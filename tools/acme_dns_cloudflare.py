#!/usr/bin/env python3
"""DNS hook for `adamantctl acme-issue --dns-hook` with a zone at Cloudflare. It uses the sign-in of the `cf` CLI.

  python3 tools/acme_dns_cloudflare.py --zone example.com add    _acme-challenge.www.example.com VALUE
  python3 tools/acme_dns_cloudflare.py --zone example.com remove _acme-challenge.www.example.com VALUE

`add` returns once every nameserver of the zone answers with the value. `remove` deletes the records with exactly this name
and value, and nothing else. Only `_acme-challenge` names inside the zone are accepted.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import re
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parent))

import safe_run  # noqa: E402

NAME = re.compile(r"_acme-challenge(\.[a-z0-9]([a-z0-9-]{0,61}[a-z0-9])?)+")
VALUE = re.compile(r"[A-Za-z0-9_-]{43}")
WAIT = 120.0


class HookError(RuntimeError):
    pass


def tool(*args: str) -> str:
    try:
        done = safe_run.run(list(args), timeout=60, max_output=4 << 20, text=True)
    except OSError as e:
        raise HookError(f"{args[0]} did not start: {e.strerror}") from None
    if done.returncode:
        raise HookError(f"{args[0]} failed: {done.stderr.strip()[-400:]}")
    return done.stdout


def ours(zone: str, name: str, value: str) -> list[str]:
    """The ids of the TXT records with this name and value."""
    listed = json.loads(tool("cf", "dns", "records", "list", "--zone", zone, "--type", "TXT", "--name-exact", name))
    listed = listed.get("result", []) if isinstance(listed, dict) else listed
    return [r["id"] for r in listed if r["type"] == "TXT" and r["name"] == name and r["content"].strip('"') == value]


def answers(server: str, name: str, value: str) -> bool:
    try:
        return f'"{value}"' in tool("dig", "+short", "+time=3", "+tries=1", name, "TXT", f"@{server}").split()
    except HookError:
        return False        # no answer this time


def add(zone: str, name: str, value: str) -> None:
    if not ours(zone, name, value):
        body = {"type": "TXT", "name": name, "content": f'"{value}"', "ttl": 60}
        tool("cf", "dns", "records", "create", "--zone", zone, "--body", json.dumps(body))
    servers = tool("dig", "+short", "+time=3", "+tries=1", zone, "NS", "@1.1.1.1").split()
    if not servers:
        raise HookError(f"no nameservers found for {zone}")
    end = time.monotonic() + WAIT
    while waiting := [s for s in servers if not answers(s, name, value)]:
        if time.monotonic() > end:
            raise HookError(f"{', '.join(waiting)} did not answer with the new record within {WAIT:.0f} seconds")
        time.sleep(2.0)


def remove(zone: str, name: str, value: str) -> None:
    for record in ours(zone, name, value):
        tool("cf", "dns", "records", "delete", record, "--zone", zone, "--force")
    if ours(zone, name, value):
        raise HookError(f"the record {name} is still there")


def main(argv: list[str] | None = None) -> int:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0], allow_abbrev=False)
    p.add_argument("--zone", required=True)
    p.add_argument("op", choices=["add", "remove"])
    p.add_argument("name")
    p.add_argument("value")
    args = p.parse_args(argv)
    try:
        if not NAME.fullmatch(args.name) or not args.name.endswith("." + args.zone):
            raise HookError(f"{args.name!r} is not an _acme-challenge name in {args.zone}")
        if not VALUE.fullmatch(args.value):
            raise HookError("the value is not the answer to an ACME challenge")
        (add if args.op == "add" else remove)(args.zone, args.name, args.value)
    except (HookError, safe_run.ChildError, ValueError, KeyError) as e:
        print(f"acme_dns_cloudflare: {e}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
