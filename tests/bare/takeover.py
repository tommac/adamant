#!/usr/bin/env python3
"""A machine of an earlier release gets this image, and the earlier image back: what is on the disk stays, and nothing that was current once is accepted again.

    python tests/bare/takeover.py --from TREE [--show]

TREE is a checkout of the earlier release with its built image in target/adamant (git worktree add TREE v1.2.1; tools/build.py there). Each image runs with the simulator and
the harness of its own tree, in a process of its own; what goes from one to the other is the disk and the firmware's variables, as on a machine whose boot file was replaced.
ADAMANT_BUILD names another build of this tree.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import pickle
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve()
OWNER = "owner-token-for-the-suites-0001"
TEXT = {f"/page{i}.html": f"<p>{i}</p>" * (400 * i + 1) for i in range(9)}


def machine(tree: Path, at: Path, boot: bool = True):
    sys.path[:0] = [str(tree / "tests/security"), str(tree / "tools")]
    from harness import Machine
    disk, nvram = pickle.loads(at.read_bytes()) if at.exists() else (None, True)
    m = Machine(disk=disk if disk is None else bytearray(disk), nvram=nvram, boot=boot)
    m.token = OWNER
    return m


def keep(m, at: Path) -> None:
    """What a machine without power has: the disk without what its own memory held, and the variables"""
    m.sim.power_cut()
    at.write_bytes(pickle.dumps((bytes(m.disk), m.nvram)))


def ask(m, tool: str, args: dict | None = None, token: str | None = OWNER) -> dict:
    r = m.mcp(tool, args or {}, token)
    return {"status": r.status, "error": r.error, **(r.data if isinstance(r.data, dict) else {"data": r.data})}


def ok(m, tool: str, args: dict | None = None, token: str | None = OWNER) -> dict:
    r = ask(m, tool, args, token)
    assert not r["error"], (tool, r)
    return r


def seen(m) -> dict:
    """Everything that a caller can see of what was written"""
    files = {p: ok(m, "get_file", {"path": p}).get("content") for p in TEXT}
    records = {k: ok(m, "kv_get", {"key": k}).get("value") for k in ("n", "long")}
    return {"files": files, "records": records, "snapshot": ok(m, "ns_walk", {"path": "/dump/0/kv/n"}).get("value"), "generation": ok(m, "status", {"full": True}).get("generation")}


# --- what one image does with a disk -------------------------------------------------------------------------------------------------------------------------------------------
def write(m) -> dict:
    """The earlier release: files, records, a snapshot with an older record, a seal"""
    m.claim(OWNER)
    ok(m, "kv_put", {"key": "n", "value": "before the snapshot", "commit": True})
    ok(m, "snapshot_create")
    for p, text in TEXT.items():
        ok(m, "put_file", {"path": p, "content": text})
    for k, v in (("n", "after the snapshot"), ("long", "x" * 200)):
        ok(m, "kv_put", {"key": k, "value": v})
    ok(m, "commit")
    seal = ok(m, "factotum", {"op": "mint_cap", "ns_mask": 3, "rights": 1, "ttl_s": 3600})["token"]
    return {**seen(m), "seal": seal}


def look(m) -> dict:
    return seen(m)


def change(m) -> dict:
    """This image: a change with a commit, and a restart"""
    r = ok(m, "kv_put", {"key": "n", "value": "written by the later image", "commit": True})
    assert r.get("durable") is True, r
    m.reboot()
    return look(m)


def door(m) -> dict:
    """What a machine says that may have refused its disk: to the owner of before, and to everybody"""
    owner = ask(m, "kv_get", {"key": "n"})
    return {"ready": m.sim.ready_reached, "public": ask(m, "status", {}, None), "owner": {k: owner.get(k) for k in ("status", "error", "value")}, "uart": m.uart[-1500:]}


DO = {"write": write, "look": look, "change": change, "door": door}


def child(tree: str, act: str, at: str, back: str) -> None:
    m = machine(Path(tree), Path(at))
    said = DO[act](m)
    keep(m, Path(back))
    print("\n@@" + json.dumps(said))


def step(tree: Path, act: str, at: Path, back: Path) -> dict:
    env = dict(os.environ)
    if tree != HERE.parents[2]:
        env["ADAMANT_BUILD"] = str(tree / "target/adamant")
    r = subprocess.run([sys.executable, "-B", str(HERE), "--child", str(tree), act, str(at), str(back)], capture_output=True, text=True, env=env)
    if r.returncode:
        raise SystemExit(f"{act} with the image of {tree} failed:\n{r.stdout[-1500:]}{r.stderr[-3000:]}")
    return json.loads(r.stdout.rsplit("\n@@", 1)[1])


def main() -> None:
    if sys.argv[1:2] == ["--child"]:
        return child(*sys.argv[2:])
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--from", dest="old", type=Path, required=True)
    ap.add_argument("--show", action="store_true")
    a = ap.parse_args()
    old, new = a.old.resolve(), HERE.parents[2]
    with tempfile.TemporaryDirectory() as d:
        at = lambda n: Path(d) / n  # noqa: E731
        said = {"written": step(old, "write", at("none"), at("old"))}
        said["taken"] = step(new, "look", at("old"), at("taken"))
        said["not changed yet"] = step(old, "look", at("taken"), at("x1"))
        said["changed"] = step(new, "change", at("taken"), at("new"))
        said["earlier image, later disk"] = step(old, "door", at("new"), at("back"))
        said["later image again"] = step(new, "door", at("back"), at("x2"))
        disk, _ = pickle.loads(at("old").read_bytes())
        _, nvram = pickle.loads(at("new").read_bytes())
        at("mixed").write_bytes(pickle.dumps((disk, nvram)))
        said["disk from before"] = step(new, "door", at("mixed"), at("x3"))
    if a.show:
        print(json.dumps(said, indent=1))
    same = lambda x, y: all(said[x][k] == said[y][k] for k in ("files", "records", "snapshot", "generation"))  # noqa: E731
    checks = {
        "this image finds every file, record and snapshot of the earlier one": same("written", "taken") and said["taken"]["records"]["n"] == "after the snapshot" and said["taken"]["snapshot"] == "before the snapshot",
        "until this image changes something, the earlier one can go on with the disk": same("written", "not changed yet"),
        "a change of this image lasts, beside what was there": said["changed"]["records"]["n"] == "written by the later image" and all(said["changed"][k] == said["written"][k] for k in ("files", "snapshot")),
        "the earlier image doesn't accept a disk that this one has changed": said["earlier image, later disk"]["owner"]["value"] is None,
        "and leaves it as it is": said["later image again"]["owner"]["value"] == "written by the later image",
        "this image doesn't accept the disk from before its change": said["disk from before"]["owner"]["value"] is None,
    }
    for what, good in checks.items():
        print("ok  " if good else "FAIL", what)
    sys.exit(not all(checks.values()))


if __name__ == "__main__":
    main()
