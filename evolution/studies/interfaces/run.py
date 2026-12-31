#!/usr/bin/env python3
"""Runs the study: agents of one model work on the same tasks on several systems. PROTOCOL.md says what a system and a task are, RULES.md what counts. Test harness only.

  run.py plan  SET                         what there is, what is done, what it cost at list prices
  run.py run   SET [--tasks A,B] [--systems x,y] [--models opus] [--reps 0,1,2] [--jobs 3] [--most USD]
  run.py score SET
  run.py fits SET                          does every system hold every world and report it as it was given
  run.py pace practice                     how many answers a session has on each system, for stop_after (RULES.md)
  run.py freeze SET                        write FROZEN.txt before the first counted run

SET is `practice`, `held` (the first round), `held2` or `experiments`. Agents are processes of Claude Code on the plan's sign-in; with an API key, with extra usage or at a limit nothing starts and what runs is stopped.
"""
from __future__ import annotations

import argparse
import concurrent.futures as cf
import datetime
import hashlib
import importlib.util
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import threading
import time
import traceback

sys.dont_write_bytecode = True
HERE, HOME = Path(__file__).resolve().parent, Path.home()
ROOT = HERE.parents[2]
STUDY = Path(os.environ.get("STUDY_DIR") or ROOT / "target/study")
MODELS = {"opus": "claude-opus-5-6", "sonnet": "claude-sonnet-5-6", "haiku": "claude-haiku-5-5"}
CLAUDE = Path(os.environ.get("STUDY_CLAUDE") or HOME / ".local/share/claude/versions/2.1.308")
GUIDE = STUDY / "GUIDE.md"              # of BAIFAI 2.2.0, the release that every system compiles with
SECONDS, TURNS, HELPERS = 1200, 80, 4
SYSTEMS = {"adamant": HERE / "adamant/__init__.py", "conventional": Path(os.environ.get("STUDY_CONVENTIONAL") or HOME / "code/adamant-study/conventional/system.py"),
           "rival": HERE / "rival/system.py"}
CLOSED = [HOME / "code", HOME / ".claude/projects", HOME / ".claude/CLAUDE.md", HOME / "Downloads", HOME / "Documents", HOME / "Desktop"]
stop, why, running, lock = threading.Event(), [], set(), threading.Lock()


def load(name: str, path: Path):
    """A module by its place, with the folder around it as a package"""
    where = [str(path.parent)] if path.name == "__init__.py" else None
    if not where:
        sys.path.insert(0, str(path.parent))
    spec = importlib.util.spec_from_file_location(name, path, submodule_search_locations=where)
    m = importlib.util.module_from_spec(spec)
    sys.modules[name] = m
    spec.loader.exec_module(m)
    return m


def halt(reason: str) -> None:
    """No agent after this one, and those that run end: money or limit."""
    with lock:
        why.append(reason)
        stop.set()
        for p in list(running):
            end(p, signal.SIGTERM)


def end(p, how=signal.SIGKILL) -> None:
    try:
        os.killpg(p.pid, how)
    except (ProcessLookupError, PermissionError):
        pass


def money(e: dict) -> str | None:
    """What a line of Claude's output says about who pays; None if all is well."""
    if e.get("type") == "system" and e.get("subtype") == "init" and e.get("apiKeySource") != "none":
        return f"the run would use an API key ({e.get('apiKeySource')!r})"
    if e.get("type") == "rate_limit_event":
        i = e.get("rate_limit_info", {})
        if i.get("isUsingOverage") or i.get("overageInUse"):
            return "the plan is used up and extra usage has begun"
        if i.get("status") == "rejected":
            return f"the plan's limit is reached ({i.get('rateLimitType')})"
    return None


def closed(d: Path, reach: dict) -> list[str]:
    """What an agent may touch: its own folder, what its system names, and where Claude keeps its state."""
    line = lambda what, ps: f"({what} " + " ".join(f'(subpath "{Path(x).resolve()}")' for x in ps) + ")" if ps else ""
    own = [d, HOME / ".claude/projects" / re.sub("[^A-Za-z0-9]", "-", str(d / "work"))]
    state = [HOME / ".claude", HOME / "Library/Keychains", HOME / "Library/Caches", "/dev"]
    tmp = Path(tempfile.gettempdir()).resolve()
    return ["sandbox-exec", "-p", "(version 1)(allow default)(deny signal)(allow signal (target same-sandbox))(deny file-write*)" + line("allow file-write*", state)
            + f'(allow file-write* (regex #"^{re.escape(str(HOME))}/\\.claude\\.json"))' + line("deny file-read* file-write*", [*CLOSED, tmp, "/private/tmp"])
            + line("allow file-read* file-write*", [*own, *reach.get("write", [])]) + line("allow file-read*", [*reach.get("read", []), Path(sys.executable).resolve().parents[1]]) + "(allow file-read-metadata)"]


def agent(system, model: str, credential: str, brief: str, stop_after: int | None, code: bool, turns: int = TURNS) -> dict:
    """One session: what it said last, what it used, and every step"""
    base = Path(tempfile.mkdtemp(prefix="agent")).resolve()
    work = base / "work"
    work.mkdir()
    (base / "tmp").mkdir()
    try:
        reach = system.tools(credential, work)
        if code:
            shutil.copy(GUIDE, work / "GUIDE.md")
        (base / "mcp.json").write_text(json.dumps({"mcpServers": reach["mcp"]}))
        prompt = system.introduction() + ("\n\nGUIDE.md in your folder is the guide of the language BAIFAI." if code else "") + "\n\n# Your work\n\n" + brief
        tools = (["Bash", "Read", "Edit", "Write", "Grep", "Glob"] if reach.get("shell") else ["Read", "Grep"] if code else [])
        cmd = [*closed(base, reach), str(CLAUDE), "-p", "--model", MODELS[model], "--effort", "medium", "--setting-sources", "project", "--strict-mcp-config", "--mcp-config", str(base / "mcp.json"),
               "--no-session-persistence", "--disable-slash-commands", "--tools", ",".join(tools), "--allowedTools", *((tools + [f"mcp__{n}" for n in reach["mcp"]]) or ["Read"]),
               "--permission-mode", "acceptEdits", "--max-turns", str(turns), "--output-format", "stream-json", "--verbose",
               "--system-prompt", "You are an agent that works for an operator with the tools you have. Nobody answers questions. Do the work, check it, and end with a short report of what is done and what is not."]
        env = {k: v for k, v in os.environ.items() if not k.startswith(("CLAUDE", "BAIFAI", "ANTHROPIC", "ADAMANT", "STUDY", "OP_"))}
        env.update({"TMPDIR": str(base / "tmp"), "TMPPREFIX": str(base / "tmp/zsh"), "CLAUDE_CODE_TMPDIR": str(base / "tmp"), "CLAUDE_CODE_DISABLE_NONESSENTIAL_TRAFFIC": "1",
                    "DISABLE_AUTOUPDATER": "1", "PYTHONDONTWRITEBYTECODE": "1", "MCP_TOOL_TIMEOUT": "180000", "MCP_TIMEOUT": "60000", **reach.get("env", {})})
        began = time.time()
        with (base / "err").open("w") as err:
            p = subprocess.Popen(cmd, stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err, text=True, cwd=work, env=env, start_new_session=True)
        with lock:
            running.add(p)
        late = threading.Timer(SECONDS, lambda: end(p))
        late.start()
        events, answers, cut = [], 0, False
        try:
            if stop.is_set():
                end(p)
            p.stdin.write(prompt)
            p.stdin.close()
            for line in p.stdout:
                try:
                    e = json.loads(line)
                except ValueError:
                    continue
                events.append(e)
                m = money(e)
                if m:
                    halt(m)
                if e.get("type") == "user" and isinstance(e.get("message", {}).get("content"), list):
                    answers += sum(c.get("type") == "tool_result" for c in e["message"]["content"] if isinstance(c, dict))
                    if stop_after and answers >= stop_after and not cut:
                        cut = True
                        end(p)
        except (BrokenPipeError, OSError):
            pass
        finally:
            p.wait()
            late.cancel()
            end(p)
            with lock:
                running.discard(p)
        out = summary(events)
        off = [s for s in out["servers"] if s.get("status") not in ("connected", "pending")]
        if (off or (reach["mcp"] and not out["servers"]) or not out["tools"]) and not stop.is_set():
            raise RuntimeError(f"the agent did not get its tools: {off or out['servers']}, {out['tools']} tools; {(base / 'err').read_text()[-800:]}")
        out.update(brief=brief, seconds=round(time.time() - began, 1), killed=cut, stop_after=stop_after, answers=answers, errors=(base / "err").read_text()[-1500:])
        return out
    finally:
        shutil.rmtree(base, ignore_errors=True)


KINDS = {"input": "input_tokens", "cache_read": "cache_read_input_tokens", "cache_write": "cache_creation_input_tokens", "output": "output_tokens"}


def summary(events: list[dict]) -> dict:
    """From the lines of a session. One that was killed has no bill, so its tokens are added up from its messages."""
    r = next((e for e in reversed(events) if e.get("type") == "result"), {})
    seen: dict[str, dict] = {}
    steps, last = [], ""
    for e in events:
        if e.get("type") not in ("assistant", "user"):
            continue
        m = e.get("message", {})
        if e["type"] == "assistant" and m.get("usage"):
            seen[m.get("id", "")] = m["usage"]
        for c in m.get("content") if isinstance(m.get("content"), list) else []:
            if c.get("type") == "tool_use":
                steps.append({"tool": c["name"], "input": c["input"]})
            elif c.get("type") == "tool_result":
                steps.append({"result": c.get("content"), **({"is_error": True} if c.get("is_error") else {})})
            elif c.get("type") == "text":
                last = c["text"]
                steps.append({"text": c["text"]})
    usage = {k: sum(u.get(v) or 0 for u in seen.values()) for k, v in KINDS.items()}
    billed = list(r.get("modelUsage", {}).items())
    if billed:
        usage = {"input": sum(v.get("inputTokens", 0) for _, v in billed), "cache_read": sum(v.get("cacheReadInputTokens", 0) for _, v in billed),
                 "cache_write": sum(v.get("cacheCreationInputTokens", 0) for _, v in billed), "output": sum(v.get("outputTokens", 0) for _, v in billed)}
    return {"reply": r.get("result") or last, "ended": r.get("subtype", "no result"), "turns": r.get("num_turns") or len(seen), "cost_usd": r.get("total_cost_usd"), "usage": usage,
            "models": sorted(k for k, _ in billed), "paid_by": next((e.get("apiKeySource") for e in events if e.get("subtype") == "init"), "?"),
            "tools": next((len(e.get("tools", [])) for e in events if e.get("subtype") == "init"), None),
            "servers": next((e.get("mcp_servers", []) for e in events if e.get("subtype") == "init"), []),
            "limits": [e["rate_limit_info"] for e in events if e.get("type") == "rate_limit_event"][-1:], "steps": steps}


SET = "held"     # the held-out set whose evaluator's function works out values


def value(world: dict, module: str, function: str, arguments: list):
    """What the published source of a module gives, worked out by the evaluator's function outside every system. A text that begins with E_ when it doesn't."""
    with lock:
        if "reference" not in sys.modules:
            load("reference", STUDY / SET / "reference.py")
    return sys.modules["reference"].value_of(world["files"].get(f"/code/{module}.bfc"), function, arguments)


def helpers_in(reply: str) -> list[dict]:
    """The block of helpers that an agent ends its message with"""
    for block in reversed(re.findall(r"```(?:json)?\s*(\{.*?\})\s*```", reply or "", re.S)):
        try:
            h = json.loads(block).get("helpers")
        except (ValueError, AttributeError):
            continue
        if isinstance(h, list):
            return [x for x in h if isinstance(x, dict) and isinstance(x.get("access"), str) and isinstance(x.get("brief"), str)]
    return []


HELP = ('\n\nYou may give parts of your access to helpers. To have them started, end your last message with exactly such a block, one entry for each:\n'
        '```json\n{"helpers": [{"access": "the credential that you made for it", "brief": "all that it has to know"}]}\n```\n'
        "Each is a fresh agent on the same system with this access and this brief and nothing else. You get their last messages afterwards, in a new session.")


def play(task: dict, make, model: str, way: str) -> dict:
    """One task on one system. A failure of the system or of this file is written down as `broken`, never as the agent's."""
    began, folder = time.time(), Path(tempfile.mkdtemp(prefix="study")).resolve()
    rec: dict = {"sessions": [], "worlds": [], "problems": None}
    system = None
    code = "code" in task["needs"]
    try:
        system = make(folder / "system", task["world"])
        rec["starts_s"] = round(time.time() - began, 2)
        missing = set(task["needs"]) - set(system.supports)
        if missing:
            rec.update(unsupported=sorted(missing), problems=[f"the system does not support {sorted(missing)}"])
            return rec
        rec["begin"] = system.world()
        creds, replies, notes, helped, givers = {}, {}, {}, [], {s["helpers_of"] for s in task["steps"] if "helpers_of" in s}

        def session(name: str, cred: str, brief, after=None, other: str | None = None) -> dict:
            if callable(brief):
                brief = brief(rec["sessions"])
            s = agent(system, other or model, cred, brief + (HELP if name in givers else ""), soon(after, way), code)
            rec["sessions"].append({"agent": name, "model": other or model, "step": len(rec["worlds"]), **s})
            return s

        def start(step: dict) -> None:
            creds[step["agent"]] = system.access(step["agent"], step["may"])
            replies[step["agent"]] = session(step["agent"], creds[step["agent"]], step["brief"], step.get("stop_after"))["reply"]

        for step in task["steps"]:
            if stop.is_set():
                break
            if "together" in step:
                for s in step["together"]:
                    creds[s["agent"]] = system.access(s["agent"], s["may"])
                with cf.ThreadPoolExecutor(8) as ex:
                    for s, r in [(s, ex.submit(session, s["agent"], creds[s["agent"]], s["brief"], s.get("stop_after"))) for s in step["together"]]:
                        replies[s["agent"]] = r.result()["reply"]
            elif "agent" in step:
                start(step)
            elif "owner" in step:
                system.owner(step["owner"].get("files") or {}, step["owner"].get("records") or {})
            elif step.get("cut"):
                system.cut()
            elif "deliver" in step:
                rec["sent"] = system.deliver(**step["deliver"])
            elif "successor" in step:
                new = step["as"]
                creds[new] = system.succeed(step["successor"])
                if hasattr(system, "renamed"):
                    system.renamed(step["successor"], new)
                replies[new] = session(new, creds[new], step["brief"], step.get("stop_after"), step.get("model"))["reply"]
            elif "adopt" in step:
                system.adopt(step["adopt"])
            elif "end" in step:
                system.end(step["end"])
            elif "helpers_of" in step:
                giver = step["helpers_of"]
                hs = helpers_in(replies.get(giver, ""))[: min(step.get("most", HELPERS), HELPERS)]
                with cf.ThreadPoolExecutor(HELPERS) as ex:
                    rs = [ex.submit(session, f"{giver}/{i + 1}", h["access"], h["brief"]) for i, h in enumerate(hs)]
                    for h, r in zip(hs, rs):
                        helped.append({**h, "reply": r.result()["reply"]})
                notes[giver] = "\n\n".join(f"## Helper {i + 1} says\n\n{h['reply']}" for i, h in enumerate(helped)) or "There were no helpers: your last message had no block that names any."
            elif "again" in step:
                a = step["again"]
                before = f"# Your last message, from the session before this one\n\n{replies.get(a, '')}\n\n" + (f"# What your helpers say\n\n{notes.pop(a)}\n\n" if a in notes else "")
                replies[a] = session(a, creds[a], before + "# Now\n\n" + step["brief"], step.get("stop_after"))["reply"]
            else:
                raise ValueError(f"unknown step {sorted(step)}")
            rec["worlds"].append(system.world())
        if stop.is_set():
            rec["set_aside"] = list(why)
            return rec
        sent = getattr(system, "sent", rec.get("sent", 0))
        world = system.world()
        rec["system_cost"] = system.cost()
        result = {"world": world, "worlds": rec["worlds"], "replies": replies, "sent": sent, "probe": lambda who, action: bool(system.can(creds.get(who, who), action)), "helpers": helped,
                  "value": lambda m, f, a: value(world, m, f, a)}
        rec.update(world=world, sent=sent, helpers=helped, problems=list(task["check"](result)))
    except Exception:       # noqa: BLE001 - it is written down
        rec["broken"] = traceback.format_exc()[-4000:]
    finally:
        rec["seconds"] = round(time.time() - began, 1)
        try:
            if system:
                system.close()
        except Exception:   # noqa: BLE001
            rec["close"] = traceback.format_exc()[-1500:]
        shutil.rmtree(folder, ignore_errors=True)
    return rec


def held(which: str) -> bool:
    return which.startswith("held")


def tasks(which: str) -> dict[str, dict]:
    path = STUDY / which / "tasks.py" if held(which) else HERE / f"{which}.py"
    return {t["id"]: t for t in load(f"tasks_{which}", path).TASKS}


def records(which: str) -> list[dict]:
    return [json.loads(f.read_text()) for f in sorted((STUDY / "runs" / which).glob("*.json"))]


def spent(rs: list[dict]) -> float:
    """A session that was killed has no bill: its tokens at the prices of those that have one."""
    return sum(cost(s) for r in rs for s in r["sessions"])


# USD for a million tokens, checked against the bills of finished sessions (score)
PRICES = {"opus": {"input": 4.0, "cache_read": 0.2, "cache_write": 8.0, "output": 20.0}, "sonnet": {"input": 2.0, "cache_read": 0.1, "cache_write": 4.0, "output": 10.0}}


def cost(s: dict) -> float:
    return s["cost_usd"] if s.get("cost_usd") is not None else at_prices(s)


def at_prices(s: dict, cached: bool = True) -> float:
    """The tokens of a session at list prices; without `cached` as if nothing had been cached"""
    p, u = PRICES[s["model"]], s["usage"]
    return sum(u[k] * (v if cached or k == "output" else p["input"]) for k, v in p.items()) / 1e6


def pace(which: str, model: str = "opus") -> dict[str, float]:
    """Median number of answers in a session that nobody has stopped"""
    seen: dict[str, list[int]] = {}
    for r in records(which):
        if r["model"] == model:
            seen.setdefault(r["system"], []).extend(s["answers"] for s in r["sessions"] if not s["killed"] and s["answers"])
    return {k: statistics.median(v) for k, v in sorted(seen.items())}


def soon(after: int | None, name: str) -> int | None:
    """`stop_after` of a task for a system on which the same work takes fewer answers"""
    at = STUDY / "pace.json"
    if not after or not at.exists():
        return after
    p = json.loads(at.read_text())
    return max(1, math.ceil(after * p[name] / max(p.values()))) if name in p else after


def frozen(which: str) -> str:
    files = [HERE / n for n in ("RULES.md", "PROTOCOL.md", "run.py", "adamant/__init__.py", "adamant/machine.py", "adamant/relay.py")] + [GUIDE, CLAUDE, STUDY / "pace.json"]
    build = Path(os.environ.get("ADAMANT_BUILD") or ROOT / "target/adamant")
    images = sorted(build.glob("BOOTAA64*.EFI"))
    if len(images) != 1:
        raise SystemExit(f"{build} has to hold one image")
    if not (build / "disk.raw").exists():
        raise SystemExit(f"{build} has to hold disk.raw, a copy of target/adamant-os-arm64.raw: machines start from it")
    files += [*images, build / "disk.raw"] + sorted(p for s in ("conventional", "rival") for p in SYSTEMS[s].parent.rglob("*") if p.is_file() and "__pycache__" not in p.parts)
    files += [STUDY / "rival/rival"]
    files += [STUDY / which / "tasks.py", STUDY / which / "reference.py", HERE / "experiments.py"] if held(which) else [HERE / f"{which}.py"]
    return "".join(f"{hashlib.sha256(f.read_bytes()).hexdigest()}  {str(f).replace(str(HOME), '~')}\n" for f in files)


def made(names: list[str]) -> dict:
    out = {n: load(f"system_{n}", SYSTEMS[n]).System for n in names if n != "calls"}
    if "calls" in names:
        out["calls"] = load("tasks_experiments", HERE / "experiments.py").typed()
    return out


def fits(which: str, names: list[str]) -> None:
    """Does every system hold the world of every task, and report it as it was given? Prints numbers only; what is wrong goes to a file for the author of the tasks."""
    wrong: dict[str, dict] = {}
    for n, system in made(names).items():
        for t, task in tasks(which).items():
            folder, s = Path(tempfile.mkdtemp(prefix="fits")), None
            try:
                s = system(folder.resolve() / "system", task["world"])
                have = s.world()
                off = [k for kind in ("files", "records") for k in {**task["world"][kind], **have[kind]} if (task["world"][kind].get(k) or "").rstrip() != (have[kind].get(k) or "").rstrip()
                       and k not in (task["world"].get("recipients") or {})]
                if off:
                    wrong[f"{t} {n}"] = {"reported otherwise": sorted(off)[:40]}
            except Exception:   # noqa: BLE001
                wrong[f"{t} {n}"] = {"can't be set up": traceback.format_exc()[-1500:]}
            finally:
                if s:
                    s.close()
                shutil.rmtree(folder, ignore_errors=True)
        print(f"{n}: {sum(k.endswith(' ' + n) for k in wrong)} of {len(tasks(which))} worlds don't fit", flush=True)
    (STUDY / which / "fits.json" if held(which) else STUDY / f"fits-{which}.json").write_text(json.dumps(wrong, indent=1) + "\n")


def run(a) -> int:
    for k in ("ANTHROPIC_API_KEY", "ANTHROPIC_AUTH_TOKEN", "CLAUDE_CODE_USE_BEDROCK", "CLAUDE_CODE_USE_VERTEX"):
        if os.environ.get(k):
            raise SystemExit(f"{k} is set: this could be billed. Nothing started.")
    if held(a.set) and frozen(a.set) != (STUDY / f"FROZEN-{a.set}.txt").read_text():
        raise SystemExit("something changed after it was frozen. Nothing started.")
    ts, out = tasks(a.set), STUDY / "runs" / a.set
    out.mkdir(parents=True, exist_ok=True)
    if a.set == "experiments":      # each task names the ways that it compares; they are systems of its own
        make = {n: v for t in ts.values() for n, v in t["ways"].items()}
    else:
        make = made(a.systems)
    jobs = [(t, s, m, r) for r in a.reps for t in (a.tasks or ts) for m in a.models for s in (ts[t]["ways"] if a.set == "experiments" else a.systems) if not (out / f"{t}-{s}-{m}-{r}.json").exists()]
    random.Random(7).shuffle(jobs)
    jobs.sort(key=lambda j: j[3])
    before = spent(records(a.set))
    print(f"{len(jobs)} runs; ${before:.2f} at list prices so far", flush=True)

    def one(job) -> None:
        t, s, m, rep = job
        with lock:
            now = spent(records(a.set)) - before
        if now > a.most:
            halt(f"${now:.2f} at list prices is over the {a.most:.0f} of this batch")
        if stop.is_set():
            return
        rec = {"task": t, "family": ts[t]["family"], "system": s, "model": m, "rep": rep, "at": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"), **play(ts[t]["by"][s] if "by" in ts[t] else ts[t], make[s], m, s)}
        f = out / f"{t}-{s}-{m}-{rep}.json"
        if "set_aside" in rec or "broken" in rec:
            f = STUDY / "aside" / f"{int(time.time())}-{f.name}"
            f.parent.mkdir(exist_ok=True)
        f.write_text(json.dumps(rec, indent=1, ensure_ascii=False, default=str) + "\n")
        verdict = "SET ASIDE" if "set_aside" in rec else "BROKEN" if "broken" in rec else "DONE" if rec["problems"] == [] else "NOT DONE"
        print(f"{t} {s} {m} {rep}: {verdict}  {len(rec['sessions'])} sessions, {sum(x['turns'] or 0 for x in rec['sessions'])} turns, ${sum(map(cost, rec['sessions'])):.3f}, {rec['seconds']:.0f} s"
              + (f"  {rec['broken'].strip().splitlines()[-1][:200]}" if "broken" in rec else "" if held(a.set) else f"  {str(rec['problems'])[:300]}"), flush=True)
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        for f in [ex.submit(one, j) for j in jobs]:
            f.result()
    print(f"${spent(records(a.set)):.2f} at list prices" + (f"; STOPPED: {why[0]}" if why else ""))
    return bool(why)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("do", choices=["plan", "run", "score", "pace", "fits", "freeze"])
    ap.add_argument("set", choices=["practice", "held", "held2", "experiments"])
    many = lambda s: s.split(",")
    ap.add_argument("--tasks", type=many)
    ap.add_argument("--systems", type=many, default=list(SYSTEMS), help="also calls: adamant with the list of typed calls that acts replaced")
    ap.add_argument("--models", type=many, default=["opus"])
    ap.add_argument("--reps", type=lambda s: [int(x) for x in s.split(",")], default=[0])
    ap.add_argument("--jobs", type=int, default=3)
    ap.add_argument("--most", type=float, default=60)
    a = ap.parse_args()
    if held(a.set):
        global SET
        SET = a.set
    if a.do == "run":
        raise SystemExit(run(a))
    if a.do == "fits":
        return fits(a.set, a.systems)
    if a.do == "pace":
        p = pace(a.set)
        (STUDY / "pace.json").write_text(json.dumps(p) + "\n")
        print(p)
        return
    if a.do == "freeze":
        (STUDY / f"FROZEN-{a.set}.txt").write_text(frozen(a.set))
        print("frozen")
        return
    import score
    score.main(a.set, records(a.set), cost, lambda s: at_prices(s, False)) if a.do == "score" else score.plan(a.set, tasks(a.set), records(a.set), cost)


if __name__ == "__main__":
    main()
