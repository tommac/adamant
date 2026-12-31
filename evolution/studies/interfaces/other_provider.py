#!/usr/bin/env python3
"""Does a task go on when its next agent is a model of another provider? The tasks S1 and S2 of experiments.py, where the first agent (Claude) is stopped in the
middle and the second one is Codex on its own sign-in, never with an API key.

    ADAMANT_SIM=hvf ADAMANT_BUILD=DIR python other_provider.py [--ways view,history] [--every] [--reps 0,1] [--model NAME] [--out FILE]

--every    the test of section 05 of the plan: each agent is killed as soon as something durable has come of its work, the power of the machine fails, and a model of the
           other provider goes on, in turns, until one of them ends by itself. With `history` it gets the transcripts of all that came before. A session of Codex that was
           killed doesn't say what it used, so that stays unknown.

A small trial and no part of the counted runs: it shows that the hand-over works without anything that belongs to one provider, and what each way of handing over
costs in tokens. Prices of two providers are not compared. Test harness only.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run  # noqa: E402

CODEX = shutil.which("codex") or "codex"
SECONDS = 900


class Until(int):
    """A `stop_after` that is reached when something durable has changed: run.py asks `answers >= stop_after` after each answer."""
    def __new__(cls, system):
        self = super().__new__(cls, 1)
        self.system, self.before = system, system.world()
        return self

    def __le__(self, answers) -> bool:
        return self.system.world() != self.before


def told(item: dict) -> list[dict]:
    """A step of Codex in the form in which run.py keeps those of Claude"""
    if item.get("type") == "agent_message":
        return [{"text": item.get("text", "")}]
    if "mcp" not in str(item.get("type")):
        return []
    return [{"tool": item.get("tool"), "input": item.get("arguments")}, {"result": (item.get("result") or {}).get("content") or str(item.get("error"))}]


def codex(system, model: str, credential: str, brief: str, until: Until | None = None) -> dict:
    """One session of Codex with the tools of the system and nothing else"""
    base = Path(tempfile.mkdtemp(prefix="codex")).resolve()
    work = base / "work"
    work.mkdir()
    try:
        reach = system.tools(credential, work)
        cmd = [CODEX, "exec", "--json", "--ephemeral", "--ignore-user-config", "--ignore-rules", "--skip-git-repo-check", "-s", "read-only", "-C", str(work),
               "-c", "features.shell_tool=false", "-c", 'web_search="disabled"', "-c", 'forced_login_method="chatgpt"', *(["-m", model] if model else [])]
        for name, s in reach["mcp"].items():
            at = f"mcp_servers.{name}"
            cmd += ["-c", f"{at}.command={json.dumps(s['command'])}", "-c", f"{at}.args={json.dumps(s.get('args', []))}", "-c", f"{at}.tool_timeout_sec=180", "-c", f"{at}.startup_timeout_sec=60",
                    "-c", f'{at}.default_tools_approval_mode="approve"']
            for k, v in (s.get("env") or {}).items():
                cmd += ["-c", f"{at}.env.{k}={json.dumps(v)}"]
        env = {k: v for k, v in os.environ.items() if not k.startswith(("CLAUDE", "BAIFAI", "ANTHROPIC", "ADAMANT", "STUDY", "OP_", "OPENAI", "CODEX"))}
        began = time.time()
        with (base / "err").open("w") as err:
            p = subprocess.Popen([*cmd, "-"], stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=err, text=True, cwd=work, env=env, start_new_session=True)
        late = threading.Timer(SECONDS, lambda: run.end(p))
        late.start()
        events, killed = [], False
        p.stdin.write(system.introduction() + "\n\n# Your work\n\n" + brief)
        p.stdin.close()
        for x in p.stdout:
            if x.startswith("{"):
                events.append(json.loads(x))
                if until is not None and not killed and events[-1].get("type") == "item.completed" and "mcp" in str(events[-1]["item"].get("type")) and until <= 1:
                    killed = True
                    run.end(p)
        p.wait()
        late.cancel()
        run.end(p)
        used = [e["usage"] for e in events if e.get("type") == "turn.completed" and e.get("usage")]
        items = [e["item"] for e in events if e.get("type") == "item.completed" and isinstance(e.get("item"), dict)]
        calls = [i for i in items if "mcp" in str(i.get("type"))]
        return {"reply": next((i.get("text") for i in reversed(items) if i.get("type") == "agent_message"), None), "usage": {k: sum(u.get(k) or 0 for u in used) for k in {k for u in used for k in u}},
                "calls": len(calls), "killed": killed, "kinds": sorted({str(i.get("type")) for i in items}), "seconds": round(time.time() - began, 1), "ended": p.returncode,
                "errors": [e for e in events if e.get("type") in ("error", "turn.failed")][:3] or (base / "err").read_text()[-600:] * (p.returncode != 0 and not killed), "steps": [s for i in items for s in told(i)]}
    finally:
        shutil.rmtree(base, ignore_errors=True)


class Turns:
    """The steps of --every: they depend on how the last session ended, so they are made while the task runs."""
    def __init__(self, first: dict, then: str, whole: bool, sessions: list, most: int = 14):
        self.first, self.then, self.whole, self.sessions, self.most, self.asked = first, then, whole, sessions, most, False

    def history(self, sessions: list[dict]) -> str:
        out = [self.then, "# Everything that the agents before you did"]
        for n, s in enumerate(sessions):
            out.append(f"## Agent {n + 1}")
            for x in s["steps"]:
                out.append("It said: " + x["text"] if "text" in x else f"It called {x['tool']} {json.dumps(x['input'], ensure_ascii=False)}" if "tool" in x else
                           "It was told: " + ("".join(c.get("text", "") for c in x["result"] if isinstance(c, dict)) if isinstance(x.get("result"), list) else str(x.get("result"))))
        return "\n\n".join(out)

    def __iter__(self):
        if not self.asked:              # run.py looks through the steps once before it begins
            self.asked = True
            return
        yield {**self.first, "stop_after": -1}
        n = 0
        while self.sessions[-1]["killed"] and n < self.most:
            n += 1
            yield {"cut": True}
            yield {"successor": f"a{n - 1}" if n > 1 else self.first["agent"], "as": f"a{n}", "brief": self.history if self.whole else self.then, "stop_after": -1, "model": "codex" if n % 2 else "opus"}


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--ways", default="view,history")
    ap.add_argument("--tasks", default="S1,S2")
    ap.add_argument("--reps", default="0")
    ap.add_argument("--every", action="store_true")
    ap.add_argument("--model", default="")
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    if any(os.environ.get(k) for k in ("ANTHROPIC_API_KEY", "OPENAI_API_KEY", "CODEX_API_KEY")):
        raise SystemExit("an API key is set: this could be billed. Nothing started.")
    if "ChatGPT" not in "".join(subprocess.run([CODEX, "login", "status"], capture_output=True, text=True).__dict__[k] for k in ("stdout", "stderr")):
        raise SystemExit("Codex is not signed in with its plan. Nothing started.")
    claude, seen = run.agent, []

    def either(system, model, credential, brief, stop_after, code, *more):
        until = Until(system) if stop_after == -1 else None
        if model != "codex":
            seen.append(claude(system, model, credential, brief, until or stop_after, code, *more))
        else:
            s = codex(system, a.model, credential, brief, until)
            seen.append({**s, "ended": str(s["ended"]), "turns": s["calls"], "cost_usd": None, "models": [a.model or "default of Codex"], "stop_after": None, "answers": s["calls"], "brief": brief})
        return seen[-1]
    run.agent = either
    ts, out = run.tasks("experiments"), []
    for t in a.tasks.split(","):
        for w in a.ways.split(","):
            task = ts[t]["by"][w]
            steps = [{**s, "model": "codex"} if "successor" in s else s for s in task["steps"]]
            for rep in map(int, a.reps.split(",")):
                seen.clear()
                if a.every:
                    steps = Turns(task["steps"][0], ts[t]["by"]["view"]["steps"][1]["brief"], w == "history", seen)
                r = run.play({**task, "steps": steps}, ts[t]["ways"][w], "opus", w)
                out.append({"task": t, "way": w, "every": a.every, "rep": rep, **{k: r.get(k) for k in ("problems", "broken", "seconds")},
                            "sessions": [{k: s.get(k) for k in ("agent", "models", "usage", "answers", "killed", "seconds", "ended", "errors", "reply")} | {"brief": len(s["brief"])} for s in r["sessions"]]})
                x = out[-1]["sessions"]
                print(t, w, rep, "DONE" if r.get("problems") == [] else r.get("broken") or r.get("problems"), r.get("sent"), [(s["models"], s["answers"], s["killed"], s["brief"], s["usage"]) for s in x], flush=True)
    if a.out:
        a.out.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
