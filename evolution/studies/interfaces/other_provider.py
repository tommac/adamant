#!/usr/bin/env python3
"""Does a task go on when its next agent is a model of another provider? The tasks S1 and S2 of experiments.py, where the first agent (Claude) is stopped in the
middle and the machine restarts. The second one is Codex on its own sign-in, never with an API key.

    ADAMANT_SIM=hvf ADAMANT_BUILD=DIR python other_provider.py [--ways view,history] [--reps 0,1] [--model NAME] [--out FILE]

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
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import run  # noqa: E402

CODEX = shutil.which("codex") or "codex"
SECONDS = 900


def codex(system, model: str, credential: str, brief: str) -> dict:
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
        p = subprocess.run([*cmd, "-"], input=system.introduction() + "\n\n# Your work\n\n" + brief, capture_output=True, text=True, cwd=work, env=env, timeout=SECONDS)
        events = [json.loads(x) for x in p.stdout.splitlines() if x.startswith("{")]
        used = [e["usage"] for e in events if e.get("type") == "turn.completed" and e.get("usage")]
        items = [e["item"] for e in events if e.get("type") == "item.completed" and isinstance(e.get("item"), dict)]
        calls = [i for i in items if "mcp" in str(i.get("type"))]
        return {"reply": next((i.get("text") for i in reversed(items) if i.get("type") == "agent_message"), None), "usage": {k: sum(u.get(k) or 0 for u in used) for k in {k for u in used for k in u}},
                "calls": len(calls), "kinds": sorted({str(i.get("type")) for i in items}), "seconds": round(time.time() - began, 1), "ended": p.returncode,
                "errors": [e for e in events if e.get("type") in ("error", "turn.failed")][:3] or p.stderr[-600:] * (p.returncode != 0), "steps": calls}
    finally:
        shutil.rmtree(base, ignore_errors=True)


def main() -> None:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--ways", default="view,history")
    ap.add_argument("--tasks", default="S1,S2")
    ap.add_argument("--reps", default="0")
    ap.add_argument("--model", default="")
    ap.add_argument("--out", type=Path)
    a = ap.parse_args()
    if any(os.environ.get(k) for k in ("ANTHROPIC_API_KEY", "OPENAI_API_KEY", "CODEX_API_KEY")):
        raise SystemExit("an API key is set: this could be billed. Nothing started.")
    if "ChatGPT" not in "".join(subprocess.run([CODEX, "login", "status"], capture_output=True, text=True).__dict__[k] for k in ("stdout", "stderr")):
        raise SystemExit("Codex is not signed in with its plan. Nothing started.")
    claude, seen = run.agent, []

    def either(system, model, credential, brief, stop_after, code, *more):
        if model != "codex":
            return claude(system, model, credential, brief, stop_after, code, *more)
        s = codex(system, a.model, credential, brief)
        seen.append(s)
        return {**s, "ended": str(s["ended"]), "turns": s["calls"], "cost_usd": None, "models": [a.model or "default of Codex"], "killed": False, "stop_after": None, "answers": s["calls"], "brief": brief}
    run.agent = either
    ts, out = run.tasks("experiments"), []
    for t in a.tasks.split(","):
        for w in a.ways.split(","):
            task = ts[t]["by"][w]
            steps = [{**s, "model": "codex"} if "successor" in s else s for s in task["steps"]]
            for rep in map(int, a.reps.split(",")):
                r = run.play({**task, "steps": steps}, ts[t]["ways"][w], "opus", w)
                out.append({"task": t, "way": w, "rep": rep, **{k: r.get(k) for k in ("problems", "broken", "seconds")},
                            "sessions": [{k: s.get(k) for k in ("agent", "models", "usage", "answers", "killed", "seconds", "ended", "errors", "reply")} for s in r["sessions"]]})
                x = out[-1]["sessions"]
                print(t, w, rep, "DONE" if r.get("problems") == [] else r.get("broken") or r.get("problems"), [(s["models"], s["answers"], s["killed"], s["usage"]) for s in x], flush=True)
    if a.out:
        a.out.write_text(json.dumps(out, indent=1, ensure_ascii=False) + "\n")


if __name__ == "__main__":
    main()
