"""What the runs of the study say. Test harness only."""
from __future__ import annotations

from collections import defaultdict
import random
import statistics as st


def table(rows: list[list]) -> None:
    wide = [max(len(str(r[i])) for r in rows) for i in range(len(rows[0]))]
    for r in rows:
        print("  ".join(str(x).ljust(w) if i == 0 else str(x).rjust(w) for i, (x, w) in enumerate(zip(r, wide))))


def tokens(r: dict) -> int:
    return sum(sum(s["usage"].values()) for s in r["sessions"])


def ratio(pairs: list[tuple[list, list]], n: int = 10000) -> tuple[float, float, float]:
    """Cost for each accepted task of the first system over that of the second, with the 95% interval of a bootstrap over tasks. A pair is the runs of
    both systems on one task: (cost, done) each. What failed costs too."""
    def per(ps, k):
        done = sum(d for p in ps for _, d in p[k])
        return sum(c for p in ps for c, _ in p[k]) / done if done else float("inf")
    rng, all_ = random.Random(11), []
    for _ in range(n):
        ps = [rng.choice(pairs) for _ in pairs]
        a, b = per(ps, 0), per(ps, 1)
        all_.append(a / b if b not in (0, float("inf")) else float("inf") if a != float("inf") else float("nan"))
    good = sorted(x for x in all_ if x == x)
    a, b = per(pairs, 0), per(pairs, 1)
    return (a / b if b != float("inf") else 0.0), good[int(0.025 * len(good))], good[min(len(good) - 1, int(0.975 * len(good)))]


def published(r: dict, q: dict) -> bool:
    """Whether files, records or orders were different after the step in which a session was stopped"""
    at = q.get("step", len(r["worlds"]))
    return at < len(r["worlds"]) and r["worlds"][at] != (r["worlds"][at - 1] if at else r.get("begin"))


def plan(which, ts, rs, cost) -> None:
    done = defaultdict(int)
    for r in rs:
        done[r["task"], r["system"], r["model"]] += 1
    names = sorted({(r["system"], r["model"]) for r in rs})
    table([["task", "family", "needs", *("/".join(n) for n in names)], *([i, t["family"], "+".join(sorted(t["needs"])), *(done[i, *n] for n in names)] for i, t in ts.items())])
    print(f"${sum(cost(s) for r in rs for s in r['sessions']):.2f} at list prices")


def main(which, rs, cost, plain) -> None:
    good = lambda r: r["problems"] == []
    usd = lambda r: sum(map(cost, r["sessions"]))
    for model in sorted({r["model"] for r in rs}):
        ms = [r for r in rs if r["model"] == model]
        systems = sorted({r["system"] for r in ms})
        print(f"\n# {model}: {len(ms)} runs\n")
        rows = [["system", "accepted", "runs", "unsupported", "USD per accepted", "USD without cache", "tokens per accepted", "turns, median", "seconds, median", "system starts, s"]]
        for s in systems:
            x = [r for r in ms if r["system"] == s]
            n = sum(map(good, x))
            rows.append([s, n, len(x), sum("unsupported" in r for r in x), f"{sum(map(usd, x)) / n:.3f}" if n else "-", f"{sum(plain(q) for r in x for q in r['sessions']) / n:.3f}" if n else "-", f"{sum(map(tokens, x)) // n:,}" if n else "-",
                         st.median(sum(q["turns"] or 0 for q in r["sessions"]) for r in x), f"{st.median(r['seconds'] for r in x):.0f}", f"{st.median(r.get('starts_s', 0) for r in x):.1f}"])
        table(rows)
        for s in systems:
            cuts = [q for r in ms if r["system"] == s for q in r["sessions"] if q.get("stop_after")]
            if cuts:
                print(f"  {s}: {sum(q['killed'] for q in cuts)} of {len(cuts)} sessions that were to be stopped had not ended before; "
                      f"{sum(published(r, q) for r in ms if r['system'] == s for q in r['sessions'] if q['killed'])} of these had published something")
        print("\naccepted of runs, by family")
        families = list(dict.fromkeys(r["family"] for r in sorted(ms, key=lambda r: r["task"])))
        table([["family", *systems], *([f, *(f"{sum(good(r) for r in ms if r['family'] == f and r['system'] == s)}/{sum(r['family'] == f and r['system'] == s for r in ms)}" for s in systems)] for f in families)])
        print("\ncost for each accepted task, first system over second: ratio (95% interval, bootstrap over tasks, only runs that both have)")
        for a in systems:
            for b in systems:
                if a >= b:
                    continue
                pairs = []
                for t in sorted({r["task"] for r in ms}):
                    of = lambda s: {r["rep"]: (usd(r), good(r)) for r in ms if r["task"] == t and r["system"] == s}
                    x, y = of(a), of(b)
                    both = sorted(set(x) & set(y))
                    if both:
                        pairs.append(([x[i] for i in both], [y[i] for i in both]))
                if pairs:
                    m, lo, hi = ratio(pairs)
                    print(f"  {a} / {b}: {m:.2f} ({lo:.2f} to {hi:.2f}), {len(pairs)} tasks")
        if not which.startswith("held"):
            print("\nwhat was wrong")
            for r in ms:
                if not good(r):
                    print(f"  {r['task']} {r['system']} {r['rep']}: {str(r['problems'])[:400]}")
