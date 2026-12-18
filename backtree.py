"""
Route B: the tree of numbers leading into 4, built backwards level by level.

Level L holds every n whose trajectory first reaches 4 after exactly L steps (L = k + m). Level 0
is {4}. The predecessors of a value y are

    2y            always (an E step),
    (y - 1) / 3   when y = 4 (mod 6) (an O step: then (y-1)/3 is an odd integer),

except that 4 is never re-entered (1 -> 4 is the only O-predecessor of 4; 2 -> 1 is E; 2's own
predecessor would be 4). By route A's theorem A3 this is the same as enumerating admissible
words, so no trajectory has to be re-run.

Per level it records the count N_L, the split by k (odd steps), the smallest n, and the residues
mod 3 / mod 6, and it compares the growth N_{L+1}/N_L with two models:

  * the residue model: O-children arise only from even nodes = 1 (mod 3), i.e. from the E-children
    of nodes = 2 (mod 3); with O-children spread evenly mod 3 this is a linear recurrence on the
    level counts by residue, whose dominant root is the predicted growth rate;
  * the simple version N_{L+1} = N_L + N_{L-1}/3, root (1 + sqrt(7/3)) / 2 = 1.2638 (one third of
    even nodes are = 1 mod 3), equivalent to the (4/3)^k of Applegate-Lagarias (1995) for the
    shortcut map, where an O and the E after it count as one step.

Cross-checks: (1) the counts of each level up to MAX equal a forward scan of n = 1..MAX by steps;
(2) the exact N(k, m) for k + m <= depth equal route A's table on its complete pairs.

    py -3 backtree.py --depth 64 --forward-max 10000000 --kmtable data/kmtable/kmtable_1_10000000.csv --out data/backtree
"""
from __future__ import annotations

import argparse
import csv
import math
import os
import sys
import time
from collections import Counter

TARGET = 4


def build(depth: int, maxn: int):
    """Per level: count, Counter of k, min n, residue counts, how many n <= maxn; also exact N(k, m).

    Only the current level is kept in memory.
    """
    rows = []
    nkm: Counter = Counter()
    cur = [(TARGET, 0)]  # (value, k)
    t0 = time.time()
    for L in range(0, depth + 1):
        if L > 0:
            nxt = []
            for y, k in cur:
                if y == 4:
                    nxt.append((8, 0))
                    nxt.append((1, 1))
                    continue
                if y != 2:
                    nxt.append((2 * y, k))
                if y % 6 == 4:
                    nxt.append(((y - 1) // 3, k + 1))
            cur = nxt
        ks = Counter(k for _, k in cur)
        res3 = Counter(y % 3 for y, _ in cur)
        even1 = sum(1 for y, _ in cur if y % 6 == 4)
        for k, c in ks.items():
            if L > 0:
                nkm[(k, L - k)] += c
        rows.append({
            "L": L, "count": len(cur), "min_n": min(y for y, _ in cur),
            "k_min": min(ks), "k_max": max(ks), "k_mean": sum(k * c for k, c in ks.items()) / len(cur),
            "r0": res3[0], "r1": res3[1], "r2": res3[2], "eq4mod6": even1,
            "ks": dict(sorted(ks.items())), "inside": sum(1 for y, _ in cur if y <= maxn),
        })
    return rows, nkm, time.time() - t0


def residue_model_rate(iters: int = 400) -> tuple[float, dict]:
    """Dominant growth rate of the residue model (see the module docstring).

    State per level: counts by (parity, residue mod 3). E-children of anything are even with residue
    2r mod 3; O-children come from even nodes = 1 (mod 3), are odd, and are split evenly mod 3.
    """
    # v[(p, r)], p = 0 even, 1 odd
    v = {(p, r): 1.0 for p in (0, 1) for r in (0, 1, 2)}
    rate = 0.0
    for _ in range(iters):
        w = {(p, r): 0.0 for p in (0, 1) for r in (0, 1, 2)}
        for (p, r), x in v.items():
            w[(0, (2 * r) % 3)] += x
            if p == 0 and r == 1:
                for rr in (0, 1, 2):
                    w[(1, rr)] += x / 3
        tot_v, tot_w = sum(v.values()), sum(w.values())
        rate = tot_w / tot_v
        v = {key: x / tot_w for key, x in w.items()}
    shares = {r: v[(0, r)] + v[(1, r)] for r in (0, 1, 2)}
    shares["eq4mod6"] = v[(0, 1)]
    shares["odd"] = sum(v[(1, r)] for r in (0, 1, 2))
    return rate, shares


def forward_steps(N: int) -> Counter:
    """Steps to the first 4 for n = 1..N (n = 4 itself has 0 steps), as a Counter."""
    from array import array
    S = array("H", [0]) * (N + 1)
    cnt: Counter = Counter()
    for n in range(1, N + 1):
        if n == TARGET:
            cnt[0] += 1
            continue
        x, s = n, 0
        while True:
            x = 3 * x + 1 if x & 1 else x >> 1
            s += 1
            if x == TARGET or x < n:
                break
        if x != TARGET:
            s += S[x]
        S[n] = s
        cnt[s] += 1
    return cnt


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Route B: the backward tree from 4, level by level.")
    ap.add_argument("--depth", type=int, default=60, help="levels to build (default 60)")
    ap.add_argument("--forward-max", type=int, default=1_000_000, help="cross-check levels against n = 1..MAX")
    ap.add_argument("--kmtable", default=None, help="route A CSV to compare N(k, m) with")
    ap.add_argument("--out", default=None, help="folder for backtree_depth<D>.txt and .csv")
    a = ap.parse_args(argv)

    rows, nkm, t_build = build(a.depth, a.forward_max)
    out = []
    w = out.append
    w(f"Route B -- backward tree from 4 to depth {a.depth}   (built in {t_build:.1f}s)")
    w("")

    # Cross-check 1: forward scan by steps
    t1 = time.time()
    fwd = forward_steps(a.forward_max)
    ok = bad = 0
    bad_levels = []
    for r in rows:
        inside = r["inside"]
        if inside == fwd.get(r["L"], 0):
            ok += 1
        else:
            bad += 1
            bad_levels.append((r["L"], inside, fwd.get(r["L"], 0)))
    beyond = sum(c for s, c in fwd.items() if s > a.depth)
    w(f"Check 1: levels 0..{a.depth} restricted to n <= {a.forward_max:,} vs a forward scan by steps "
      f"({time.time() - t1:.1f}s): {ok} levels agree, {bad} disagree" + (f" {bad_levels[:5]}" if bad else "")
      + f"; {beyond:,} n <= {a.forward_max:,} need more than {a.depth} steps.")

    # Cross-check 2: route A's complete pairs
    if a.kmtable and os.path.exists(a.kmtable):
        agree = dis = 0
        disl = []
        with open(a.kmtable, encoding="utf-8") as f:
            for r in csv.DictReader(f):
                k, m = int(r["k"]), int(r["m"])
                if r["complete"] == "1" and k + m <= a.depth:
                    if nkm.get((k, m), 0) == int(r["count"]):
                        agree += 1
                    else:
                        dis += 1
                        disl.append((k, m, nkm.get((k, m), 0), r["count"]))
        w(f"Check 2: exact N(k, m) from the tree vs route A's complete pairs with k + m <= {a.depth}: "
          f"{agree} agree, {dis} disagree" + (f" {disl[:5]}" if dis else ""))
    w("")

    # Growth
    lam_simple = (1 + math.sqrt(7 / 3)) / 2
    lam_model, sh = residue_model_rate()
    w(f"Growth models: simple N(L+1) = N(L) + N(L-1)/3 -> {lam_simple:.6f};  residue model -> {lam_model:.6f}")
    w(f"  residue model's limiting level shares: = 0 mod 3 {sh[0]:.4f}, = 1 {sh[1]:.4f}, = 2 {sh[2]:.4f}; "
      f"= 4 mod 6 {sh['eq4mod6']:.4f}; odd (O-children) {sh['odd']:.4f} = 1 - 1/lambda {1 - 1 / lam_model:.4f}")
    w(f"  (per shortcut step: (4/3); log check: lambda^2 = lambda + 1/3 has root {lam_simple:.6f})")
    w("")
    w(f"  {'L':>3} {'N_L':>12} {'N_L/N_L-1':>10} {'share=4mod6':>11} {'r0':>7} {'r1':>7} {'r2':>7} "
      f"{'k range':>9} {'k/L':>6} {'min n':>8}")
    prev = None
    for r in rows:
        N = r["count"]
        ratio = f"{N / prev:.5f}" if prev else "-"
        share = r["eq4mod6"] / N
        rr = [r["r0"] / N, r["r1"] / N, r["r2"] / N]
        kl = f"{r['k_mean'] / r['L']:.3f}" if r["L"] else "-"
        if r["L"] <= 20 or r["L"] % 5 == 0 or r["L"] == a.depth:
            w(f"  {r['L']:>3} {N:>12,} {ratio:>10} {share:>11.4f} {rr[0]:>7.4f} {rr[1]:>7.4f} {rr[2]:>7.4f} "
              f"{r['k_min']:>4}..{r['k_max']:<4} {kl:>6} {r['min_n']:>8}")
        prev = N
    tail = [rows[i]["count"] / rows[i - 1]["count"] for i in range(max(1, a.depth - 9), a.depth + 1)]
    w("")
    w(f"Mean N_L/N_(L-1) over the last 10 levels: {sum(tail) / len(tail):.6f} "
      f"(simple model {lam_simple:.6f}, residue model {lam_model:.6f})")
    last = rows[-1]
    r0s = [r["r0"] / r["count"] for r in rows[-10:]]
    w(f"Last 10 levels: share = 0 mod 3 averages {sum(r0s) / len(r0s):.4f} (model {sh[0]:.4f})")
    if a.depth >= 20:
        slope = (rows[-1]["k_mean"] - rows[-11]["k_mean"]) / 10
        # Slope s of the mean k: an O-child (share q = 1 - 1/lambda of a level) adds 1 to a parent that
        # sits one level further back (every O follows an E), so s = q(1 - s), s = (lambda-1)/(2 lambda-1).
        s_model = (lam_model - 1) / (2 * lam_model - 1)
        w(f"Mean k grows by {slope:.4f} per level over the last 10 (model (lambda-1)/(2 lambda-1) = {s_model:.4f}, "
          f"i.e. m/k -> {(1 - s_model) / s_model:.3f}); k/L at L = {a.depth} is {last['k_mean'] / a.depth:.4f}")
    total = sum(r["count"] for r in rows)
    w(f"Total n with at most {a.depth} steps to 4: {total:,}")
    text = "\n".join(out)
    print(text)

    if a.out:
        os.makedirs(a.out, exist_ok=True)
        stem = os.path.join(a.out, f"backtree_depth{a.depth}")
        with open(stem + ".txt", "w", encoding="utf-8") as f:
            f.write(text + "\n")
        with open(stem + ".csv", "w", newline="", encoding="utf-8") as f:
            cw = csv.writer(f)
            cw.writerow(["L", "count", "min_n", "k_min", "k_max", "k_mean", "r0", "r1", "r2", "eq4mod6", "count_by_k"])
            for r in rows:
                cw.writerow([r["L"], r["count"], r["min_n"], r["k_min"], r["k_max"], f"{r['k_mean']:.6f}",
                             r["r0"], r["r1"], r["r2"], r["eq4mod6"],
                             " ".join(f"{k}:{c}" for k, c in r["ks"].items())])
        print(f"\nwrote {stem}.txt and {stem}.csv")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
