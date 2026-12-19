"""
C5: why the error in C4 is almost always negative.

C4 (section 2.4): for a prefix e_0 < ... < e_(k-2) with A allowed last positions, exactly one residue
class of last positions (mod 3^(k-1), in steps of 2) meets 3^k | 2^(m+2) - c. Number the allowed last
positions from the top: e = m - 2 - 2t, t = 0..A-1. Reading the word backwards from 4 (cmod3.py), the
last O at t sends 4 to the entry point x_t = (4^(t+2) - 1)/3, and the next value up the walk is
y_t = (x_t 2^h - 1)/3 with h = d - 2 - 2t, d = m - e_(k-2).

The good class t* (mod 3^(k-1)) is never one where the walk would hit a multiple of 3 too early:
  level 1: x_t = 0 (mod 3) (the dead entries 21, 1365, ...; E3) -- t = 1 (mod 3) is never good;
  level 2 (k >= 3): y_t = 0 (mod 3) -- one more class mod 9 is never good.
MODEL: apart from these two exclusions, t* is uniform. Then P(t* = t | d) depends only on t mod 9 and
d mod 18, independently of k, and the C4 error has leading term
    N(k, m) - W(k, m)/3^(k-1)  ~  S * C(m-3, k-2) / 3^(k-1)
where S = mean over a period of the cumulative per-prefix error from the top; S = -2/3 for k >= 3.

This script computes
  (1) the exact error N - W/3^(k-1) for large m, by a DP over prefix residues (no enumeration);
  (2) the model constant S from the mod-9 table;
  (3) the ratio exact / prediction.

It also classifies the sign of the error on every pair with k + m <= 56 from the exact counts of
backtree.py (the 636 / 41 / 79 of section 2.4).

    py -3 c5.py --k 2 3 4 5 6 7 8 --m 20 50 100 200 400 800 \
        --backtree ../CollatzResearch/data/backtree/backtree_depth60.csv --out ../CollatzResearch/data/c5
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from fractions import Fraction
from math import comb
import csv
from collections import Counter


def W(k: int, m: int) -> int:
    """Admissible e-sequences: 0 <= e_0 < ... < e_{k-1} <= m-2, e_{k-1} = m (mod 2)."""
    if k < 1 or m < k + 1:
        return 0
    return sum(comb(j, k - 1) for j in range(k - 1, m - 1) if (m - j) % 2 == 0)


def n_allowed(d: int) -> int:
    """Allowed last positions above e_(k-2) = m - d: e <= m - 2, e = m (mod 2), e > m - d."""
    return (d - 3) // 2 + 1 if d >= 3 else 0


def count_good(A: int, t_star: int, P: int) -> int:
    return 0 if t_star >= A else (A - 1 - t_star) // P + 1


def exact_error(k: int, m: int) -> tuple[int, int, Fraction]:
    """(N, W, N - W/P) for k >= 2 by a DP over prefix residues c mod 3^(k-1)."""
    P = 3 ** (k - 1)
    M = 3 ** k
    # good t for a prefix with c-part B: 2^(m-2-2t) = 2^(m+2) - 3B (mod 3^k)
    inv4 = pow(4, -1, M)
    tab = {}
    v = pow(2, m - 2, M)
    for t in range(P):
        tab[v] = t
        v = v * inv4 % M
    # dp[j][r] = number of j-subsets of [0, e) with cS = r (mod P); adding a new largest e: 2^e + 3c
    dp = [[0] * P for _ in range(k - 1)]
    dp[0][0] = 1
    N = 0
    Wsum = 0
    for e in range(m - 2):  # e = largest prefix position p
        A = n_allowed(m - e)
        two_e = pow(2, e, P)
        row = dp[k - 2]
        if A > 0:
            for r, cnt in enumerate(row):
                if cnt:
                    B = (two_e + 3 * r) % P
                    T = (pow(2, m + 2, M) - 3 * B) % M
                    N += cnt * count_good(A, tab[T], P)
                    Wsum += cnt * A
        for j in range(k - 2, 0, -1):
            src = dp[j - 1]
            dst = dp[j]
            for r, cnt in enumerate(src):
                if cnt:
                    dst[(two_e + 3 * r) % P] += cnt
    assert Wsum == W(k, m), (k, m, Wsum, W(k, m))
    return N, Wsum, Fraction(N) - Fraction(Wsum, P)


def model_table(level2: bool) -> list[list[bool]]:
    """V[d % 18][t % 9]: is t a possible good position for this d (level 1, and level 2 if asked)?"""
    V = []
    for d in range(18, 36):
        row = []
        for t in range(9):
            x = (4 ** (t + 2) - 1) // 3
            h = d - 2 - 2 * t
            # work mod 27 with h made nonnegative (2 has order 18 mod 27)
            y3 = x * pow(2, h % 18, 27) % 27  # x 2^h mod 27
            ok = x % 3 != 0 and y3 % 3 == 1
            if ok and level2:
                ok = ((y3 - 1) // 3) % 3 != 0
            row.append(ok)
        V.append(row)
    return V


def model_constant(level2: bool) -> tuple[Fraction, list[Fraction]]:
    """Mean cumulative per-prefix error S (times P, divided by P later), and G(d) for d = 3..38."""
    V = model_table(level2)
    dens = Fraction(sum(V[0]), 9)  # possible classes per 9 (the same for every d)
    for row in V:
        assert Fraction(sum(row), 9) == dens
    G = []
    for d in range(3, 3 + 36):
        A = n_allowed(d)
        row = V[d % 18]
        # P * P(t* = t) - 1 = row[t % 9] / dens - 1
        G.append(sum((Fraction(1) / dens if row[t % 9] else 0) - 1 for t in range(A)))
    # G has period 18 in d once A is large; average the cumulative sums over the stable period
    period = G[18:36]
    assert sum(period) == 0
    S = Fraction(0)
    cums = []
    for x in G:
        S += x
        cums.append(S)
    Sbar = sum(cums[18:36]) / 18
    return Sbar, G


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--k", type=int, nargs="+", default=[3, 4, 5, 6])
    ap.add_argument("--m", type=int, nargs="+", default=[50, 100, 200, 400])
    ap.add_argument("--backtree", default=None, help="backtree.py CSV, for the sign classification")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    t0 = time.time()
    lines: list[str] = []

    def out(s: str = "") -> None:
        print(s)
        lines.append(s)

    out("C5: sign and size of the C4 error N(k, m) - W(k, m)/3^(k-1)")
    out()
    # checks against cmod3.py (exact N from the tree)
    for (k, m, N_known) in [(5, 50, 12279)]:
        N, Wv, err = exact_error(k, m)
        out(f"check: k={k} m={m}: N = {N} (tree: {N_known}) {'OK' if N == N_known else 'MISMATCH'}")
    out()
    for level2 in (False, True):
        Sbar, G = model_constant(level2)
        V = model_table(level2)
        name = "level 1 only (k = 2)" if not level2 else "levels 1 and 2 (k >= 3)"
        out(f"model, {name}: possible classes t mod 9 by d mod 18 (x = possible):")
        for d in range(18):
            out(f"  d = {d:2d} (mod 18): " + "".join("x" if b else "." for b in V[d]))
        out(f"  G(d) for d = 3..20 (P * mean error per prefix): "
            + " ".join(str(g) for g in G[:18]))
        out(f"  mean cumulative error S = {Sbar}")
        out()
    S2, _ = model_constant(False)
    S3, _ = model_constant(True)
    out("exact error against the prediction S * C(m-3, k-2) / 3^(k-1)")
    out(f"{'k':>3} {'m':>5} {'N':>22} {'N - W/P':>16} {'prediction':>14} {'ratio':>8}")
    for k in a.k:
        S = S2 if k == 2 else S3
        for m in a.m:
            if m < k + 1:
                continue
            N, Wv, err = exact_error(k, m)
            pred = S * comb(m - 3, k - 2) / Fraction(3 ** (k - 1))
            ratio = float(err / pred) if pred else float("nan")
            out(f"{k:>3} {m:>5} {N:>22} {float(err):>16.3f} {float(pred):>14.3f} {ratio:>8.4f}")
    if a.backtree:
        out()
        rows = {}
        with open(a.backtree, encoding="utf-8") as f:
            for r in csv.DictReader(f):
                rows[int(r["L"])] = {int(x.split(":")[0]): int(x.split(":")[1])
                                     for x in r["count_by_k"].split()}
        signs = Counter()
        pos = []
        for L in range(3, 57):
            for k in range(1, L):
                m = L - k
                if m < k + 1:
                    continue
                err = Fraction(rows[L].get(k, 0)) - Fraction(W(k, m), 3 ** (k - 1))
                sgn = (err > 0) - (err < 0)
                signs[sgn] += 1
                if sgn > 0:
                    pos.append((k, m, err))
        out(f"signs on the pairs with k + m <= 56 (exact N from backtree): negative {signs[-1]},"
            f" positive {signs[1]}, zero {signs[0]}")
        byk = Counter(k for k, _, _ in pos)
        out("  positive by k: " + ", ".join(f"k={k}: {c}" for k, c in sorted(byk.items())))
        out("  positive with k >= 3: " + ", ".join(f"({k},{m}) {float(e):+.3f}" for k, m, e in pos if k >= 3))
        out(f"  largest m with a positive error for k >= 3: {max((m for k, m, _ in pos if k >= 3), default=None)}")
    out()
    out(f"time {time.time() - t0:.1f} s")
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        ks = "-".join(map(str, a.k))
        path = os.path.join(a.out, f"c5_k{ks}_m{max(a.m)}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"wrote {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
