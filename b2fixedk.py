"""
B2 for fixed k (notes 2.13, Lean `B2k.lean`): check |N_rho(k, m) - W(k, m)/3^(k+j-1)| < C(m-2, k-1)
for every residue rho mod 3^j (j = 1, 2, 3) on the exact counts of the backward tree from 4, and show
the residues mod 9 becoming uniform as m grows for fixed k. Also prints the level-wise residue
shares (observation B2 itself, which is out of reach in full).

    py -3 b2fixedk.py --depth 52 --out ../CollatzResearch/data/backtree
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from collections import defaultdict
from math import comb

from cmod3 import W


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--depth", type=int, default=52)
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    t0 = time.time()
    lines: list[str] = []

    def out(s: str = "") -> None:
        print(s, flush=True)
        lines.append(s)

    D = a.depth
    cur = [(4, 0)]
    cnt: dict[tuple[int, int, int, int], int] = defaultdict(int)
    for L in range(1, D + 1):
        cur = [(2 * y, k) for y, k in cur] + [((y - 1) // 3, k + 1) for y, k in cur if y % 6 == 4 and y > 4]
        for y, k in cur:
            for j in (1, 2, 3):
                cnt[(k, L - k, j, y % 3 ** j)] += 1
        if L == D:
            N = len(cur)
            for j in (1, 2, 3):
                M = 3 ** j
                c = [0] * M
                for y, _ in cur:
                    c[y % M] += 1
                out(f"level {L} (N = {N}): 3^{j} * share of each residue mod {M}: max |dev| = "
                    f"{max(abs(M * x / N - 1) for x in c):.4f}")
    viol = pairs = 0
    worst, worst_at = 0.0, None
    for k in range(1, D):
        for m in range(k + 1, D + 1 - k):
            pairs += 1
            b = comb(m - 2, k - 1)
            for j in (1, 2, 3):
                for r in range(3 ** j):
                    d = abs(cnt[(k, m, j, r)] - W(k, m) / 3 ** (k + j - 1))
                    viol += d >= b
                    if d / b > worst:
                        worst, worst_at = d / b, (k, m, j, r)
    out(f"B2 for fixed k on {pairs} pairs (k, m), k + m <= {D}, residues mod 3, 9, 27: {viol} violations; "
        f"max |dev| / C(m-2, k-1) = {worst:.3f} at (k, m, j, rho) = {worst_at}")
    for k in (2, 3, 4):
        row = []
        for m in range(10, D + 1 - k, 8):
            tot = sum(cnt[(k, m, 2, r)] for r in range(9))
            row.append(f"m={m}: {sum(abs(cnt[(k, m, 2, r)] / tot - 1 / 9) for r in range(9)) / 2:.4f}")
        out(f"k = {k}, total variation from uniform mod 9: " + "  ".join(row))
    out(f"time {time.time() - t0:.0f} s")
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"b2fixedk_depth{D}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"wrote {path}")
    return 1 if viol else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
