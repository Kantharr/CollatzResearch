"""
Entry shares: why 5, 341 and 85 take 93.8%, 3.8% and 2.4% of all trajectories.

Every trajectory reaches 4 through exactly one entry x_j = (4^j - 1)/3 (P6): 5, 21, 85, 341, 1365, ...
The entries with 3 | x_j (j = 0 mod 3) have no odd predecessor (E3), so their share tends to 0.

OBSERVED. For each n < N the entry is found by following n until it first drops below n (then it has
the same entry as that value) or reaches a power of 2 (then the last odd value is the entry).

MODEL. The share of x is the probability that a random trajectory passes through x. For a large odd
c with 3 not dividing c, take that probability to be kappa F(c)/c, where F is a density on the 3-adic
residues. A trajectory passes c's parent y exactly when it passes one of y's odd children
c_i = (2^i y - 1)/3 (the i with 2^i y = 1 mod 3), and c_i is about 2^i y/3, so F must satisfy
    F(y) = sum_i 3 2^(-i) F(c_i).
F is computed mod 3^r by power iteration, with the lifts of c_i averaged; the eigenvalue comes out 1.
EXACT MARGINALS (notes 2.13). As y runs through the lifts of a class mod 3^(j+1), c_i runs evenly
through the lifts of its class mod 3^j, so the means m_j of F over the classes mod 3^j satisfy
    m_(j+1)(y) = sum_i 3 2^(-i) m_j(c_i mod 3^j),   m_0 = 1,
a sum over i in residue classes mod 2 3^j (geometric series in 2^(-2 3^j)). So F is unique, its
marginals are rational and consistent (the mean over the lifts is m_j), and the eigenvalue is
exactly 1. Mod 3: 0 : 1 : 2 (a value = 2 mod 3 has the first child (2y - 1)/3 instead of (4y - 1)/3,
so it is passed twice as often); mod 9: (0, 8, 16, 0, 11, 4, 0, 2, 22)/7.
The share of an entry is then the sum of F(c)/c over its "boundary" ancestors, the first ancestors
>= S on each backward path (they are disjoint events), with the tree below S followed exactly.

    py -3 entryshares.py --max 100000000 --out ../CollatzResearch/data/entries
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from array import array
from fractions import Fraction


def entry_index(x: int) -> int:
    """j with 3x + 1 = 4^j, or 0 if there is none."""
    v = 3 * x + 1
    if v & (v - 1):
        return 0
    e = v.bit_length() - 1
    return e // 2 if e % 2 == 0 else 0


def observed(N: int) -> array:
    E = array("b", [0]) * N
    for n in range(2, N):
        x, last_odd = n, 0
        while True:
            if x & 1:
                last_odd = x
                x = 3 * x + 1
            else:
                x >>= 1
            if x < n:
                break
        if x & (x - 1) == 0:  # dropped to a power of 2: the last odd value is the entry
            E[n] = entry_index(last_odd) if last_odd > 1 else 0
        else:
            E[n] = E[x]
    return E


def eigen_F(r: int, I: int = 60) -> tuple[list[float], float]:
    M = 3 ** r
    trans: list[list[tuple[int, float]]] = [[] for _ in range(M)]
    for y in range(M):
        if y % 3 == 0:
            continue
        p = 1
        for i in range(1, I + 1):
            p = p * 2 % (3 * M)
            if p * y % 3 != 1:
                continue
            c0 = ((p * y - 1) // 3) % (M // 3)
            w = 3 * 2.0 ** (-i) / 3
            for t in range(3):
                trans[y].append((c0 + t * (M // 3), w))
    F = [0.0 if y % 3 == 0 else 1.0 for y in range(M)]
    s = 1.0
    for _ in range(1000):
        G = [sum(w * F[c] for c, w in trans[y]) for y in range(M)]
        s = sum(G) / M
        G = [g / s for g in G]
        diff = max(abs(a - b) for a, b in zip(F, G))
        F = G
        if diff < 1e-13:
            break
    return F, s


def exact_marginals(J: int) -> list[list[Fraction]]:
    """The means of F over the classes mod 3^j, j = 0..J, as exact fractions."""
    margs = [[Fraction(1)]]
    for j in range(J):
        m, M, M1, per = margs[-1], 3 ** j, 3 ** (j + 1), 2 * 3 ** j
        nxt = []
        for k in range(M1):
            tot = Fraction(0)
            if k % 3:
                for i in range(1, per + 1):
                    v = pow(2, i, 3 * M1) * k % (3 * M1)
                    if v % 3 == 1:
                        tot += Fraction(3, 2 ** i) * m[((v - 1) // 3) % M]
                tot /= 1 - Fraction(1, 2 ** per)
            nxt.append(tot)
        assert all(sum(nxt[k + M * t] for t in range(3)) == 3 * m[k] for k in range(M)), "inconsistent"
        margs.append(nxt)
    return margs


def boundary_weight(y: int, F: list[float], S: int, I: int = 60) -> float:
    M = len(F)
    total = 0.0
    stack = [y]
    while stack:
        z = stack.pop()
        p = 2
        for _ in range(I):
            v = p * z
            if v % 3 == 1:
                c = (v - 1) // 3
                if c >= S:
                    total += F[c % M] / c
                elif c > 1:
                    stack.append(c)
            p *= 2
    return total


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--max", type=int, default=10 ** 7, help="observed shares for n < MAX (default 1e7)")
    ap.add_argument("--r", type=int, default=8, help="F modulo 3^r (default 8)")
    ap.add_argument("--S", type=int, default=10 ** 5, help="tree followed exactly below S (default 1e5)")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    t0 = time.time()
    lines: list[str] = []

    def out(s: str = "") -> None:
        print(s, flush=True)
        lines.append(s)

    ents = [2, 4, 5, 7, 8, 10, 11]
    E = observed(a.max)
    out("Observed entry shares (% of n in [3, N)):")
    obs = {}
    for e in range(3, 10):
        N = 10 ** e
        if N > a.max:
            break
        cnt: dict[int, int] = {}
        for n in range(3, N):
            cnt[E[n]] = cnt.get(E[n], 0) + 1
        obs = {j: 100 * c / (N - 3) for j, c in cnt.items()}
        out(f"  N = 10^{e}: " + "  ".join(f"{(4 ** j - 1) // 3 if j else 'pow2'}: {v:.4f}"
                                        for j, v in sorted(obs.items()) if v >= 1e-4))
    out()
    F, s = eigen_F(a.r)
    M = len(F)
    m3 = [sum(F[y] for y in range(M) if y % 3 == k) / (M // 3) for k in range(3)]
    m9 = [sum(F[y] for y in range(M) if y % 9 == k) / (M // 9) * 7 for k in range(9)]
    out(f"Model: F mod 3^{a.r}, eigenvalue {s:.10f}")
    out("  mean of F on residues mod 3: " + ", ".join(f"{v:.6f}" for v in m3))
    out("  7 * mean of F on residues mod 9: " + ", ".join(f"{v:.6f}" for v in m9))
    ex = exact_marginals(4)
    out("  exact marginals (consistent at every level): mod 3: " + ", ".join(map(str, ex[1]))
        + "; mod 9: " + ", ".join(map(str, ex[2])))
    dev = max(abs(sum(F[y] for y in range(M) if y % 3 ** j == k) / (M // 3 ** j) - float(ex[j][k]))
              for j in range(1, min(4, a.r) + 1) for k in range(3 ** j))
    out(f"  power iteration vs exact, mod 3..81: max difference {dev:.1e}")
    d = {j: boundary_weight((4 ** j - 1) // 3, F, a.S) for j in ents}
    tot = sum(d.values())
    out(f"Predicted shares (tree exact below S = {a.S}) vs observed at N = {a.max:.0e}:")
    for j in ents:
        out(f"  {(4 ** j - 1) // 3:>8}: predicted {100 * d[j] / tot:8.4f}%   observed {obs.get(j, 0):8.4f}%")
    out()
    out(f"time {time.time() - t0:.0f} s")
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"entryshares_{a.max}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"wrote {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
