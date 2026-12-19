"""
C5 proved: the model of c5.py gives the exact leading term of the C4 error, for every k >= 3.

THE SUM. Write the positions as distances from the top, x_j = m - e_(k-1-j), so the prefix is
1 <= x_1 < x_2 < ... < x_(k-1) <= m (x_1 = the top prefix position, x_(k-1) = m - e_0). Dividing the
condition 3^k | 2^(m+2) - c by 2^m, the last position e = m - 2 - 2t is good iff
    4^(-1-t) = g  (mod 3^k),     g = 4 - sum_j 3^j 2^(-x_j),
so the good class is tau = t* mod P (P = 3^(k-1)) with 4^(-1-tau) = g. A prefix has
A = floor((x_1 - 1)/2) allowed positions; with r = A mod P its contribution to P (N - W/P) is
    F(x) = P [tau < r] - r.
So P (N - W/P) = sum of F over the simplex, and F is periodic in every x_j with period L = 2P.

THE FACES. Expand F in characters of (Z/L)^(k-1). With gaps x_1 = 1 + g_0, x_(j+1) = x_j + 1 + g_j and
slack g_(k-1) = m - x_(k-1), the simplex sum of a character is a complete homogeneous polynomial
h_M(z_0, ..., z_(k-1)) in roots of unity, of degree (largest multiplicity among the z_i) - 1 in m.
Degree k - 1 needs all z_i = 1: only the trivial character. Degree k - 2 needs k - 1 equal z_i, which
happens exactly for characters of ONE face coordinate: x_1 (top), x_(j+1) - x_j (neighbours), or
x_(k-1) (bottom, x_(k-1) <= m). So, with F_phi the average of F over the torus conditioned on phi,
    P (N - W/P) = mean(F) * C(m, k-1) + sum_(d) G1(d) C(m - d, k - 2) + (other faces) + O(m^(k-3)),
where G1 = F_(x_1) - mean(F) is the top marginal. A face contributes nothing at order m^(k-2) if its
marginal is constant.

THE MARGINALS (proof; this script checks the finite cases).
 Lemma V. For independent uniform x_j, 2^(-x_j) is a uniform unit mod 3^k (2 is a primitive root),
   and V = sum over j >= 2 of 3^j 2^(-x_j) is uniform on the residues of 3-adic valuation exactly 2:
   9 times a uniform unit already is, and adding anything of valuation >= 3 permutes that set.
 Top face. Given x_1 = a, g = (4 - 3 * 2^(-a)) - V is uniform on {g = c mod 9, g != c mod 27}, so
   log_4 g is uniform on 2 of the 3 lifts mod 9 of a fixed class mod 3 (C6, levels 1 and 2), and
   uniform beyond. Hence, with s = floor((a - 1)/2) mod 9,
       G1(a) = (9/2) #{0 <= tau < s : tau mod 9 is one of the 2 allowed classes} - s,
   which depends only on a mod 18 and is the same for every k >= 3: it is the k = 3 table. This is
   c5.py's model.
 Bottom face, k >= 4. Fixing x_(k-1) (valuation k - 1 >= 3) leaves V uniform: marginal constant.
 Neighbour faces x_(j+1) - x_j = delta, j >= 2. The pair gives 3^j 2^(-x_j) (1 + 3 * 2^(-delta)),
   still 3^j times a uniform unit, and the 9-term stays uniform: marginal constant.
 Neighbour face x_2 - x_1 = delta. Given (a, delta), g = 4 - 3 * 2^(-a) (1 + 3 * 2^(-delta)) - V'' with
   V'' uniform on valuation exactly 3 (k >= 4), so E[F | a, delta] depends only on a mod 54 and
   delta mod 6, the same function for every k >= 4: checked on the k = 4 torus. k = 3: checked on its
   torus (L = 18), together with its bottom face.
 Mean. mean(F) = mean of G1 over a period = 0 (the k = 3 table).
So only the top face survives, and summing by parts with S(d) = G1(1) + ... + G1(d) (period 18,
mean S = -2/3):
    N(k, m) - W(k, m)/3^(k-1) = -(2/3) C(m - 1, k - 2) / 3^(k-1) + O_k(m^(k-3))      (k >= 3).

This script checks the simplex identity against c5.py's exact DP, does the finite checks above with
exact fractions, and compares the exact error with the top-face sum and with -(2/3) C(m - 1, k - 2).

    py -3 c5proof.py --k 3 4 5 6 7 8 --m 50 100 200 400 800 --out ../CollatzResearch/data/c5
"""
from __future__ import annotations

import argparse
import itertools
import os
import sys
import time
from fractions import Fraction
from math import comb

from c5 import exact_error


class Torus:
    """F on (Z/L)^(k-1), L = 2 * 3^(k-1)."""

    def __init__(self, k: int):
        self.k = k
        self.P = 3 ** (k - 1)
        self.M = 3 ** k
        self.L = 2 * self.P
        inv2 = pow(2, -1, self.M)
        self.p2 = [pow(inv2, x, self.M) for x in range(self.L)]  # 2^(-x) mod 3^k
        self.tau = {}
        inv4 = pow(4, -1, self.M)
        v = inv4
        for t in range(self.P):
            self.tau[v] = t  # 4^(-1-t)
            v = v * inv4 % self.M

    def F(self, x1: int, g: int) -> int:
        tau = self.tau[g % self.M]
        r = ((x1 - 1) // 2) % self.P
        return self.P * (tau < r) - r

    def F_at(self, xs) -> int:
        g = (4 - sum(3 ** (j + 1) * self.p2[x % self.L] for j, x in enumerate(xs))) % self.M
        return self.F(xs[0], g)

    def unit_term(self, j: int) -> dict[int, Fraction]:
        """Law of 3^j 2^(-x) for x uniform on Z/L."""
        d: dict[int, Fraction] = {}
        for x in range(self.L):
            s = 3 ** j * self.p2[x] % self.M
            d[s] = d.get(s, Fraction(0)) + Fraction(1, self.L)
        return d

    def conv(self, a: dict, b: dict) -> dict:
        c: dict[int, Fraction] = {}
        for u, pu in a.items():
            for v, pv in b.items():
                w = (u + v) % self.M
                c[w] = c.get(w, Fraction(0)) + pu * pv
        return c

    def law(self, js) -> dict:
        out = {0: Fraction(1)}
        for j in js:
            out = self.conv(out, self.unit_term(j))
        return out

    def EF(self, a: int, V: dict, shift: int = 0) -> Fraction:
        """E[F | x_1 = a] when the rest of g is V + shift."""
        base = 4 - 3 * self.p2[a % self.L] - shift
        return sum((pv * self.F(a, base - v) for v, pv in V.items()), Fraction(0))


def simplex_sum(T: Torus, m: int) -> int:
    return sum(T.F_at(xs) for xs in itertools.combinations(range(1, m + 1), T.k - 1))


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--k", type=int, nargs="+", default=[3, 4, 5, 6])
    ap.add_argument("--m", type=int, nargs="+", default=[50, 100, 200, 400])
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    t0 = time.time()
    lines: list[str] = []
    ok_all = True

    def out(s: str = "") -> None:
        print(s)
        lines.append(s)

    def check(name: str, cond: bool) -> None:
        nonlocal ok_all
        ok_all &= cond
        out(f"  {name}: {'OK' if cond else 'FAILS'}")

    out("C5 proved: the C4 error is the top face of a periodic sum over the simplex")
    out()
    out("1. Simplex identity P (N - W/P) = sum of F (brute force against c5.py's DP):")
    for k, m in [(3, 12), (3, 25), (4, 14), (4, 20), (5, 14), (5, 17), (6, 15)]:
        T = Torus(k)
        s = simplex_sum(T, m)
        _, _, err = exact_error(k, m)
        check(f"k={k} m={m}: sum F = {s}, P * err = {err * T.P}", Fraction(s) == err * T.P)
    out()

    out("2. Finite checks (exact fractions)")
    T3 = Torus(3)
    V3 = T3.law([2])
    G1 = [T3.EF(x, V3) for x in range(T3.L)]  # index = a mod 18
    out("  k = 3 top marginal G1(a), a = 1..18: " + " ".join(str(G1[x % 18]) for x in range(1, 19)))
    check("mean F = mean G1 = 0", sum(G1) == 0)
    # Lemma V on k = 4, 5: the law of sum_(j >= 2) 3^j 2^(-x_j) is uniform on valuation exactly 2
    for k in (4, 5):
        T = Torus(k)
        V = T.law(range(2, k))
        support = [v for v in range(T.M) if v % 9 == 0 and v % 27 != 0]
        check(f"Lemma V, k={k}: uniform on the {len(support)} residues of valuation 2",
              set(V) == set(support) and len(set(V.values())) == 1)
    # top marginal is the same table for k = 4, 5
    for k in (4, 5):
        T = Torus(k)
        V = T.law(range(2, k))
        Gk = [T.EF(x, V) for x in range(T.L)]
        check(f"top marginal for k={k} equals the k = 3 table (period 18)",
              all(Gk[x] == G1[x % 18] for x in range(T.L)))
    # k = 3: neighbour face x_2 - x_1 and bottom face x_2, by full enumeration of the torus
    face12 = {dl: Fraction(0) for dl in range(T3.L)}
    bottom = {c: Fraction(0) for c in range(T3.L)}
    for x1 in range(T3.L):
        for x2 in range(T3.L):
            f = Fraction(T3.F_at((x1, x2)), T3.L)
            face12[(x2 - x1) % T3.L] += f
            bottom[x2] += f
    check("k = 3, neighbour face x_2 - x_1: marginal constant 0", set(face12.values()) == {0})
    check("k = 3, bottom face x_2: marginal constant 0", set(bottom.values()) == {0})
    # k >= 4: neighbour face x_2 - x_1 (stable: V'' uniform on valuation 3), on the k = 4 torus
    T4 = Torus(4)
    V4 = T4.law([3])
    vals = set()
    for dl in range(T4.L):
        tot = Fraction(0)
        for x1 in range(T4.L):
            shift = 9 * T4.p2[(x1 + dl) % T4.L] % T4.M
            tot += T4.EF(x1, V4, shift)
        vals.add(tot / T4.L)
    check("k >= 4 (k = 4 torus), neighbour face x_2 - x_1: marginal constant 0", vals == {0})
    # the conceptual cases, confirmed on k = 4, 5
    for k in (4, 5):
        T = Torus(k)
        bvals = set()
        rest = T.law(range(2, k - 1))
        for c in range(T.L):
            shift = 3 ** (k - 1) * T.p2[c] % T.M
            bvals.add(sum((T.EF(x, rest, shift) for x in range(T.L)), Fraction(0)) / T.L)
        check(f"k={k}, bottom face: marginal constant 0", bvals == {0})
        for j in range(2, k - 1):
            nvals = set()
            others = T.law([i for i in range(2, k) if i not in (j, j + 1)])
            for dl in range(T.L):
                pair: dict[int, Fraction] = {}
                for x in range(T.L):
                    s = (3 ** j * T.p2[x] + 3 ** (j + 1) * T.p2[(x + dl) % T.L]) % T.M
                    pair[s] = pair.get(s, Fraction(0)) + Fraction(1, T.L)
                V = T.conv(others, pair)
                nvals.add(sum((T.EF(x, V) for x in range(T.L)), Fraction(0)) / T.L)
            check(f"k={k}, neighbour face x_{j + 1} - x_{j}: marginal constant 0", nvals == {0})
    S = []
    acc = Fraction(0)
    for d in range(1, 19):
        acc += G1[d % 18]
        S.append(acc)
    Sbar = sum(S) / 18
    check(f"running sums S(d) have period 18 and mean {Sbar}", S[-1] == 0 and Sbar == Fraction(-2, 3))
    out()

    out("3. Exact error against the top face and the leading term")
    out("   E = N - W/P; top = (1/P) sum_d G1(d) C(m-d, k-2); lead = -(2/3) C(m-1, k-2)/P;")
    out("   (E - top) * P / m^(k-3) stays bounded (it is a quasi-polynomial of degree <= k-3).")
    out(f"{'k':>3} {'m':>5} {'E':>16} {'top':>16} {'(E-top)P/m^(k-3)':>18} {'E/lead':>9}")
    for k in a.k:
        P = 3 ** (k - 1)
        for m in a.m:
            if m < k + 1:
                continue
            _, _, err = exact_error(k, m)
            top = sum(G1[d % 18] * comb(m - d, k - 2) for d in range(1, m + 1)) / P
            lead = Fraction(-2, 3) * comb(m - 1, k - 2) / P
            resid = (err - top) * P / Fraction(m) ** (k - 3)
            out(f"{k:>3} {m:>5} {float(err):>16.3f} {float(top):>16.3f} {float(resid):>18.4f}"
                f" {float(err / lead):>9.4f}")
    out()
    out("all checks " + ("PASS" if ok_all else "FAIL"))
    out(f"time {time.time() - t0:.1f} s")
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"c5proof_k{'-'.join(map(str, a.k))}_m{max(a.m)}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"wrote {path}")
    return 0 if ok_all else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
