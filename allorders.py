"""
The C4 error to all orders in m, with constants that do not depend on k (notes section 2.20).

THEOREM. For k >= 3 and m >= 0, with E(k, m) = 3^(k-1) N(k, m) - W(k, m),
    E(k, m) = g_1 C(m, k-2) + g_2 C(m, k-3) + ... + g_(k-2) C(m, 1) + p_k(m),
where p_k has period 2 * 3^(k-1) in m and the rational constants g_1, g_2, ... = -2/3, 5/2, 47/36, ... are the
same for every k. (C5 and its next term are g_1 and g_2.)

PROOF IDEA. E is a sum of a periodic function F(x_1, ..., x_(k-1)) over 1 <= x_1 < ... < x_(k-1) <= m (c5proof.py).
Expand F in the characters chi of the group {1 mod 3} mod 3^k: the part of conductor 3^c is
    H_c = sum over chi of chi(g) S_chi(A),   g = 4 - sum_j 3^j 2^(-x_j),   A = floor((x_1 - 1)/2),
    S_chi(A) = sum_(t<A) chi(4)^(1+t),
and involves only x_1, ..., x_(c-1), so it does not depend on k. In a Fourier term of H_c let z_i be the product of the
roots of unity attached to x_i, ..., x_(c-1).
LEMMA. The coefficient is 0 if z_i = z_l for some i < l <= c-1, or if z_i = 1 for some i <= c-2.
So the generating function of E in m has only simple poles away from z = 1 (the periodic part), and at z = 1 the
part H_c first contributes at order c-2 (the constants settle).

This script checks, for the k given:
  (1) the lemma on the full tori for c = 3 and 4, for every chi of conductor 3^c (floating point);
  (2) the constants summed by conductor, c = 2, 3, 4 (floating point);
  (3) the constants from E itself, exactly, and that they agree for every k;
  (4) that E minus the polynomial is periodic from m = 0 on, over three periods, exactly;
  (5) from which m on the error is negative, proved from the exact formula, and every exception with m > k.
E comes from one DP over positions counted from the top, which gives every m at once; it is tested against the
independent DP of c5.py.

    py -3 ../collatz-tools/allorders.py --k 3 4 5 6 7 --out data/c5

Needs numpy. Exit code 1 if a check fails.
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from fractions import Fraction
from math import comb

import numpy as np

import c5

TOL = 1e-9


def characters(c: int):
    """(L, g, A, log4, [(h, chi values, S_chi(A))]) on the torus (Z/L)^(c-1), chi of conductor exactly 3^c."""
    M, P = 3 ** c, 3 ** (c - 1)
    L = 2 * P
    log4 = np.zeros(M, dtype=int)
    v = 1
    for i in range(P):
        log4[v] = i
        v = v * 4 % M
    inv2 = pow(2, -1, M)
    ip = np.array([pow(inv2, x, M) for x in range(L)])
    x = np.arange(L)                       # x = 0 stands for x = L
    A = ((x - 1) % L) // 2
    grid = np.meshgrid(*[x] * (c - 1), indexing="ij", sparse=True)
    g = 4 * np.ones((1,) * (c - 1), dtype=int)
    for j, X in enumerate(grid, 1):
        g = (g - 3 ** j * ip[X]) % M
    out = []
    for h in range(1, P):
        if h % 3:
            w = np.exp(2j * np.pi * h / P)
            S = w * (w ** A - 1) / (w - 1)
            out.append((np.exp(2j * np.pi * h * log4 / P)[g], S.reshape((L,) + (1,) * (c - 2))))
    return L, grid, out


def lemma_check(c: int) -> tuple[float, float]:
    """(largest |coefficient| where the lemma says 0, largest elsewhere)."""
    L, grid, chars = characters(c)
    z = [None] * c
    s = 0
    for i in range(c - 2, -1, -1):
        s = (s + grid[i]) % L
        z[i] = s                           # frequency of z_(i+1)
    z[c - 1] = np.zeros((1,) * (c - 1), dtype=int)
    shape = (L,) * (c - 1)
    zero = np.zeros(shape, dtype=bool)
    for i in range(c - 2):
        for l in range(i + 1, c):
            zero |= np.broadcast_to(z[i] == z[l], shape)
    inside = outside = 0.0
    for chi, S in chars:
        F = np.abs(np.fft.fftn(chi * S)) / L ** (c - 1)
        inside = max(inside, float(F[zero].max()))
        outside = max(outside, float(F[~zero].max()))
    return inside, outside


def conductor_part(c: int, nmax: int) -> np.ndarray:
    """Coefficients of u^0 .. u^nmax of B_c, u = (1-z)/z: the mean of H_c when the gaps are geometric."""
    L, _, chars = characters(c)
    root = np.exp(2j * np.pi * np.arange(L) / L)
    phi = [np.where(np.arange(L) == 0, 1, 0).astype(complex)]
    for n in range(1, nmax + 1):           # u r / (1 + u - r) = sum_n (-1)^(n-1) r u^n / (1-r)^n
        w = np.zeros(L, dtype=complex)
        w[1:] = (-1) ** (n - 1) * root[1:] / (1 - root[1:]) ** n
        phi.append(w)
    total = np.zeros(nmax + 1, dtype=complex)
    for chi, S in chars:
        f = [chi * S]
        for i in range(c - 1, 0, -1):
            F = [np.fft.fft(a, axis=-1) for a in f]
            f = [np.fft.ifft(sum(F[n - j] * phi[j] for j in range(n + 1) if n - j < len(F)), axis=-1)
                 for n in range(nmax + 1)]
            f = [np.diagonal(a, axis1=-2, axis2=-1) if i > 1 else a[0] for a in f]
        total += np.array([complex(a) for a in f])
    return total.real


def error_series(k: int, m_max: int) -> list[int]:
    """E(k, m) = 3^(k-1) N - W for m = 0 .. m_max. State: (x_1 mod L, sum_(j>=2) 3^j 2^(-x_j) mod 3^k)."""
    P, M = 3 ** (k - 1), 3 ** k
    L, nv = 2 * P, 3 ** (k - 2)
    inv2, inv4 = pow(2, -1, M), pow(4, -1, M)
    tau = np.zeros(M, dtype=np.int64)
    v = inv4
    for t in range(P):
        tau[v] = t
        v = v * inv4 % M
    a = np.arange(L)
    r = (((a - 1) % L) // 2) % P
    p2 = np.array([pow(inv2, int(x), M) for x in a], dtype=np.int64)
    g = (4 - 3 * p2[:, None] - 9 * np.arange(nv)[None, :]) % M
    F = P * (tau[g] < r[:, None]) - r[:, None]
    S = [None] + [np.zeros((L, nv), dtype=np.int64) for _ in range(k - 2)]
    E = [0] * (m_max + 1)
    total, z = 0, 1
    for x in range(1, m_max + 1):
        z = z * inv2 % M
        for j in range(k - 1, 1, -1):      # x becomes x_j on top of j - 1 chosen positions
            shift = (3 ** j * z % M) // 9
            if j == k - 1:
                total += int((S[j - 1] * np.roll(F, -shift, axis=1)).sum())
            else:
                S[j] += np.roll(S[j - 1], shift, axis=1)
        S[1][x % L, 0] += 1
        E[x] = total
    return E


def differences(y: list) -> list:
    """Newton coefficients: y[i] = sum_j d[j] C(i, j)."""
    d = []
    while y:
        d.append(y[0])
        y = [b - a for a, b in zip(y, y[1:])]
    return d


def averaged_constants(k: int, E: list[int]) -> list[Fraction]:
    """Fit E on each residue class of m, average the polynomials over a period, and return the coefficients of
    C(m, k-2), ..., C(m, 0). Raises if a class is not a polynomial of degree <= k-2 (two spare points)."""
    L, d = 2 * 3 ** (k - 1), k - 2
    vals = [Fraction(0)] * (d + 1)
    for r in range(1, L + 1):
        D = differences([E[r + L * i] for i in range(k + 1)])
        if any(D[d + 1:]):
            raise ValueError(f"k = {k}: class {r} mod {L} is not a polynomial of degree {d}")
        for x in range(d + 1):
            u, b = Fraction(x - r, L), Fraction(1)
            for i in range(d + 1):
                vals[x] += D[i] * b
                b = b * (u - i) / (i + 1)
    return list(reversed(differences([v / L for v in vals])))


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--k", type=int, nargs="+", default=[3, 4, 5, 6, 7])
    ap.add_argument("--out", help="folder for allorders_k<...>.txt")
    args = ap.parse_args(argv)
    ks = sorted(set(args.k))
    if ks[0] < 3 or ks[-1] > 7:
        ap.error("k must be between 3 and 7 (k = 8 would overflow 64-bit counts)")
    lines: list[str] = []
    ok = True

    def say(s: str = "") -> None:
        print(s, flush=True)
        lines.append(s)

    def check(label: str, good: bool) -> None:
        nonlocal ok
        ok &= good
        say(f"  [{'PASS' if good else 'FAIL'}] {label}")

    t0 = time.time()
    say("(1) Lemma: Fourier coefficients of chi(g) S_chi(A), every chi of conductor 3^c")
    for c in (3, 4):
        inside, outside = lemma_check(c)
        check(f"c = {c}: at most {inside:.1e} where the lemma says 0 (elsewhere up to {outside:.3f})", inside < TOL)

    say("(2) Constants by conductor: coefficients of u, u^2 of B_c")
    total = np.zeros(3)
    for c in (2, 3, 4):
        b = conductor_part(c, 2)
        total += b
        say(f"  c = {c}: " + ", ".join(f"{x:+.6f}" for x in b[1:]))
        check(f"B_{c} vanishes below order max(1, c-2)", bool(np.all(np.abs(b[:max(1, c - 2)]) < TOL)))
    check(f"sum = {total[1]:.6f}, {total[2]:.6f} = -2/3, 5/2", abs(total[1] + 2 / 3) < TOL and abs(total[2] - 5 / 2) < TOL)

    say("(3)-(5) Exact error E(k, m) = 3^(k-1) N - W")
    known: list[Fraction] = []
    for k in ks:
        L = 2 * 3 ** (k - 1)
        E = error_series(k, L * (k + 1))
        check(f"k = {k}: E agrees with c5.py at m = 12, 25, 40",
              all(3 ** (k - 1) * N - W == E[m] for m in (12, 25, 40) for N, W, _ in [c5.exact_error(k, m)]))
        const = averaged_constants(k, E)
        g = const[:k - 2]                  # the theorem covers g_1 .. g_(k-2)
        n = min(len(g), len(known))
        check(f"k = {k}: constants {', '.join(map(str, g))}" + (" agree with smaller k" if n else ""), g[:n] == known[:n])
        known = g if len(g) > len(known) else known
        say(f"         mean of the periodic part: {const[k - 2]}")

        def poly(m: int) -> Fraction:
            return sum((g[j - 1] * comb(m, k - 1 - j) for j in range(1, k - 1)), Fraction(0))

        p = [E[m] - poly(m) for m in range(3 * L + 1)]
        check(f"k = {k}: E - polynomial has period {L} from m = 0 (3 periods), range {float(min(p)):.2f} .. {float(max(p)):.2f}",
              all(p[m] == p[m + L] for m in range(2 * L + 1)))
        top, m1 = max(p[:L]), 1
        while True:                        # value < 0 and every forward difference <= 0: negative from m1 on
            D = differences([poly(m1 + i) + top for i in range(k)])
            if D[0] < 0 and all(x <= 0 for x in D[1:]):
                break
            m1 += 1
        exc = [m for m in range(k + 1, m1) if E[m] >= 0]
        say(f"         N < W/3^{k - 1} for every m >= {m1}; N >= W/3^{k - 1} with {k} < m < {m1}: {exc or 'none'}")

    say("All checks PASS" if ok else "CHECK FAILED")
    print(f"{time.time() - t0:.0f} s")
    if args.out:
        os.makedirs(args.out, exist_ok=True)
        path = os.path.join(args.out, "allorders_k" + "-".join(map(str, ks)) + ".txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print("wrote", path)
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
