"""
Hercher's Theorem 27 (2023): the constant 3/4, an improvement to 0.7230, and the limit 1/(2 ln 2).

For a nontrivial cycle with K odd members, all members > X0 (every n <= X0 reaches 1), write
T(n_i) = sum of 1/x over the odd values x of the i-th increasing run (Hercher's notation; the shortcut
map C(x) = (3x+1)/2). Since 2^(K+L)/3^K = prod (1 + 1/(3x)) < exp((1/3) sum T(n_i)), a bound
sum T(n_i) <= c K / X0 gives
    log2 3 < (K + L)/K < log2 3 + c / (3 ln 2 X0)
(Eliahou's method is c = 1). Hercher's Lemma 26 / Theorem 27 prove c = 3/4, which lowers the X0 needed
for the next cycle bound (K > 1.375e11) from 3781 * 2^60 to 2836 * 2^60 (his Remark 28).

THE WALK. In log scale w = ln(value / X0) >= 0, an odd value at height w contributes at most e^(-w)/X0
(the run's later values are >= (3/2)^t times its start), the shortcut odd step moves up by a = ln(3/2)
and an extra halving moves down by b = ln 2. So the best constant obtainable from "every member > X0"
alone is the largest average of e^(-w) over up-steps of a walk that never goes below 0.

UPPER BOUND (certificate). A potential h with
    h(w) >= e^(-w) - c + h(w + a)   (w >= 0),        h(w) >= h(w - b)   (w >= b),
telescopes around any cycle to sum T(n_i) <= c K / X0. The script builds h as a step function on
cells of width D (rewards at the left end of a cell, destinations over every cell the step can reach,
with a margin for the true local minima being up to 1/X0 above the nominal ones). It is found in
floating point, then rounded to multiples of 2^-64 and every inequality is checked in exact integer
arithmetic (verify_exact: ln(3/2), ln 2 and e^(-D) from mpmath intervals, rewards rounded up). It
succeeds for c = 0.7230 with D = 1e-5: Theorem 27 holds with 0.7230.

LOWER BOUND (the limit of the method). The greedy walk -- down whenever the height is >= b, else up --
is a rotation by a on [0, a + b), its up-steps are uniform on [0, b), and their average is
    (1 - e^(-b)) / b = 1 / (2 ln 2) = 0.72135...
So no argument that uses only the values can give a constant below 1/(2 ln 2). The certificate's
greedy walk is this rotation; c* = 1/(2 ln 2) is the natural conjecture.

None of this improves the current cycle bound: Hercher's Corollary 29 (residue classes, a 5-week
computation) needs only 1536 * 2^60, below Barina's 2^71.

    py -3 cyclebound.py --out ../CollatzResearch/data/cycles
"""
from __future__ import annotations

import argparse
import math
import os
import sys
import time
from fractions import Fraction

import mpmath as mp

from cycles import least_cycle

A = math.log(1.5)
B = math.log(2.0)


def certificate(c: float, D: float, U: float = 3.0, max_sweeps: int = 100000, eps: float = 1e-12,
                boost: float = 0.0, return_h: bool = False):
    """(valid, sweeps, range of h) for the potential certificate at constant c, cell width D.

    Floating point. boost is added to every reward (a stricter problem, leaving room for the exact
    check in verify_exact); with return_h the potential itself is returned as a fourth item."""
    n = int(round(U / D))  # cells 0..n-1 = [jD, (j+1)D), cell n = [U, inf)

    def cell(x: float) -> int:
        if x < 0:
            return 0
        j = int(x / D)
        return n if j > n else j

    ur, u0, u1, d0, d1 = [], [], [], [], []
    for j in range(n + 1):
        lo = j * D
        hi = (j + 1) * D if j < n else math.inf
        ur.append(math.exp(-lo) * (1 + 1e-12) + boost - c)
        if j < n:
            u0.append(cell(lo + A - eps)); u1.append(cell(hi + A + eps))
        else:
            u0.append(n); u1.append(n)
        if hi + eps > B:
            d0.append(cell(lo - B - eps)); d1.append(cell(hi - B + eps) if j < n else n)
        else:
            d0.append(-1); d1.append(-2)
    h = [0.0] * (n + 1)
    converged = False
    sweeps = 0
    for sweeps in range(1, max_sweeps + 1):
        changed = False
        for j in range(n, -1, -1):
            a0, a1 = u0[j], u1[j]
            m = h[a0] if a0 == a1 else max(h[a0:a1 + 1])
            v = ur[j] + m
            if v > h[j] + 1e-14:
                h[j] = v
                changed = True
        for j in range(n + 1):
            a0 = d0[j]
            if a0 < 0:
                continue
            a1 = d1[j]
            m = h[a0] if a0 == a1 else max(h[a0:a1 + 1])
            if m > h[j] + 1e-14:
                h[j] = m
                changed = True
        if not changed:
            converged = True
            break
        if h[0] > 1e3:
            break
    ok = converged
    if ok:
        for j in range(n + 1):
            if h[j] + 1e-12 < ur[j] + max(h[u0[j]:u1[j] + 1]):
                ok = False
                break
            if d0[j] >= 0 and h[j] + 1e-12 < max(h[d0[j]:d1[j] + 1]):
                ok = False
                break
    if return_h:
        return ok, sweeps, max(h) - min(h), h
    return ok, sweeps, max(h) - min(h)


def _frac(x) -> Fraction:
    """An mpf (an endpoint of an mpmath interval) as an exact Fraction."""
    man, e = mp.mpf(x).man_exp
    return Fraction(man) * Fraction(2) ** e if e >= 0 else Fraction(man, 2 ** (-e))


def verify_exact(h: list[float], c: Fraction, D: Fraction, U: Fraction, eps: Fraction, S: int = 64):
    """Check the potential certificate in exact integer arithmetic. Returns (ok, range bound, why).

    h (from certificate(..., return_h=True)) is rounded to integers H at scale 2^S and every
    inequality is checked exactly:
      up:   H[j] - max H[u0..u1] >= E_j - c 2^S, E_j >= e^(-jD) 2^S (cell n: e^(-U) 2^S);
            u0..u1 = all cells meeting [lo + a, hi + a + eps), a = ln(3/2) in a rigorous interval;
      down: H[j] >= max H[d0..d1] for every cell meeting [b, inf), d0..d1 = all cells meeting
            [lo - b, hi - b), b = ln 2 in a rigorous interval.
    The upper bounds E_j come from an mpmath interval for e^(-D) and the recursion
    E_j = ceil(E_(j-1) Q / 2^S), Q >= e^(-D) 2^S, which only rounds up. The range bound is
    (max H - min H) / 2^S, exact for the rounded potential that was checked."""
    n = U / D
    if n.denominator != 1:
        return False, None, "U/D not an integer"
    n = int(n)
    if len(h) != n + 1:
        return False, None, "potential has the wrong length"
    iv = mp.iv
    old = iv.dps
    iv.dps = 50
    try:
        Ai = iv.log(iv.mpf(3) / 2)
        Bi = iv.log(iv.mpf(2))
        Ei = iv.exp(-iv.mpf(D.numerator) / D.denominator)
        A_lo, A_hi = _frac(Ai.a), _frac(Ai.b)
        B_lo, B_hi = _frac(Bi.a), _frac(Bi.b)
        Q = math.ceil(_frac(Ei.b) * 2 ** S)
    finally:
        iv.dps = old
    one = 1 << S
    H = [int(round(x * one)) for x in h]
    # Offsets: cell(x) = floor(x / D), and with lo = jD, floor((lo + t)/D) = j + floor(t/D).
    up0 = math.floor(A_lo / D)
    up1 = 1 + math.floor((A_hi + eps) / D)
    dn0 = math.floor(-B_hi / D)
    dn1 = 1 + math.floor(-B_lo / D)
    p, q = c.numerator, c.denominator
    E = one
    for j in range(n + 1):
        if j:
            E = -(-(E * Q) // one)
        if j < n:
            a0, a1 = min(n, j + up0), min(n, j + up1)
        else:
            a0 = a1 = n
        M = max(H[a0:a1 + 1])
        if q * (H[j] - M) < q * E - p * one:
            return False, None, f"up inequality fails at cell {j}"
        if j == n or (j + 1) * D > B_lo:
            b0 = max(0, j + dn0)
            b1 = n if j == n else min(n, j + dn1)
            if H[j] < max(H[b0:b1 + 1]):
                return False, None, f"down inequality fails at cell {j}"
    return True, Fraction(max(H) - min(H), one), "all inequalities hold exactly"


def rotation_average(steps: int = 2_000_000) -> float:
    w, R, ups = 0.0, 0.0, 0
    for _ in range(steps):
        if w >= B:
            w -= B
        else:
            R += math.exp(-w)
            ups += 1
            w += A
    return R / ups


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--c", type=float, default=0.7230, help="constant to certify (default 0.7230)")
    ap.add_argument("--D", type=float, default=1e-5, help="cell width (default 1e-5)")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    t0 = time.time()
    lines: list[str] = []

    def out(s: str = "") -> None:
        print(s, flush=True)
        lines.append(s)

    out("Hercher Theorem 27: sum T(n_i) <= c K / X0 for every nontrivial cycle")
    out()
    mp.mp.dps = 60
    m, k = least_cycle(mp.mpf(2) ** 71)
    out(f"The next cycle bound (K > 1.375e11) needs the fraction m/k = {m}/{k} excluded:")
    L3 = mp.log(3, 2)
    rows = [("Eliahou, exact product (1 + 1/(3 X0))^K", None),
            ("c = 1 (T(n_i) <= k_i / X0)", mp.mpf(1)),
            ("c = 3/4 (Hercher Lemma 26 / Thm 27)", mp.mpf(3) / 4),
            (f"c = {a.c} (certificate below)", mp.mpf(str(a.c))),
            ("c = 1/(2 ln 2) (limit of the method)", 1 / (2 * mp.log(2)))]
    for name, c in rows:
        if c is None:
            X = 1 / (mp.power(2, mp.mpf(m) / k) - 3)
        else:
            X = c / (3 * mp.log(2) * (mp.mpf(m) / k - L3))
        out(f"  {name:42s} X0 >= {mp.nstr(X / mp.mpf(2) ** 60, 8):>10} * 2^60")
    out("  (Hercher Remark 28: 3781 and 2836 * 2^60; Corollary 29, with residue classes: 1536 * 2^60.)")
    out()
    out(f"Certificate for c = {a.c}, cell width D = {a.D} (potential h on [0, 3) plus a tail):")
    ok, sweeps, rng, h = certificate(a.c, a.D, boost=1e-9, return_h=True)
    out(f"  floating point (rewards raised by 1e-9): {'converged' if ok else 'NOT converged'} after"
        f" {sweeps} sweeps, range(h) = {rng:.5f}")
    if ok:
        ok, R, why = verify_exact(h, Fraction(str(a.c)), Fraction(str(a.D)), Fraction(3), Fraction(1, 10 ** 12))
        out(f"  exact check (h rounded to multiples of 2^-64, integers only): {'VALID' if ok else 'NOT VALID'}"
            f" -- {why}")
        if ok:
            out(f"  range(h) <= {mp.nstr(mp.mpf(R.numerator) / R.denominator, 12)}")
    for c, D in [(0.75, 1e-3), (0.73, 2e-4)]:
        ok2, s2, r2 = certificate(c, D)
        out(f"  (c = {c}, D = {D}: {'VALID' if ok2 else 'NOT VALID'} after {s2} sweeps)")
    out()
    rot = rotation_average()
    out(f"Limit: the rotation walk averages {rot:.6f}; (1 - e^-b)/b = 1/(2 ln 2) = {1 / (2 * math.log(2)):.6f}")
    out()
    out(f"time {time.time() - t0:.0f} s")
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, "cyclebound_thm27.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
        print(f"wrote {path}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
