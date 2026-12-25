"""
A rule for the constants g_1, g_2, ... = -2/3, 5/2, 47/36, ... of the C4 error (allorders.py; notes section 2.22).

Let S = 2^(-y_0) + 3 * 2^(-y_1) + 9 * 2^(-y_2) + ... (3-adic), where y_0 < y_1 < ... have independent geometric gaps:
P(gap = a) = p q^(a-1), q = 1 - p (Tao's Syracuse random variable; there p = 1/2). Put
    f(x; p) = lim 3^(k-1) P(S = x mod 3^k)      as a formal power series in p, x a 3-adic unit (f = 0 off the units).
RULE.  With p = u/(1+u):   g_1 u^2 + g_2 u^3 + g_3 u^4 + ... = f(4; p) - 1/(2 + u).
S = 2^(-y_0) (1 + 3 S') gives f(x) = 3p f((2x-1)/3) + q f(2x), so the coefficients f_n of p^n satisfy
    f_0 = 1/2,   f_n(x) - f_n(2x) = 3 f_(n-1)((2x-1)/3) - f_(n-1)(2x),   mean of f_n over the units = 0 (n >= 1)
(the first term only if 3 | 2x - 1). f_n depends on x mod 3^(n+1), and x -> 2x is one cycle through the units, so f_n is
one running sum of length 2 * 3^n.

TOP PART. Let t_n = f_n minus its average over x + 3^n Z. Then, mod 3^(n+1), t_n is 0 except at four points:
    t_n = (-1)^(n+1) 3^(n-1)/2  at 3^n - 1 and (3^n - 1)/2,     minus that at -(3^n + 1) and -(3^n + 1)/2.
So t_n(4) = 0 for every n except 2, and therefore the mean of the periodic part p_k is g_(k-1) for every k >= 3.

The script computes the constants exactly, compares them with the values found from the counts N(k, m) (allorders.py,
an independent computation), and checks the top part. Standard library only.

    py -3 ../collatz-tools/gammarule.py --n 10 --out data/c5
"""
from __future__ import annotations

import argparse
import os
import sys
from fractions import Fraction
from math import comb

# from the exact counts, allorders.py with k = 3..7; the last one is the mean of p_7
FROM_COUNTS = [Fraction(-2, 3), Fraction(5, 2), Fraction(47, 36), Fraction(-1975, 72), Fraction(-274331, 432),
               Fraction(4905371, 864)]


def next_level(f: dict, n: int) -> dict:
    """f_n (keys: units mod 3^(n+1)) from f_(n-1) (keys: units mod 3^n)."""
    M, L = 3 ** n, 2 * 3 ** n
    g, x, s, total = {}, 1, Fraction(0), Fraction(0)
    for _ in range(L):
        y = 2 * x % (3 * M)
        s += f[y % M]                                   # f_n(2x) = f_n(x) + f_(n-1)(2x) - 3 f_(n-1)((2x-1)/3)
        if y % 3 == 1 and (y - 1) // 3 % 3:
            s -= 3 * f[(y - 1) // 3 % M]
        g[y] = s
        total += s
        x = y
    if x != 1 or s:
        raise ValueError(f"n = {n}: the cycle does not close")
    return {x: v - total / L for x, v in g.items()}


def top_ok(f: dict, n: int) -> bool:
    M, P = 3 ** (n + 1), 3 ** n
    v = Fraction((-1) ** (n + 1) * 3 ** (n - 1), 2)
    want = {(P - 1) % M: v, (P - 1) // 2 % M: v, -(P + 1) % M: -v, -(P + 1) // 2 % M: -v}
    return len(want) == 4 and all(
        a - (a + f[(x + P) % M] + f[(x + 2 * P) % M]) / 3 == want.get(x, 0) for x, a in f.items())


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--n", type=int, default=10, help="highest power of p (cost 2 * 3^n)")
    ap.add_argument("--out", help="folder for gammarule_n<N>.txt")
    args = ap.parse_args(argv)
    if not 2 <= args.n <= 13:
        ap.error("n must be between 2 and 13")
    lines: list[str] = []
    ok = True

    def say(s: str) -> None:
        print(s, flush=True)
        lines.append(s)

    def check(label: str, good: bool) -> None:
        nonlocal ok
        ok &= good
        say(f"  [{'PASS' if good else 'FAIL'}] {label}")

    f = {1: Fraction(1, 2), 2: Fraction(1, 2)}
    at4, tops = [Fraction(1, 2)], []
    for n in range(1, args.n + 1):
        f = next_level(f, n)
        at4.append(f[4 % 3 ** (n + 1)])
        tops.append(top_ok(f, n))
    # p^n = sum over j >= n of (-1)^(j-n) C(j-1, j-n) u^j
    in_u = [at4[0]] + [sum(((-1) ** (j - n) * comb(j - 1, j - n) * at4[n] for n in range(1, j + 1)), Fraction(0))
                       for j in range(1, args.n + 1)]
    c = [a - Fraction((-1) ** j, 2 ** (j + 1)) for j, a in enumerate(in_u)]
    g = c[2:]
    check("no terms u^0, u^1", c[0] == c[1] == 0)
    for j, v in enumerate(g, 1):
        say(f"  g_{j} = {v}   ({float(v):.6g})")
    r = min(len(g), len(FROM_COUNTS))
    check(f"g_1 .. g_{r} equal the constants from the counts N(k, m)", g[:r] == FROM_COUNTS[:r])
    check(f"top part: four points, stated values, n = 1..{args.n}", all(tops))
    say("All checks PASS" if ok else "CHECK FAILED")
    if args.out:
        os.makedirs(args.out, exist_ok=True)
        with open(os.path.join(args.out, f"gammarule_n{args.n}.txt"), "w", encoding="utf-8") as h:
            h.write("\n".join(lines) + "\n")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
