"""
Route D: the cycle equation n (2^m - 3^k) = c.

A cycle through n with k odd steps and m halvings (word w read from n) satisfies
(3^k n + c(w)) / 2^m = n, so

    n = c(w) / (2^m - 3^k),        c(w) = sum_i 3^(k-1-i) 2^(e_i)        (Bohm-Sontacchi 1978).

D1 (search): every cyclic word of length L = k + m <= MAX_L with no OO (cyclically), starting with
    an O, plus the all-E word; keep those where (2^m - 3^k) | c(w), run the word from n = c/(2^m - 3^k)
    to confirm it really cycles, and list the distinct cycles found, positive and negative.
    Expected: {0}, {1, 4, 2}, and on the negative side {-1, -2}, {-5, -14, -7, -20, -10} and the
    18-step cycle through -17 -- and nothing else.
    For each cycle found it also checks the product identity 2^m / 3^k = prod over its odd members
    x of (1 + 1/(3x)).
D2 (bound): if every n <= X0 is known to reach 1, every odd member of a nontrivial cycle exceeds
    X0, so 1 < 2^m/3^k = prod (1 + 1/(3x)) < (1 + 1/(3 X0))^k, i.e.

        log2 3 < m / k < log2(3 + 1/X0).

    The fraction with the smallest denominator in that open interval gives the least possible k and
    m (Eliahou 1993's method). The script lists it for several X0 and the X0 at which each new
    bound starts.

    py -3 cycles.py --max-l 34 --out ../CollatzResearch/data/cycles
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from fractions import Fraction

import mpmath as mp

mp.mp.dps = 100


# ---------------------------------------------------------------------------
# D1: exhaustive search over short cyclic words
# ---------------------------------------------------------------------------

def run_word(n: int, word: str) -> list[int] | None:
    """The values visited from n along word (standard map), or None if a parity does not match."""
    seen = [n]
    x = n
    for ch in word:
        if ch == "O":
            if x % 2 == 0:
                return None
            x = 3 * x + 1
        else:
            if x % 2:
                return None
            x //= 2
        seen.append(x)
    return seen if x == n else None


def search(max_l: int):
    cycles: dict[tuple[int, ...], dict] = {}
    words = 0
    hits = 0

    def record(word: str, k: int, m: int, a: int, c: int, b: int):
        nonlocal hits
        d = b - a
        if d == 0 or c % d:
            return
        n = c // d
        vals = run_word(n, word)
        if vals is None:
            raise AssertionError(f"divisible but not a cycle: {word} n={n}")
        hits += 1
        cyc = vals[:-1]
        # canonical form: rotate to the smallest |value|, then smallest value
        key_i = min(range(len(cyc)), key=lambda i: (abs(cyc[i]), cyc[i]))
        prim = cyc[key_i:] + cyc[:key_i]
        # reduce to the primitive period
        for p in range(1, len(prim) + 1):
            if len(prim) % p == 0 and prim == prim[:p] * (len(prim) // p):
                prim = prim[:p]
                break
        key = tuple(prim)
        if key not in cycles:
            odd = [x for x in prim if x % 2]
            kk, mm = len(odd), len(prim) - len(odd)
            lhs = Fraction(2 ** mm, 3 ** kk)
            rhs = Fraction(1)
            for x in odd:
                rhs *= 1 + Fraction(1, 3 * x)
            cycles[key] = {"k": kk, "m": mm, "first_word": word, "product_ok": lhs == rhs}

    # all-E words: x -> x/2 cycles only at 0
    for L in range(1, max_l + 1):
        words += 1
        record("E" * L, 0, L, 1, 0, 2 ** L)

    # words starting with O, no OO, last letter E (so no OO across the wrap)
    def dfs(word: list[str], k: int, m: int, a: int, c: int, b: int):
        nonlocal words
        L = k + m
        if L >= 2 and word[-1] == "E":
            words += 1
            record("".join(word), k, m, a, c, b)
        if L == max_l:
            return
        # extend: E always; O only after E
        word.append("E")
        dfs(word, k, m + 1, a, c, 2 * b)
        word.pop()
        if word[-1] == "E":
            word.append("O")
            dfs(word, k + 1, m, 3 * a, 3 * c + b, b)
            word.pop()

    # x -> (a x + c) / b; O: (3a, 3c + b, b); E: (a, c, 2b)
    sys.setrecursionlimit(10000)
    dfs(["O"], 1, 0, 3, 1, 1)
    return cycles, words, hits


# ---------------------------------------------------------------------------
# D2: least cycle size from a verification bound X0
# ---------------------------------------------------------------------------

def simplest(lo, hi) -> tuple[int, int]:
    """(p, q) with p/q in the open interval (lo, hi) and q as small as possible (then p too)."""
    fl = int(mp.floor(lo))
    if fl + 1 < hi:
        return fl + 1, 1
    p, q = simplest(1 / (hi - fl), 1 / (lo - fl))
    return fl * p + q, p


def least_cycle(x0) -> tuple[int, int]:
    """(m, k) of the smallest possible nontrivial cycle if every n <= x0 reaches 1."""
    return simplest(mp.log(3, 2), mp.log(3 + 1 / mp.mpf(x0), 2))


def threshold(m: int, k: int):
    """X0 = 1 / (2^(m/k) - 3): m/k lies inside (log2 3, log2(3 + 1/X0)) exactly for X0 below this, so
    from this X0 on the fraction m/k is excluded and the least cycle moves to the next fraction."""
    return 1 / (mp.power(2, mp.mpf(m) / k) - 3)


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Route D: the cycle equation.")
    ap.add_argument("--max-l", type=int, default=30, help="longest cyclic word to search (default 30)")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    o = []
    w = o.append

    t0 = time.time()
    cycles, words, hits = search(a.max_l)
    w(f"Route D -- the cycle equation n (2^m - 3^k) = c")
    w("")
    w(f"D1: {words:,} cyclic words of length <= {a.max_l} (no OO, starting with O, plus E^L) "
      f"in {time.time() - t0:.1f}s; {hits:,} meet (2^m - 3^k) | c, all of them confirmed as cycles.")
    w(f"  distinct cycles: {len(cycles)}")
    ok = True
    for key, d in sorted(cycles.items(), key=lambda kv: (kv[1]['k'] + kv[1]['m'], kv[0])):
        sign = "trivial" if key == (1, 4, 2) else ("zero" if key == (0,) else ("negative" if key[0] < 0 else "POSITIVE NONTRIVIAL"))
        if sign == "POSITIVE NONTRIVIAL":
            ok = False
        prod = "product identity holds" if d["product_ok"] else "PRODUCT IDENTITY FAILS"
        if d["k"] and not d["product_ok"]:
            ok = False
        vals = ", ".join(str(x) for x in key) if len(key) <= 20 else ", ".join(str(x) for x in key[:20]) + ", ..."
        w(f"  length {d['k'] + d['m']:>2} (k = {d['k']}, m = {d['m']}): {{{vals}}}  [{sign}; {prod if d['k'] else 'k = 0'}]")
    w("")

    w("D2: least nontrivial cycle if every n <= X0 reaches 1   (log2 3 < m/k < log2(3 + 1/X0))")
    w(f"  {'X0':>14}  {'k (odd steps)':>18}  {'m (halvings)':>18}  {'k + m (length)':>18}  note")
    cases = [
        (mp.mpf(2) ** 40, "2^40", "Eliahou 1993: length >= 17,087,915 (his length counts T-steps = m)"),
        (mp.mpf(2) ** 60 * 5, "5 * 2^60", "Lagarias' overview (W2): 10,439,860,591 (= m) and 6,586,818,670 odd (= k)"),
        (mp.mpf(2) ** 68, "2^68", "Barina 2021's limit"),
        (mp.mpf(2) ** 71, "2^71", "Barina 2025's limit, by this method alone"),
        (mp.mpf(3781) * mp.mpf(2) ** 60, "3781 * 2^60", "Hercher 2023 Remark 28: X0 'previous methods' need for K > 1.375e11"),
    ]
    for x0, label, note in cases:
        m, k = least_cycle(x0)
        w(f"  {label:>14}  {k:>18,}  {m:>18,}  {k + m:>18,}  {note}")
    w("  Hercher 2023 Cor. 29 (a 5-week computation) lowers the X0 needed for the 3781 * 2^60 row to")
    w("  1536 * 2^60 = 3 * 2^69 < 2^71; with Barina 2025 this gives the current bound: k > 1.375e11 and")
    w("  length >= 355,504,839,929 (the figure Barina 2025 quotes).")
    w("")
    w("  Thresholds (this method): from X0 = 1/(2^(m/k) - 3) of the previous fraction on, the least cycle is")
    prev = None
    e = mp.mpf(30)
    while e <= 80:
        r = least_cycle(mp.mpf(2) ** e)
        if r != prev:
            m, k = r
            if prev is None:
                w(f"    X0 = 2^30 (scan start): k = {k:,}, m = {m:,}, length {k + m:,}")
            else:
                t = threshold(*prev)
                w(f"    X0 >= {mp.nstr(t / mp.mpf(2) ** 60, 8):>14} * 2^60 (= 2^{mp.nstr(mp.log(t, 2), 6)}): "
                  f"k = {k:,}, m = {m:,}, length {k + m:,}")
            prev = r
        e += mp.mpf("0.01")
    text = "\n".join(o)
    print(text)
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"cycles_L{a.max_l}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text + "\n")
        print(f"\nwrote {path}")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
