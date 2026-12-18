"""
Route A: parity words grouped by (k, m) -- k odd steps, m even steps until the value first reaches 4.

For every n the word collapses to f(x) = (3^k x + c) / 2^m with f(n) = 4, so

    3^k n + c = 2^(m+2),    c = sum_i 3^(k-1-i) 2^(e_i),

where e_i is the number of E steps before the i-th O (see parity_formula.py). Two facts make a fast
scan possible:

  * c is not extra data: c = 2^(m+2) - 3^k n. Only (k, m) needs storing per n.
  * (k, m) of n follows from (k, m) of any later value x on its trajectory: if the steps n -> x
    hold k' O's and m' E's, then k(n) = k' + k(x), m(n) = m' + m(x). Walking until the value
    drops below n (or hits 4) and looking x up costs a few steps per n.

What it checks for n >= 3 not a power of 2 (k >= 1), exactly, in integers:

  A1  3^k - 2^k  <=  c  <=  2^(m-1-k) (3^k - 2^k)            (c_min(k), c_max(k, m))
  A2  hence (2^(m+2) - c_max) / 3^k  <=  n  <=  (2^(m+2) - 3^k + 2^k) / 3^k
  A3  m >= k + 1
  O1  c < 3^k n, i.e. 2^(m+1) <= 3^k n < 2^(m+2): m + 2 is the bit length of 3^k n.
      (Observed, not proved: equivalent to prod over the odd values x_i of (1 + 1/(3 x_i)) < 2.)

and it tabulates every (k, m) pair met: how many n, the n and c ranges, whether the pair is
COMPLETE (every n with that pair is <= N, because A2 caps n), and for complete pairs the count
against W(k, m), the number of admissible e-sequences (an upper bound by injectivity, P7).

The backward check enumerates every admissible e-sequence with m <= M, keeps those with
3^k | 2^(m+2) - c and n > 0, and confirms each candidate n really has that word. Its exact counts
N(k, m) must equal the forward counts on every complete pair.

    py -3 kmtable.py --max 1000000 --backward-m 22 --out ../CollatzResearch/data/kmtable
"""
from __future__ import annotations

import argparse
import csv
import math
import os
import sys
import time
from array import array
from itertools import combinations
from math import comb

TARGET = 4


# ---------------------------------------------------------------------------
# Forward scan
# ---------------------------------------------------------------------------

def scan(N: int) -> tuple[array, array]:
    """k[n], m[n] for 1 <= n <= N (index 0 unused). k[4] = m[4] = 0."""
    K = array("H", [0]) * (N + 1)
    M = array("H", [0]) * (N + 1)
    for n in range(1, N + 1):
        if n == TARGET:
            continue
        x, kk, mm = n, 0, 0
        # n = 1, 2, 3 walk to 4 directly; larger n stop at the first value below n.
        while True:
            if x & 1:
                x = 3 * x + 1
                kk += 1
            else:
                x >>= 1
                mm += 1
            if x == TARGET or x < n:
                break
        if x != TARGET:
            kk += K[x]
            mm += M[x]
        K[n], M[n] = kk, mm
    return K, M


def c_min(k: int) -> int:
    return 3 ** k - 2 ** k


def c_max(k: int, m: int) -> int:
    return 2 ** (m - 1 - k) * (3 ** k - 2 ** k)


def admissible_words(k: int, m: int) -> int:
    """W(k, m): e-sequences 0 <= e_0 < ... < e_{k-1} <= m - 2 with e_{k-1} = m (mod 2).

    The trailing E-run after the last O is m - e_{k-1}: even and >= 2 (P6), for n >= 3.
    """
    if k < 1 or m < k + 1:
        return 0
    return sum(comb(j, k - 1) for j in range(k - 1, m - 1) if (m - j) % 2 == 0)


def analyse(N: int, K: array, M: array) -> dict:
    pairs: dict[tuple[int, int], list] = {}
    fail = {"A1": [], "A2": [], "A3": [], "O1": [], "id": []}
    max_ratio, max_ratio_n = 0.0, None
    for n in range(3, N + 1):
        k, m = K[n], M[n]
        if k == 0:  # a power of 2: c = 0, no odd step
            if n & (n - 1):
                fail["id"].append(n)
            continue
        p3 = 3 ** k
        c = (1 << (m + 2)) - p3 * n
        if c <= 0:
            fail["id"].append(n)
            continue
        if m < k + 1:
            fail["A3"].append(n)
            continue
        lo, hi = c_min(k), c_max(k, m)
        if not lo <= c <= hi:
            fail["A1"].append(n)
        # A2 is A1 rewritten; checked in integers as well.
        if not ((1 << (m + 2)) - hi <= p3 * n <= (1 << (m + 2)) - lo):
            fail["A2"].append(n)
        if not c < p3 * n:
            fail["O1"].append(n)
        ratio = 1.0 + c / (p3 * n) if k < 600 else 1.0
        if ratio > max_ratio:
            max_ratio, max_ratio_n = ratio, n
        rec = pairs.get((k, m))
        if rec is None:
            pairs[(k, m)] = [1, n, n, c, c]
        else:
            rec[0] += 1
            if n > rec[2]:
                rec[2] = n
            if c < rec[3]:
                rec[3] = c
            if c > rec[4]:
                rec[4] = c
    return {"pairs": pairs, "fail": fail, "max_ratio": max_ratio, "max_ratio_n": max_ratio_n}


def n_cap(k: int, m: int) -> int:
    """Largest n allowed by A2 for the pair (k, m)."""
    return ((1 << (m + 2)) - c_min(k)) // 3 ** k


# ---------------------------------------------------------------------------
# Backward enumeration
# ---------------------------------------------------------------------------

def km_of(n: int, K: array, M: array) -> tuple[int, int]:
    if n < len(K):
        return K[n], M[n]
    x, kk, mm = n, 0, 0
    while x != TARGET:
        if x & 1:
            x = 3 * x + 1
            kk += 1
        else:
            x >>= 1
            mm += 1
        if x < len(K) and x != TARGET:
            return kk + K[x], mm + M[x]
    return kk, mm


def backward(max_m: int, K: array, M: array) -> dict[tuple[int, int], tuple[int, int, int]]:
    """For all k >= 1 and k + 1 <= m <= max_m, from the words themselves:
    (positive, congruent, real) = admissible words with c < 2^(m+2) (so n > 0), those of them with
    3^k | 2^(m+2) - c, and those whose n (>= 3) really has that word -- the exact N(k, m).
    """
    counts: dict[tuple[int, int], tuple[int, int, int]] = {}
    for m in range(2, max_m + 1):
        top = 1 << (m + 2)
        for k in range(1, m):
            p3 = 3 ** k
            # Smallest c is 3^k - 2^k; once that exceeds 2^(m+2), no n > 0 is left.
            if c_min(k) >= top:
                break
            found = positive = congruent = 0
            for last in range(k - 1, m - 1):
                if (m - last) % 2:
                    continue
                base = 2 ** last  # the last O's term, 3^0 * 2^(e_{k-1})
                for rest in combinations(range(last), k - 1):
                    c = base
                    for i, e in enumerate(rest):
                        c += 3 ** (k - 1 - i) * (1 << e)
                    r = top - c
                    if r <= 0:
                        continue
                    positive += 1
                    if r % p3:
                        continue
                    congruent += 1
                    n = r // p3
                    if n < 3:
                        continue
                    if km_of(n, K, M) == (k, m):
                        found += 1
            if positive:
                counts[(k, m)] = (positive, congruent, found)
    return counts


# ---------------------------------------------------------------------------
# Report
# ---------------------------------------------------------------------------

def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Route A: parity words grouped by (k, m).")
    ap.add_argument("--max", type=int, default=1_000_000, help="scan n = 1..MAX (default 10^6)")
    ap.add_argument("--backward-m", type=int, default=22, help="enumerate all words with m <= this (default 22)")
    ap.add_argument("--out", default=None, help="folder for kmtable_1_MAX.csv and kmtable_1_MAX.txt")
    a = ap.parse_args(argv)
    N = a.max

    t0 = time.time()
    K, M = scan(N)
    t_scan = time.time() - t0
    res = analyse(N, K, M)
    t_an = time.time() - t0 - t_scan
    pairs, fail = res["pairs"], res["fail"]

    t1 = time.time()
    back = backward(a.backward_m, K, M) if a.backward_m >= 2 else {}
    t_back = time.time() - t1

    out = []
    w = out.append
    w(f"Route A -- (k, m) table for n = 1..{N:,}   (scan {t_scan:.1f}s, checks {t_an:.1f}s, backward m<={a.backward_m} {t_back:.1f}s)")
    w("")
    w("Checks for every n >= 3 that is not a power of 2:")
    labels = {
        "id": "identity 3^k n + c = 2^(m+2) with c > 0 (powers of 2: k = 0)",
        "A3": "A3  m >= k + 1",
        "A1": "A1  3^k - 2^k <= c <= 2^(m-1-k)(3^k - 2^k)",
        "A2": "A2  the same as bounds on n",
        "O1": "O1  c < 3^k n  (m + 2 = bit length of 3^k n)",
    }
    for key in ("id", "A3", "A1", "A2", "O1"):
        bad = fail[key]
        w(f"  {labels[key]:<58} {'HOLDS' if not bad else 'FAILS'}" + (f"  ({len(bad)} n, first {bad[:5]})" if bad else ""))
    w(f"  largest 1 + c/(3^k n) = prod(1 + 1/(3 x_i)): {res['max_ratio']:.6f} at n = {res['max_ratio_n']}")
    w("")

    # Attainment of the A1 bounds
    at_min = [(k, m) for (k, m), r in pairs.items() if r[3] == c_min(k)]
    at_max = [(k, m) for (k, m), r in pairs.items() if r[4] == c_max(k, m)]
    w(f"(k, m) pairs met: {len(pairs):,}.  c = c_min(k) attained on {len(at_min):,} pairs, "
      f"c = c_max(k, m) on {len(at_max):,}.")
    ks = sorted({k for k, _ in pairs})
    w(f"k ranges over {ks[0]}..{ks[-1]}; m over {min(m for _, m in pairs)}..{max(m for _, m in pairs)}.")
    w("")

    # Completeness and counts against W(k, m)
    complete = {km: r for km, r in pairs.items() if n_cap(*km) <= N}
    w(f"COMPLETE pairs (every n with the pair is <= {N:,}, by A2): {len(complete):,}")
    if complete:
        tot_n = sum(r[0] for r in complete.values())
        w(f"  n on complete pairs: {tot_n:,} of {sum(r[0] for r in pairs.values()):,} scanned (n >= 3, k >= 1)")
    w("")

    # Backward vs forward
    if back:
        agree = disagree = 0
        bad_pairs = []
        for km, (_, _, cnt) in back.items():
            if not cnt:
                continue
            if n_cap(*km) <= N:
                if pairs.get(km, [0])[0] == cnt:
                    agree += 1
                else:
                    disagree += 1
                    bad_pairs.append((km, cnt, pairs.get(km, [0])[0]))
        # Complete pairs the forward scan met but the enumeration (m <= M) did not produce:
        missing = [km for km in complete if km[1] <= a.backward_m and not back.get(km, (0, 0, 0))[2]]
        pos = sum(v[0] for v in back.values())
        cong = sum(v[1] for v in back.values())
        real = sum(v[2] for v in back.values())
        expect = sum(v[0] / 3 ** k for (k, _), v in back.items())
        w(f"Backward enumeration, all admissible words with m <= {a.backward_m}:")
        w(f"  words giving n > 0: {pos:,}; meeting 3^k | 2^(m+2) - c: {cong:,} "
          f"(if c were spread evenly mod 3^k: {expect:,.1f}); real words of some n >= 3: {real:,}")
        w(f"  congruent but not real (n's own word differs, e.g. it reaches 4 earlier): {cong - real:,}")
        # The mod-3 part is automatic (c = 2^(e_last) = 2^m = 2^(m+2) mod 3, the trailing run being
        # even), so the fair comparison spreads c evenly mod 3^(k-1) only.
        expect3 = sum(v[0] / 3 ** (k - 1) for (k, _), v in back.items())
        w(f"  spread evenly mod 3^(k-1) instead (mod 3 is automatic): {expect3:,.1f} expected; "
          f"real / expected = {real / expect3:.4f}")
        w(f"    {'k':>3} {'words n>0':>12} {'real':>8} {'expected':>10} {'ratio':>7}")
        for k in sorted({k for k, _ in back}):
            pk = sum(v[0] for (kk, _), v in back.items() if kk == k)
            rk = sum(v[2] for (kk, _), v in back.items() if kk == k)
            ek = pk / 3 ** (k - 1)
            if pk:
                w(f"    {k:>3} {pk:>12,} {rk:>8,} {ek:>10.1f} {rk / ek if ek else 0:>7.3f}")
        w(f"  complete pairs compared: {agree + disagree}; counts agree on {agree}, disagree on {disagree}"
          + (f" {bad_pairs[:5]}" if bad_pairs else "") + f"; forward-only pairs: {len(missing)}")
        w("")

    # Per-k summary
    w("Per k: m range, how many n, and the m range for COMPLETE pairs")
    w(f"  {'k':>4} {'m_min':>6} {'m_max':>6} {'n':>9}  {'complete m':>12}  m_min - k*log2(3)")
    for k in ks:
        ms = [m for kk, m in pairs if kk == k]
        nn = sum(pairs[(k, m)][0] for m in ms)
        cm = [m for (kk, m) in complete if kk == k]
        crange = f"{min(cm)}..{max(cm)}" if cm else "-"
        if k <= 20 or k % 10 == 0 or k == ks[-1]:
            w(f"  {k:>4} {min(ms):>6} {max(ms):>6} {nn:>9,}  {crange:>12}  {min(ms) - k * math.log2(3):8.3f}")
    text = "\n".join(out)
    print(text)

    if a.out:
        os.makedirs(a.out, exist_ok=True)
        stem = os.path.join(a.out, f"kmtable_1_{N}")
        with open(stem + ".txt", "w", encoding="utf-8") as f:
            f.write(text + "\n")
        with open(stem + ".csv", "w", newline="", encoding="utf-8") as f:
            cw = csv.writer(f)
            cw.writerow(["k", "m", "count", "n_min", "n_max", "c_min_obs", "c_max_obs",
                         "c_min_bound", "c_max_bound", "n_cap", "complete", "admissible_words", "backward_count"])
            for (k, m) in sorted(pairs):
                r = pairs[(k, m)]
                cw.writerow([k, m, r[0], r[1], r[2], r[3], r[4], c_min(k), c_max(k, m), n_cap(k, m),
                             int(n_cap(k, m) <= N), admissible_words(k, m),
                             back[(k, m)][2] if (k, m) in back else ""])
        print(f"\nwrote {stem}.txt and {stem}.csv")

    return 1 if any(fail[k] for k in ("id", "A3", "A1", "A2")) else 0


if __name__ == "__main__":
    sys.exit(main())
