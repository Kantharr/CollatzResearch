"""
Route C: the 3-adic condition 3^k | 2^(m+2) - c, read backwards from 4.

Write a word by its E-runs counted from the end: h_0 = trailing run (after the last O), h_t = E's
between the (k-t)-th and (k-t+1)-th O, and a free leading run e_0. Backwards from 4 the word is

    u_0 = 4;   u_(t+1) = (u_t * 2^(h_t) - 1) / 3   (t = 0..k-1);   n = u_k * 2^(e_0).

C1 (to check): the congruence holds iff every step is an integer, i.e. u_t * 2^(h_t) = 1 (mod 3) for
    all t. Then u_t is never 0 mod 3 before an O, the parity of h_t is forced by u_t mod 3
    (u = 1: h even; u = 2: h odd), and n > 0 automatically -- so no admissible word with
    c >= 2^(m+2) can meet the congruence.
C2 (to check): along one doubling chain u, 2u, 4u, ... the O-children x_h = (u 2^h - 1)/3 at the
    allowed h satisfy x_(h+2) = 4 x_h + 1, and x -> 4x + 1 mod 3^j is a single cycle of length 3^j:
    the O-children run through every residue mod 3^j exactly once per 3^j of them.
    (Proof: x_n = 4^n x_0 + (4^n - 1)/3, so x_n = x_0 mod 3^j iff 3^(j+1) | 4^n - 1 iff 3^j | n.)
C4 (to check): fix e_0 < ... < e_(k-2) (a "prefix"). The allowed last positions e_(k-1) (above
    e_(k-2), at most m-2, parity of m) step by 2, so 2^(e_(k-1)) runs through powers of 4 times a
    constant; 4 has order 3^(k-1) mod 3^k and the target 2^(m+2) - (prefix terms) lies in the same
    class mod 3. So exactly one allowed position in every 3^(k-1) consecutive ones meets the
    condition (good positions are 2 * 3^(k-1) apart), each prefix contributes floor or ceil of
    A / 3^(k-1) (A = its allowed positions), and with C1 + A3
        | N(k, m) - W(k, m) / 3^(k-1) | < C(m-2, k-1)   (the number of prefixes), for every k, m.
    For fixed k, W ~ m^k / (2 k!), so N(k, m) ~ W(k, m) / 3^(k-1) with relative error O(k 3^(k-1) / m).
C3 (to measure): the spread of c mod 3^j over admissible words of a fixed (k, m), against the
    3^(j-1) classes allowed by A4, as m grows; and the exact N(k, m) (from the tree) against
    W(k, m) / 3^(k-1) for k <= 5, where every admissible word has n > 0.

    py -3 cmod3.py --max-m 24 --tree-depth 56 --out ../CollatzResearch/data/cmod3
"""
from __future__ import annotations

import argparse
import os
import sys
import time
from collections import Counter, defaultdict
from itertools import combinations
from math import comb

TARGET = 4


def W(k: int, m: int) -> int:
    """Admissible e-sequences: 0 <= e_0 < ... < e_{k-1} <= m-2, e_{k-1} = m (mod 2)."""
    if k < 1 or m < k + 1:
        return 0
    return sum(comb(j, k - 1) for j in range(k - 1, m - 1) if (m - j) % 2 == 0)


def backward_walk(e: tuple[int, ...], m: int) -> int | None:
    """n from the word by the backward walk, or None if some step is not an integer."""
    k = len(e)
    u = TARGET
    nxt = m  # position after the run being read
    for t in range(k):
        i = k - 1 - t
        h = nxt - e[i]  # E's after the i-th O up to the next O (or the end)
        u <<= h
        if u % 3 != 1:
            return None
        u = (u - 1) // 3
        nxt = e[i]
    return u << e[0]


# ---------------------------------------------------------------------------
# C1 and C3 over all admissible words with m <= max_m
# ---------------------------------------------------------------------------

def words_pass(max_m: int, mods: tuple[int, ...]):
    stats = {"words": 0, "positive": 0, "congruent": 0, "congruent_nonpos": 0,
             "walk_ok": 0, "mismatch": 0}
    # spread[(k, m)][j] = Counter of (c * 2^-(m+2)) mod 3^j over positive admissible words
    spread: dict[tuple[int, int], dict[int, Counter]] = defaultdict(lambda: defaultdict(Counter))
    for m in range(2, max_m + 1):
        top = 1 << (m + 2)
        for k in range(1, m):
            if 3 ** k - 2 ** k >= top and k > 1:
                # c >= c_min(k) >= 2^(m+2): no positive word; still check C1 on a sample-free basis
                pass
            p3 = 3 ** k
            for last in range(k - 1, m - 1):
                if (m - last) % 2:
                    continue
                for rest in combinations(range(last), k - 1):
                    e = rest + (last,)
                    c = 0
                    for i, ei in enumerate(e):
                        c += 3 ** (k - 1 - i) << ei
                    stats["words"] += 1
                    r = top - c
                    cong = r % p3 == 0
                    walk = backward_walk(e, m)
                    if cong:
                        stats["congruent"] += 1
                        if r <= 0:
                            stats["congruent_nonpos"] += 1
                    if walk is not None:
                        stats["walk_ok"] += 1
                    if (walk is not None) != cong or (walk is not None and walk * p3 != r):
                        stats["mismatch"] += 1
                    if r > 0:
                        stats["positive"] += 1
                        for j in mods:
                            q = 3 ** j
                            # normalise by 2^(m+2) so the target class is 1 for every m
                            spread[(k, m)][j][(c * pow(2, -(m + 2), q)) % q] += 1
            # enumeration of words with no positive member grows fast; stop at k where none remain
            if 3 ** k - 2 ** k >= top:
                break
    return stats, spread


def prefix_pass(max_m: int):
    """C4 directly: per prefix, good last positions are 2 * 3^(k-1) apart and their number is floor or
    ceil of A / 3^(k-1)."""
    st = {"prefixes": 0, "count_bad": 0, "gap_bad": 0}
    for m in range(2, max_m + 1):
        top = 1 << (m + 2)
        for k in range(1, m):
            q = 3 ** k
            per = 3 ** (k - 1)
            for pre in combinations(range(m - 2), k - 1):
                lo = pre[-1] + 1 if pre else 0
                cands = [e for e in range(lo, m - 1) if (m - e) % 2 == 0]
                if not cands:
                    continue
                st["prefixes"] += 1
                base = 0
                for i, ei in enumerate(pre):
                    base += 3 ** (k - 1 - i) << ei
                good = [e for e in cands if (top - base - (1 << e)) % q == 0]
                A = len(cands)
                if len(good) not in (A // per, -(-A // per)):
                    st["count_bad"] += 1
                if any(b - a != 2 * per for a, b in zip(good, good[1:])):
                    st["gap_bad"] += 1
            if 3 ** k - 2 ** k >= top:
                break
    return st


def tv_from_uniform(cnt: Counter, j: int) -> float:
    """Total variation distance of cnt from uniform on the 3^(j-1) classes = 1 (mod 3)."""
    q = 3 ** j
    classes = [x for x in range(q) if x % 3 == 1]
    tot = sum(cnt.values())
    if not tot:
        return float("nan")
    u = 1 / len(classes)
    off = sum(v for x, v in cnt.items() if x % 3 != 1) / tot
    return 0.5 * (sum(abs(cnt.get(x, 0) / tot - u) for x in classes) + off)


# ---------------------------------------------------------------------------
# C2 on the tree: residues of the O-children mod 3^j, level by level
# ---------------------------------------------------------------------------

def tree_pass(depth: int, j_max: int):
    """Exact N(k, m) for k + m <= depth and residue counts of odd (O-child) nodes mod 3^j_max."""
    q = 3 ** j_max
    nkm: Counter = Counter()
    odd_res: Counter = Counter()  # over all levels >= 20
    chain_checks = chain_fail = 0
    cur = [(TARGET, 0)]
    for L in range(1, depth + 1):
        nxt = []
        for y, k in cur:
            if y == 4:
                nxt += [(8, 0), (1, 1)]
                continue
            if y != 2:
                nxt.append((2 * y, k))
            if y % 6 == 4:
                x = (y - 1) // 3
                nxt.append((x, k + 1))
                # C2: the next O-child on this doubling chain is 4x + 1, at y * 4
                if y < 10 ** 12:
                    chain_checks += 1
                    if ((4 * y) - 1) // 3 != 4 * x + 1:
                        chain_fail += 1
        cur = nxt
        for y, k in cur:
            nkm[(k, L - k)] += 1
            if L >= 20 and y & 1:
                odd_res[y % q] += 1
    return nkm, odd_res, chain_checks, chain_fail


def cycle_check(j_max: int) -> list[tuple[int, int]]:
    """For j = 1..j_max: the length of the cycle of x -> 4x + 1 mod 3^j starting at 0."""
    out = []
    for j in range(1, j_max + 1):
        q = 3 ** j
        x, n = (4 * 0 + 1) % q, 1
        while x != 0:
            x = (4 * x + 1) % q
            n += 1
        out.append((j, n))
    return out


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Route C: the 3-adic condition read backwards.")
    ap.add_argument("--max-m", type=int, default=22)
    ap.add_argument("--tree-depth", type=int, default=50)
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    mods = (2, 3, 4)
    o = []
    w = o.append

    t0 = time.time()
    st, spread = words_pass(a.max_m, mods)
    t_words = time.time() - t0
    w(f"Route C -- the condition 3^k | 2^(m+2) - c read backwards   (words m <= {a.max_m}: {t_words:.1f}s)")
    w("")
    w(f"C1 over all {st['words']:,} admissible words with m <= {a.max_m} (incl. those with n <= 0):")
    w(f"  congruent: {st['congruent']:,}; of them with c >= 2^(m+2): {st['congruent_nonpos']}")
    w(f"  backward walk integral at every step: {st['walk_ok']:,}")
    w(f"  words where 'walk integral' and 'congruent' differ, or the walk's n differs: {st['mismatch']}"
      f"  -> C1 {'HOLDS' if st['mismatch'] == 0 and st['congruent_nonpos'] == 0 else 'FAILS'}")
    w("")

    t2 = time.time()
    ps = prefix_pass(min(a.max_m, 22))
    w(f"C4 per prefix ({ps['prefixes']:,} prefixes, m <= {min(a.max_m, 22)}, {time.time() - t2:.1f}s): "
      f"count not floor/ceil of A/3^(k-1): {ps['count_bad']}; good positions not 2*3^(k-1) apart: {ps['gap_bad']}"
      f"  -> {'HOLDS' if ps['count_bad'] == 0 and ps['gap_bad'] == 0 else 'FAILS'}")
    w("")
    w("C2: x -> 4x + 1 mod 3^j, cycle length through 0:  "
      + ", ".join(f"j={j}: {n}" for j, n in cycle_check(8)))
    t1 = time.time()
    nkm, odd_res, cc, cf = tree_pass(a.tree_depth, 4)
    w(f"  on the tree to depth {a.tree_depth} ({time.time() - t1:.1f}s): next O-child on a doubling chain = 4x + 1 "
      f"in {cc - cf:,} of {cc:,} cases")
    tot = sum(odd_res.values())
    for j in (1, 2, 3, 4):
        q = 3 ** j
        cnt = Counter()
        for r, v in odd_res.items():
            cnt[r % q] += v
        dev = max(abs(cnt.get(x, 0) / tot - 1 / q) for x in range(q))
        w(f"  odd tree nodes (levels 20..{a.tree_depth}, {tot:,}) mod {q:>2}: largest deviation from 1/{q}: "
          f"{dev:.5f} (relative {dev * q:.3%})")
    w("")

    w("C3a: spread of c * 2^-(m+2) mod 3^j over positive admissible words, by (k, m)")
    w("     total variation distance from uniform on the 3^(j-1) classes = 1 mod 3 (A4 forces = 1 mod 3)")
    w(f"  {'k':>3} " + " ".join(f"{'m=' + str(m):>16}" for m in range(8, a.max_m + 1, 4)))
    for k in range(2, 8):
        cells = []
        for m in range(8, a.max_m + 1, 4):
            d = spread.get((k, m))
            if d:
                cells.append("/".join(f"{tv_from_uniform(d[j], j):.3f}" for j in mods))
            else:
                cells.append("-")
        w(f"  {k:>3} " + " ".join(f"{c:>16}" for c in cells))
    w("     (each cell: TV mod 9 / mod 27 / mod 81)")
    w("")

    w("C3b: exact N(k, m) (tree) against W(k, m) / 3^(k-1) -- every admissible word has n > 0 for k <= 5")
    w(f"  {'m':>3} " + " ".join(f"{'k=' + str(k):>20}" for k in range(1, 6)))
    for m in range(6, a.tree_depth - 1, 4):
        cells = []
        for k in range(1, 6):
            if k + m > a.tree_depth:
                cells.append("-")
                continue
            N = nkm.get((k, m), 0)
            e = W(k, m) / 3 ** (k - 1)
            cells.append(f"{N}/{e:.1f}={N / e:.3f}" if e else "-")
        w(f"  {m:>3} " + " ".join(f"{c:>20}" for c in cells))
    w("")
    viol = checked = 0
    worst = (0.0, None)
    below = above = 0
    for m in range(1, a.tree_depth):
        for k in range(1, m):
            if k + m > a.tree_depth:
                continue
            N = nkm.get((k, m), 0)
            e = W(k, m) / 3 ** (k - 1)
            bound = comb(m - 2, k - 1) if m >= 2 else 0
            checked += 1
            if abs(N - e) >= bound and not (N == 0 and e == 0):
                viol += 1
            if N < e:
                below += 1
            elif N > e:
                above += 1
            if e >= 50:
                r = abs(N / e - 1)
                if r > worst[0]:
                    worst = (r, (k, m, N, round(e, 1)))
    w(f"C4 bound |N(k, m) - W/3^(k-1)| < C(m-2, k-1) on all {checked} pairs with k + m <= {a.tree_depth}: "
      f"{viol} violations -> {'HOLDS' if viol == 0 else 'FAILS'}")
    w(f"  N below W/3^(k-1) on {below} pairs, above on {above}; largest |N/(W/3^(k-1)) - 1| with W/3^(k-1) >= 50: "
      f"{worst[0]:.3f} at (k, m, N, W/3^(k-1)) = {worst[1]}")
    text = "\n".join(o)
    print(text)
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"cmod3_m{a.max_m}_depth{a.tree_depth}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text + "\n")
        print(f"\nwrote {path}")
    return 0 if st["mismatch"] == 0 and st["congruent_nonpos"] == 0 and ps["count_bad"] == 0 and viol == 0 else 1


if __name__ == "__main__":
    sys.exit(main())
