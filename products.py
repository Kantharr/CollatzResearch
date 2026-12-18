"""
Route E: the structure of c, and the correction factor P(n) = 1 + c / (3^k n).

For n >= 3, not a power of 2, with word (k, m) to 4:

    P(n) = 1 + c/(3^k n) = 2^(m+2) / (3^k n) = prod over the odd values x of n's trajectory before 4
           of (1 + 1/(3x))                                                     (section 2.2, O1).

E1 (theorem; checked here): P is monotone up the backward tree. An E-predecessor 2y has the same P,
    an O-predecessor x = (y-1)/3 has P(x) = P(y) (1 + 1/(3x)). An odd multiple of 3 has no
    O-predecessor (nor does any of its doublings), so every branch either ends at an odd multiple of
    3 -- where P reaches its maximum on that branch -- or goes on forever.
E2 (theorem; checked here): c is a double-base chain: c = sum_i 3^(k-1-i) 2^(e_i), powers of 2
    strictly increasing and powers of 3 decreasing by exactly 1. Given k, c determines the word's
    e-sequence by 2-adic peeling (e_0 = v_2(c), then c - 3^(k-1) 2^(e_0) is a chain of k-1 terms).
    Given c alone it does not (19 = 3*1 + 16 = 9 + 3*2 + 4). In base 2, v_2(c) = v_2(n) = e_0; in
    base 3, c = 2^(m+2) (mod 3^k), i.e. the lowest k ternary digits of c are those of 2^(m+2).
O1 test (observed): the largest P over
    (a) every n <= N (forward scan),
    (b) every node of the backward tree to depth D (all n with at most D steps, n up to 2^(D+2)),
    (c) a beam search: per level keep the B nodes of largest P (dead branches dropped), to depth DB.
Also: the distribution of P over n <= N and how trajectories enter 4 (the last odd value before 4
    is one of 5, 21, 85, 341, ... = (4^j - 1)/3).

    py -3 products.py --max 10000000 --depth 60 --beam 50000 --beam-depth 1000 --out ../CollatzResearch/data/products
"""
from __future__ import annotations

import argparse
import heapq
import math
import os
import sys
import time
from array import array
from collections import Counter
from itertools import combinations

TARGET = 4
LN2, LN3 = math.log(2), math.log(3)


# ---------------------------------------------------------------------------
# (a) forward scan: k, m and the last odd value before 4
# ---------------------------------------------------------------------------

def scan(N: int):
    K = array("H", [0]) * (N + 1)
    M = array("H", [0]) * (N + 1)
    LAST = array("Q", [0]) * (N + 1)  # last odd value before reaching 4 (0: none, n a power of 2)
    for n in range(1, N + 1):
        if n == TARGET:
            continue
        x, kk, mm, last = n, 0, 0, 0
        while True:
            if x & 1:
                last = x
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
            if LAST[x]:
                last = LAST[x]
        K[n], M[n], LAST[n] = kk, mm, last
    return K, M, LAST


def forward_report(N: int, w) -> float:
    t0 = time.time()
    K, M, LAST = scan(N)
    t_scan = time.time() - t0
    BINS = 200_000  # P in [1, 2) in bins of 5e-6 (P >= 2 goes to the last bin and is counted separately)
    hist = array("L", [0]) * (BINS + 1)
    total = 0.0
    pmin, pmax = 9.0, 0.0
    top: list[tuple[float, int]] = []
    over2 = 0
    entry_at = {}
    entry = Counter()
    checkpoints = {10 ** j for j in range(3, 10) if 10 ** j <= N} | {N}
    for n in range(3, N + 1):
        if n & (n - 1) == 0:
            continue
        lp = (M[n] + 2) * LN2 - K[n] * LN3 - math.log(n)
        p = math.exp(lp)
        hist[min(BINS, int((p - 1) * BINS))] += 1
        total += p
        pmin, pmax = min(pmin, p), max(pmax, p)
        if lp >= LN2:
            over2 += 1
        if len(top) < 12:
            heapq.heappush(top, (lp, -n))
        elif lp > top[0][0] + 1e-15:
            heapq.heapreplace(top, (lp, -n))
        entry[LAST[n]] += 1
        if n in checkpoints:
            entry_at[n] = Counter(entry)
    cnt = sum(hist)

    def q(f: float) -> float:
        target, acc = f * cnt, 0
        for i, h in enumerate(hist):
            acc += h
            if acc >= target:
                return 1 + (i + 0.5) / BINS
        return pmax
    w(f"(a) n = 3..{N:,}, powers of 2 excluded ({cnt:,} values; scan {t_scan:.1f}s)")
    w(f"  P(n) >= 2: {over2}   (O1 {'HOLDS' if over2 == 0 else 'FAILS'})")
    w(f"  quantiles of P (to 5e-6): min {pmin:.6f}, 1% {q(.01):.5f}, 10% {q(.1):.5f}, 25% {q(.25):.5f}, median {q(.5):.5f}, "
      f"75% {q(.75):.5f}, 90% {q(.9):.5f}, 99% {q(.99):.5f}, max {pmax:.6f}")
    w(f"  mean P {total / cnt:.6f}")
    tops = sorted(((math.exp(lp), -mn) for lp, mn in top), reverse=True)
    w("  largest P (smallest n per value): " + ", ".join(f"{n} ({p:.6f})" for p, n in tops[:12]))
    w("  how trajectories enter 4 (share of n <= N by the last odd value before 4):")
    keys = [5, 21, 85, 341, 1365, 5461]
    w(f"    {'N':>12} " + " ".join(f"{k:>8}" for k in keys) + f" {'other':>8}")
    for c in sorted(entry_at):
        e = entry_at[c]
        tot = sum(e.values())
        other = tot - sum(e.get(k, 0) for k in keys)
        w(f"    {c:>12,} " + " ".join(f"{e.get(k, 0) / tot:>8.5f}" for k in keys) + f" {other / tot:>8.5f}")
    return pmax


# ---------------------------------------------------------------------------
# (b) the backward tree, exact P per node
# ---------------------------------------------------------------------------

def tree_report(depth: int, w) -> float:
    t0 = time.time()
    # start below 4: children of 4 are 8 (E) and 1 (O); the branch {1, 2} is excluded (n >= 3)
    cur = [(8, 0.0, 0)]  # (value, log P, k); P(8) = 1
    best = []  # heap of (logP, -n, level)
    per_level = []
    id_fail = id_checked = 0
    for L in range(2, depth + 1):
        nxt = []
        for y, lp, k in cur:
            nxt.append((2 * y, lp, k))
            if y % 6 == 4:
                x = (y - 1) // 3
                nxt.append((x, lp + math.log1p(1 / (3 * x)), k + 1))
        cur = nxt
        # the product carried down the tree must equal 2^(m+2) / (3^k n), m = L - k
        for y, lp, k in cur:
            id_checked += 1
            exact = (L - k + 2) * LN2 - k * LN3 - math.log(y)
            if abs(lp - exact) > 1e-9:
                id_fail += 1
        mx = max(lp for _, lp, _ in cur)
        per_level.append((L, len(cur), math.exp(mx)))
        for y, lp, _ in cur:
            if lp >= mx - 1e-12 or (best and lp > best[0][0]) or len(best) < 10:
                if y & (y - 1):  # skip powers of 2
                    item = (lp, -y, L)
                    if len(best) < 10:
                        heapq.heappush(best, item)
                    elif item > best[0]:
                        heapq.heapreplace(best, item)
    gmax = max(p for _, _, p in per_level)
    w(f"(b) backward tree, levels 2..{depth} (every n with 2..{depth} steps; {time.time() - t0:.1f}s)")
    w(f"  E1: product carried down the tree = 2^(m+2)/(3^k n) at {id_checked - id_fail:,} of {id_checked:,} nodes "
      f"(to 1e-9 in log)")
    w("  largest P per level (every 5th): " + ", ".join(f"L{L}: {p:.6f}" for L, _, p in per_level if L % 5 == 0))
    bs = sorted(best, reverse=True)
    seen = set()
    out = []
    for lp, mn, L in bs:
        n = -mn
        key = round(lp, 12)
        if key in seen:
            continue
        seen.add(key)
        out.append(f"{n} (P {math.exp(lp):.6f}, {L} steps{', odd multiple of 3: branch ends' if n % 2 and n % 3 == 0 else ''})")
    w("  largest P in the tree: " + "; ".join(out[:6]))
    w(f"  P >= 2 anywhere in the tree: {'yes' if gmax >= 2 else 'no'} (max {gmax:.6f})")
    return gmax


# ---------------------------------------------------------------------------
# (c) beam search for large P
# ---------------------------------------------------------------------------

def beam_report(width: int, depth: int, w) -> float:
    t0 = time.time()
    cur = [(0.0, 8)]
    best = (0.0, 8, 1)
    checkpoints = []
    for L in range(2, depth + 1):
        nxt = []
        for lp, y in cur:
            if y % 3 == 0:
                continue  # dead: no O-predecessor ever again
            nxt.append((lp, 2 * y))
            if y % 6 == 4:
                x = (y - 1) // 3
                nxt.append((lp + math.log1p(1 / (3 * x)), x))
        if not nxt:
            break
        cur = heapq.nlargest(width, nxt) if len(nxt) > width else nxt
        top_lp, top_y = max(cur)
        top_here = top_lp
        if top_lp > best[0]:
            best = (top_lp, top_y, L)
        live = [(lp, y) for lp, y in cur if y % 3]
        live_best = max(live) if live else (0.0, 0)
        if L % 100 == 0 or L == depth:
            checkpoints.append((L, math.exp(top_here), math.exp(live_best[0]), live_best[1]))
    w(f"(c) beam search, width {width:,}, to depth {depth} ({time.time() - t0:.1f}s) -- exploratory, not exhaustive")
    w("  best P kept at level: " + ", ".join(f"L{L}: {p:.6f}" for L, p, _, _ in checkpoints))
    L, _, pl, yl = checkpoints[-1]
    w(f"  best branch still able to grow at L{L}: P = {pl:.9f} (node ~2^{yl.bit_length()})")
    n = best[1]
    w(f"  overall best: P = {math.exp(best[0]):.6f} at a node with {best[2]} steps "
      f"(value {n if n < 10 ** 30 else f'~2^{n.bit_length()}'})")
    return math.exp(best[0])


# ---------------------------------------------------------------------------
# E2 checks
# ---------------------------------------------------------------------------

def peel(c: int, k: int) -> tuple[int, ...] | None:
    e = []
    for j in range(k, 0, -1):
        if c <= 0:
            return None
        v = (c & -c).bit_length() - 1
        if e and v <= e[-1]:
            return None
        e.append(v)
        c -= 3 ** (j - 1) << v
    return tuple(e) if c == 0 else None


def e2_report(max_m: int, N: int, w) -> None:
    t0 = time.time()
    words = fails = 0
    reps: dict[int, set] = {}
    for m in range(2, max_m + 1):
        for k in range(1, m):
            for last in range(k - 1, m - 1):
                if (m - last) % 2:
                    continue
                for rest in combinations(range(last), k - 1):
                    e = rest + (last,)
                    c = sum(3 ** (k - 1 - i) << ei for i, ei in enumerate(e))
                    words += 1
                    if peel(c, k) != e:
                        fails += 1
                    reps.setdefault(c, set()).add(k)
    multi = sorted(c for c, ks in reps.items() if len(ks) > 1)
    w(f"E2 over all admissible words with m <= {max_m} ({words:,} words, {time.time() - t0:.1f}s):")
    w(f"  2-adic peeling recovers the e-sequence from (c, k): {words - fails:,} of {words:,}")
    w(f"  distinct c: {len(reps):,}; c with words of more than one k: {len(multi):,} "
      f"(smallest: {', '.join(map(str, multi[:6]))})")
    # base 2 / base 3 on the forward scan
    K, M, _ = scan(min(N, 10 ** 6))
    bad2 = bad3 = 0
    for n in range(3, min(N, 10 ** 6) + 1):
        if n & (n - 1) == 0:
            continue
        k, m = K[n], M[n]
        c = (1 << (m + 2)) - 3 ** k * n
        if (c & -c) != (n & -n):
            bad2 += 1
        if (c - (1 << (m + 2))) % 3 ** k:
            bad3 += 1
    w(f"  n <= {min(N, 10 ** 6):,}: v_2(c) = v_2(n) fails {bad2}; c = 2^(m+2) mod 3^k fails {bad3}")


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Route E: the structure of c and P(n) = 1 + c/(3^k n).")
    ap.add_argument("--max", type=int, default=1_000_000)
    ap.add_argument("--depth", type=int, default=50)
    ap.add_argument("--beam", type=int, default=20000)
    ap.add_argument("--beam-depth", type=int, default=500)
    ap.add_argument("--words-m", type=int, default=20)
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    o = []
    w = o.append
    w("Route E -- the structure of c and P(n) = 1 + c/(3^k n) = 2^(m+2)/(3^k n)")
    w("")
    e2_report(a.words_m, a.max, w)
    w("")
    pa = forward_report(a.max, w)
    w("")
    pb = tree_report(a.depth, w)
    w("")
    pc = beam_report(a.beam, a.beam_depth, w)
    w("")
    w(f"O1 summary: largest P found -- forward {pa:.6f}, tree {pb:.6f}, beam {pc:.6f}; "
      f"{'none reaches 2' if max(pa, pb, pc) < 2 else 'P >= 2 FOUND'}")
    text = "\n".join(o)
    print(text)
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"products_{a.max}_d{a.depth}_b{a.beam}x{a.beam_depth}.txt")
        with open(path, "w", encoding="utf-8") as f:
            f.write(text + "\n")
        print(f"\nwrote {path}")
    return 0 if max(pa, pb, pc) < 2 else 1


if __name__ == "__main__":
    sys.exit(main())
