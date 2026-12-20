"""
A': the largest c for given (k, m), and O1 for every n with a bounded number of odd steps.

For a real word, 3^k n + c = 2^(m+2), so
    c / 2^(m+2) = 1 - 1/P(n),     P(n) = 2^(m+2) / (3^k n) = prod over odd values x of (1 + 1/(3x))
(E1). The largest c for a given (k, m) comes from the smallest n with that pair, i.e. the largest P.
Doubling n keeps k and P and adds 1 to m, so for fixed k, as m grows,
    max c / 2^(m+2)  ->  1 - 1/M_k,     M_k = sup { P(n) : n has k odd steps }.
A1's bound c <= 2^(m-1-k)(3^k - 2^k) is the ratio ((3/2)^k - 1)/8, which passes 1 at k = 6.
The sharp bound c < 2^(m+1) for all real words is exactly O1 (P < 2).

SCALE LEMMA. Let B > 4 and n >= B. The first value v < B of n's trajectory is v = w/2 with w >= B,
so v is in [B/2, B), and every odd value before v is >= B. Since P multiplies along the trajectory,
    P(n) <= P(v) (1 + 1/(3B))^(k(n) - k(v)).
If k(n) > k(v), the step into v's doubling chain is an odd step 3x + 1 = 2^a v, so 3 does not divide
v (a multiple of 3 is reached only by doubling; E1). So with M_B = max { P(u) : 3 <= u < B } and
M'_j = max { P(v) : B/2 <= v < B, 3 does not divide v, k(v) = j }:
    every n with k odd steps has P(n) <= U_k = max(M_k(B), max_(j < k) M'_j (1 + 1/(3B))^(k - j)),
    where M_k(B) = max { P(n) : n < B, k(n) = k } is attained. In particular P(n) < 2 (O1) for every
    n with k(n) <= K_O1 = floor(ln(2/M_B) / ln(1 + 1/(3B))).

EXCURSION LEMMA (notes 2.14). The part of the trajectory before v is a walk in w = ln(x/B) >= 0: up
ln(3/2) + delta (0 <= delta <= 1/(3B)) per odd value, down ln 2 per halving, until it drops below B.
The potential certificate of cyclebound.py (section 2.11), rerun with the margin 1/(3B) and checked
in exact integer arithmetic (verify_exact), telescopes along it: sum over those odd x of 1/x <= (c k1 + R)/B with c = 0.7230 and R = range(h). So
    P(n) <= P(v) exp(g(k1)),   g(k1) = min(k1 ln(1 + 1/(3B)), (c k1 + R)/(3B)),   k1 = k(n) - k(v),
which stretches every reach below by about 1/c = 1.38 (1/(2 ln 2) = 1.386 is the limit of the method).

This script scans n < B, finds M_k(B), M'_j, U_k and K_O1 (the maxima are confirmed exactly with
integers, every entry bound with mpmath interval arithmetic), and lists the exact c_max(k, m) for
small k against A1's bound.

    py -3 cmax.py --max 10000000 --out ../CollatzResearch/data/cmax

For B >= 10^9 the scan runs in C (cmaxscan.c) and this script reads its candidates:
    py -3 cmax.py --scan-file ../CollatzResearch/data/cmax/cmaxscan_10000000000.txt --out ...
"""
from __future__ import annotations

import argparse
import math
import os
import sys
import time
from array import array
from fractions import Fraction

TARGET = 4
LN2 = math.log(2.0)
LN3 = math.log(3.0)


def scan(N: int) -> tuple[array, array]:
    """k[n], m[n] for 1 <= n < N (steps until the first 4). Same method as kmtable.py."""
    K = array("H", [0]) * N
    M = array("H", [0]) * N
    for n in range(1, N):
        if n == TARGET:
            continue
        x, kk, mm = n, 0, 0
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


def P_exact(n: int, k: int, m: int) -> Fraction:
    return Fraction(2 ** (m + 2), 3 ** k * n)


def best_exact(cands: list[tuple[int, int, int]]) -> tuple[Fraction, int]:
    """The exact maximum of P over candidate (n, k, m), and the smallest n attaining it."""
    best = None
    arg = None
    for n, k, m in sorted(cands):
        p = P_exact(n, k, m)
        if best is None or p > best:
            best, arg = p, n
    return best, arg


def main(argv: list[str]) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--max", type=int, default=10_000_000, help="B: scan 3 <= n < B")
    ap.add_argument("--cmax-k", type=int, default=12, help="list exact c_max(k, m) for k <= this")
    ap.add_argument("--walk-c", type=float, default=0.7230,
                    help="excursion-lemma constant (0 = plain scale lemma only; default 0.7230)")
    ap.add_argument("--walk-D", type=float, default=1e-5, help="cell width of the certificate (default 1e-5)")
    ap.add_argument("--scan-file", default=None,
                    help="read the candidates from cmaxscan.c's output instead of scanning in Python"
                         " (B is taken from the file)")
    ap.add_argument("--out", default=None)
    a = ap.parse_args(argv)
    B = a.max
    t0 = time.time()
    lines: list[str] = []

    def out(s: str = "") -> None:
        print(s)
        lines.append(s)

    EPS = 1e-9
    # per k: candidates for the best P over n < B (within EPS of the float maximum), and over
    # [B/2, B) with 3 not dividing v; the maxima are then decided exactly by best_exact
    cand_all: dict[int, list] = {}
    cand_top: dict[int, list] = {}
    nmin: dict[tuple[int, int], int] = {}
    mof: dict[int, int] = {}
    if a.scan_file:
        omin: dict[tuple[int, int], int] = {}
        with open(a.scan_file, encoding="utf-8") as fh:
            header = fh.readline()
            if not header.startswith("# cmaxscan"):
                raise SystemExit("not a cmaxscan output file")
            B = int(header.split("B=")[1].split()[0])
            for line in fh:
                kind, k, x, y = line.split()
                k = int(k)
                if kind == "N":
                    omin[(k, int(x))] = int(y)
                    continue
                n, m = int(x), int(y)
                mof[n] = m
                (cand_all if kind == "A" else cand_top).setdefault(k, []).append((n, k, m))
        # smallest n of each pair (k, m): n = o 2^(m - m') for the smallest odd o with (k, m')
        for (k, m1), o in omin.items():
            v, m = o, m1
            while v < B:
                if nmin.get((k, m), B) > v:
                    nmin[(k, m)] = v
                v, m = 2 * v, m + 1
        t_scan = time.time() - t0
        scan_note = f"cmaxscan.c, {a.scan_file.replace(chr(92), '/').split('/')[-1]}"
    else:
        K, M = scan(B)
        t_scan = time.time() - t0
        scan_note = f"{t_scan:.0f} s"
        best_all: dict[int, float] = {}
        best_top: dict[int, float] = {}
        half = B // 2
        for n in range(3, B):
            k = K[n]
            if k == 0:
                continue  # powers of 2: P = 1
            m = M[n]
            if (k, m) not in nmin:
                nmin[(k, m)] = n
            lp = (m + 2) * LN2 - k * LN3 - math.log(n)
            b = best_all.get(k)
            if b is None or lp > b + EPS:
                best_all[k] = lp
                cand_all[k] = [(n, k, m)]
            elif lp > b - EPS:
                cand_all[k].append((n, k, m))
                best_all[k] = max(b, lp)
            if n >= half and n % 3 != 0:
                b = best_top.get(k)
                if b is None or lp > b + EPS:
                    best_top[k] = lp
                    cand_top[k] = [(n, k, m)]
                elif lp > b - EPS:
                    cand_top[k].append((n, k, m))
                    best_top[k] = max(b, lp)
        for c in list(cand_all.values()) + list(cand_top.values()):
            for n, _, m in c:
                mof[n] = m
    Mk = {k: best_exact(c) for k, c in cand_all.items()}
    Mtop = {j: best_exact(c)[0] for j, c in cand_top.items()}
    Mtop[0] = Fraction(1)  # entry at a power of 2 in [B/2, B): P = 1
    MB, MB_k = max((v[0], k) for k, v in Mk.items())
    MB_n = Mk[MB_k][1]

    out(f"A' and O1 for bounded k: scan of 3 <= n < B = {B:,} ({scan_note})")
    out()
    out(f"M_B = max P(n), n < B: {float(MB):.10f} at n = {MB_n} (k = {MB_k}),"
        f" exactly 2^{mof[MB_n] + 2} / (3^{MB_k} * {MB_n})")
    f = math.log1p(1 / (3 * B))
    import mpmath as mp
    mp.mp.dps = 50
    wc = wR = wRx = None
    if a.walk_c > 0:
        from cyclebound import certificate, verify_exact
        ok, sweeps, rng, h = certificate(a.walk_c, a.walk_D, eps=1 / (3 * B) + 1e-12, boost=1e-9,
                                         return_h=True)
        if ok:
            ok, Rx, why = verify_exact(h, Fraction(str(a.walk_c)), Fraction(str(a.walk_D)), Fraction(3),
                                       Fraction(1, 3 * B))
        if ok:
            wc, wR = a.walk_c, float(Rx) + 1e-6
            wRx = Rx + Fraction(1, 10 ** 6)  # exact, >= range(h)
            out(f"excursion lemma: certificate for c = {wc} with margin 1/(3B) VALID ({sweeps} sweeps,"
                f" checked in exact arithmetic), R = range(h) + 1e-6 = {wR:.6f}")
        else:
            out(f"excursion lemma: certificate for c = {a.walk_c} NOT valid; plain scale lemma only")

    def gain(k1: int) -> float:
        g = k1 * f
        if wc is not None:
            g = min(g, (wc * k1 + wR) / (3 * B))
        return g

    # Rigorous comparisons: mpmath interval arithmetic (every quantity enclosed, then compared by
    # endpoints), so "ln M'_j + g(k1) <= ln X" is proved rather than evaluated.
    iv = mp.iv
    iv.dps = 50

    def ivq(q: Fraction):
        return iv.mpf(q.numerator) / q.denominator

    iv_f = iv.log(1 + iv.mpf(1) / (3 * B))
    iv_c = ivq(Fraction(str(wc))) if wc is not None else None
    iv_R = ivq(wRx) if wc is not None else None
    iv_lnMtop: dict = {}

    def entry_le(j: int, k1: int, lt_lo) -> bool:
        """Proved: ln M'_j + g(k1) <= lt_lo (one of the two forms of g suffices, g is their min)."""
        if j not in iv_lnMtop:
            iv_lnMtop[j] = iv.log(ivq(Mtop[j]))
        base = iv_lnMtop[j]
        if (base + k1 * iv_f).b <= lt_lo:
            return True
        return iv_c is not None and (base + (iv_c * k1 + iv_R) / (3 * B)).b <= lt_lo
    js = sorted(Mtop)
    jmax = max(js, key=lambda j: Mtop[j])
    out(f"M'_j: entry values v in [B/2, B), not multiples of 3; largest M'_j = {float(Mtop[jmax]):.10f}"
        f" (j = {jmax}; 993 = 3 * 331 is excluded)")
    out("scale lemma: every n with k odd steps has P(n) <= max(M_k(B), max_(j < k) M'_j exp(g(k - j))).")

    def K_for(target: Fraction) -> tuple[int, int]:
        """Float estimate of the largest K with ln M'_j + g(K - j) <= ln target for every j."""
        best = None
        for j in js:
            room = math.log(float(target) / float(Mtop[j]))
            Kj = j + math.floor(room / f)
            if wc is not None:
                Kj = max(Kj, j + math.floor((3 * B * room - wR) / wc))
            if best is None or Kj < best[0]:
                best = (Kj, j)
        return best[0] + 1, best[1]

    def confirm(target: Fraction, K: int) -> bool:
        """Interval-arithmetic proof of ln M'_j + g(K - j) <= ln target for every j < K."""
        lt = iv.log(ivq(target)).a
        return all(entry_le(j, K - j, lt) for j in js if j < K)

    def reach(target: Fraction) -> tuple[int, int]:
        """Largest K proved by confirm (the K + 1 check fails, so it is exact for this bound)."""
        K, j = K_for(target)
        while confirm(target, K + 1):
            K += 1
        while not confirm(target, K):
            K -= 1
        return K, j

    K1p, j1p = reach(MB)
    out(f"  O1' (P(n) <= P({MB_n}) = {float(MB):.10f}) holds for every n with k(n) <= {K1p:,}"
        f" (binding entry class j = {j1p}; interval arithmetic)")
    K1, j1 = reach(Fraction(2))
    out(f"  O1 (P(n) < 2, i.e. c < 2^(m+1) for every real word) holds for every n with k(n) <= {K1:,}")
    for target in (Fraction(13, 10), Fraction(3, 2)):
        Kt, _ = reach(target)
        out(f"  P(n) <= {float(target)} for every n with k(n) <= {Kt:,}")
    out()
    # exact M_k for every k where the entry bound stays below M_k(B)
    kmax_scan = max(Mk)
    out("per k: M_k(B) = max P over n < B with k odd steps (attained at n*), and whether it is the")
    out("exact maximum over ALL n with k odd steps (every entry bound M'_j (1 + 1/(3B))^(k-j), j < k,")
    out("is below it). Limit ratios c_max/2^(m+2): A1 gives ((3/2)^k - 1)/8, the sharp value is 1 - 1/M_k.")
    out(f"{'k':>4} {'n*':>10} {'m*':>5} {'M_k':>14} {'exact':>6} {'A1 ratio':>10} {'1 - 1/M_k':>11}")
    pinned = []
    for k in range(1, kmax_scan + 1):
        if k not in Mk:
            continue
        L, nstar = Mk[k]
        lnL_lo = iv.log(ivq(L)).a
        ok = all(entry_le(j, k - j, lnL_lo) for j in js if j < k)
        if ok:
            pinned.append(k)
        if k <= 120 or k % 25 == 0:
            a1 = ((1.5) ** k - 1) / 8
            out(f"{k:>4} {nstar:>10} {mof[nstar]:>5} {float(L):>14.10f} {'yes' if ok else 'no':>6} {a1:>10.4g}"
                f" {1 - 1 / float(L):>11.6f}")
    first_gap = next((k for k in range(1, kmax_scan + 1) if k not in pinned), None)
    out(f"M_k is exact for every k < {first_gap} ({len(pinned)} of {kmax_scan} values of k in all)")
    out()
    # monotonicity of M_k(B)
    rec = []
    best = Fraction(0)
    for k in range(1, kmax_scan + 1):
        if k in Mk and Mk[k][0] > best:
            best = Mk[k][0]
            rec.append((k, Mk[k][1], float(best)))
    out("records of M_k(B) as k grows (k, n*, M_k):")
    out("  " + ", ".join(f"({k}, {n}, {p:.6f})" for k, n, p in rec))
    out()
    # exact c_max(k, m) for small k against A1
    out(f"exact c_max(k, m) = 2^(m+2) - 3^k n_min(k, m) as a fraction of 2^(m+2), for k <= {a.cmax_k}")
    out("(n_min from the scan; exact whenever some n < B has the pair):")
    for k in range(1, a.cmax_k + 1):
        ms = sorted(m for (kk, m) in nmin if kk == k)
        if not ms:
            continue
        row = []
        for m in ms[:6] + ms[-2:] if len(ms) > 8 else ms:
            n0 = nmin[(k, m)]
            c = 2 ** (m + 2) - 3 ** k * n0
            row.append(f"m={m}: {c / 2 ** (m + 2):.4f}")
        a1 = ((1.5) ** k - 1) / 8
        out(f"  k={k:>2} (A1 {a1:.4f}, limit {1 - 1 / float(Mk[k][0]):.4f}): " + ", ".join(row))
    out()
    out(f"time {time.time() - t0:.0f} s")
    if a.out:
        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"cmax_{B}.txt")
        with open(path, "w", encoding="utf-8") as fh:
            fh.write("\n".join(lines) + "\n")
        print(f"wrote {path}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
