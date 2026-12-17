"""
Test candidate patterns in Collatz parity words and their expanded formulas
over every n in [LO, HI]. Each pattern is stated, checked on every n, and
reported as HOLDS (with the count checked) or FAILS (with the first
counterexamples). See parity_formula.py for the notation:

    f(x) = (3^k x + c) / 2^m,  f(n) = 4,  so  3^k n + c = 2^(m+2).

Usage (from the research folder):
    py -3 ../collatz-tools/patterns.py 1 100000
    py -3 ../collatz-tools/patterns.py 1 100000 --out data/parity/patterns_1_100000.txt
"""

from __future__ import annotations

import argparse
import math
import sys
from collections import Counter, defaultdict

from parity_formula import analyse, run_length

LOG2_3 = math.log2(3)


class Check:
    def __init__(self, name: str, statement: str):
        self.name, self.statement = name, statement
        self.checked, self.bad = 0, []

    def test(self, ok: bool, n: int, detail: str = "") -> None:
        self.checked += 1
        if not ok and len(self.bad) < 5:
            self.bad.append(f"n={n} {detail}".strip())
        if not ok:
            self.failed = True

    failed = False

    def line(self) -> str:
        head = f"[{'FAILS' if self.failed else 'HOLDS'}] {self.name}: {self.statement}"
        tail = f"    checked {self.checked} cases"
        if self.bad:
            tail += "; first counterexamples: " + "; ".join(self.bad)
        return head + "\n" + tail


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("lo", type=int)
    ap.add_argument("hi", type=int)
    ap.add_argument("--out", help="also write the report to this file")
    ap.add_argument("--prefix-bits", type=int, default=12, help="largest m for the residue-class check")
    args = ap.parse_args(argv)

    words = [analyse(n) for n in range(args.lo, args.hi + 1)]
    out: list[str] = [f"Collatz parity-word patterns for n in [{args.lo}, {args.hi}] ({len(words)} numbers)", ""]

    p1 = Check("P1 no OO", "an O step is always followed by E (3x+1 of an odd x is even), so the word never contains OO")
    p2 = Check("P2 identity", "3^k * n + c = 2^(m+2) exactly")
    p3 = Check("P3 c parity", "c is odd exactly when n is odd (c = n mod 2)")
    p4 = Check("P4 c mod 3", "for k >= 1, c is never divisible by 3; c = 2^(e_last) (mod 3)")
    p5 = Check("P5 gap", "m + 2 >= k*log2(3) + log2(n); the gap is log2(1 + c/(3^k n)), "
               "zero exactly when k = 0 (n a power of 2)")
    p6 = Check("P6 word ends", "unless n is a power of 2, the E-run after the last O has even length 2a-2, "
               "because the last odd value is (4^a - 1)/3 (1, 5, 21, 85, ...) whose 3x+1 is 4^a")
    last_odd = Counter()
    p7 = Check("P7 injective", "different n have different words (the inverse formula recovers n)")

    seen_word: dict[str, int] = {}
    gaps = []
    for w in words:
        n, word = w.n, w.word
        p1.test("OO" not in word, n, word if "OO" in word else "")
        p2.test(3 ** w.k * n + w.c == 2 ** (w.m + 2), n)
        p3.test(w.c % 2 == n % 2, n, f"c={w.c}")
        if w.k:
            p4.test(w.c % 3 != 0 and w.c % 3 == pow(2, w.e[-1], 3), n, f"c={w.c}")
        gap = (w.m + 2) - (w.k * LOG2_3 + math.log2(n))
        if w.k:
            gaps.append((gap, n))
        p5.test((gap > 0 if w.k else gap == 0) and abs(gap - math.log2(1 + w.c / (3 ** w.k * n))) < 1e-9, n, f"gap={gap}")
        if "O" in word:
            tail = len(word) - 1 - word.rindex("O")
            a = (tail + 2) // 2
            lo_val = w.values[word.rindex("O")]
            last_odd[lo_val] += 1
            p6.test(tail % 2 == 0 and lo_val == (4 ** a - 1) // 3, n, f"tail E^{tail}, last odd {lo_val}")
        else:
            p6.test(n & (n - 1) == 0, n, "no O but not a power of 2")
        p7.test(word not in seen_word, n, f"same word as {seen_word.get(word)}")
        seen_word.setdefault(word, n)

    # P8: the first m E-steps fix n mod 2^m (Terras-type residue classes).
    p8 = Check("P8 residues", "numbers whose words agree up to and including the m-th E are congruent mod 2^m; "
               "and the 2^m residues mod 2^m give 2^m different such prefixes")
    for m in range(1, args.prefix_bits + 1):
        by_prefix: dict[str, set[int]] = defaultdict(set)
        for w in words:
            idx, count = -1, 0
            for i, ch in enumerate(w.word):
                if ch == "E":
                    count += 1
                    if count == m:
                        idx = i
                        break
            if idx >= 0:
                by_prefix[w.word[: idx + 1]].add(w.n % 2 ** m)
        for prefix, residues in by_prefix.items():
            p8.test(len(residues) == 1, m, f"prefix {run_length(prefix)} -> residues {sorted(residues)[:6]}")
        # every residue that occurs has its own prefix
        res_count = Counter(next(iter(r)) for r in by_prefix.values() if len(r) == 1)
        p8.test(all(v == 1 for v in res_count.values()), m, "two prefixes share a residue")

    for chk in (p1, p2, p3, p4, p5, p6, p7, p8):
        out.append(chk.line())

    # Descriptive statistics (not claims).
    out += ["", "Statistics"]
    ratios = [w.m / w.k for w in words if w.k]
    out.append(f"  m/k over n with k >= 1: min {min(ratios):.4f}, max {max(ratios):.4f}, mean {sum(ratios)/len(ratios):.4f}"
               f"  (log2 3 = {LOG2_3:.4f})")
    gaps.sort()
    out.append("  smallest gaps m+2 - k log2 3 - log2 n with k >= 1 (3^k n closest to 2^(m+2)):")
    for g, n in gaps[:8]:
        w = words[n - args.lo]
        out.append(f"    n={n:>8}  gap={g:.6f}  k={w.k:>3} m={w.m:>3}  c={w.c}")
    longest = max(words, key=lambda w: len(w.word))
    out.append(f"  longest word: n={longest.n}, {len(longest.word)} steps (k={longest.k}, m={longest.m})")
    runs = Counter()
    for w in words:
        for part in run_length(w.word).split():
            if part.startswith("E"):
                runs[int(part[2:]) if "^" in part else 1] += 1
    total = sum(runs.values())
    out.append("  lengths of E-runs (how many halvings follow each 3x+1, plus leading runs): "
               + ", ".join(f"{r}: {runs[r] / total:.3f}" for r in sorted(runs)[:10]))
    out.append("    (for comparison, a fair-coin model gives 1/2, 1/4, 1/8, ...)")
    out.append("  last odd value before 4 (the 'entry point' (4^a-1)/3): "
               + ", ".join(f"{v}: {c}" for v, c in last_odd.most_common(6)))

    text = "\n".join(out)
    print(text)
    if args.out:
        with open(args.out, "w", encoding="utf-8") as fh:
            fh.write(text + "\n")
        print(f"\nwrote {args.out}", file=sys.stderr)
    return 1 if any(c.failed for c in (p1, p2, p3, p4, p5, p6, p7, p8)) else 0


if __name__ == "__main__":
    sys.exit(main())
