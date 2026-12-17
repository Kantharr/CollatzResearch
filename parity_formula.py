"""
Parity words and nested formulas of Collatz trajectories.

For a starting number n, apply the Collatz map

    odd  x -> 3x + 1   (letter O)
    even x -> x / 2    (letter E)

until the value first reaches 4, and record the letters (the parity word).
Then compose the same steps symbolically on a variable x. Any composition of
3x+1 and x/2 is an affine map, so the nested expression always expands to

    f(x) = (3^k * x + c) / 2^m

where k = number of O steps, m = number of E steps and

    c = sum_{i=0}^{k-1} 3^(k-1-i) * 2^(e_i)

with e_i = number of E steps taken before the i-th O step (counted from 0).
Since f(n) = 4, every trajectory satisfies 3^k * n + c = 2^(m+2), so

    n = (2^(m+2) - c) / 3^k.

Usage (from the research folder, so output lands in its data/):
    py -3 ../collatz-tools/parity_formula.py 3 7 27
    py -3 ../collatz-tools/parity_formula.py 27 --max-nested 400
    py -3 ../collatz-tools/parity_formula.py --range 1 1000 --csv data/parity/parity_1_1000.csv
"""

from __future__ import annotations

import argparse
import csv
import sys
from dataclasses import dataclass

TARGET = 4
MAX_STEPS = 100_000  # safety net only; no known trajectory comes close


@dataclass
class Word:
    n: int
    values: list[int]  # n, ..., 4 (the value before each step, then 4)
    word: str  # "O"/"E" per step
    k: int  # O steps
    m: int  # E steps
    c: int  # constant term of the expanded numerator
    e: list[int]  # E steps before each O step

    def apply(self, x: int) -> tuple[int, int]:
        """Numerator and denominator of f(x) = (3^k x + c) / 2^m."""
        return 3 ** self.k * x + self.c, 2 ** self.m


def trajectory(n: int) -> tuple[list[int], str]:
    """Values from n until the first 4, and the parity word of the steps taken."""
    if n < 1:
        raise ValueError("n must be a positive integer")
    values, letters = [n], []
    x = n
    while x != TARGET:
        if len(letters) >= MAX_STEPS:
            raise RuntimeError(f"n={n}: no 4 within {MAX_STEPS} steps")
        if x % 2:
            letters.append("O")
            x = 3 * x + 1
        else:
            letters.append("E")
            x //= 2
        values.append(x)
    return values, "".join(letters)


def compose(word: str) -> tuple[int, int, int, list[int]]:
    """(k, m, c, e) with the word's composition equal to (3^k x + c) / 2^m.

    Built step by step: if the map so far is (A x + B) / 2^M, then
      O gives 3(Ax + B)/2^M + 1 = (3A x + 3B + 2^M) / 2^M
      E gives (A x + B) / 2^(M+1).
    """
    a, b, m, e = 1, 0, 0, []
    for ch in word:
        if ch == "O":
            e.append(m)
            a, b = 3 * a, 3 * b + 2 ** m
        elif ch == "E":
            m += 1
        else:
            raise ValueError(f"bad letter {ch!r}")
    k = len(e)
    assert a == 3 ** k
    return k, m, b, e


def analyse(n: int) -> Word:
    values, word = trajectory(n)
    k, m, c, e = compose(word)
    w = Word(n, values, word, k, m, c, e)
    num, den = w.apply(n)
    assert num == TARGET * den, (n, num, den)  # f(n) = 4 exactly
    return w


def nested(word: str) -> str:
    """The nested expression, innermost step first: e.g. OEOEE -> ((3((3x+1)/2)+1)/2)/2."""
    expr = "x"
    for ch in word:
        if ch == "O":
            expr = "3x+1" if expr == "x" else f"3({expr})+1"
        else:
            expr = "x/2" if expr == "x" else f"({expr})/2"
    return expr


def run_length(word: str) -> str:
    """Compact form: OEOEEEE -> O E O E^4."""
    if not word:
        return "(empty)"
    out, i = [], 0
    while i < len(word):
        j = i
        while j < len(word) and word[j] == word[i]:
            j += 1
        out.append(word[i] if j - i == 1 else f"{word[i]}^{j - i}")
        i = j
    return " ".join(out)


def expanded_terms(w: Word) -> str:
    """The numerator written as 3^k x + sum of 3^a 2^b terms, before collecting."""
    parts = [f"3^{w.k}*x"]
    parts += [f"3^{w.k - 1 - i}*2^{ei}" for i, ei in enumerate(w.e)]
    return f"({' + '.join(parts)}) / 2^{w.m}"


def report(w: Word, max_nested: int) -> str:
    lines = [f"n = {w.n}"]
    lines.append(f"  trajectory ({len(w.word)} step{'' if len(w.word) == 1 else 's'}): " + " -> ".join(map(str, w.values)))
    lines.append(f"  parity word: {w.word or '(empty: n is already 4)'}")
    lines.append(f"  run-length:  {run_length(w.word)}")
    lines.append(f"  k = {w.k} odd steps (3x+1), m = {w.m} even steps (x/2)")
    nest = nested(w.word)
    if len(nest) > max_nested:
        nest = nest[: max_nested // 2] + f" ...[{len(nest) - max_nested} chars]... " + nest[-max_nested // 2:]
    lines.append(f"  nested:      f(x) = {nest}")
    lines.append(f"  expanded:    f(x) = {expanded_terms(w)}")
    lines.append(f"  collected:   f(x) = ({3 ** w.k}x + {w.c}) / {2 ** w.m}")
    lines.append(f"  check:       f({w.n}) = ({3 ** w.k * w.n + w.c}) / {2 ** w.m} = {TARGET}")
    lines.append(f"  inverse:     n = (2^{w.m + 2} - c) / 3^{w.k} = ({2 ** (w.m + 2)} - {w.c}) / {3 ** w.k} = {w.n}")
    return "\n".join(lines)


CSV_FIELDS = ["n", "steps", "k", "m", "c", "word", "run_length", "e", "max_value"]


def csv_row(w: Word) -> dict:
    return {
        "n": w.n,
        "steps": len(w.word),
        "k": w.k,
        "m": w.m,
        "c": w.c,
        "word": w.word,
        "run_length": run_length(w.word),
        "e": " ".join(map(str, w.e)),
        "max_value": max(w.values),
    }


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("numbers", nargs="*", type=int, help="starting numbers to report in full")
    ap.add_argument("--range", nargs=2, type=int, metavar=("LO", "HI"), help="every n in [LO, HI]")
    ap.add_argument("--csv", help="write one row per n to this CSV file")
    ap.add_argument("--max-nested", type=int, default=300, help="truncate the nested expression to about this many characters")
    ap.add_argument("--quiet", action="store_true", help="no per-number report (use with --csv)")
    args = ap.parse_args(argv)

    ns = list(args.numbers)
    if args.range:
        lo, hi = args.range
        ns += range(lo, hi + 1)
    if not ns:
        ap.error("give some numbers or --range")

    words = [analyse(n) for n in ns]
    if not args.quiet:
        print("\n\n".join(report(w, args.max_nested) for w in words))
    if args.csv:
        with open(args.csv, "w", newline="", encoding="utf-8") as fh:
            wr = csv.DictWriter(fh, fieldnames=CSV_FIELDS)
            wr.writeheader()
            wr.writerows(csv_row(w) for w in words)
        print(f"\nwrote {len(words)} rows to {args.csv}", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main())
