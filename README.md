# Collatz Tools

Companion computational toolchain for John Odom's research on the Collatz (3x+1) conjecture.

This repo holds scripts only. The notes, cited papers and all run output live in the research
folder `C:\Users\Owner\source\repos\CollatzResearch`. Run the scripts from there so output lands in
its `data/`.

## Layout

```
.
├── parity_formula.py  -- parity word of n until it reaches 4, nested 3x+1 / x/2 formula,
│                         its expansion (3^k x + c)/2^m, the check f(n) = 4 and the inverse
├── patterns.py        -- states candidate patterns (P1-P8) and checks them on every n in a range
├── kmtable.py         -- route A: words grouped by (k, m); bounds on c and n, the word <-> n
│                         correspondence, and a backward enumeration of all words with m <= M
├── backtree.py        -- route B: the tree of numbers leading into 4, level by level (L steps)
├── cmod3.py           -- route C: the condition 3^k | 2^(m+2) - c, read backwards from 4
├── cycles.py          -- route D: the cycle equation n (2^m - 3^k) = c; short-cycle search and the
│                         continued-fraction lower bound on cycle length
├── products.py        -- route E: c as a double-base chain, and P(n) = 1 + c/(3^k n) = 2^(m+2)/(3^k n):
│                         its distribution, how trajectories enter 4, and searches for large P
├── c5.py              -- C5: why the C4 error is negative (dead walk values near the top of the word)
├── c5proof.py         -- C5 proved: the model is the top face of a periodic simplex sum; finite checks; next term 11/6
├── allorders.py       -- the C4 error to all orders: exact formula, constants independent of k, explicit sign (needs numpy)
├── gammarule.py       -- a rule for the constants of allorders.py: coefficients of the density of a random backward walk at 4
├── cyclebound.py      -- Hercher's Theorem 27: constant 3/4 -> 0.7230 (certificate), limit 1/(2 ln 2)
├── b2fixedk.py        -- B2 for fixed k: residues mod 3^j of N(k, m) checked against the Lean bound
├── entryshares.py     -- entry shares 93.8 / 3.8 / 2.4%: observed, and a 3-adic hit-probability model
├── cmax.py            -- A': the largest c for each k, and O1 / O1' for every n with a bounded number of odd steps (scale + excursion lemma)
├── cmaxscan.c         -- the scan of cmax.py in C (multithreaded): candidates for B = 10^9 .. 10^11, read by cmax.py --scan-file
├── hercher29.c        -- Hercher's Corollary 29 at X0 = 2^71: exhaustive case search with residue classes (multithreaded, resumable)
└── lean/              -- Lean 4 + Mathlib formalization of the main theorems (see "Lean" below)
```

## Requirements

- Python 3.10 or later, standard library only (`py -3` on this machine is 3.14), except that
  `cycles.py`, `cyclebound.py` and `cmax.py` need `mpmath` and `allorders.py` needs `numpy`.

## Scripts

### parity_formula.py

```sh
py -3 ../collatz-tools/parity_formula.py 3 7 27 [--max-nested 400]
py -3 ../collatz-tools/parity_formula.py --range 1 10000 --csv data/parity/parity_1_10000.csv --quiet
```

The map is x -> 3x+1 (odd, letter O) and x -> x/2 (even, letter E), followed until the value first
equals 4. The composition of the steps is f(x) = (3^k x + c)/2^m with
c = sum_i 3^(k-1-i) 2^(e_i) (e_i = E steps before the i-th O). Every result is checked exactly
(f(n) = 4 in integers). CSV columns: `n, steps, k, m, c, word, run_length, e, max_value`.

### patterns.py

```sh
py -3 ../collatz-tools/patterns.py 1 1000000 [--out data/parity/patterns_1_1000000.txt] [--prefix-bits 12]
```

Prints each pattern as `[HOLDS]` / `[FAILS]` with the number of cases checked and the first
counterexamples, then descriptive statistics. Exit code 1 if any pattern fails. 10^6 takes about a
minute.

### kmtable.py

```sh
py -3 ../collatz-tools/kmtable.py --max 10000000 --backward-m 24 --out data/kmtable
```

Scans n = 1..MAX storing only (k, m) per n (c = 2^(m+2) - 3^k n), checks the bounds
3^k - 2^k <= c <= 2^(m-1-k)(3^k - 2^k) and the observation c < 3^k n, and tabulates every (k, m)
pair (count, n and c ranges, whether the pair is complete below MAX). It then enumerates every
admissible word with m <= M, keeps those with 3^k | 2^(m+2) - c and n > 0, confirms each is the
real word of its n, and compares the counts with the scan. Writes `kmtable_1_MAX.txt` and `.csv`.
Exit code 1 if a proved bound fails. 10^7 with M = 24 takes about 40 s.

### backtree.py

```sh
py -3 ../collatz-tools/backtree.py --depth 60 --forward-max 10000000 --kmtable data/kmtable/kmtable_1_10000000.csv --out data/backtree
```

Builds level L = {n reaching 4 in exactly L steps} from level L-1 (predecessors 2y, and (y-1)/3
when y = 4 mod 6), keeping one level in memory. Per level: count, split by k, smallest n, residues
mod 3. Compares the growth with lambda = (1 + sqrt(7/3))/2 (the unshortened form of the 4/3 rate),
and cross-checks the levels against a forward scan and the exact N(k, m) against `kmtable.py`'s
complete pairs. Depth 60 takes about 10 s (1.3 million n on the last level).

### cmod3.py

```sh
py -3 ../collatz-tools/cmod3.py --max-m 24 --tree-depth 56 --out data/cmod3
```

Checks, over every admissible word with m <= MAX_M (including those with n <= 0), that the
congruence holds exactly when the backward walk from 4 stays integral (so it forces n > 0). Checks,
prefix by prefix, that exactly one allowed last position in every 3^(k-1) meets it, and the
resulting bound |N(k, m) - W(k, m)/3^(k-1)| < C(m-2, k-1) on the exact counts from the tree. Also
measures the residues of odd tree nodes and of c mod 9, 27, 81. About 45 s.

### cycles.py

```sh
py -3 ../collatz-tools/cycles.py --max-l 40 --out data/cycles
```

Searches every cyclic word of length <= MAX_L with no OO for (2^m - 3^k) | c, runs each hit to confirm
the cycle, and checks the product identity 2^m/3^k = prod (1 + 1/(3x)) on the cycles found. Then
computes, for several verification limits X0, the fraction with the smallest denominator in
(log2 3, log2(3 + 1/X0)): the least k and m a nontrivial cycle could have (Eliahou's method), and the
X0 at which each bound starts. Needs `mpmath`. Length 40 takes about 2 minutes (34: 6 s).

### products.py

```sh
py -3 ../collatz-tools/products.py --max 10000000 --depth 60 --beam 50000 --beam-depth 1000 --words-m 22 --out data/products
```

Checks that c's e-sequence is recovered from (c, k) by 2-adic peeling, and that v_2(c) = v_2(n) and
c = 2^(m+2) mod 3^k. Then it measures P(n) for n <= MAX (quantiles, largest values, and the share of n
by the last odd value before 4). It computes P exactly at every tree node to DEPTH, and runs a beam
search for large P to BEAM_DEPTH steps. Exit code 1 if any P >= 2 turns up. About 90 s.

### c5.py

```sh
py -3 ../collatz-tools/c5.py --k 2 3 4 5 6 7 8 --m 20 50 100 200 400 800 --backtree data/backtree/backtree_depth60.csv --out data/c5
```

Computes the exact C4 error N(k, m) - W(k, m)/3^(k-1) by a DP over prefix residues mod 3^(k-1), with
no enumeration, so large m is cheap. It prints the mod-9 model (the good last position never puts a
backward-walk value on a multiple of 3) and its constant S, and compares the exact error with the
prediction S * C(m-3, k-2)/3^(k-1). With `--backtree` it also counts the signs of the error on every
pair with k + m <= 56. About 4 s.

### c5proof.py

```sh
py -3 ../collatz-tools/c5proof.py --k 3 4 5 6 7 8 --m 50 100 200 400 800 --out data/c5
```

Checks the proof that N(k, m) - W(k, m)/3^(k-1) = -(2/3) C(m-1, k-2)/3^(k-1) + O(m^(k-3)) for every
k >= 3 (notes section 2.10). The error is a sum over the simplex of a periodic function F; only the
faces of the simplex contribute at order m^(k-2), and only the top face has a non-constant marginal.
The script verifies the simplex identity against c5.py's DP, does the finite checks the proof
reduces to (the k = 3 and k = 4 tori, plus k = 5 as a cross-check), and compares the exact error with
the top-face sum. Section 4 proves the next term, + (11/6) C(m, k-3)/3^(k-1) for k >= 4: of all pairs of
face coordinates only (x_1, x_2 - x_1) interacts (all six pairs on the k = 4 torus, the one pair Lemma V
does not settle on the k = 5 torus), and the two period means are 13/12 (top face) and 3/4 (that
pair). Exit code 1 if a check fails. About 28 s.

### allorders.py

```sh
py -3 ../collatz-tools/allorders.py --k 3 4 5 6 7 --out data/c5
```

Checks the theorem that extends C5 to all orders (notes section 2.20): for k >= 3 and m >= 0,
3^(k-1) N(k, m) - W(k, m) = g_1 C(m, k-2) + g_2 C(m, k-3) + ... + g_(k-2) C(m, 1) + p_k(m), where p_k has
period 2 * 3^(k-1) and the constants g_j do not depend on k. It tests the vanishing lemma behind the proof
on the full tori for conductor 3^3 and 3^4 (floating point), computes the constants exactly for each k and
compares them, checks that the remainder is periodic over three periods (exact), and derives from the
formula the m from which N(k, m) < W(k, m)/3^(k-1) always holds. Needs numpy. Exit code 1 if a check fails.
About 70 s, nearly all of it for k = 7.

### gammarule.py

```sh
py -3 ../collatz-tools/gammarule.py --n 10 --out data/c5
```

The rule for the constants g_j of `allorders.py` (notes section 2.22): with S = sum_j 3^j 2^(-y_j), y_j positions with
independent geometric gaps (parameter p = u/(1+u); Tao's Syracuse random variable), g_1 u^2 + g_2 u^3 + ... is the
3-adic density of S at 4 minus 1/(2+u). The density satisfies f(x) = 3p f((2x-1)/3) + (1-p) f(2x), so each order in p is
one running sum along 1, 2, 4, ... mod 3^(n+1). The script computes g_1 .. g_(n-1) exactly, compares g_1 .. g_6 with the
values from the counts N(k, m), and checks the four-point formula for the new part at each level, which explains why the
mean of p_k is g_(k-1). Exit code 1 if a check fails. n = 10 takes about 2 s, n = 12 about 15 s.

### cyclebound.py

```sh
py -3 ../collatz-tools/cyclebound.py --out data/cycles
```

Hercher's Theorem 27 bounds sum T(n_i) (sum of 1/x over the odd members of a cycle) by c K/X0 with
c = 3/4. The script reproduces his X0 thresholds (3781 and 2836 * 2^60) and proves c = 0.7230 by a
potential-function certificate on a walk in log scale (up ln(3/2) per odd value, down ln 2 per extra
halving, never below 0), with every rounding in the cycle's favour. The potential is found in floating
point and then checked in exact integer arithmetic (`verify_exact`: rounded to multiples of 2^-64,
ln(3/2), ln 2 and e^(-D) from mpmath intervals). The same check runs in Lean's kernel
(`lean/Collatz/WalkData.lean`, `WalkCertOK.lean`, `Walk.lean`), where Theorem 27 with 0.723 is proved for X0 >= 10^6. The rotation
walk shows 1/(2 ln 2) = 0.72135 is the limit of arguments from the values alone (notes section 2.11).
Needs mpmath (via cycles.py). About 20 s.

### b2fixedk.py

```sh
py -3 ../collatz-tools/b2fixedk.py --depth 52 --out data/backtree
```

Builds the backward tree to the given depth and checks the bound of `B2_real` (Lean `B2k.lean`) for
every pair (k, m) with k + m <= depth and every residue mod 3, 9, 27. Exit code 1 on a violation.
Notes section 2.13. About 1 s.

### entryshares.py

```sh
py -3 ../collatz-tools/entryshares.py --max 100000000 --out data/entries
```

Counts each trajectory's entry point (5, 85, 341, ...) for n < 10^k, then predicts the shares: a
large c is passed with probability about F(c)/c, where F is the 3-adic density with
F(y) = sum_i 3 2^(-i) F((2^i y - 1)/3) (computed mod 3^r), summed over each entry's first ancestors
above S. Notes section 2.12. About 1 min at 10^8 (10 s at the default 10^7).

### cmax.py

```sh
py -3 ../collatz-tools/cmax.py --max 10000000 --out data/cmax
```

Scans 3 <= n < B and uses the scale lemma: a trajectory from n >= B first drops below B at some v in
[B/2, B), with every earlier odd value >= B, so P(n) <= P(v) (1 + 1/(3B))^(k(n) - k(v)). It reports the
exact maximum M_k of P over all n with k odd steps wherever the bound pins it, the sharp bound
c <= (1 - 1/M_k) 2^(m+2), and the number of odd steps up to which O1 (P < 2) and O1' (P <= P(993))
hold for every n. The maxima are confirmed exactly in integers. By default it also applies the
excursion lemma (notes 2.14): the trajectory above B is the walk of `cyclebound.py`, whose potential
certificate (rebuilt with margin 1/(3B)) gives sum 1/x <= (0.7230 k1 + 0.8110)/B over those odd values,
which stretches every reach by 1.38. `--walk-c 0` turns it off. Every entry bound is proved with
mpmath interval arithmetic, and each reach is exact (the next k fails). 10^7 takes about 25 s; 10^8 about 2 min and 400 MB. The scale lemma itself,
and the step from the scan's maxima to O1, are proved in `lean/Collatz/Scale.lean`; the excursion
lemma, for B >= 10^6, in `lean/Collatz/Walk.lean` (with the certificate checked by Lean's kernel).

### cmaxscan.c

```sh
gcc -O3 -march=native -pthread -o cmaxscan ../collatz-tools/cmaxscan.c -lm
./cmaxscan 10000000000 12 > data/cmax/cmaxscan_10000000000.txt
py -3 ../collatz-tools/cmax.py --scan-file data/cmax/cmaxscan_10000000000.txt --out data/cmax
```

The scan part of `cmax.py` in C, for large B. Only odd n are scanned (doubling keeps k and P). A table
of k and m (uint16) covers odd n < min(B, 10^9), 2 GB; larger n follow their trajectory until it
drops below the table, in 64-bit arithmetic with a 128-bit fallback when 3x + 1 would overflow. It
prints only candidates: for each k, every n whose floating-point ln P is within 10^-9 of the best
(for M_k(B)) and every v in [B/2, B), 3 not dividing v (for M'_j), plus the smallest odd n of each
(k, m) for k <= 12. `cmax.py --scan-file` then decides every maximum exactly and every bound with
interval arithmetic, as for its own scan. Checked: identical `cmax.py` output at 10^7 and 10^8, the
same candidates at 10^8 with a 10^6 table, and k, m against Python for n whose trajectories pass
2^64 (`./cmaxscan km n ...`). Times with 12 threads: 10^9 20 s, 10^10 92 s, 10^11 17 min.

### hercher29.c

```sh
gcc -O2 -pthread -o hercher29 ../collatz-tools/hercher29.c -lm
./hercher29 test 20 0                                   # self-test against exact trajectories
./hercher29 sample 300 12                               # speed and an estimate of the total
./hercher29 run run_3781.log 12 DEADLINE_EPOCH 3781 30  # the search; stops at the deadline, resumes from the log
```

A second, separately written check of the conclusion of Hercher's Corollary 29, at Barina's verification limit
X0 = 2^71 (Hercher needs only 1536 * 2^60). Claim: every nontrivial cycle with all members >= 2^71 has
sum T(n_i) <= K/(3781 * 2^60), so K > 1.375 * 10^11 and the cycle has at least 355,504,839,929 members (shortcut
map). The bound is Hercher's, not new. The program fixes the parity bits of a run's first member one at a time and
closes a case when that member is >= U = 3781 * 2^60 (A), when its completed runs satisfy the bound (B), or, once
only one integer below U is left in the residue class mod 2^j, by following it exactly (I, or X if it falls below
X0). Residues and followed values are 128-bit integers; the bounds are double precision with a relative slack of
10^-12. It is a computation, not a formal proof. The proof outline is in the comment at the top; notes section
2.21. Exit code 1 on any error. The full search takes about 22 h on 12 threads.

## Expected output

`patterns.py 1 1000000`: P1-P8 `HOLDS`; longest word n = 837799, 522 steps (k = 195, m = 327).

`kmtable.py --max 10000000 --backward-m 24`: every check `HOLDS`; 2,071 (k, m) pairs, 1,998
complete; largest 1 + c/(3^k n) = 1.253142 at n = 993; 4,733 real words among 9,216,835 admissible
words with m <= 24, 0 congruent-but-not-real, counts agree on all 145 comparable pairs.

`backtree.py --depth 60 --forward-max 10000000`: 61/61 levels agree with the forward scan, 323/323
complete (k, m) pairs agree with route A; growth over the last 10 levels 1.263777 (model 1.263763);
N_60 = 1,315,036; 6,300,340 n reach 4 in at most 60 steps.


`cmod3.py --max-m 24 --tree-depth 56`: 11,100,774 words, 4,733 congruent, all with integral walks
and n > 0 (C1 `HOLDS`); 2,079,527 prefixes, each floor/ceil of A/3^(k-1) (C4 `HOLDS`); the bound
holds on all 756 pairs with k + m <= 56.


`cycles.py --max-l 40`: 165,580,180 words, 103 hits, 5 cycles ({0}, {1, 4, 2}, {-1, -2}, the 5-cycle
through -5, the 18-cycle through -17). X0 = 2^40 gives m >= 17,087,915 (Eliahou 1993). X0 = 2^71 gives
k >= 72,057,431,991 and length >= 186,265,759,595. The next bound (length 355,504,839,929) starts at
X0 = 3780.385 * 2^60.

`gammarule.py --n 12`: all checks `PASS`; g_1 .. g_9 = -2/3, 5/2, 47/36, -1975/72, -274331/432, 4905371/864,
719809583/5184, -64849635711/128, -110318824679411/62208.

`hercher29 run ... 3781 30`: 418,315 units, 15,549,122,945,714 nodes; closed A 1,275,728,373,017,
B 5,742,592,382,488, I 355,484,289,110, X 400,756,428,242; errors 0; max depth 71, max block 51 runs, max exact
steps 165; every case closed (2026-12-25). With 2731 instead of 3781 (c = 3/4, Theorem 27): 718 nodes, blocks of
at most 4 runs, every case closed, under 1 s. `test 16 0`, `test 20 0`, `test 71 2000000`: 0 violations, 0 Terras
mismatches.


`products.py --max 10000000 --depth 60 --beam 50000 --beam-depth 1000`: peeling recovers all
2,796,191 words; max P = 1.253142 (n = 993 * 2^j) for n <= 10^7, 1.248859 over every n with at most
60 steps, and the beam's best leaf is again 993. 93.79% of n <= 10^7 enter 4 through 5.

`c5.py --k 2 .. 8 --m .. 800 --backtree ...`: k = 5, m = 50 gives N = 12,279 (matches the tree); S = 5/6
for k = 2 and -2/3 for k >= 3; exact / prediction at m = 800 between 0.994 and 0.996 for k = 6, 7, 8;
signs on k + m <= 56: 636 negative, 41 positive (27 with k = 2, the rest with m <= 14), 79 zero.

`c5proof.py --k 3 .. 8 --m .. 800`: all checks PASS; G1 = 0 0 -1 -1 5/2 -2 3/2 3/2 1/2 -4 -1/2 -1/2 3
-3/2 2 -5/2 1 1 (a = 1..18), mean of its running sums -2/3; (E - top) P / m^(k-3) at m = 800: 0, 0.78,
0.378, 0.126, 0.0315, 0.0063 for k = 3..8; (P E - E2)/m^(k-4) with E2 = -(2/3) C(m-1, k-2) +
(11/6) C(m, k-3) at m = 800: 20.3 (k = 4, bounded periodic), 2.24, 0.954, 0.309, 0.075 for k = 4..8.

`allorders.py --k 3 4 5 6 7`: all checks PASS; constants -2/3, 5/2, 47/36, -1975/72, -274331/432; the error is
negative for every m >= 17, 19, 25, 33, 47 (k = 3 .. 7), and the only m > k where it is not are 9-11, 8-10,
9-12, 11-14 and none.

`cyclebound.py`: X0 >= 3780.385, 2835.2888, 2733.2184, 2726.9714 * 2^60 for c = 1, 3/4, 0.7230,
1/(2 ln 2); certificate for c = 0.7230 at D = 1e-5 converged after 142 sweeps, exact check VALID, range(h) <=
0.810931780072; rotation average 0.721348.

`b2fixedk.py --depth 52`: 650 pairs, 0 violations, max ratio 0.988 at (k, m, j, rho) = (2, 3, 3, 3);
level-52 deviations 0.0008 / 0.0076 / 0.0119 mod 3 / 9 / 27.

`entryshares.py --max 100000000`: observed 5: 93.7738, 85: 2.3724, 341: 3.7937%; eigenvalue
1.0000000000, exact mod 9 means 0, 8/7, 16/7, 0, 11/7, 4/7, 0, 2/7, 22/7 (power iteration within
9e-16); predicted 93.5770, 2.4942, 3.8618%.

`cmax.py --max 10000000`: M_B = P(993) = 1.2531421444; certificate VALID, R = 0.810933; O1 for every n
with k <= 19,403,089, O1' for every n with k <= 5,036 (`--walk-c 0`: 14,028,449 and 3,656); M_k exact
for every k <= 50 (k = 3: n* = 17, c <= 53 * 2^(m-7)).
`cmax.py --max 100000000`: the same M_B; O1 for k <= 194,030,341, O1' for k <= 49,815; M_k exact for
every k <= 59.
`cmaxscan 10^9` + `cmax.py --scan-file`: O1 for k <= 1,940,302,730, O1' for k <= 497,469; M_k exact for
every k <= 82. `cmaxscan 10^10`: O1 for k <= 19,403,026,509, O1' for k <= 4,973,902; M_k exact for
every k <= 88. `cmaxscan 10^11` (17 min): O1 for k <= 194,030,264,178, O1' for k <= 49,738,108; M_k
exact for every k <= 105.

## Lean

`lean/` is a Lake project (`Collatz`, Lean and Mathlib v4.36.0) with machine-checked proofs, no
`sorry`, using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). This includes
the walk certificate, whose 300,001 potential values and reward bounds are checked by the kernel
itself (`decide +kernel` in `WalkCertOK.lean`, one small check per window of 500 cells, no
`native_decide`).

Checks run on 2026-12-20 (Lean 4.36.0):
- `#print axioms` over all 906 theorems (601 of them the certificate windows): only the three
  standard axioms; no `axiom` declarations.
- `leanchecker` (the kernel replaying each module's declarations from the `.olean` files): every
  module passes.
- The headline statements were printed with every numeral and coercion typed (`1/X0` is rational,
  not truncating division).
- The excursion hypotheses are satisfiable (x = B = 1000001, T = 3), so the lemma is not vacuous.
- Tampered certificates (a raised floor, a lowered value, a zero potential, a lowered or wrong
  reward bound, a dropped value, a raised tail value) each fail at least one of the 601 window
  tests (between 1 and 278 of them); the genuine certificate passes all 601.
- `lake check --paranoid` on a `leanexport` export of all 906 theorems with their dependencies
  (242 MB, 29,788 declarations; run with `--inadvisably-no-sandbox`, since the sandbox needs Linux
  or macOS): all six checkers accept everything, i.e. Lean's default and paranoid kernels and the
  four independent ones (lean4lean, nanoda, con-leche, con-ron), certificate included; axioms
  propext, Quot.sound, Classical.choice (about 70 min). Before the certificate was split into
  windows, the four independent checkers stopped at their resource limits (timeout, stack
  overflow, fuel) on its whole-list computations.
- Rerun on 2026-12-21 to 23 on a new export whose theorem list was compared with the file: five of
  the six accept; con-leche rejected nothing but did not finish. Its memory grows with each of the
  601 window theorems, and it was stopped at about 61 GB.

| File | Theorem | Notes section |
|---|---|---|
| `Collatz/Basic.lean` | `runQ_formula`: a word applied to x is (3^k x + c)/2^m; `formula_wordOf`: 2^m · col^[L] x = 3^k x + c for the real word | 1 |
| `Collatz/Realize.lean` | `A3`: no OO, not ending in O, 3^k ∣ 2^(m+2) - c ⇒ n = (2^(m+2) - c)/3^k is positive, has that word, and first reaches 4 at the end (A3 + C1) | 2.2, 2.4 |
| | `real_word`: conversely, n ∉ {1, 2} first reaching 4 after L steps has a word with no OO, ending in E, with 3^k n + c = 2^(m+2) | 2.2 |
| | `cycle_realize`: the same for cycles, n = c/(2^m - 3^k) (Böhm–Sontacchi) | 2.5 |
| `Collatz/ThreeAdic.lean` | `three_pow_dvd_four_pow_sub_one`: 3^k ∣ 4^t - 1 ⇔ 3^(k-1) ∣ t | 2.4 |
| | `C4_window`: exactly one allowed last position in every 3^(k-1) consecutive ones works | 2.4 |
| | `C4_count`: the count over A consecutive positions is ⌊A/3^(k-1)⌋ or one more; `A4_target` supplies its hypothesis | 2.2, 2.4 |
| `Collatz/C4Sum.lean` | `C4_sum`: summed over the C(m-2, k-1) prefixes, \|3^(k-1) N - W\| ≤ (3^(k-1) - 1) C(m-2, k-1), where W counts admissible e-sequences and N those with 3^k ∣ 2^(m+2) - c; `C4_sum_lt`: \|N - W/3^(k-1)\| < C(m-2, k-1) for m ≥ k + 1 | 2.4 |
| `Collatz/Count.lean` | `cOf_eq_cS`: the two definitions of c agree; `Nc_eq_card_real`: N(k, m) is exactly the number of n ≥ 3 that first reach 4 after k + m steps, k of them odd (bijection via A3 and `real_word`); `C4_real`: the C4 bound for those numbers | 2.2, 2.4 |
| `Collatz/Bounds.lean` | `A1`: 3^k - 2^k ≤ c ≤ 2^(m-1-k)(3^k - 2^k) and m ≥ k + 1; `A2`: 2^(m-1-k)(9·2^k - 3^k) ≤ 3^k n ≤ 2^(m+2) - 3^k + 2^k for real n; `cmax_not_good`: the upper bound on c is never reached by a real word when k ≥ 3 | 2.2 |
| `Collatz/Tree.lean` | `level_succ`: level L+1 = doubles of level L plus odd predecessors (y - 1)/3 of its nodes ≡ 4 (mod 6), for L ≠ 2; `B1`: N_(L+1) = N_L + R2_(L-1) for L ≥ 4 | 2.3 |
| `Collatz/Products.lean` | `Pq_eq_prod`, `P_level`: P(n) = 2^(m+2)/(3^k n) = 1 + c/(3^k n) = ∏ (1 + 1/(3x)) over the odd values; `E1_even`, `E1_odd`, `chain_of_dvd_three`: P is monotone up the tree and branches end at multiples of 3 (E1); `O1_iff`: P(n) < 2 ⇔ m + 2 is the bit length of 3^k n | 2.6 |
| | `cS_inj`, `v2_cS`, `v2_real`: for fixed k, c determines the e-sequence; v2(c) = v2(n) = e_0 (E2) | 2.6 |
| | `entry`, `entry_of_real`: the last odd value is (4^j - 1)/3, j ≥ 2, and ≡ j (mod 3); `dead_entry`: for 3 ∣ j at most log2 N + 1 of the n ≤ N enter through it (E3) | 2.6 |
| `Collatz/Cycles.lean` | `D2`: if every n ≤ X0 reaches 1, a nontrivial positive cycle has 3^k < 2^m < (3 + 1/X0)^k (Eliahou's inequality; turned into numbers in `CycleLength.lean`) | 2.5 |
| `Collatz/CycleLength.lean` | `farey`: a/b < m/k < c/d with bc - ad = 1 gives k >= b + d, m >= a + c; `cycle_bound_of_pair`: D2 plus a Farey pair around [log2 3, log2(3 + 1/X0)] bounds every nontrivial cycle; `cycle_bound_2_40` (m >= 17,087,915, Eliahou 1993) and `cycle_bound_2_68` (for any X0 >= 2^68, e.g. Bařina's 2^71: k >= 72,057,431,991 odd steps, length >= 186,265,759,595), with log(3/2) and log(4/3) to 27 decimals; certificate-free, accepted by all six checkers of `lake check --paranoid` | 2.5 |
| `Collatz/Scale.lean` | `scale`: for n ≥ B > 4 the first value v < B has B ≤ 2v, v is on level L - T and P(n) ≤ (1 + 1/(3B))^k₁ P(v), with 3 ∤ v if k₁ ≥ 1; `O1_of_scan`: if P ≤ M below B and P ≤ M' on [B/2, B) off multiples of 3, then M < 2 and M'(1 + 1/(3B))^K < 2 give O1 for every n with at most K odd steps (the scan itself is `cmax.py`); `P_le_scan_class`, `Mk_exact`, `P_le_of_scan_class`: the per-class form with bounds M_k, M'_j indexed by the number of odd steps, giving the exact M_k and O1′ for bounded k | 2.9 |
| `Collatz/C6.lean` | `C6`: a value with an odd step before it is not a multiple of 3, so the backward-walk values u_1, ..., u_(k-1) are units mod 3; `C6_entry`: for k ≥ 2 the entry (4^j - 1)/3 has 3 ∤ j; `C6_level2`: for k ≥ 3 the odd value y before it, 3y + 1 = 2^h x, has 3 ∤ y, so 2^h x ≢ 1 (mod 9); `prev_odd`: the step from one odd value to the previous one | 2.8 |
| `Collatz/Terras.lean` | `terras`, `tvec_surj`: for T(x) = x/2 or (3x + 1)/2 the first m parity bits determine x mod 2^m, and every pattern occurs (Terras 1976); `P8`, `P8_exists`: the same for col, with the word up to its m-th E | 2, 3 |
| `Collatz/WalkData.lean` | the walk certificate: `Valid H E lo`, the inequalities a certificate must satisfy; the potential found by floating-point Gauss–Seidel iteration inside Lean (`Hcert`, not trusted), rounded to integers at scale 2^64 | 2.11, 2.14 |
| `Collatz/WalkWin.lean` | the check split into windows: the certificate as 601 chunks of 500 cells (`chunkCell`), one Boolean test `winOK c` per chunk reading that chunk and the chunks an up-step (81 ahead), a down-step (138 ahead) or the reward recursion (1 ahead) reaches, plus lengths, ranges and the tail cell; `valid_of_windows`: if every window passes, the certificate is `Valid` | 2.11 |
| `Collatz/WalkCertOK.lean` | `cert_valid`: the certificate is valid. `#emit_cert` evaluates `Hcert` and the reward bounds at elaboration time and adds them as data (601 chunks of 500); `#check_windows` proves `win_0` ... `win_600` (`winOK` for each chunk) by `decide +kernel` and chains them into `all_win`; `valid_of_windows` gives `cert_valid` (about 13 min and 4 GB, the slowest module) | 2.11 |
| `Collatz/Walk.lean` | `walk_cycle`: for any check-passing certificate, a cycle whose members are all ≥ X0 ≥ 10^6 has ∑ X0/y ≤ 0.723 k over its odd members (cells pinned by 0.40546 < ln(3/2) < 0.405466, 0.69314 < ln 2 < 0.69315, e^D ≥ 1 + D + D²/2); `walk_excursion`: a path that stays ≥ B ≥ 10^6 until it drops below B has ∑ B/y ≤ 0.723 k₁ + 0.81094; with the certificate: `thm27` (Hercher's Theorem 27 with 0.723 in place of 3/4), `thm27_cycle` (2^m ≤ 3^k exp(0.723 k/(3 X0))), `thm27_of_verified` (under D2's hypothesis), `excursion`, `excursion_Pq` (P over the excursion ≤ exp((0.723 k₁ + 0.81094)/(3B))) | 2.11, 2.14 |
| `Collatz/AllOrders.lean` | `all_orders_real`: there are rationals γ_j, the same for every k, with γ_1 = -2/3, such that for every k ≥ 3 some p with period 2 · 3^(k-1) gives 3^(k-1) #{n ≥ 3 first reaching 4 with k odd and m even steps} - W(k, m) = ∑_(j=1)^(k-2) γ_j C(m, k-1-j) + p(m) for every m (Theorem 3.8 of the note). Proof without characters: the counts satisfy A(m+1, x) = A(m, 2x) + [3 ∣ 2x-1] A(m, (2x-1)/3); the part new mod 3^(l+1) sums to 0 over lifts, so sums along x, 2x, 4x, ... vanish (`cycle_sum`) and the remainder is periodic (`Qc_periodic`). γ_0 = 0 and γ_1 = -2/3 by `decide +kernel`. Export of the headline theorems (14,820 declarations) accepted by all six checkers of `lake check --paranoid` (2026-12-25) | 2.20, 2.23 |
| `Collatz/SecondOrder.lean` | Consequences of `AllOrders`: `all_orders_cut` (cutting the formula after J terms leaves O(m^(k-2-J))); `second_order`: for k ≥ 3, 3^(k-1) N(k, m) - W(k, m) = -(2/3) C(m-1, k-2) + O_k(m^(k-3)) (Theorem 3.4 of the note); `third_order`: for k ≥ 4 the next term is (11/6) C(m, k-3) (Proposition 3.7); `error_neg`: 3^(k-1) N(k, m) < W(k, m) for all large m; `gam_two`: γ_2 = 5/2, from tables of the coefficient functions mod 9 and 27 checked by `decide +kernel`. Export accepted by all six checkers of `lake check --paranoid` (2026-12-25) | 2.10, 2.20 |
| `Collatz/Pointwise.lean` | A bound on the error that is uniform in k. `Dc_bound`: with D_l = 3^(l+1) A_(l+1) - 3^l A_l (A_l(K, m, x) = #{K-subsets s of [0, m) : 3^l ∣ 2^m x - c(s)}), \|D_(l+1)(K+1, m, x)\| ≤ 6 · 3^l A_l(K, m, x) for l ≤ K; `E_bound_real`: \|3^(k-1) N(k, m) - W(k, m)\| ≤ 2 ∑_(j<k-1) 3^j A_j(k-1, m, 4). Base `base_bound` (\|3A_2 - A_1\| ≤ 2 C(m, K)): the top two elements, window sums of a 6-periodic pattern (`window_Ico`, finite check `win_check` by `decide +kernel`); step: `Ac_succ` and the triangle inequality. Explicit form for m ≥ 24k²: `E_explicit` (\|E(k, m)\| ≤ 4(k-1) C(m, k-1)), `ratio_bound`, `ratio_real` (\|3^(k-1) N/W - 1\| ≤ 9k²/m, W > 0), via `coarse` (3^j A_j(K, m, x) ≤ 2 C(m, K)) and `Wc_lower` (W ≥ C(m-1, k)/2). Export accepted by all six checkers of `lake check --paranoid` (2026-12-25) | 2.28 |
| `Collatz/B2k.lean` | `B2_real`: for fixed k, \|#{n ≥ 3 first reaching 4 after k odd and m even steps, n ≡ ρ (mod 3^j)} - W(k, m)/3^(k+j-1)\| < C(m-2, k-1) (C4's proof at modulus 3^(k+j), via `dvd_shift_iff`); B2 for fixed k | 2.13 |

Build (the Mathlib packages under `lean/.lake/packages` are hard links to another local checkout and
are not in the repository; on a fresh clone `lake exe cache get` fetches them):

```sh
cd lean
lake build
```

`WalkCertOK.lean` is the slow module: about 13 minutes and 4 GB of memory (the floating-point
iteration in Lean's interpreter, then the 601 window checks in the kernel); everything else builds
in a few minutes.
