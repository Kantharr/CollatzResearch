import Mathlib

/-!
# Parity words and the formula (3^k x + c) / 2^m

Section 1 of `research_notes.md`. A *word* is a list of steps `O` (x ↦ 3x + 1) and `E` (x ↦ x / 2).
For a word `w` with `k` odd steps and `m` even steps, applying the steps to `x` as affine maps gives
`(3^k x + c w) / 2^m`, where `c` is defined by `c [] = 0`, `c (O :: w) = 3^(k w) + c w`,
`c (E :: w) = 2 c w` (this is the sum `∑ 3^(k-1-i) 2^(e_i)` over the positions `e_i` of the `O`'s).

* `runQ_formula`: the affine composition, over `ℚ`.
* `Follows w x`: the Collatz trajectory of `x` has parity word `w`.
* `Follows.two_pow_mul_runZ`: then `2^m · (value after w) = 3^k x + c`.
* `wordOf x L`: the actual parity word of the first `L` steps of `x`; `formula_wordOf`.
-/

namespace Collatz

/-- One step of the Collatz map, on `ℤ`. -/
def col (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else 3 * x + 1

/-- A step of a parity word: `O` is the odd step x ↦ 3x + 1, `E` the even step x ↦ x / 2. -/
inductive Step
  | O
  | E
  deriving DecidableEq, Repr

open Step

/-- Parity words, read from the starting value onwards. -/
abbrev Word := List Step

/-- Number of odd steps `k`. -/
def kOf : Word → ℕ
  | [] => 0
  | O :: w => kOf w + 1
  | E :: w => kOf w

/-- Number of even steps `m`. -/
def mOf : Word → ℕ
  | [] => 0
  | O :: w => mOf w
  | E :: w => mOf w + 1

/-- The constant `c` of the formula `(3^k x + c) / 2^m`. -/
def cOf : Word → ℤ
  | [] => 0
  | O :: w => 3 ^ kOf w + cOf w
  | E :: w => 2 * cOf w

/-- One step as an affine map of `ℚ`. -/
def stepQ : Step → ℚ → ℚ
  | O, x => 3 * x + 1
  | E, x => x / 2

/-- A word applied to `x` as a composition of affine maps (no parity condition). -/
def runQ : Word → ℚ → ℚ
  | [], x => x
  | s :: w, x => runQ w (stepQ s x)

/-- **The formula.** Applying `w` to `x` gives `(3^k x + c) / 2^m`. -/
theorem runQ_formula (w : Word) (x : ℚ) :
    runQ w x = (3 ^ kOf w * x + cOf w) / 2 ^ mOf w := by
  induction w generalizing x with
  | nil => simp [runQ, kOf, mOf, cOf]
  | cons s w ih =>
    cases s with
    | O =>
      simp only [runQ, stepQ, ih, kOf, mOf, cOf]
      push_cast
      ring
    | E =>
      simp only [runQ, stepQ, ih, kOf, mOf, cOf]
      push_cast
      field_simp
      ring

/-- One step on `ℤ` (the parity is not checked). -/
def stepZ : Step → ℤ → ℤ
  | O, x => 3 * x + 1
  | E, x => x / 2

/-- A word applied to an integer step by step. -/
def runZ : Word → ℤ → ℤ
  | [], x => x
  | s :: w, x => runZ w (stepZ s x)

/-- `Follows w x`: at every step the parity of the current value matches the letter of `w`, i.e. `w`
is the parity word of the first `w.length` steps of the Collatz trajectory of `x`. -/
def Follows : Word → ℤ → Prop
  | [], _ => True
  | O :: w, x => x % 2 = 1 ∧ Follows w (3 * x + 1)
  | E :: w, x => x % 2 = 0 ∧ Follows w (x / 2)

theorem col_of_odd {x : ℤ} (h : x % 2 = 1) : col x = 3 * x + 1 := by
  simp [col, h]

theorem col_of_even {x : ℤ} (h : x % 2 = 0) : col x = x / 2 := by
  simp [col, h]

/-- Along a followed word, `runZ` is the Collatz iterate. -/
theorem Follows.runZ_eq_iterate {w : Word} {x : ℤ} (h : Follows w x) :
    runZ w x = col^[w.length] x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | O =>
      obtain ⟨hx, hw⟩ := h
      rw [List.length_cons, Function.iterate_succ_apply, col_of_odd hx]
      exact ih hw
    | E =>
      obtain ⟨hx, hw⟩ := h
      rw [List.length_cons, Function.iterate_succ_apply, col_of_even hx]
      exact ih hw

/-- Along a followed word, the integer run agrees with the rational one. -/
theorem Follows.cast_runZ {w : Word} {x : ℤ} (h : Follows w x) :
    (runZ w x : ℚ) = runQ w x := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | O =>
      obtain ⟨_, hw⟩ := h
      simp only [runZ, stepZ, runQ, stepQ]
      rw [ih hw]
      push_cast
      rfl
    | E =>
      obtain ⟨hx, hw⟩ := h
      simp only [runZ, stepZ, runQ, stepQ]
      rw [ih hw]
      obtain ⟨y, rfl⟩ : (2 : ℤ) ∣ x := Int.dvd_of_emod_eq_zero hx
      rw [Int.mul_ediv_cancel_left _ (by norm_num)]
      congr 1
      push_cast
      ring

/-- **The formula along a trajectory.** If `x` follows `w`, the value reached satisfies
`2^m · value = 3^k x + c`. -/
theorem Follows.two_pow_mul_runZ {w : Word} {x : ℤ} (h : Follows w x) :
    2 ^ mOf w * runZ w x = 3 ^ kOf w * x + cOf w := by
  have h1 := h.cast_runZ
  rw [runQ_formula] at h1
  have h2 : ((2 ^ mOf w * runZ w x : ℤ) : ℚ) = ((3 ^ kOf w * x + cOf w : ℤ) : ℚ) := by
    push_cast
    rw [h1]
    field_simp
  exact_mod_cast h2

/-- The parity of a value, as a step. -/
def parity (x : ℤ) : Step := if x % 2 = 0 then E else O

/-- The parity word of the first `L` steps of the trajectory of `x`. -/
def wordOf (x : ℤ) : ℕ → Word
  | 0 => []
  | L + 1 => parity x :: wordOf (col x) L

@[simp] theorem length_wordOf (x : ℤ) (L : ℕ) : (wordOf x L).length = L := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih => simp [wordOf, ih]

theorem follows_wordOf (x : ℤ) (L : ℕ) : Follows (wordOf x L) x := by
  induction L generalizing x with
  | zero => trivial
  | succ L ih =>
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have hp : parity x = E := by simp [parity, hx]
      simp only [wordOf, hp, Follows]
      refine ⟨hx, ?_⟩
      rw [← col_of_even hx]
      exact ih _
    · have hp : parity x = O := by simp [parity, hx]
      simp only [wordOf, hp, Follows]
      refine ⟨hx, ?_⟩
      rw [← col_of_odd hx]
      exact ih _

/-- A followed word is the actual parity word. -/
theorem Follows.wordOf_eq {w : Word} {x : ℤ} (h : Follows w x) : wordOf x w.length = w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    cases s with
    | O =>
      obtain ⟨hx, hw⟩ := h
      simp only [List.length_cons, wordOf, parity, hx, col_of_odd hx]
      simp [ih hw]
    | E =>
      obtain ⟨hx, hw⟩ := h
      simp only [List.length_cons, wordOf, parity, hx, col_of_even hx]
      simp [ih hw]

/-- **The formula for the actual word** of the first `L` steps of `x`. -/
theorem formula_wordOf (x : ℤ) (L : ℕ) :
    2 ^ mOf (wordOf x L) * col^[L] x = 3 ^ kOf (wordOf x L) * x + cOf (wordOf x L) := by
  have hf := follows_wordOf x L
  have := hf.two_pow_mul_runZ
  rwa [hf.runZ_eq_iterate, length_wordOf] at this

end Collatz
