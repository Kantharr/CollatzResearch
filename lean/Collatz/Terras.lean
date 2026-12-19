import Collatz.Basic

/-!
# Pattern P8: Terras's theorem

Section 2 (pattern P8) and section 3 of `research_notes.md`; Terras (1976), *A stopping time problem
on the positive integers*, Acta Arith. 30.

**Terras.** For the shortcut map `T x = x/2` (`x` even), `(3x + 1)/2` (`x` odd), the first `m` parity
bits of `x` determine `x` mod `2^m`, and every pattern of `m` bits occurs:
* `terras`: `tvec x m = tvec y m ↔ 2^m ∣ x - y`;
* `tvec_surj`: every `v : List Bool` is `tvec x v.length` for some `x`.
So `x mod 2^m ↦ tvec x m` is a bijection from residues mod `2^m` onto bit patterns of length `m`.

**P8** (the same for the unshortened map `col`). An odd step `O` of `col` is always followed by an
`E` (`3x + 1` is even), and `O E` is one step of `T`. So the parity word of `col` up to and including
its `m`-th `E` is `expand (tvec x m)`, where `expand` writes `true` as `O E` and `false` as `E`
(`expand_tvec`, `mOf_expand`, `expand_ends_E`). Then
* `P8`: two integers have the same `col`-word up to the `m`-th `E` iff they are congruent mod `2^m`;
* `P8_exists`: every word built from blocks `O E` and `E`, with `m` blocks, is that prefix for some `x`
  (hence for exactly one residue class mod `2^m`).
Everything holds for all integers, not only positive ones.
-/

namespace Collatz

open Step

/-- Terras's shortcut map. -/
def T (x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

/-- The first `m` parity bits of `x` under `T` (`true` = odd). -/
def tvec (x : ℤ) : ℕ → List Bool
  | 0 => []
  | m + 1 => decide (x % 2 = 1) :: tvec (T x) m

@[simp] theorem length_tvec (x : ℤ) (m : ℕ) : (tvec x m).length = m := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => simp [tvec, ih]

theorem T_of_even {x : ℤ} (h : x % 2 = 0) : T x = x / 2 := by simp [T, h]

theorem T_of_odd {x : ℤ} (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by simp [T, h]

theorem coprime_two_pow_three (m : ℕ) : IsCoprime ((2 : ℤ) ^ m) 3 :=
  IsCoprime.pow_left (Int.isCoprime_iff_gcd_eq_one.mpr rfl)

/-- One step of Terras's theorem: `x ≡ y (mod 2^(m+1))` iff `x, y` have the same parity and
`T x ≡ T y (mod 2^m)`. -/
theorem terras_step (m : ℕ) (x y : ℤ) :
    (x % 2 = y % 2 ∧ (2 : ℤ) ^ m ∣ T x - T y) ↔ (2 : ℤ) ^ (m + 1) ∣ x - y := by
  constructor
  · rintro ⟨hpar, q, hq⟩
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by omega
      have hsub : x - y = 2 * (T x - T y) := by rw [T_of_even hx, T_of_even hy]; omega
      exact ⟨q, by rw [pow_succ]; linear_combination hsub + 2 * hq⟩
    · have hy : y % 2 = 1 := by omega
      have hsub : 3 * (x - y) = 2 * (T x - T y) := by rw [T_of_odd hx, T_of_odd hy]; omega
      apply (coprime_two_pow_three (m + 1)).dvd_of_dvd_mul_left
      exact ⟨q, by rw [pow_succ]; linear_combination hsub + 2 * hq⟩
  · rintro ⟨q, hq⟩
    rw [pow_succ] at hq
    have hq' : x - y = 2 * (2 ^ m * q) := by rw [hq]; ring
    have hpar : x % 2 = y % 2 := by
      generalize 2 ^ m * q = r at hq'
      omega
    refine ⟨hpar, ?_⟩
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have hy : y % 2 = 0 := by omega
      have hsub : x - y = 2 * (T x - T y) := by rw [T_of_even hx, T_of_even hy]; omega
      have h2 : 2 * (T x - T y) = 2 * (2 ^ m * q) := by linear_combination -hsub + hq
      exact ⟨q, mul_left_cancel₀ two_ne_zero h2⟩
    · have hy : y % 2 = 1 := by omega
      have hsub : 3 * (x - y) = 2 * (T x - T y) := by rw [T_of_odd hx, T_of_odd hy]; omega
      have h2 : 2 * (T x - T y) = 2 * (2 ^ m * (3 * q)) := by linear_combination -hsub + 3 * hq
      exact ⟨3 * q, mul_left_cancel₀ two_ne_zero h2⟩

/-- **Terras's theorem, injectivity.** The first `m` parity bits agree iff `x ≡ y (mod 2^m)`. -/
theorem terras (m : ℕ) : ∀ x y : ℤ, tvec x m = tvec y m ↔ (2 : ℤ) ^ m ∣ x - y := by
  induction m with
  | zero => intro x y; simp [tvec]
  | succ m ih =>
    intro x y
    rw [← terras_step m x y]
    simp only [tvec, List.cons.injEq]
    rw [ih (T x) (T y), and_congr_left_iff]
    intro _
    rcases Int.emod_two_eq_zero_or_one x with hx | hx <;>
      rcases Int.emod_two_eq_zero_or_one y with hy | hy <;> simp [hx, hy]

/-- **Terras's theorem, surjectivity.** Every pattern of parity bits occurs. -/
theorem tvec_surj : ∀ v : List Bool, ∃ x : ℤ, tvec x v.length = v
  | [] => ⟨0, rfl⟩
  | b :: v => by
    obtain ⟨x', hx'⟩ := tvec_surj v
    set m := v.length
    cases b with
    | false =>
      refine ⟨2 * x', ?_⟩
      have he : (2 * x') % 2 = 0 := by omega
      have hT : T (2 * x') = x' := by rw [T_of_even he]; omega
      simp only [List.length_cons, tvec, hT, he]
      simpa using hx'
    | true =>
      -- solve 3x + 1 = 2z with z ≡ x' (mod 2^m), using an inverse of 3 mod 2^(m+1)
      obtain ⟨u, w, huw⟩ := (coprime_two_pow_three (m + 1)).symm
      obtain ⟨x, hx⟩ : ∃ x, x = u * (2 * x' - 1) := ⟨_, rfl⟩
      obtain ⟨z, hz⟩ : ∃ z, z = x' - w * 2 ^ m * (2 * x' - 1) := ⟨_, rfl⟩
      have h3 : 3 * x + 1 = 2 * z := by
        rw [hx, hz]
        rw [pow_succ] at huw
        linear_combination (2 * x' - 1) * huw
      have ho : x % 2 = 1 := by omega
      have hT : T x = z := by rw [T_of_odd ho]; omega
      have hzx : tvec z m = tvec x' m :=
        (terras m z x').mpr ⟨-w * (2 * x' - 1), by rw [hz]; ring⟩
      refine ⟨x, ?_⟩
      simp only [List.length_cons, tvec, hT, ho]
      simpa using hzx.trans hx'

/-- 27 → 41 → 62 → 31 → 47: bits odd, odd, even, odd, odd. -/
example : tvec 27 5 = [true, true, false, true, true] := by decide

/-! ## P8: the unshortened map -/

/-- Write a `T`-pattern as a `col`-word: an odd step `O E`, an even step `E`. -/
def expand : List Bool → Word
  | [] => []
  | true :: v => O :: E :: expand v
  | false :: v => E :: expand v

theorem mOf_expand : ∀ v : List Bool, mOf (expand v) = v.length
  | [] => rfl
  | true :: v => by simp [expand, mOf, mOf_expand v]
  | false :: v => by simp [expand, mOf, mOf_expand v]

theorem kOf_expand : ∀ v : List Bool, kOf (expand v) = v.count true
  | [] => rfl
  | true :: v => by simp [expand, kOf, kOf_expand v]
  | false :: v => by simp [expand, kOf, kOf_expand v]

/-- A nonempty expanded word ends in `E`. -/
theorem expand_ends_E : ∀ v : List Bool, v ≠ [] → ∃ w, expand v = w ++ [E]
  | [], h => absurd rfl h
  | [true], _ => ⟨[O], rfl⟩
  | [false], _ => ⟨[], rfl⟩
  | true :: b :: v, _ => by
    obtain ⟨w, hw⟩ := expand_ends_E (b :: v) (List.cons_ne_nil _ _)
    exact ⟨O :: E :: w, by simp only [expand, hw, List.cons_append]⟩
  | false :: b :: v, _ => by
    obtain ⟨w, hw⟩ := expand_ends_E (b :: v) (List.cons_ne_nil _ _)
    exact ⟨E :: w, by simp only [expand, hw, List.cons_append]⟩

theorem expand_injective : Function.Injective expand := by
  intro v₁
  induction v₁ with
  | nil =>
    intro v₂ h
    cases v₂ with
    | nil => rfl
    | cons b v => cases b <;> simp [expand] at h
  | cons b v ih =>
    intro v₂ h
    cases v₂ with
    | nil => cases b <;> simp [expand] at h
    | cons b' v' =>
      cases b <;> cases b' <;> simp only [expand, List.cons.injEq, reduceCtorEq, false_and,
        true_and] at h ⊢
      · exact ih h
      · exact ih h

/-- `expand (tvec x m)` is the actual `col`-word of `x` up to and including its `m`-th `E`. -/
theorem expand_tvec (m : ℕ) : ∀ x : ℤ, wordOf x (expand (tvec x m)).length = expand (tvec x m) := by
  induction m with
  | zero => intro x; rfl
  | succ m ih =>
    intro x
    rcases Int.emod_two_eq_zero_or_one x with hx | hx
    · have hp : parity x = E := by simp [parity, hx]
      simp only [tvec, hx, show ¬((0 : ℤ) = 1) by norm_num, decide_false, expand,
        List.length_cons, wordOf, hp, col_of_even hx, ← T_of_even hx, ih]
    · have hp : parity x = O := by simp [parity, hx]
      have he : (3 * x + 1) % 2 = 0 := by omega
      have hp' : parity (3 * x + 1) = E := by simp [parity, he]
      simp only [tvec, hx, decide_true, expand, List.length_cons, wordOf, hp, col_of_odd hx, hp',
        col_of_even he, ← T_of_odd hx, ih]

/-- **P8.** Two integers have the same `col`-word up to the `m`-th `E` iff they are congruent
mod `2^m`. -/
theorem P8 (m : ℕ) (x y : ℤ) :
    expand (tvec x m) = expand (tvec y m) ↔ (2 : ℤ) ^ m ∣ x - y := by
  rw [expand_injective.eq_iff, terras]

/-- **P8, every prefix occurs.** Every word made of `m` blocks `O E` and `E` is the `col`-word up to the
`m`-th `E` of some `x` (and, by `P8`, of exactly the integers in one class mod `2^m`). -/
theorem P8_exists (v : List Bool) :
    ∃ x : ℤ, tvec x v.length = v ∧ wordOf x (expand v).length = expand v := by
  obtain ⟨x, hx⟩ := tvec_surj v
  refine ⟨x, hx, ?_⟩
  have := expand_tvec v.length x
  rwa [hx] at this

end Collatz
