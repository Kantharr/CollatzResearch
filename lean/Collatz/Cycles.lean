import Collatz.Products

/-!
# The cycle bound: theorem D2 (Eliahou's inequality)

Section 2.5 of `research_notes.md`. For a cycle through `x > 0` of length `L` with `k` odd and `m`
even steps, `2^m / 3^k = Pq x L` is the product of `1 + 1/(3y)` over the odd members `y` (the product
formula of `Products.lean`; this is D1's identity). Each factor lies in `(1, 1 + 1/(3 X0))` when every
odd member exceeds `X0`, so

    3^k < 2^m < (3 + 1/X0)^k,    i.e.    log2 3 < m/k < log2 (3 + 1/X0).

* `Pq_bounds`: the factor bounds along any trajectory.
* `kOf_pos_of_cycle`: a positive cycle has an odd step.
* `cycle_reach_one`: a cycle that reaches 1 is the trivial cycle `{1, 2, 4}`.
* `D2`: if every `n ≤ X0` reaches 1, every nontrivial positive cycle satisfies the inequality above.

Not formalized: the continued-fraction search for the fraction `m/k` of least denominator in that
interval, which turns the inequality into the numerical bounds of section 2.5.
-/

namespace Collatz

open Step Finset

theorem fac_le {y : ℤ} (hy : 0 < y) : 1 ≤ fac y := by
  rcases Int.emod_two_eq_zero_or_one y with h | h
  · rw [fac_of_even h]
  · exact (one_lt_fac hy h).le

theorem fac_lt {X0 : ℚ} (hX : 0 < X0) {y : ℤ} (hy : X0 < y) (h : y % 2 = 1) :
    fac y < 1 + 1 / (3 * X0) := by
  simp only [fac, h, ↓reduceIte]
  have : 1 / (3 * (y : ℚ)) < 1 / (3 * X0) := by
    apply one_div_lt_one_div_of_lt (by positivity)
    linarith
  linarith

/-- **The factor bounds.** If every odd value among the first `L` values of `x > 0` exceeds `X0 > 0`,
then `1 ≤ Pq x L ≤ (1 + 1/(3 X0))^k`, both strict when `k ≥ 1`. -/
theorem Pq_bounds {X0 : ℚ} (hX : 0 < X0) (L : ℕ) :
    ∀ x : ℤ, 0 < x → (∀ i < L, col^[i] x % 2 = 1 → X0 < col^[i] x) →
      1 ≤ Pq x L ∧ Pq x L ≤ (1 + 1 / (3 * X0)) ^ kOf (wordOf x L) ∧
        (1 ≤ kOf (wordOf x L) → 1 < Pq x L ∧ Pq x L < (1 + 1 / (3 * X0)) ^ kOf (wordOf x L)) := by
  induction L with
  | zero =>
    intro x hx _
    simp [Pq_zero hx.ne', wordOf, kOf]
  | succ L ih =>
    intro x hx hbig
    set B := 1 + 1 / (3 * X0) with hB
    have hB1 : 1 < B := by have : 0 < 1 / (3 * X0) := by positivity
                           linarith
    obtain ⟨h1, h2, h3⟩ := ih (col x) (col_pos hx) (fun i hi ho => by
      have := hbig (i + 1) (by omega)
      rw [Function.iterate_succ_apply] at this
      exact this ho)
    rw [Pq_succ hx]
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · have hp : parity x = E := by simp [parity, h]
      simp only [wordOf, hp, kOf, fac_of_even h, one_mul]
      exact ⟨h1, h2, h3⟩
    · have hp : parity x = O := by simp [parity, h]
      simp only [wordOf, hp, kOf]
      have hf1 := one_lt_fac hx h
      have hf2 : fac x < B := fac_lt hX (by simpa using hbig 0 (by omega) (by simpa using h)) h
      set P := Pq (col x) L
      set k := kOf (wordOf (col x) L)
      have hBk : 1 ≤ B ^ k := one_le_pow₀ hB1.le
      have hlt : fac x * P < B ^ (k + 1) := by
        rw [pow_succ, mul_comm (B ^ k)]
        exact mul_lt_mul hf2 h2 (by linarith) (by linarith)
      refine ⟨by nlinarith, hlt.le, fun _ => ⟨by nlinarith, hlt⟩⟩

theorem cOf_eq_zero : ∀ w : Word, kOf w = 0 → cOf w = 0
  | [], _ => rfl
  | O :: w, h => by simp [kOf] at h
  | E :: w, h => by
    simp only [cOf]
    rw [cOf_eq_zero w (by simpa [kOf] using h)]
    norm_num

/-- A positive cycle has at least one odd step. -/
theorem kOf_pos_of_cycle {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x) :
    1 ≤ kOf (wordOf x L) := by
  by_contra hk
  have hk0 : kOf (wordOf x L) = 0 := by omega
  have hf := formula_wordOf x L
  rw [hcyc, hk0, cOf_eq_zero _ hk0, pow_zero, one_mul, add_zero] at hf
  have hm : mOf (wordOf x L) = L := by
    have := kOf_add_mOf (wordOf x L)
    rw [hk0, length_wordOf] at this
    omega
  rw [hm] at hf
  have : (2 : ℤ) ≤ 2 ^ L := le_self_pow₀ (by norm_num) (by omega)
  nlinarith

/-- From 1 the trajectory stays in `{1, 2, 4}`. -/
theorem iterate_one (t : ℕ) : col^[t] 1 = 1 ∨ col^[t] 1 = 2 ∨ col^[t] 1 = 4 := by
  induction t with
  | zero => left; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with h | h | h <;> rw [h] <;> simp [col]

/-- **A cycle that reaches 1 is the trivial cycle.** -/
theorem cycle_reach_one {x : ℤ} {L : ℕ} (hL : 1 ≤ L) (hcyc : col^[L] x = x) {j : ℕ}
    (h1 : col^[j] x = 1) : x = 1 ∨ x = 2 ∨ x = 4 := by
  have hper : ∀ r, col^[L * r] x = x := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => rw [Nat.mul_succ, Function.iterate_add_apply, hcyc, ih]
  have := hper j
  rw [show L * j = (L * j - j) + j by
    have : j ≤ L * j := Nat.le_mul_of_pos_left j hL
    omega, Function.iterate_add_apply, h1] at this
  rw [← this]
  exact iterate_one _

/-- **Theorem D2 (Eliahou's inequality).** If every `n` with `1 ≤ n ≤ X0` reaches 1, then every
positive cycle other than `{1, 2, 4}`, with `k` odd and `m` even steps, satisfies
`3^k < 2^m < (3 + 1/X0)^k` (and `k ≥ 1`). -/
theorem D2 (X0 : ℕ) (hX : 1 ≤ X0) (hver : ∀ n : ℤ, 1 ≤ n → n ≤ X0 → ∃ j, col^[j] n = 1)
    {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x)
    (hnt : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    1 ≤ kOf (wordOf x L) ∧ (3 : ℚ) ^ kOf (wordOf x L) < 2 ^ mOf (wordOf x L) ∧
      (2 : ℚ) ^ mOf (wordOf x L) < (3 + 1 / X0) ^ kOf (wordOf x L) := by
  have hk := kOf_pos_of_cycle hx hL hcyc
  have hX' : (0 : ℚ) < X0 := by exact_mod_cast hX
  -- every member of the cycle exceeds X0, since it does not reach 1
  have hbig : ∀ i < L, col^[i] x % 2 = 1 → (X0 : ℚ) < col^[i] x := by
    intro i _ _
    by_contra hle
    push Not at hle
    have hle' : col^[i] x ≤ X0 := by exact_mod_cast hle
    obtain ⟨j, hj⟩ := hver _ (le_iterate i x hx).2 hle'
    rw [← Function.iterate_add_apply] at hj
    rcases cycle_reach_one hL hcyc hj with h | h | h
    · exact hnt.1 h
    · exact hnt.2.1 h
    · exact hnt.2.2 h
  obtain ⟨-, -, h3⟩ := Pq_bounds hX' L x hx hbig
  obtain ⟨hlo, hhi⟩ := h3 hk
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hP : Pq x L = 2 ^ mOf (wordOf x L) / 3 ^ kOf (wordOf x L) := by
    simp only [Pq, hcyc]
    field_simp
  set k := kOf (wordOf x L)
  set m := mOf (wordOf x L)
  rw [hP] at hlo hhi
  have h3k : (0 : ℚ) < 3 ^ k := by positivity
  refine ⟨hk, ?_, ?_⟩
  · rwa [one_lt_div h3k] at hlo
  · rw [div_lt_iff₀ h3k, ← mul_pow] at hhi
    rwa [show (1 + 1 / (3 * (X0 : ℚ))) * 3 = 3 + 1 / X0 by field_simp] at hhi

/-- With `X0 = 1` (`1` reaches 1), the inequality reads `3^k < 2^m < 4^k`. -/
example {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x)
    (hnt : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    (3 : ℚ) ^ kOf (wordOf x L) < 2 ^ mOf (wordOf x L) ∧
      (2 : ℚ) ^ mOf (wordOf x L) < 4 ^ kOf (wordOf x L) := by
  obtain ⟨-, h1, h2⟩ := D2 1 le_rfl (fun n h1 h2 => ⟨0, by simp; omega⟩) hx hL hcyc hnt
  norm_num at h2
  exact ⟨h1, h2⟩

end Collatz
