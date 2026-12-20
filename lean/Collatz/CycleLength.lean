import Collatz.Cycles

/-!
# Explicit cycle-length bounds from D2

Section 2.5 of `research_notes.md`. D2 (`Cycles.lean`) says that if every `n ≤ X0` reaches 1, a
nontrivial positive cycle with `k` odd and `m` even steps has `3^k < 2^m < (3 + 1/X0)^k`, i.e.
`log₂ 3 < m/k < log₂(3 + 1/X0)`. The continued-fraction step that turns this into numbers needs only
the Farey lemma (`farey`): if `a/b < m/k < c/d` with `bc - ad = 1`, then `k ≥ b + d` and
`m ≥ a + c`. So a Farey pair around the window gives the bound (`cycle_bound_of_pair`); the pair is
found outside Lean (Stern–Brocot descent, as in `cycles.py`) and only checked here, through
`log(3/2)` and `log(4/3)` to 27 decimals (Mathlib's series for `log (1 - x)`, 55 and 44 terms).

* `cycle_bound_2_40`: `X0 = 2^40` gives `m ≥ 17,087,915` (Eliahou 1993) and `k ≥ 10,781,274`;
* `cycle_bound_2_68`: any `X0 ≥ 2^68` (Bařina's verification reaches `2^71`) gives
  `k ≥ 72,057,431,991` odd steps, `m ≥ 114,208,327,604` and length `≥ 186,265,759,595`.

The verification itself (every `n ≤ X0` reaches 1) is a hypothesis, not formalized.
-/

namespace Collatz.CycleLength

open Real

/-! ## The Farey lemma -/

/-- If `a/b < m/k < c/d` and `bc - ad = 1`, then `k ≥ b + d` and `m ≥ a + c`. -/
theorem farey {a b c d k m : ℕ} (hdet : b * c = a * d + 1) (h1 : a * k < m * b)
    (h2 : m * d < c * k) : b + d ≤ k ∧ a + c ≤ m := by
  have hdet' : (b : ℤ) * c = a * d + 1 := by exact_mod_cast hdet
  have hX : (1 : ℤ) ≤ c * k - d * m := by
    have : (m : ℤ) * d < c * k := by exact_mod_cast h2
    linarith
  have hY : (1 : ℤ) ≤ m * b - a * k := by
    have : (a : ℤ) * k < m * b := by exact_mod_cast h1
    linarith
  have ek : (k : ℤ) = b * (c * k - d * m) + d * (m * b - a * k) := by
    linear_combination (-(k : ℤ)) * hdet'
  have em : (m : ℤ) = c * (m * b - a * k) + a * (c * k - d * m) := by
    linear_combination (-(m : ℤ)) * hdet'
  have hb : (0 : ℤ) ≤ b := by positivity
  have hd : (0 : ℤ) ≤ d := by positivity
  have ha : (0 : ℤ) ≤ a := by positivity
  have hc : (0 : ℤ) ≤ c := by positivity
  constructor
  · have : (b : ℤ) + d ≤ k := by nlinarith
    exact_mod_cast this
  · have : (a : ℤ) + c ≤ m := by nlinarith
    exact_mod_cast this

/-! ## From D2 to a Farey pair -/

/-- **The bound from a Farey pair.** If `a/b < log₂ 3` and `log₂(3 + 1/X0) < c/d` with
`bc - ad = 1`, and every `n ≤ X0` reaches 1, every nontrivial positive cycle has `k ≥ b + d` odd
and `m ≥ a + c` even steps. -/
theorem cycle_bound_of_pair {a b c d : ℕ} (hdet : b * c = a * d + 1) (X0 : ℕ) (hX : 1 ≤ X0)
    (hlo : (a : ℝ) * log 2 < b * log 3) (hhi : (d : ℝ) * log (3 + 1 / X0) < c * log 2)
    (hver : ∀ n : ℤ, 1 ≤ n → n ≤ X0 → ∃ j, col^[j] n = 1)
    {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x)
    (hnt : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    b + d ≤ kOf (wordOf x L) ∧ a + c ≤ mOf (wordOf x L) := by
  obtain ⟨hk, h3, h2⟩ := D2 X0 hX hver hx hL hcyc hnt
  set k := kOf (wordOf x L)
  set m := mOf (wordOf x L)
  have hX' : (0 : ℝ) < X0 := by exact_mod_cast hX
  have hpos : (0 : ℝ) < 3 + 1 / X0 := by positivity
  have h3' : (3 : ℝ) ^ k < 2 ^ m := by exact_mod_cast h3
  have h2' : (2 : ℝ) ^ m < (3 + 1 / X0) ^ k := by
    have : ((2 : ℚ) ^ m : ℝ) < (((3 : ℚ) + 1 / X0) ^ k : ℚ) := by exact_mod_cast h2
    push_cast at this
    exact this
  -- logarithms: k log 3 < m log 2 < k log (3 + 1/X0)
  have l1 : (k : ℝ) * log 3 < m * log 2 := by
    have := Real.log_lt_log (by positivity) h3'
    rwa [Real.log_pow, Real.log_pow] at this
  have l2 : (m : ℝ) * log 2 < k * log (3 + 1 / X0) := by
    have := Real.log_lt_log (by positivity) h2'
    rwa [Real.log_pow, Real.log_pow] at this
  have hlog2 : (0 : ℝ) < log 2 := Real.log_pos (by norm_num)
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · simp [h0] at hdet
    · exact h0
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hd' : (0 : ℝ) ≤ d := by positivity
  -- a k < m b
  have e1 : (a : ℝ) * k * log 2 < m * b * log 2 := by
    have := mul_lt_mul_of_pos_right hlo hk'
    have := mul_lt_mul_of_pos_left l1 hb'
    nlinarith
  have e1' : a * k < m * b := by
    have : (a : ℝ) * k < m * b := lt_of_mul_lt_mul_right e1 hlog2.le
    exact_mod_cast this
  -- m d < c k
  have e2 : (m : ℝ) * d * log 2 < c * k * log 2 := by
    have := mul_lt_mul_of_pos_right hhi hk'
    have := mul_le_mul_of_nonneg_left l2.le hd'
    nlinarith
  have e2' : m * d < c * k := by
    have : (m : ℝ) * d < c * k := lt_of_mul_lt_mul_right e2 hlog2.le
    exact_mod_cast this
  exact farey hdet e1' e2'

/-! ## Logarithms to 27 decimals -/

theorem log_three_halves_tight :
    (4054651081081643819780131125 : ℝ) / 10 ^ 28 < log (3 / 2) ∧
      log (3 / 2) < 4054651081081643819780131183 / 10 ^ 28 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num [abs_of_pos]) 55
  have hl : log (1 - 1 / 3 : ℝ) = -log (3 / 2) := by
    rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem log_four_thirds_tight :
    (2876820724517809274392190048 : ℝ) / 10 ^ 28 < log (4 / 3) ∧
      log (4 / 3) < 2876820724517809274392190071 / 10 ^ 28 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 4) (by norm_num [abs_of_pos]) 44
  have hl : log (1 - 1 / 4 : ℝ) = -log (4 / 3) := by
    rw [show (1 : ℝ) - 1 / 4 = (4 / 3)⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

/-- `log 2 = log(4/3) + log(3/2)` and `log 3 = log(4/3) + 2 log(3/2)`. -/
theorem log_two_three_eq :
    log 2 = log (4 / 3) + log (3 / 2) ∧ log 3 = log (4 / 3) + 2 * log (3 / 2) := by
  constructor
  · rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  · rw [two_mul, ← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num

/-- `log (3 + 1/X0) ≤ log 3 + 1/(3 X0)`. -/
theorem log_three_add_le {X0 : ℝ} (hX : 0 < X0) : log (3 + 1 / X0) ≤ log 3 + 1 / (3 * X0) := by
  have e : 3 + 1 / X0 = 3 * (1 + 1 / (3 * X0)) := by field_simp
  rw [e, Real.log_mul (by norm_num) (by positivity)]
  have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * X0) by positivity)
  linarith

/-! ## The bounds -/

/-- **Eliahou's bound.** If every `n ≤ 2^40` reaches 1, a nontrivial positive cycle has
`m ≥ 17,087,915` even and `k ≥ 10,781,274` odd steps. -/
theorem cycle_bound_2_40 (hver : ∀ n : ℤ, 1 ≤ n → n ≤ 2 ^ 40 → ∃ j, col^[j] n = 1)
    {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x)
    (hnt : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    10781274 ≤ kOf (wordOf x L) ∧ 17087915 ≤ mOf (wordOf x L) := by
  obtain ⟨u1, u2⟩ := log_three_halves_tight
  obtain ⟨v1, v2⟩ := log_four_thirds_tight
  obtain ⟨e2, e3⟩ := log_two_three_eq
  have hX : (0 : ℝ) < ((2 ^ 40 : ℕ) : ℝ) := by positivity
  have hl := log_three_add_le hX
  have h := cycle_bound_of_pair (a := 16785921) (b := 10590737) (c := 301994) (d := 190537)
    (by norm_num) (2 ^ 40) (by norm_num) (by push_cast; rw [e2, e3]; nlinarith)
    (by
      have : (190537 : ℝ) * log (3 + 1 / ((2 ^ 40 : ℕ) : ℝ)) ≤
          190537 * (log 3 + 1 / (3 * ((2 ^ 40 : ℕ) : ℝ))) := by gcongr
      push_cast at this ⊢
      rw [e2]; rw [e3] at this
      nlinarith)
    (by exact_mod_cast hver) hx hL hcyc hnt
  constructor <;> omega

/-- **The bound at `2^68` and beyond.** If every `n ≤ X0` reaches 1 for some `X0 ≥ 2^68` (Bařina's
computation reaches `2^71`), a nontrivial positive cycle has `k ≥ 72,057,431,991` odd steps,
`m ≥ 114,208,327,604` even steps and length `L ≥ 186,265,759,595`. -/
theorem cycle_bound_2_68 (X0 : ℕ) (hX : 2 ^ 68 ≤ X0)
    (hver : ∀ n : ℤ, 1 ≤ n → n ≤ X0 → ∃ j, col^[j] n = 1)
    {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x)
    (hnt : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    72057431991 ≤ kOf (wordOf x L) ∧ 114208327604 ≤ mOf (wordOf x L) ∧ 186265759595 ≤ L := by
  obtain ⟨u1, u2⟩ := log_three_halves_tight
  obtain ⟨v1, v2⟩ := log_four_thirds_tight
  obtain ⟨e2, e3⟩ := log_two_three_eq
  have hX' : 295147905179352825856 ≤ X0 := by norm_num at hX; exact hX
  have hX68 : (295147905179352825856 : ℝ) ≤ X0 := by exact_mod_cast hX'
  have hX0 : (0 : ℝ) < X0 := lt_of_lt_of_le (by norm_num) hX68
  have hl := log_three_add_le hX0
  have hinv : 1 / (3 * (X0 : ℝ)) ≤ 1 / (3 * 295147905179352825856) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hX1 : 1 ≤ X0 := le_trans (Nat.one_le_two_pow) hX
  have h := cycle_bound_of_pair (a := 103768467013) (b := 65470613321) (c := 10439860591)
    (d := 6586818670) (by norm_num) X0 hX1
    (by push_cast; rw [e2, e3]; nlinarith)
    (by
      have : (6586818670 : ℝ) * log (3 + 1 / (X0 : ℝ)) ≤
          6586818670 * (log 3 + 1 / (3 * 295147905179352825856)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
      push_cast
      rw [e2]; rw [e3] at this
      nlinarith)
    hver hx hL hcyc hnt
  have hlen := kOf_add_mOf (wordOf x L)
  rw [length_wordOf] at hlen
  refine ⟨h.1, h.2, ?_⟩
  omega

end Collatz.CycleLength
