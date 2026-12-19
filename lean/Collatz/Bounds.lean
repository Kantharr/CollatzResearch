import Collatz.Count

/-!
# Bounds on `c` and `n`: theorems A1 and A2

Section 2.2 of `research_notes.md`. For an admissible e-sequence with `k` odd and `m` even steps:

* `cS_lower`: `c ≥ 3^k - 2^k`, the value of the word `(OE)^k ...` (`e_i = i`).
* `cS_upper`: if every position is `< M`, then `c ≤ 2^(M-k) (3^k - 2^k)`, the value of the word with
  all positions pushed to the top (`e_i = M - k + i`).
* `A1`: so `3^k - 2^k ≤ c ≤ 2^(m-1-k) (3^k - 2^k)`, and `m ≥ k + 1` when `k ≥ 1`.
* `A2`: for every `n` in `realSet k m` (first reaches 4 with `k` odd and `m` even steps),
  `2^(m-1-k) (9 · 2^k - 3^k) ≤ 3^k n ≤ 2^(m+2) - 3^k + 2^k`.
* `cmax_not_good`: the upper bound on `c` is never reached by a real word when `k ≥ 3`.
-/

namespace Collatz

open Finset

theorem card_le_of_lt {s : Finset ℕ} {M : ℕ} (h : ∀ x ∈ s, x < M) : s.card ≤ M := by
  have : s ⊆ range M := fun x hx => mem_range.mpr (h x hx)
  simpa using card_le_card this

theorem cS_empty : cS ∅ = 0 := by simp [cS]

/-- **A1, lower half.** `c ≥ 3^k - 2^k`. -/
theorem cS_lower (s : Finset ℕ) : (3 : ℤ) ^ s.card - 2 ^ s.card ≤ cS s := by
  induction s using Finset.induction_on_max with
  | empty => simp [cS_empty]
  | insert a s h ih =>
    have ha : a ∉ s := fun hm => lt_irrefl _ (h a hm)
    rw [cS_insert h, card_insert_of_notMem ha]
    have hk : s.card ≤ a := card_le_of_lt h
    have h2 : (2 : ℤ) ^ s.card ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hk
    rw [pow_succ, pow_succ]
    linarith

/-- **A1, upper half.** If every position is `< M`, then `c ≤ 2^(M-k) (3^k - 2^k)`. -/
theorem cS_upper (s : Finset ℕ) :
    ∀ M, (∀ x ∈ s, x < M) → cS s ≤ 2 ^ (M - s.card) * ((3 : ℤ) ^ s.card - 2 ^ s.card) := by
  induction s using Finset.induction_on_max with
  | empty => intro M _; simp [cS_empty]
  | insert a s h ih =>
    intro M hM
    have ha : a ∉ s := fun hm => lt_irrefl _ (h a hm)
    have haM : a < M := hM a (mem_insert_self a s)
    rw [cS_insert h, card_insert_of_notMem ha]
    set k := s.card
    have hk : k ≤ a := card_le_of_lt h
    have ih' := ih a h
    obtain ⟨d, rfl⟩ : ∃ d, a = k + d := ⟨a - k, by omega⟩
    obtain ⟨M', rfl⟩ : ∃ M', M = k + d + 1 + M' := ⟨M - (k + d + 1), by omega⟩
    rw [show k + d - k = d by omega] at ih'
    rw [show k + d + 1 + M' - (k + 1) = d + M' by omega]
    have h32 : (2 : ℤ) ^ (k + 1) ≤ 3 ^ (k + 1) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have hM' : (2 : ℤ) ^ d ≤ 2 ^ (d + M') := pow_le_pow_right₀ (by norm_num) (by omega)
    have key : (2 : ℤ) ^ (k + d) + 3 * cS s ≤ 2 ^ d * (3 ^ (k + 1) - 2 ^ (k + 1)) := by
      rw [pow_add, pow_succ, pow_succ]
      nlinarith [ih']
    calc (2 : ℤ) ^ (k + d) + 3 * cS s ≤ 2 ^ d * (3 ^ (k + 1) - 2 ^ (k + 1)) := key
      _ ≤ 2 ^ (d + M') * (3 ^ (k + 1) - 2 ^ (k + 1)) :=
          mul_le_mul_of_nonneg_right hM' (by linarith)

/-- **Theorem A1.** An admissible e-sequence for `(k, m)` has `3^k - 2^k ≤ c ≤ 2^(m-1-k) (3^k - 2^k)`,
and `m ≥ k + 1` if `k ≥ 1`. -/
theorem A1 {k m : ℕ} {s : Finset ℕ} (hs : s ∈ admS k m) :
    (3 : ℤ) ^ k - 2 ^ k ≤ cS s ∧ cS s ≤ 2 ^ (m - 1 - k) * ((3 : ℤ) ^ k - 2 ^ k) ∧
      (1 ≤ k → k + 1 ≤ m) := by
  simp only [admS, mem_filter, mem_powersetCard] at hs
  obtain ⟨⟨hsub, hcard⟩, -⟩ := hs
  have hlt : ∀ x ∈ s, x < m - 1 := fun x hx => mem_range.mp (hsub hx)
  have hkm := card_le_of_lt hlt
  refine ⟨hcard ▸ cS_lower s, ?_, fun hk => by omega⟩
  have := cS_upper s (m - 1) hlt
  rwa [hcard, show m - 1 - k = m - 1 - k from rfl] at this

/-- `3^k n + c = 2^(m+2)` for `n ∈ realSet k m`, with the e-sequence of its word. -/
theorem real_eq {k m : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : n ∈ realSet k m) :
    esOf (wordOf n (k + m)) ∈ goodS k m ∧ 3 ^ k * n + cS (esOf (wordOf n (k + m))) = 2 ^ (m + 2) := by
  obtain ⟨hg, hdiv⟩ := good_of_real hk hn
  refine ⟨hg, ?_⟩
  obtain ⟨d, hd⟩ := (mem_filter.mp hg).2
  rw [hd, Int.mul_ediv_cancel_left _ (by positivity)] at hdiv
  rw [hdiv] at hd
  linarith

/-- **Theorem A2.** Every `n` that first reaches 4 with `k ≥ 1` odd and `m` even steps satisfies
`2^(m-1-k) (9 · 2^k - 3^k) ≤ 3^k n ≤ 2^(m+2) - 3^k + 2^k`, and `m ≥ k + 1`. -/
theorem A2 {k m : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : n ∈ realSet k m) :
    2 ^ (m - 1 - k) * (9 * 2 ^ k - 3 ^ k) ≤ 3 ^ k * n ∧ 3 ^ k * n ≤ 2 ^ (m + 2) - 3 ^ k + 2 ^ k ∧
      k + 1 ≤ m := by
  obtain ⟨hg, heq⟩ := real_eq hk hn
  obtain ⟨hlo, hhi, hkm⟩ := A1 (mem_filter.mp hg).1
  have hkm := hkm hk
  refine ⟨?_, by linarith, hkm⟩
  have h2 : (2 : ℤ) ^ (m + 2) = 2 ^ (m - 1 - k) * (8 * 2 ^ k) := by
    rw [show m + 2 = (m - 1 - k + k) + 3 by omega, pow_add, pow_add]
    ring
  nlinarith

/-- **The upper bound of A1 is not attained for `k ≥ 3`.** A good e-sequence with
`c = 2^(m-1-k) (3^k - 2^k)` has `k ≤ 2` (the extreme word gives `n = 2^(m-1-k) (9 · 2^k - 3^k) / 3^k`,
and `9 · 2^k - 3^k` has only two factors 3). -/
theorem cmax_not_good {k m : ℕ} {s : Finset ℕ} (hs : s ∈ goodS k m)
    (hc : cS s = 2 ^ (m - 1 - k) * ((3 : ℤ) ^ k - 2 ^ k)) : k ≤ 2 := by
  by_contra hk
  obtain ⟨hadm, n, hn⟩ := mem_filter.mp hs
  have hkm := (A1 hadm).2.2 (by omega)
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
  set a := m - 1 - (j + 3)
  have h2 : (2 : ℤ) ^ (m + 2) = 2 ^ a * (8 * 2 ^ (j + 3)) := by
    rw [show m + 2 = (a + (j + 3)) + 3 by omega, pow_add, pow_add]
    ring
  rw [hc, h2] at hn
  -- divide by 9: 3^(j+1) n = 2^a (2^(j+3) - 3^(j+1)), so 3 ∣ 2^(a+j+3)
  have h9 : (3 : ℤ) ^ (j + 1) * n = 2 ^ a * (2 ^ (j + 3) - 3 ^ (j + 1)) := by
    have : (9 : ℤ) * (3 ^ (j + 1) * n) = 9 * (2 ^ a * (2 ^ (j + 3) - 3 ^ (j + 1))) := by
      rw [show (9 : ℤ) * (3 ^ (j + 1) * n) = 3 ^ (j + 3) * n by ring]
      rw [← hn]
      ring
    linarith
  have h3 : (3 : ℤ) ∣ 2 ^ (a + (j + 3)) := by
    refine ⟨3 ^ j * n + 2 ^ a * 3 ^ j, ?_⟩
    rw [pow_add]
    have : (2 : ℤ) ^ a * 2 ^ (j + 3) = 3 ^ (j + 1) * n + 2 ^ a * 3 ^ (j + 1) := by linarith
    rw [this]
    ring
  have := two_pow_mod_three (a + (j + 3))
  have h0 := Int.emod_eq_zero_of_dvd h3
  split_ifs at this <;> omega

/-! ## Checks -/

/-- The smallest word `(OE)^3 EE` (`e = 0, 1, 2`) attains `c = 3^3 - 2^3`. -/
example : cS {0, 1, 2} = 3 ^ 3 - 2 ^ 3 := by decide

/-- The largest word for `k = 3`, `m = 8` (`e = 4, 5, 6`) attains `c = 2^4 (3^3 - 2^3)`. -/
example : cS {4, 5, 6} = 2 ^ (8 - 1 - 3) * (3 ^ 3 - 2 ^ 3) := by decide

end Collatz
