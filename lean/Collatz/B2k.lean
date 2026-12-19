import Collatz.Count

/-!
# B2 for fixed k: residues mod 3^j

Section 2.13 of `research_notes.md`. Observation B2 (section 2.3) says the levels of the backward
tree from 4 are equidistributed mod 3, 9, 27, ... In full that is out of reach: with B1 it would
give the growth rate of a single 3x+1 tree, a form of the Lagarias-Weiss conjecture. For a fixed
number `k` of odd steps it follows from the proof of C4, with modulus `3^(k+j)` instead of `3^k`:

* `dvd_shift_iff`: `3^(k+j) ∣ X - 3^k ρ` iff `3^k ∣ X` and `X / 3^k ≡ ρ (mod 3^j)`.
* `NcR k m j ρ`: the admissible e-sequences with `3^(k+j) ∣ 2^(m+2) - c - 3^k ρ`, i.e. those whose
  number `n = (2^(m+2) - c) / 3^k` is an integer `≡ ρ (mod 3^j)`.
* `prefix_boundR`: per prefix, with `P = 3^(k+j-1)`, `|P · good - allowed| ≤ P - 1` (the allowed last
  positions meeting the condition are one residue class mod `2 · 3^(k+j-1)`, by `C4_count`).
* `B2_sum_lt`: `|NcR - W(k, m) / 3^(k+j-1)| < C(m-2, k-1)` for `m ≥ k + 1`.
* `B2_real`: the same for `#{n ≥ 3 first reaching 4 after k odd and m even steps, n ≡ ρ (mod 3^j)}`.
  So for fixed `k` the residues of these `n` mod `3^j` become uniform as `m → ∞`.
-/

namespace Collatz

open Finset

/-- `3^(k+j) ∣ X - 3^k ρ` iff `3^k ∣ X` and the quotient is `≡ ρ (mod 3^j)`. -/
theorem dvd_shift_iff (k j : ℕ) (X ρ : ℤ) :
    (3 : ℤ) ^ (k + j) ∣ X - 3 ^ k * ρ ↔ (3 : ℤ) ^ k ∣ X ∧ (3 : ℤ) ^ j ∣ X / 3 ^ k - ρ := by
  constructor
  · rintro ⟨d, hd⟩
    have hX : X = 3 ^ k * (ρ + 3 ^ j * d) := by
      rw [pow_add] at hd
      linear_combination hd
    refine ⟨⟨_, hX⟩, ⟨d, ?_⟩⟩
    rw [hX, Int.mul_ediv_cancel_left _ (by positivity)]
    ring
  · rintro ⟨⟨q, rfl⟩, ⟨d, hd⟩⟩
    rw [Int.mul_ediv_cancel_left _ (by positivity)] at hd
    exact ⟨d, by rw [pow_add]; linear_combination 3 ^ k * hd⟩

/-- The admissible e-sequences whose number is an integer `≡ ρ (mod 3^j)`. -/
def NcR (k m j : ℕ) (ρ : ℤ) : ℕ :=
  ((admS k m).filter (fun s => (3 : ℤ) ^ (k + j) ∣ 2 ^ (m + 2) - cS s - 3 ^ k * ρ)).card

/-- The good last positions after the prefix `r`, for the residue `ρ` mod `3^j`. -/
def goodR (k m j : ℕ) (ρ : ℤ) (r : Finset ℕ) : ℕ :=
  ((allowed m r).filter (fun e => (3 : ℤ) ^ (k + j) ∣ 2 ^ (m + 2) - (2 ^ e + 3 * cS r) - 3 ^ k * ρ)).card

/-- **B2 per prefix.** With `P = 3^(k+j-1)`: `|P · goodR - allowed| ≤ P - 1`. -/
theorem prefix_boundR {k : ℕ} (hk : 1 ≤ k) (m j : ℕ) (ρ : ℤ) (r : Finset ℕ) :
    (allowed m r).card ≤ 3 ^ (k + j - 1) * goodR k m j ρ r + (3 ^ (k + j - 1) - 1) ∧
      3 ^ (k + j - 1) * goodR k m j ρ r ≤ (allowed m r).card + (3 ^ (k + j - 1) - 1) := by
  have hkj : 1 ≤ k + j := by omega
  set P := 3 ^ (k + j - 1) with hP
  have hPpos : 0 < P := by positivity
  set T : ℤ := 2 ^ (m + 2) - 3 * cS r - 3 ^ k * ρ with hTdef
  have hT : (3 : ℤ) ∣ T - 2 ^ e0 m r := by
    have h1 := A4_target m (e0 m r) (cS r) (e0_parity m r)
    have h2 : (3 : ℤ) ∣ 3 ^ k * ρ := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) ρ
    have := dvd_sub h1 h2
    rwa [show (2 : ℤ) ^ (m + 2) - 3 * cS r - 2 ^ e0 m r - 3 ^ k * ρ = T - 2 ^ e0 m r by
      rw [hTdef]; ring] at this
  have hg : goodR k m j ρ r =
      ((Ico 0 (0 + nA m r)).filter (fun t => (3 : ℤ) ^ (k + j) ∣ T - 2 ^ (e0 m r + 2 * t))).card := by
    rw [goodR, card_allowed_filter, zero_add, ← range_eq_Ico]
    congr 1
    apply filter_congr
    intro t _
    rw [hTdef, show (2 : ℤ) ^ (m + 2) - (2 ^ (e0 m r + 2 * t) + 3 * cS r) - 3 ^ k * ρ =
      2 ^ (m + 2) - 3 * cS r - 3 ^ k * ρ - 2 ^ (e0 m r + 2 * t) by ring]
  have hlo : nA m r / P ≤ goodR k m j ρ r := by
    rw [hg]
    exact (C4_count hkj (e0 m r) T hT (nA m r) 0).1
  have hhi : goodR k m j ρ r ≤ (nA m r + (P - 1)) / P := by
    rw [hg]
    exact C4_count_le hkj (e0 m r) T hT (nA m r) 0
  rw [card_allowed]
  constructor
  · calc nA m r = P * (nA m r / P) + nA m r % P := (Nat.div_add_mod _ _).symm
      _ ≤ P * goodR k m j ρ r + (P - 1) := by
        have := Nat.mod_lt (nA m r) hPpos
        exact Nat.add_le_add (Nat.mul_le_mul_left P hlo) (by omega)
  · exact le_trans (Nat.mul_le_mul_left P hhi) (Nat.mul_div_le (nA m r + (P - 1)) P)

theorem NcR_eq {k m : ℕ} (hk : 1 ≤ k) (j : ℕ) (ρ : ℤ) :
    NcR k m j ρ = ∑ r ∈ prefixes k m, goodR k m j ρ r := by
  rw [NcR, card_sum_prefix hk]
  apply sum_congr rfl
  intro r _
  rw [goodR]
  congr 1
  apply filter_congr
  intro e he
  rw [cS_insert ((lt_iff_lo_le r e).mpr (mem_filter.mp he).2.1)]

/-- **B2 for fixed k, summed.** With `P = 3^(k+j-1)`: `|P · NcR - W| ≤ (P - 1) · C(m-2, k-1)`. -/
theorem B2_sum {k : ℕ} (hk : 1 ≤ k) (m j : ℕ) (ρ : ℤ) :
    Wc k m ≤ 3 ^ (k + j - 1) * NcR k m j ρ + (3 ^ (k + j - 1) - 1) * (m - 2).choose (k - 1) ∧
      3 ^ (k + j - 1) * NcR k m j ρ ≤ Wc k m + (3 ^ (k + j - 1) - 1) * (m - 2).choose (k - 1) := by
  rw [Wc_eq hk, NcR_eq hk, ← card_prefixes, mul_sum, mul_comm _ (prefixes k m).card,
    ← smul_eq_mul, ← sum_const]
  constructor
  · rw [← sum_add_distrib]
    exact sum_le_sum (fun r _ => (prefix_boundR hk m j ρ r).1)
  · rw [← sum_add_distrib]
    exact sum_le_sum (fun r _ => (prefix_boundR hk m j ρ r).2)

theorem B2_sum_abs {k : ℕ} (hk : 1 ≤ k) (m j : ℕ) (ρ : ℤ) :
    |(NcR k m j ρ : ℚ) - Wc k m / 3 ^ (k + j - 1)| ≤
      (1 - 1 / 3 ^ (k + j - 1)) * (m - 2).choose (k - 1) := by
  obtain ⟨h1, h2⟩ := B2_sum hk m j ρ
  have hP1 : 1 ≤ 3 ^ (k + j - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hsub : ((3 ^ (k + j - 1) - 1 : ℕ) : ℚ) = (3 : ℚ) ^ (k + j - 1) - 1 := by
    rw [Nat.cast_sub hP1]
    push_cast
    ring
  have h1q := (Nat.cast_le (α := ℚ)).mpr h1
  have h2q := (Nat.cast_le (α := ℚ)).mpr h2
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsub] at h1q h2q
  push_cast at h1q h2q
  set P : ℚ := 3 ^ (k + j - 1)
  have hPpos : 0 < P := by positivity
  set N : ℚ := ((NcR k m j ρ : ℕ) : ℚ)
  set W : ℚ := ((Wc k m : ℕ) : ℚ)
  set C : ℚ := (((m - 2).choose (k - 1) : ℕ) : ℚ)
  have e1 : N - W / P = (P * N - W) / P := by field_simp
  have e2 : (1 - 1 / P) * C = ((P - 1) * C) / P := by field_simp
  rw [e1, e2, abs_div, abs_of_pos hPpos, div_le_div_iff_of_pos_right hPpos, abs_le]
  constructor <;> linarith

/-- **B2 for fixed k** (section 2.13): `|NcR - W / 3^(k+j-1)| < C(m-2, k-1)` when `m ≥ k + 1`. -/
theorem B2_sum_lt {k m : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m) (j : ℕ) (ρ : ℤ) :
    |(NcR k m j ρ : ℚ) - Wc k m / 3 ^ (k + j - 1)| < (m - 2).choose (k - 1) := by
  refine lt_of_le_of_lt (B2_sum_abs hk m j ρ) ?_
  have hC : (0 : ℚ) < (m - 2).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hP : (0 : ℚ) < 1 / 3 ^ (k + j - 1) := by positivity
  nlinarith

/-- `NcR` counts numbers: the `n` of `realSet k m` with `n ≡ ρ (mod 3^j)`. -/
theorem NcR_eq_card_real {k m : ℕ} (hk : 1 ≤ k) (j : ℕ) (ρ : ℤ) :
    NcR k m j ρ = ((realSet k m).filter (fun n => (3 : ℤ) ^ j ∣ n - ρ)).card := by
  rw [NcR]
  refine card_bij' (fun s _ => (2 ^ (m + 2) - cS s) / 3 ^ k) (fun n _ => esOf (wordOf n (k + m)))
    ?_ ?_ ?_ ?_
  · intro s hs
    obtain ⟨hadm, hd⟩ := mem_filter.mp hs
    obtain ⟨h1, h2⟩ := (dvd_shift_iff k j _ ρ).mp hd
    exact mem_filter.mpr ⟨(real_of_good hk (mem_filter.mpr ⟨hadm, h1⟩)).1, h2⟩
  · intro n hn
    obtain ⟨hr, hj⟩ := mem_filter.mp hn
    obtain ⟨hg, heq⟩ := good_of_real hk hr
    obtain ⟨hadm, h1⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨hadm, (dvd_shift_iff k j _ ρ).mpr ⟨h1, by rw [heq]; exact hj⟩⟩
  · intro s hs
    obtain ⟨hadm, hd⟩ := mem_filter.mp hs
    exact (real_of_good hk (mem_filter.mpr ⟨hadm, ((dvd_shift_iff k j _ ρ).mp hd).1⟩)).2
  · intro n hn
    exact (good_of_real hk (mem_filter.mp hn).1).2

/-- **B2 for fixed k, for the numbers** (section 2.13): for `m ≥ k + 1` and every residue `ρ`,
`|#{n ∈ realSet k m | n ≡ ρ (mod 3^j)} - W(k, m) / 3^(k+j-1)| < C(m-2, k-1)`. -/
theorem B2_real {k m : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m) (j : ℕ) (ρ : ℤ) :
    |(((realSet k m).filter (fun n => (3 : ℤ) ^ j ∣ n - ρ)).card : ℚ) - Wc k m / 3 ^ (k + j - 1)| <
      (m - 2).choose (k - 1) := by
  rw [← NcR_eq_card_real hk]
  exact B2_sum_lt hk hm j ρ

end Collatz
