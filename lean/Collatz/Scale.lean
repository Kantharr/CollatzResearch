import Collatz.Cycles

/-!
# The scale lemma: A′ and O1 for a bounded number of odd steps

Section 2.9 of `research_notes.md`. For `n` on level `L` (first reaching 4 after `L` steps),
`P(n) = Pq n L = 2^(m+2) / (3^k n)` and `c / 2^(m+2) = 1 - 1/P(n)` (`P_level`), so the largest `c`
for a given `k` is governed by the largest `P`, and O1 (`c < 2^(m+1)`) is `P(n) < 2` (`O1_iff`).

**The scale lemma** (`scale`). Let `B > 4` and `n ≥ B` on level `L`. The first value `v` of the
trajectory below `B` is reached by a halving, so `B ≤ 2v`; every value before it is `≥ B`; `v` is on
level `L - T`; and, splitting the product formula at `v`,

    P(n) ≤ (1 + 1/(3B))^(k(n) - k(v)) · P(v).

If an odd step comes before `v`, then `3 ∤ v` (a multiple of 3 is only reached by doublings,
`kOf_zero_of_dvd_three`).

**The certificate** (`P_le_scan`, `O1_of_scan`). If `P(u) ≤ M` for every `u < B` and `P(v) ≤ M'` for
every `v` in `[B/2, B)` with `3 ∤ v`, then every `n` has `P(n) ≤ M` or `P(n) ≤ M' (1 + 1/(3B))^k(n)`.
So `M < 2` and `M' (1 + 1/(3B))^K < 2` give O1 for every `n` with at most `K` odd steps. The scan
`cmax.py` supplies `M` and `M'` (with `B = 10^8`: `M = P(993) ≈ 1.25314`, `M' ≈ 1.25299`, so
`K = 140,283,957`); that scan is computation, not part of this file.

Not formalized: the sharper per-class bound `max_(j < k) M'_j (1 + 1/(3B))^(k - j)` (which gives O1′
and the exact `M_k` for `k ≤ 50`).
-/

namespace Collatz

open Step Finset

/-- `k` is additive along the trajectory. -/
theorem kOf_wordOf_add (L1 : ℕ) : ∀ (L2 : ℕ) (x : ℤ),
    kOf (wordOf x (L1 + L2)) = kOf (wordOf x L1) + kOf (wordOf (col^[L1] x) L2) := by
  induction L1 with
  | zero => intro L2 x; simp [wordOf, kOf]
  | succ L1 ih =>
    intro L2 x
    rw [show L1 + 1 + L2 = (L1 + L2) + 1 by omega]
    simp only [wordOf, Function.iterate_succ_apply]
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · have hp : parity x = E := by simp [parity, h]
      simp only [hp, kOf]
      exact ih L2 (col x)
    · have hp : parity x = O := by simp [parity, h]
      simp only [hp, kOf]
      rw [ih L2 (col x)]
      ring

/-- `P` is multiplicative along the trajectory. -/
theorem Pq_add {x : ℤ} (hx : 0 < x) (L1 L2 : ℕ) :
    Pq x (L1 + L2) = Pq x L1 * Pq (col^[L1] x) L2 := by
  rw [Pq_eq_prod _ x hx, Pq_eq_prod _ x hx, Pq_eq_prod _ _ (le_iterate L1 x hx).2, prod_range_add]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  rw [← Function.iterate_add_apply, Nat.add_comm i L1]

/-- The non-strict factor bound: if every odd value among the first `L` values is `≥ X0 > 0`, then
`Pq x L ≤ (1 + 1/(3 X0))^k`. -/
theorem Pq_le {X0 : ℚ} (hX : 0 < X0) (L : ℕ) :
    ∀ x : ℤ, 0 < x → (∀ i < L, col^[i] x % 2 = 1 → X0 ≤ col^[i] x) →
      Pq x L ≤ (1 + 1 / (3 * X0)) ^ kOf (wordOf x L) := by
  induction L with
  | zero => intro x hx _; simp [Pq_zero hx.ne', wordOf, kOf]
  | succ L ih =>
    intro x hx hbig
    have h2 := ih (col x) (col_pos hx) (fun i hi ho => by
      have := hbig (i + 1) (by omega)
      rw [Function.iterate_succ_apply] at this
      exact this ho)
    have hP := Pq_pos (col_pos hx) L
    rw [Pq_succ hx]
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · have hp : parity x = E := by simp [parity, h]
      simp only [wordOf, hp, kOf, fac_of_even h, one_mul]
      exact h2
    · have hp : parity x = O := by simp [parity, h]
      simp only [wordOf, hp, kOf]
      have hxq : X0 ≤ (x : ℚ) := by simpa using hbig 0 (by omega) (by simpa using h)
      have hf : fac x ≤ 1 + 1 / (3 * X0) := by
        simp only [fac, h, ↓reduceIte]
        have : 1 / (3 * (x : ℚ)) ≤ 1 / (3 * X0) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      have hR : 0 ≤ 1 + 1 / (3 * X0) := by
        have : 0 < 1 / (3 * X0) := by positivity
        linarith
      rw [pow_succ, mul_comm _ (1 + 1 / (3 * X0))]
      exact mul_le_mul hf h2 hP.le hR

/-- A multiple of 3 is reached without odd steps (its backward tree is a doubling chain). -/
theorem kOf_zero_of_dvd_three (L : ℕ) : ∀ x : ℤ, 3 ∣ col^[L] x → kOf (wordOf x L) = 0 := by
  induction L with
  | zero => intro x _; rfl
  | succ L ih =>
    intro x h
    have hx := chain_of_dvd_three h (L + 1) x rfl
    have he : x % 2 = 0 := by
      have : x = 2 * (2 ^ L * col^[L + 1] x) := by
        rw [pow_succ] at hx
        linear_combination hx
      rw [this]
      exact Int.mul_emod_right 2 _
    have hp : parity x = E := by simp [parity, he]
    simp only [wordOf, hp, kOf]
    exact ih (col x) (by rwa [Function.iterate_succ_apply] at h)

/-- **The scale lemma.** For `B > 4` and `n ≥ B` on level `L`, let `v = col^[T] n` be the first value
below `B`. Then `T ≥ 1`, all earlier values are `≥ B`, `B ≤ 2v` (`v` is reached by a halving), `v` is on
level `L - T`, `k(n) = k₁ + k(v)` with `k₁` the odd steps before `v`,
`P(n) ≤ (1 + 1/(3B))^k₁ · P(v)`, and `3 ∤ v` if `k₁ ≥ 1`. -/
theorem scale {B : ℤ} (hB : 4 < B) {L : ℕ} {n : ℤ} (hn : n ∈ level L) (hnB : B ≤ n) :
    ∃ T, 1 ≤ T ∧ T ≤ L ∧ (∀ i < T, B ≤ col^[i] n) ∧
      B ≤ 2 * col^[T] n ∧ col^[T] n < B ∧ col^[T] n ∈ level (L - T) ∧
      kOf (wordOf n L) = kOf (wordOf n T) + kOf (wordOf (col^[T] n) (L - T)) ∧
      Pq n L ≤ (1 + 1 / (3 * (B : ℚ))) ^ kOf (wordOf n T) * Pq (col^[T] n) (L - T) ∧
      (1 ≤ kOf (wordOf n T) → ¬ 3 ∣ col^[T] n) := by
  classical
  obtain ⟨h0, h4, hf⟩ := mem_level.mp hn
  have hex : ∃ T, col^[T] n < B := ⟨L, by rw [h4]; exact hB⟩
  obtain ⟨T, hTlt, hmin⟩ : ∃ T, col^[T] n < B ∧ ∀ i < T, B ≤ col^[i] n :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => not_lt.mp (Nat.find_min hex hi)⟩
  have hTL : T ≤ L := by
    by_contra hc
    have := hmin L (by omega)
    omega
  have hT1 : 1 ≤ T := by
    by_contra hc
    have hT0 : T = 0 := by omega
    rw [hT0] at hTlt
    simp at hTlt
    omega
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  -- the step into v is a halving
  have hw := hmin S (by omega)
  have hv : col^[S + 1] n = col (col^[S] n) := Function.iterate_succ_apply' col S n
  have he : col^[S] n % 2 = 0 := by
    by_contra ho
    have ho' : col^[S] n % 2 = 1 := by omega
    rw [hv, col_of_odd ho'] at hTlt
    omega
  have h2v : B ≤ 2 * col^[S + 1] n := by
    rw [hv, col_of_even he]
    omega
  -- v is on level L - T
  have hlev : col^[S + 1] n ∈ level (L - (S + 1)) := by
    refine mem_level.mpr ⟨(le_iterate (S + 1) n h0).2, ?_, fun j hj => ?_⟩
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel hTL]
      exact h4
    · rw [← Function.iterate_add_apply]
      exact hf _ (by omega)
  have hLL : S + 1 + (L - (S + 1)) = L := by omega
  have hk := kOf_wordOf_add (S + 1) (L - (S + 1)) n
  rw [hLL] at hk
  have hsplit := Pq_add h0 (S + 1) (L - (S + 1))
  rw [hLL] at hsplit
  have hBq : (0 : ℚ) < B := by exact_mod_cast (show (0 : ℤ) < B by omega)
  have hle := Pq_le hBq (S + 1) n h0 (fun i hi _ => by exact_mod_cast hmin i hi)
  refine ⟨S + 1, hT1, hTL, hmin, h2v, hTlt, hlev, hk, ?_, fun hk1 h3 => ?_⟩
  · rw [hsplit]
    exact mul_le_mul_of_nonneg_right hle (Pq_pos (le_iterate (S + 1) n h0).2 _).le
  · have := kOf_zero_of_dvd_three (S + 1) n h3
    omega

/-- **The certificate.** If `P(u) ≤ M` for every `u < B` and `P(v) ≤ M'` for every `v` with
`B ≤ 2v < 2B` and `3 ∤ v`, then every `n` has `P(n) ≤ M` or `P(n) ≤ M' (1 + 1/(3B))^k(n)`. -/
theorem P_le_scan {B : ℤ} (hB : 4 < B) {M M' : ℚ}
    (hM : ∀ L u, u ∈ level L → u < B → Pq u L ≤ M)
    (hM' : ∀ L u, u ∈ level L → B ≤ 2 * u → u < B → ¬ 3 ∣ u → Pq u L ≤ M')
    {L : ℕ} {n : ℤ} (hn : n ∈ level L) :
    Pq n L ≤ M ∨ (0 < M' ∧ Pq n L ≤ M' * (1 + 1 / (3 * (B : ℚ))) ^ kOf (wordOf n L)) := by
  by_cases hnB : n < B
  · exact Or.inl (hM L n hn hnB)
  obtain ⟨T, -, -, -, h2, hlt, hlev, hk, hP, h3⟩ := scale hB hn (by omega)
  have hBq : (0 : ℚ) < B := by exact_mod_cast (show (0 : ℤ) < B by omega)
  set R := 1 + 1 / (3 * (B : ℚ)) with hRdef
  have hR : 1 ≤ R := by
    have : 0 < 1 / (3 * (B : ℚ)) := by positivity
    linarith
  set v := col^[T] n
  have hvpos : 0 < Pq v (L - T) := Pq_pos (mem_level.mp hlev).1 _
  rcases Nat.eq_zero_or_pos (kOf (wordOf n T)) with hk0 | hk0
  · left
    rw [hk0, pow_zero, one_mul] at hP
    exact hP.trans (hM _ _ hlev hlt)
  · right
    have hv := hM' _ _ hlev h2 hlt (h3 hk0)
    have hM'0 : 0 < M' := hvpos.trans_le hv
    refine ⟨hM'0, ?_⟩
    calc Pq n L ≤ R ^ kOf (wordOf n T) * Pq v (L - T) := hP
      _ ≤ R ^ kOf (wordOf n T) * M' := mul_le_mul_of_nonneg_left hv (pow_nonneg (by linarith) _)
      _ ≤ R ^ kOf (wordOf n L) * M' :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hR (by omega)) hM'0.le
      _ = M' * R ^ kOf (wordOf n L) := mul_comm _ _

/-- **O1 for a bounded number of odd steps.** With the certificate of `P_le_scan`, `M < 2` and
`M' (1 + 1/(3B))^K < 2`, every `n` with at most `K` odd steps has `P(n) < 2`, i.e. (for `k ≥ 1`,
`O1_iff`) `c < 2^(m+1)`. -/
theorem O1_of_scan {B : ℤ} (hB : 4 < B) {M M' : ℚ}
    (hM : ∀ L u, u ∈ level L → u < B → Pq u L ≤ M)
    (hM' : ∀ L u, u ∈ level L → B ≤ 2 * u → u < B → ¬ 3 ∣ u → Pq u L ≤ M')
    (hM2 : M < 2) {K : ℕ} (hK : M' * (1 + 1 / (3 * (B : ℚ))) ^ K < 2)
    {L : ℕ} {n : ℤ} (hn : n ∈ level L) (hk : kOf (wordOf n L) ≤ K) : Pq n L < 2 := by
  have hBq : (0 : ℚ) < B := by exact_mod_cast (show (0 : ℤ) < B by omega)
  have hR : 1 ≤ 1 + 1 / (3 * (B : ℚ)) := by
    have : 0 < 1 / (3 * (B : ℚ)) := by positivity
    linarith
  rcases P_le_scan hB hM hM' hn with h | ⟨hM'0, h⟩
  · exact h.trans_lt hM2
  · calc Pq n L ≤ M' * (1 + 1 / (3 * (B : ℚ))) ^ kOf (wordOf n L) := h
      _ ≤ M' * (1 + 1 / (3 * (B : ℚ))) ^ K :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hk) hM'0.le
      _ < 2 := hK

end Collatz
