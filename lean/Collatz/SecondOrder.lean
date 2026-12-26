import Collatz.AllOrders

/-!
# The sign of the C4 error, and its first two terms

Theorem 3.4 and Proposition 3.7 of the note, as consequences of `AllOrders`: cutting the exact formula after `J` terms
leaves an error `O(m^(k-2-J))`. With `γ_1 = -2/3` and `γ_2 = 5/2` this gives

    3^(k-1) N(k, m) - W(k, m) = -(2/3) C(m-1, k-2) + O(m^(k-3))                       (k ≥ 3),
    3^(k-1) N(k, m) - W(k, m) = -(2/3) C(m-1, k-2) + (11/6) C(m, k-3) + O(m^(k-4))    (k ≥ 4),

and `3^(k-1) N(k, m) < W(k, m)` for all large `m`.
-/

namespace Collatz

open Finset

/-! ## The value of `γ_2` -/

/-- Values of a function with period `3^(l+1)` from a finite table. -/
theorem Lft.eq_table {l : ℕ} {f : ℤ → ℚ} (hf : Lft l f) (T : List ℚ)
    (hT : ∀ n < 3 ^ (l + 1), f (n : ℕ) = T.getD n 0) (x : ℤ) :
    f x = T.getD (x % 3 ^ (l + 1)).toNat 0 := by
  have hpos : (0 : ℤ) < 3 ^ (l + 1) := by positivity
  have h0 := Int.emod_nonneg x hpos.ne'
  have h1 := Int.emod_lt_of_pos x hpos
  have h2 : (((x % 3 ^ (l + 1)).toNat : ℕ) : ℤ) = x % 3 ^ (l + 1) := Int.toNat_of_nonneg h0
  rw [← hT _ (by zify; rw [h2]; exact h1), h2]
  conv_lhs => rw [← Int.emod_add_mul_ediv x (3 ^ (l + 1)), mul_comm]
  exact hf.per_mul _ _

def T11 : List ℚ := [0, 3/2, 3/2, 0, 0, -3/2, 0, -3/2, 0]
def T21 : List ℚ := [0, -11/4, -5/4, 0, 5/2, -5/4, 0, 1/4, 5/2]
def T22 : List ℚ := [0, 0, 0, 0, -9/2, 0, 0, 0, -9/2, 0, 0, 0, 0, 0, 0, 0, 0, 9/2, 0, 0, 0, 0, 9/2, 0, 0, 0, 0]

theorem cf11 : cf 1 1 = fun x => T11.getD (x % 9).toNat 0 :=
  funext ((cf_lft 1 1).eq_table T11 (by decide +kernel))

theorem cf21 : cf 2 1 = fun x => T21.getD (x % 9).toNat 0 :=
  funext ((cf_lft 2 1).eq_table T21 (by
    have : cf 2 1 = slv 6 (fun x => stp (cf 1 0) x - T11.getD (x % 9).toNat 0) := by
      show slv 6 (fun x => stp (cf 1 0) x - cf 1 1 x) = _
      simp only [cf11]
    rw [this]
    decide +kernel))

theorem cf22 : cf 2 2 = fun x => T22.getD (x % 27).toNat 0 :=
  funext ((cf_lft 2 2).eq_table T22 (by
    have : cf 2 2 = slv 18 (fun x => stp (fun y => T11.getD (y % 9).toNat 0) x - 0) := by
      show slv 18 (fun x => stp (cf 1 1) x - cf 1 2 x) = _
      simp only [cf11, cf_eq_zero 1 2 _ (by norm_num : 1 < 2)]
    rw [this]
    decide +kernel))

theorem gam_two : gam 2 = 5 / 2 := by
  have h1 : cf 3 1 4 = slv 6 (fun x => stp (cf 2 0) x - T21.getD (x % 9).toNat 0) 4 := by
    show slv 6 (fun x => stp (cf 2 0) x - cf 2 1 x) 4 = _
    simp only [cf21]
  have h2 : cf 3 2 4 = slv 18 (fun x => stp (fun y => T21.getD (y % 9).toNat 0) x
      - T22.getD (x % 27).toNat 0) 4 := by
    show slv 18 (fun x => stp (cf 2 1) x - cf 2 2 x) 4 = _
    simp only [cf21, cf22]
  have h3 : cf 3 3 4 = slv 54 (fun x => stp (fun y => T22.getD (y % 27).toNat 0) x - 0) 4 := by
    show slv 54 (fun x => stp (cf 2 2) x - cf 2 3 x) 4 = _
    simp only [cf22, cf_eq_zero 2 3 _ (by norm_num : 2 < 3)]
  rw [gam, sum_range_succ, sum_range_succ, sum_range_one, h1, h2, h3]
  decide +kernel

/-! ## Cutting the exact formula -/

/-- A periodic function is bounded. -/
theorem bounded_of_periodic {p : ℕ → ℚ} {L : ℕ} (hL : 0 < L) (hp : ∀ m, p (m + L) = p m) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ m, |p m| ≤ C := by
  refine ⟨∑ i ∈ range L, |p i|, sum_nonneg (fun _ _ => abs_nonneg _), fun m => ?_⟩
  have h : p m = p (m % L) := (Function.Periodic.map_mod_nat hp m).symm
  rw [h]
  exact single_le_sum (f := fun i => |p i|) (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt m hL))

theorem choose_le_pow_of_le {m r d : ℕ} (hm : 1 ≤ m) (h : r ≤ d) : (m.choose r : ℚ) ≤ (m : ℚ) ^ d := by
  have h1 : m.choose r ≤ m ^ d := (Nat.choose_le_pow m r).trans (Nat.pow_le_pow_right hm h)
  exact_mod_cast h1

/-- **The formula cut after `J` terms.** -/
theorem all_orders_cut {k J : ℕ} (hk : 2 ≤ k) (hJ : J ≤ k - 2) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |3 ^ (k - 1) * (Nc k m : ℚ) - Wc k m - ∑ i ∈ range J, gam (i + 1) * (m.choose (k - 2 - i) : ℚ)| ≤
        C * (m : ℚ) ^ (k - 2 - J) := by
  obtain ⟨C0, hC0, hp⟩ := bounded_of_periodic (by positivity) (pk_periodic k)
  refine ⟨∑ i ∈ Ico J (k - 2), |gam (i + 1)| + C0, add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) hC0,
    fun m hm => ?_⟩
  have hm1 : (1 : ℚ) ≤ (m : ℚ) ^ (k - 2 - J) := one_le_pow₀ (by exact_mod_cast hm)
  rw [all_orders hk m, ← sum_range_add_sum_Ico _ hJ, add_assoc, add_sub_cancel_left, add_mul, sum_mul]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)) ?_)
  · have hi := mem_Ico.mp hi
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (m.choose (k - 2 - i) : ℚ))]
    exact mul_le_mul_of_nonneg_left (choose_le_pow_of_le hm (by omega)) (abs_nonneg _)
  · exact (hp m).trans (le_mul_of_one_le_right hC0 hm1)

theorem choose_pascal {m r : ℕ} (hm : 1 ≤ m) :
    (m.choose (r + 1) : ℚ) = ((m - 1).choose (r + 1) : ℚ) + ((m - 1).choose r : ℚ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.choose_succ_succ, Nat.add_sub_cancel]
  push_cast
  ring

theorem choose_pred_le {m r d : ℕ} (hm : 1 ≤ m) (h : r ≤ d) : ((m - 1).choose r : ℚ) ≤ (m : ℚ) ^ d :=
  le_trans (by exact_mod_cast Nat.choose_le_choose r (Nat.sub_le m 1)) (choose_le_pow_of_le hm h)

/-- **Theorem 3.4.** For `k ≥ 3`: `3^(k-1) N(k, m) - W(k, m) = -(2/3) C(m-1, k-2) + O_k(m^(k-3))`, where `N` counts the
`n ≥ 3` that first reach 4 after exactly `k` odd and `m` even steps. -/
theorem second_order {k : ℕ} (hk : 3 ≤ k) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |3 ^ (k - 1) * ((realSet k m).card : ℚ) - Wc k m + 2 / 3 * ((m - 1).choose (k - 2) : ℚ)| ≤
        C * (m : ℚ) ^ (k - 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  obtain ⟨C, hC, h⟩ := all_orders_cut (k := n + 3) (J := 1) (by omega) (by omega)
  refine ⟨C + 2 / 3, by positivity, fun m hm => ?_⟩
  have h := h m hm
  have hb := choose_pred_le (r := n) (d := n) hm le_rfl
  have hb0 : (0 : ℚ) ≤ ((m - 1).choose n : ℚ) := by positivity
  rw [← Nc_eq_card_real (by omega)]
  simp only [sum_range_one, zero_add, gam_one, Nat.sub_zero, show n + 3 - 2 = n + 1 by omega,
    show n + 1 - 1 = n by omega, show n + 3 - 3 = n by omega] at h ⊢
  rw [choose_pascal hm] at h
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- **Proposition 3.7.** For `k ≥ 4` the next term is `(11/6) C(m, k-3)`. -/
theorem third_order {k : ℕ} (hk : 4 ≤ k) :
    ∃ C : ℚ, 0 ≤ C ∧ ∀ m : ℕ, 1 ≤ m →
      |3 ^ (k - 1) * ((realSet k m).card : ℚ) - Wc k m + 2 / 3 * ((m - 1).choose (k - 2) : ℚ)
        - 11 / 6 * (m.choose (k - 3) : ℚ)| ≤ C * (m : ℚ) ^ (k - 4) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 4 := ⟨k - 4, by omega⟩
  obtain ⟨C, hC, h⟩ := all_orders_cut (k := n + 4) (J := 2) (by omega) (by omega)
  refine ⟨C + 2 / 3, by positivity, fun m hm => ?_⟩
  have h := h m hm
  have hb := choose_pred_le (r := n) (d := n) hm le_rfl
  have hb0 : (0 : ℚ) ≤ ((m - 1).choose n : ℚ) := by positivity
  have hp := choose_pascal (m := m) (r := n) hm
  rw [← Nc_eq_card_real (by omega)]
  simp only [sum_range_succ, sum_range_zero, zero_add, gam_one, gam_two, Nat.sub_zero,
    show (1 : ℕ) + 1 = 2 from rfl, show n + 4 - 2 = n + 1 + 1 by omega, show n + 1 + 1 - 1 = n + 1 by omega,
    show n + 1 + 1 - 2 = n by omega, show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega] at h ⊢
  rw [choose_pascal (r := n + 1) hm] at h
  rw [abs_le] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

/-- **The error is negative for large `m`**: `N(k, m) < W(k, m) / 3^(k-1)`. -/
theorem error_neg {k : ℕ} (hk : 3 ≤ k) :
    ∃ M : ℕ, ∀ m : ℕ, M ≤ m → 3 ^ (k - 1) * (realSet k m).card < Wc k m := by
  obtain ⟨C, hC, h⟩ := second_order hk
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 3 := ⟨k - 3, by omega⟩
  simp only [show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega] at h
  obtain ⟨M, hM⟩ := exists_nat_gt (C * (3 / 2) * (2 ^ (n + 1) * ((n + 1).factorial : ℚ)))
  refine ⟨max M (2 * n + 2), fun m hm => ?_⟩
  have hm1 : M ≤ m := (le_max_left _ _).trans hm
  have hm2 : 2 * n + 2 ≤ m := (le_max_right _ _).trans hm
  have hmq : C * (3 / 2) * (2 ^ (n + 1) * ((n + 1).factorial : ℚ)) < m := lt_of_lt_of_le hM (by exact_mod_cast hm1)
  have hmpos : (0 : ℚ) < m := by exact_mod_cast (by omega : 0 < m)
  -- C(m-1, n+1) ≥ (m/2)^(n+1) / (n+1)!
  have h1 := Nat.pow_sub_le_descFactorial (m - 1) (n + 1)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  have h2 : m ^ (n + 1) ≤ 2 ^ (n + 1) * (m - 1 + 1 - (n + 1)) ^ (n + 1) := by
    rw [← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  have h3 : m ^ (n + 1) ≤ 2 ^ (n + 1) * ((n + 1).factorial * (m - 1).choose (n + 1)) :=
    h2.trans (Nat.mul_le_mul_left _ h1)
  have h3q : (m : ℚ) ^ (n + 1) ≤ 2 ^ (n + 1) * (((n + 1).factorial : ℚ) * ((m - 1).choose (n + 1) : ℚ)) := by
    exact_mod_cast h3
  set D : ℚ := 2 ^ (n + 1) * ((n + 1).factorial : ℚ) with hD
  have hDpos : 0 < D := by positivity
  have h4 : C * (m : ℚ) ^ n < 2 / 3 * ((m - 1).choose (n + 1) : ℚ) := by
    have hpn : (0 : ℚ) < (m : ℚ) ^ n := by positivity
    have h5 : C * (3 / 2) * D * (m : ℚ) ^ n < m * (m : ℚ) ^ n := mul_lt_mul_of_pos_right hmq hpn
    have h6 : (m : ℚ) * (m : ℚ) ^ n = (m : ℚ) ^ (n + 1) := by ring
    have h7 : D * (C * (m : ℚ) ^ n) < D * (2 / 3 * ((m - 1).choose (n + 1) : ℚ)) := by
      rw [h6] at h5
      have : (2 : ℚ) ^ (n + 1) * (((n + 1).factorial : ℚ) * ((m - 1).choose (n + 1) : ℚ)) =
          D * ((m - 1).choose (n + 1) : ℚ) := by rw [hD]; ring
      rw [this] at h3q
      linarith
    exact lt_of_mul_lt_mul_left h7 hDpos.le
  have h8 := (abs_le.mp (h m (by omega))).2
  have h9 : (3 : ℚ) ^ (n + 3 - 1) * ((realSet (n + 3) m).card : ℚ) < Wc (n + 3) m := by linarith
  exact_mod_cast h9

end Collatz
