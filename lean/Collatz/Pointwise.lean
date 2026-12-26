import Collatz.AllOrders

/-!
# A pointwise bound that is uniform in `k`

Section 2.28 of `research_notes.md`. With `Dc l K m x = 3^(l+1) A_(l+1) - 3^l A_l`,

    |Dc (l+1) (K+1) m x| ≤ 6 · 3^l · Ac K l m x        (l ≤ K),

hence `|3^(k-1) N(k, m) - W(k, m)| ≤ 2 ∑_(j < k-1) 3^j Ac (k-1) j m 4`. The base `l = 0` sums over the top two elements: for a
fixed second element the top one runs through a window of a 6-periodic pattern with sum 0 over a period, whose window sums are at
most 2. The step is the recursion `Ac_succ` and the triangle inequality.
-/

namespace Collatz

open Finset

/-! ## Window sums of a 6-periodic pattern -/

/-- The pattern `3 [9 ∣ X - 2^i] - [3 ∣ Y - 2^i]`. -/
def sw (X Y : ℤ) (i : ℕ) : ℤ := (if (9 : ℤ) ∣ X - 2 ^ i then 3 else 0) - (if (3 : ℤ) ∣ Y - 2 ^ i then 1 else 0)

/-- The same pattern on residues: `u = X mod 9`, `r = i mod 6`. -/
def swN (u r : ℕ) : ℤ :=
  (if (u + 9 - 2 ^ r % 9) % 9 = 0 then 3 else 0) - (if (u + 9 - 2 ^ r % 9) % 3 = 0 then 1 else 0)

theorem two_pow_mod_nine (i : ℕ) : 2 ^ i % 9 = 2 ^ (i % 6) % 9 := by
  conv_lhs => rw [← Nat.mod_add_div i 6, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ 6)]
  norm_num

theorem sw_eq_swN {X Y : ℤ} (h : X % 3 = Y % 3) (i : ℕ) : sw X Y i = swN (X % 9).toNat (i % 6) := by
  have hu : (((X % 9).toNat : ℕ) : ℤ) = X % 9 := Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have hu9 : (X % 9).toNat < 9 := by omega
  have hv : (2 : ℤ) ^ i % 9 = ((2 ^ (i % 6) % 9 : ℕ) : ℤ) := by
    rw [← two_pow_mod_nine]
    push_cast
    rfl
  have hv9 : 2 ^ (i % 6) % 9 < 9 := Nat.mod_lt _ (by norm_num)
  unfold sw swN
  generalize (2 : ℤ) ^ i = t at hv ⊢
  generalize 2 ^ (i % 6) % 9 = v at hv hv9 ⊢
  generalize (X % 9).toNat = u at hu hu9 ⊢
  have e1 : (9 : ℤ) ∣ X - t ↔ (u + 9 - v) % 9 = 0 := by omega
  have e2 : (3 : ℤ) ∣ Y - t ↔ (u + 9 - v) % 3 = 0 := by omega
  simp only [e1, e2]

theorem win_check : ∀ u < 9, ∀ a < 6, ∀ n < 6, |∑ q ∈ range n, swN u ((a + q) % 6)| ≤ 2 := by
  decide +kernel

theorem six_check : ∀ u < 9, ∀ a < 6, ∑ q ∈ range 6, swN u ((a + q) % 6) = 0 := by
  decide +kernel

theorem swN_window (u a : ℕ) (hu : u < 9) : ∀ n, |∑ q ∈ range n, swN u ((a + q) % 6)| ≤ 2 := by
  have hr : ∀ q, (a + q) % 6 = (a % 6 + q) % 6 := fun q => by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < 6
    · simp only [hr]
      exact win_check u hu (a % 6) (Nat.mod_lt _ (by norm_num)) n hn
    · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 6 := ⟨n - 6, by omega⟩
      rw [sum_range_add]
      have h6 := six_check u hu ((a + n') % 6) (Nat.mod_lt _ (by norm_num))
      have e : ∀ q, ((a + n') % 6 + q) % 6 = (a + (n' + q)) % 6 := fun q => by omega
      simp only [e] at h6
      rw [h6, add_zero]
      exact ih n' (by omega)

/-- **Window sums are at most 2.** -/
theorem window_Ico {X Y : ℤ} (hXY : X % 3 = Y % 3) (a b : ℕ) : |∑ i ∈ Ico a b, sw X Y i| ≤ 2 := by
  rw [sum_Ico_eq_sum_range]
  simp only [sw_eq_swN hXY]
  exact swN_window _ a (by omega) _

/-! ## The level-1 counts as window sums -/

theorem three_dvd_two_pow_mul (m : ℕ) (z : ℤ) : (3 : ℤ) ∣ 2 ^ m * z ↔ (3 : ℤ) ∣ z := by
  constructor
  · intro h
    rcases Int.Prime.dvd_mul' (p := 3) (by norm_num) h with h | h
    · exact absurd h (not_three_dvd_two_pow m)
    · exact h
  · exact fun h => Dvd.dvd.mul_left h _

theorem sum_range_choose_hockey (K m : ℕ) : ∑ j ∈ range m, (j.choose K : ℤ) = (m.choose (K + 1) : ℤ) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih, Nat.choose_succ_succ' m K]; push_cast; ring

theorem Ac_zero_elems (l m : ℕ) (y : ℤ) : (Ac 0 l m y : ℤ) = if (3 : ℤ) ^ l ∣ 2 ^ m * y then 1 else 0 := by
  unfold Ac
  rw [powersetCard_zero, filter_singleton]
  have h0 : cS (∅ : Finset ℕ) = 0 := by simp [cS]
  rw [h0, sub_zero]
  split_ifs <;> simp

theorem Ac_empty (K l : ℕ) (x : ℤ) : Ac (K + 1) l 0 x = 0 := by
  simp [Ac]

/-- `A_1` by the position of the top element. -/
theorem Ac_one_sum (K m : ℕ) (y : ℤ) :
    (Ac (K + 1) 1 m y : ℤ) = ∑ j ∈ range m, (if (3 : ℤ) ∣ 2 ^ m * y - 2 ^ j then (j.choose K : ℤ) else 0) := by
  induction m generalizing y with
  | zero => simp [Ac_empty]
  | succ m ih =>
    rw [Ac_succ K 0 m y]
    push_cast
    rw [ih (2 * y), sum_range_succ]
    congr 1
    · apply sum_congr rfl
      intro j _
      rw [show (2 : ℤ) ^ (m + 1) * y = 2 ^ m * (2 * y) by ring]
    · have hiff : (3 : ℤ) ∣ 2 ^ (m + 1) * y - 2 ^ m ↔ (3 : ℤ) ∣ 2 * y - 1 := by
        rw [show (2 : ℤ) ^ (m + 1) * y - 2 ^ m = 2 ^ m * (2 * y - 1) by ring]
        exact three_dvd_two_pow_mul m _
      simp only [hiff, Ac_level_zero]

/-- The step at the top position: `9 ∣ 2^(m+1) x - 2^m - 3 w`. -/
theorem top_gen (m : ℕ) (x w : ℤ) :
    sw (2 ^ (m + 1) * x - 3 * w) (2 ^ (m + 1) * x) m =
      if (3 : ℤ) ∣ 2 * x - 1 then (if (3 : ℤ) ∣ 2 ^ m * ((2 * x - 1) / 3) - w then 3 else 0) - 1 else 0 := by
  unfold sw
  by_cases h1 : (3 : ℤ) ∣ 2 * x - 1
  · obtain ⟨z, hz⟩ := h1
    have hz' : (2 * x - 1) / 3 = z := by rw [hz]; exact Int.mul_ediv_cancel_left _ (by norm_num)
    have e : (2 : ℤ) ^ (m + 1) * x - 3 * w - 2 ^ m = 3 * (2 ^ m * z - w) := by linear_combination 2 ^ m * hz
    have e2 : (2 : ℤ) ^ (m + 1) * x - 2 ^ m = 3 * (2 ^ m * z) := by linear_combination 2 ^ m * hz
    have h9 : (9 : ℤ) ∣ 2 ^ (m + 1) * x - 3 * w - 2 ^ m ↔ (3 : ℤ) ∣ 2 ^ m * z - w := by
      rw [e, show (9 : ℤ) = 3 * 3 by norm_num]
      exact Int.mul_dvd_mul_iff_left (by norm_num)
    have h3 : (3 : ℤ) ∣ 2 ^ (m + 1) * x - 2 ^ m := by rw [e2]; exact dvd_mul_right _ _
    have hc : (3 : ℤ) ∣ 2 * x - 1 := ⟨z, hz⟩
    simp only [hc, ite_true, hz', h9, h3]
  · have h9 : ¬ (9 : ℤ) ∣ 2 ^ (m + 1) * x - 3 * w - 2 ^ m := by
      intro h
      apply h1
      have h3' : (3 : ℤ) ∣ 2 ^ (m + 1) * x - 3 * w - 2 ^ m := dvd_trans (by norm_num) h
      have := dvd_add h3' (dvd_mul_right (3 : ℤ) w)
      rw [show (2 : ℤ) ^ (m + 1) * x - 3 * w - 2 ^ m + 3 * w = 2 ^ m * (2 * x - 1) by ring] at this
      exact (three_dvd_two_pow_mul m _).mp this
    have h3 : ¬ (3 : ℤ) ∣ 2 ^ (m + 1) * x - 2 ^ m := by
      rw [show (2 : ℤ) ^ (m + 1) * x - 2 ^ m = 2 ^ m * (2 * x - 1) by ring, three_dvd_two_pow_mul]
      exact h1
    simp [h9, h3, h1]

/-- One element: `3 A_2 - A_1` is a window sum. -/
theorem F_one (m : ℕ) (x : ℤ) :
    3 * (Ac 1 2 m x : ℤ) - Ac 1 1 m x = ∑ i ∈ range m, sw (2 ^ m * x) (2 ^ m * x) i := by
  induction m generalizing x with
  | zero => simp [Ac_empty]
  | succ m ih =>
    have ht := top_gen m x 0
    simp only [mul_zero, sub_zero] at ht
    have hs : ∑ i ∈ range m, sw (2 ^ (m + 1) * x) (2 ^ (m + 1) * x) i =
        ∑ i ∈ range m, sw (2 ^ m * (2 * x)) (2 ^ m * (2 * x)) i := by
      rw [show (2 : ℤ) ^ (m + 1) * x = 2 ^ m * (2 * x) by ring]
    rw [sum_range_succ, hs, ← ih (2 * x), ht, Ac_succ 0 1 m x, Ac_succ 0 0 m x]
    push_cast
    rw [Ac_zero_elems, Ac_level_zero, pow_one, Nat.choose_zero_right]
    split_ifs <;> push_cast <;> ring

theorem extra_eq (K m : ℕ) (x : ℤ) :
    ∑ j ∈ range m, (j.choose K : ℤ) * sw (2 ^ (m + 1) * x - 3 * 2 ^ j) (2 ^ (m + 1) * x) m =
      if (3 : ℤ) ∣ 2 * x - 1 then 3 * (Ac (K + 1) 1 m ((2 * x - 1) / 3) : ℤ) - (m.choose (K + 1) : ℤ) else 0 := by
  simp only [top_gen]
  split_ifs with hc
  · rw [Ac_one_sum, ← sum_range_choose_hockey, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    split_ifs <;> ring
  · simp

/-- At least two elements: `3 A_2 - A_1` as a sum over the second element of window sums over the top one. -/
theorem F_two (K m : ℕ) (x : ℤ) :
    3 * (Ac (K + 2) 2 m x : ℤ) - Ac (K + 2) 1 m x =
      ∑ j ∈ range m, (j.choose K : ℤ) * ∑ i ∈ Ico (j + 1) m, sw (2 ^ m * x - 3 * 2 ^ j) (2 ^ m * x) i := by
  induction m generalizing x with
  | zero => simp [Ac_empty]
  | succ m ih =>
    have hR : ∑ j ∈ range (m + 1), (j.choose K : ℤ) *
          ∑ i ∈ Ico (j + 1) (m + 1), sw (2 ^ (m + 1) * x - 3 * 2 ^ j) (2 ^ (m + 1) * x) i =
        ∑ j ∈ range m, (j.choose K : ℤ) * ∑ i ∈ Ico (j + 1) m, sw (2 ^ m * (2 * x) - 3 * 2 ^ j) (2 ^ m * (2 * x)) i +
        ∑ j ∈ range m, (j.choose K : ℤ) * sw (2 ^ (m + 1) * x - 3 * 2 ^ j) (2 ^ (m + 1) * x) m := by
      rw [sum_range_succ, Ico_self, sum_empty, mul_zero, add_zero, ← sum_add_distrib]
      apply sum_congr rfl
      intro j hj
      have hj := mem_range.mp hj
      rw [sum_Ico_succ_top (by omega), mul_add]
      congr 2
      apply sum_congr rfl
      intro i _
      rw [show (2 : ℤ) ^ (m + 1) * x = 2 ^ m * (2 * x) by ring]
    rw [hR, ← ih (2 * x), extra_eq, Ac_succ (K + 1) 1 m x, Ac_succ (K + 1) 0 m x]
    push_cast
    rw [Ac_level_zero]
    split_ifs <;> ring

/-- **The base: `|3 A_2 - A_1| ≤ 2 C(m, K)`** for `K + 1` elements. -/
theorem base_bound (K m : ℕ) (x : ℤ) : |3 * (Ac (K + 1) 2 m x : ℤ) - Ac (K + 1) 1 m x| ≤ 2 * (m.choose K : ℤ) := by
  cases K with
  | zero =>
    rw [F_one, range_eq_Ico]
    simpa using window_Ico (X := 2 ^ m * x) (Y := 2 ^ m * x) rfl 0 m
  | succ K =>
    rw [F_two]
    calc |∑ j ∈ range m, (j.choose K : ℤ) * ∑ i ∈ Ico (j + 1) m, sw (2 ^ m * x - 3 * 2 ^ j) (2 ^ m * x) i|
        ≤ ∑ j ∈ range m, |(j.choose K : ℤ) * ∑ i ∈ Ico (j + 1) m, sw (2 ^ m * x - 3 * 2 ^ j) (2 ^ m * x) i| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ range m, (j.choose K : ℤ) * 2 := by
          apply sum_le_sum
          intro j _
          rw [abs_mul, abs_of_nonneg (by positivity)]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply window_Ico
          generalize (2 : ℤ) ^ m * x = a
          generalize (2 : ℤ) ^ j = b
          omega
      _ = 2 * (m.choose (K + 1) : ℤ) := by rw [← sum_mul, sum_range_choose_hockey]; ring

/-! ## The bound at every level -/

/-- **Lemma.** `|D_(l+1)(K+1, m, x)| ≤ 6 · 3^l · A_l(K, m, x)` for `l ≤ K`. -/
theorem Dc_bound : ∀ (l K m : ℕ) (x : ℤ), l ≤ K → |Dc (l + 1) (K + 1) m x| ≤ 6 * 3 ^ l * (Ac K l m x : ℚ) := by
  intro l
  induction l with
  | zero =>
    intro K m x _
    have hb := base_bound K m x
    have hq : |(3 : ℚ) * (Ac (K + 1) 2 m x : ℚ) - (Ac (K + 1) 1 m x : ℚ)| ≤ 2 * (m.choose K : ℚ) := by
      exact_mod_cast hb
    unfold Dc
    rw [Ac_level_zero, show (3 : ℚ) ^ (0 + 1 + 1) * (Ac (K + 1) (0 + 1 + 1) m x : ℚ) - 3 ^ (0 + 1) * (Ac (K + 1) (0 + 1) m x : ℚ)
      = 3 * (3 * (Ac (K + 1) 2 m x : ℚ) - (Ac (K + 1) 1 m x : ℚ)) by norm_num; ring, abs_mul]
    norm_num
    linarith
  | succ l ih =>
    intro K m x hlK
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    induction m generalizing x with
    | zero =>
      unfold Dc
      simp [Ac_empty]
    | succ m ihm =>
      rw [Dc_step (l + 1) (K' + 1) m x, Ac_succ K' l m x]
      push_cast
      have h1 := ihm (2 * x)
      have h2 : |stp (Dc (l + 1) (K' + 1) m) x| ≤
          if (3 : ℤ) ∣ 2 * x - 1 then 3 * (6 * 3 ^ l * (Ac K' l m ((2 * x - 1) / 3) : ℚ)) else 0 := by
        unfold stp
        split_ifs
        · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 3)]
          exact mul_le_mul_of_nonneg_left (ih K' m _ (by omega)) (by norm_num)
        · simp
      calc |Dc (l + 1 + 1) (K' + 1 + 1) m (2 * x) + stp (Dc (l + 1) (K' + 1) m) x|
          ≤ |Dc (l + 1 + 1) (K' + 1 + 1) m (2 * x)| + |stp (Dc (l + 1) (K' + 1) m) x| := abs_add_le _ _
        _ ≤ _ := by
          rw [pow_succ] at h1 ⊢
          split_ifs at h2 ⊢
          · nlinarith [h1, h2]
          · linarith

/-! ## Consequences -/

/-- **The error is at most `2 ∑_(j < k-1) 3^j A_j(k-1, m, 4)`.** -/
theorem E_bound {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    |Ec k m| ≤ 2 * ∑ j ∈ range (k - 1), 3 ^ j * (Ac (k - 1) j m 4 : ℚ) := by
  rw [Ec_eq_sum (by omega)]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 3), div_le_iff₀ (by norm_num : (0 : ℚ) < 3)]
  calc |∑ l ∈ range n, Dc (l + 1) (n + 1) m 4| ≤ ∑ l ∈ range n, |Dc (l + 1) (n + 1) m 4| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ range n, 6 * 3 ^ l * (Ac n l m 4 : ℚ) :=
        sum_le_sum (fun l hl => Dc_bound l n m 4 (by have := mem_range.mp hl; omega))
    _ = 2 * (∑ j ∈ range n, 3 ^ j * (Ac n j m 4 : ℚ)) * 3 := by
        rw [mul_sum, sum_mul]; apply sum_congr rfl; intro j _; ring

/-- The same for the integers themselves. -/
theorem E_bound_real {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    |3 ^ (k - 1) * ((realSet k m).card : ℚ) - Wc k m| ≤ 2 * ∑ j ∈ range (k - 1), 3 ^ j * (Ac (k - 1) j m 4 : ℚ) := by
  rw [← Nc_eq_card_real (by omega)]
  exact E_bound hk m

end Collatz
