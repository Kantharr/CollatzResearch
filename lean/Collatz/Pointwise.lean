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

/-! ## The explicit bound for `m ≥ 24 k²` -/

theorem three_dvd_two_pow_sub (a j : ℕ) : (3 : ℤ) ∣ 2 ^ a - 2 ^ j ↔ j % 2 = a % 2 := by
  have h1 := two_pow_mod_three a
  have h2 := two_pow_mod_three j
  generalize (2 : ℤ) ^ a = u at *
  generalize (2 : ℤ) ^ j = v at *
  split_ifs at h1 h2 <;> omega

/-- Signed sum of `C(j, K)` over `j < m`, `+` on the parity class `r`, `-` on the other. -/
def gsum (K r m : ℕ) : ℤ := ∑ j ∈ range m, (if j % 2 = r then (j.choose K : ℤ) else -(j.choose K : ℤ))

/-- The signed sum is squeezed by its top term: its sign is fixed by the parity of the next index. -/
theorem gsum_bounds (K r : ℕ) (hr : r < 2) (m : ℕ) :
    (m % 2 = r → -(((m - 1).choose K : ℕ) : ℤ) ≤ gsum K r m ∧ gsum K r m ≤ 0) ∧
    (m % 2 ≠ r → 0 ≤ gsum K r m ∧ gsum K r m ≤ ((m - 1).choose K : ℤ)) := by
  induction m with
  | zero => simp [gsum]
  | succ m ih =>
    have hmono : ((m - 1).choose K : ℤ) ≤ (m.choose K : ℤ) := by
      exact_mod_cast Nat.choose_le_choose K (Nat.sub_le m 1)
    have hs : gsum K r (m + 1) = gsum K r m + (if m % 2 = r then (m.choose K : ℤ) else -(m.choose K : ℤ)) := by
      simp only [gsum, sum_range_succ]
    rw [hs, Nat.add_sub_cancel]
    by_cases h : m % 2 = r
    · obtain ⟨h1, h2⟩ := ih.1 h
      rw [if_pos h]
      exact ⟨fun h' => absurd h' (by omega), fun _ => ⟨by linarith, by linarith⟩⟩
    · obtain ⟨h1, h2⟩ := ih.2 h
      rw [if_neg h]
      exact ⟨fun _ => ⟨by linarith, by linarith⟩, fun h' => absurd (by omega) h'⟩

theorem two_par_sum (K r m : ℕ) :
    2 * ∑ j ∈ range m, (if j % 2 = r then (j.choose K : ℤ) else 0) = (m.choose (K + 1) : ℤ) + gsum K r m := by
  rw [gsum, ← sum_range_choose_hockey, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  split_ifs <;> ring

/-- `A_1`: the top element has a fixed parity, so at most the larger parity class counts. -/
theorem Ac_one_le (K m : ℕ) (y : ℤ) :
    2 * (Ac (K + 1) 1 m y : ℤ) ≤ (m.choose (K + 1) : ℤ) + ((m - 1).choose K : ℤ) := by
  rw [Ac_one_sum]
  by_cases hex : ∃ j0 < m, (3 : ℤ) ∣ 2 ^ m * y - 2 ^ j0
  · obtain ⟨j0, -, hj0⟩ := hex
    have hle : ∑ j ∈ range m, (if (3 : ℤ) ∣ 2 ^ m * y - 2 ^ j then (j.choose K : ℤ) else 0) ≤
        ∑ j ∈ range m, (if j % 2 = j0 % 2 then (j.choose K : ℤ) else 0) := by
      apply sum_le_sum
      intro j _
      split_ifs with h1 h2
      · exact le_rfl
      · have h := dvd_sub h1 hj0
        rw [sub_sub_sub_cancel_left] at h
        exact absurd ((three_dvd_two_pow_sub j0 j).mp h) h2
      · positivity
      · exact le_rfl
    have hb := gsum_bounds K (j0 % 2) (Nat.mod_lt _ (by norm_num)) m
    have h2 := two_par_sum K (j0 % 2) m
    have hg : gsum K (j0 % 2) m ≤ ((m - 1).choose K : ℤ) := by
      by_cases h : m % 2 = j0 % 2
      · exact le_trans (hb.1 h).2 (by positivity)
      · exact (hb.2 h).2
    linarith
  · push_neg at hex
    rw [sum_eq_zero (fun j hj => if_neg (hex j (mem_range.mp hj)))]
    positivity

/-- **Coarse bound.** `3^j A_j(K, m, x) ≤ 2 C(m, K)` for `j ≤ K` and `m ≥ 24 K²`. -/
theorem coarse : ∀ (K m : ℕ) (x : ℤ) (j : ℕ), j ≤ K → 24 * K ^ 2 ≤ m →
    3 ^ j * (Ac K j m x : ℚ) ≤ 2 * (m.choose K : ℚ) := by
  intro K
  induction K with
  | zero =>
    intro m x j hj _
    obtain rfl : j = 0 := by omega
    rw [Ac_level_zero]
    norm_num
  | succ K ih =>
    intro m x j hj hm
    have hmK : 24 * K ^ 2 ≤ m := le_trans (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (Nat.le_succ K) 2)) hm
    have hC0 : (0 : ℚ) ≤ (m.choose K : ℚ) := by positivity
    have hC1 : (0 : ℚ) ≤ (m.choose (K + 1) : ℚ) := by positivity
    have key : (3 + 24 * K : ℚ) * (m.choose K : ℚ) ≤ (m.choose (K + 1) : ℚ) := by
      have hKm : K ≤ m := by nlinarith
      obtain ⟨d, rfl⟩ : ∃ d, m = d + K := ⟨m - K, by omega⟩
      have hr := Nat.choose_succ_right_eq (d + K) K
      rw [Nat.add_sub_cancel] at hr
      have hrq : ((d + K).choose (K + 1) : ℚ) * ((K : ℚ) + 1) = ((d + K).choose K : ℚ) * d := by exact_mod_cast hr
      have hmq : (24 * ((K : ℚ) + 1) ^ 2) ≤ d + K := by exact_mod_cast hm
      have hd : (3 + 24 * K : ℚ) * (K + 1) ≤ d := by nlinarith
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < K + 1)
      calc (3 + 24 * K : ℚ) * ((d + K).choose K : ℚ) * (K + 1) = ((d + K).choose K : ℚ) * ((3 + 24 * K) * (K + 1)) := by ring
        _ ≤ ((d + K).choose K : ℚ) * d := mul_le_mul_of_nonneg_left hd hC0
        _ = _ := hrq.symm
    rcases j with _ | i
    · rw [Ac_level_zero]
      norm_num
      linarith
    · have htel : 3 ^ (i + 1) * (Ac (K + 1) (i + 1) m x : ℚ) =
          3 * (Ac (K + 1) 1 m x : ℚ) + ∑ l ∈ range i, Dc (l + 1) (K + 1) m x := by
        have h := sum_range_sub (fun l => (3 : ℚ) ^ (l + 1) * (Ac (K + 1) (l + 1) m x : ℚ)) i
        simp only [Dc]
        rw [h]
        simp only [zero_add, pow_one]
        ring
      have hD : ∑ l ∈ range i, Dc (l + 1) (K + 1) m x ≤ 12 * K * (m.choose K : ℚ) := by
        calc ∑ l ∈ range i, Dc (l + 1) (K + 1) m x ≤ ∑ l ∈ range i, |Dc (l + 1) (K + 1) m x| :=
              sum_le_sum (fun l _ => le_abs_self _)
          _ ≤ ∑ l ∈ range i, 12 * (m.choose K : ℚ) := by
              apply sum_le_sum
              intro l hl
              have hl' := mem_range.mp hl
              have h1 := Dc_bound l K m x (by omega)
              have h2 := ih m x l (by omega) hmK
              linarith
          _ = (i : ℚ) * (12 * (m.choose K : ℚ)) := by rw [sum_const, card_range, nsmul_eq_mul]
          _ ≤ 12 * K * (m.choose K : ℚ) := by
              have : (i : ℚ) ≤ K := by exact_mod_cast (by omega : i ≤ K)
              nlinarith
      have hA1 : 2 * (Ac (K + 1) 1 m x : ℚ) ≤ (m.choose (K + 1) : ℚ) + (m.choose K : ℚ) := by
        have h := Ac_one_le K m x
        have h' : (((m - 1).choose K : ℕ) : ℤ) ≤ (m.choose K : ℤ) := by
          exact_mod_cast Nat.choose_le_choose K (Nat.sub_le m 1)
        have h'' : 2 * (Ac (K + 1) 1 m x : ℤ) ≤ (m.choose (K + 1) : ℤ) + (m.choose K : ℤ) := by linarith
        exact_mod_cast h''
      rw [htel]
      linarith

/-- **Corollary 2, first part.** `|E(k, m)| ≤ 4 (k-1) C(m, k-1)` for `m ≥ 24 k²`. -/
theorem E_explicit {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 24 * k ^ 2 ≤ m) :
    |Ec k m| ≤ 4 * ((k - 1 : ℕ) : ℚ) * (m.choose (k - 1) : ℚ) := by
  have hm' : 24 * (k - 1) ^ 2 ≤ m :=
    le_trans (Nat.mul_le_mul_left 24 (Nat.pow_le_pow_left (Nat.sub_le k 1) 2)) hm
  calc |Ec k m| ≤ 2 * ∑ j ∈ range (k - 1), 3 ^ j * (Ac (k - 1) j m 4 : ℚ) := E_bound hk m
    _ ≤ 2 * ∑ j ∈ range (k - 1), 2 * (m.choose (k - 1) : ℚ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply sum_le_sum
        intro j hj
        exact coarse (k - 1) m 4 j (by have := mem_range.mp hj; omega) hm'
    _ = 4 * ((k - 1 : ℕ) : ℚ) * (m.choose (k - 1) : ℚ) := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring

/-- `W(k, m) ≥ C(m-1, k)/2`: the top element has the parity of `m`, the class holding the larger binomials. -/
theorem Wc_lower {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : ((m - 1).choose k : ℚ) ≤ 2 * (Wc k m : ℚ) := by
  rw [← Ac_eq_Wc hk]
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  rcases m with _ | n
  · simp
  · have hsum := Ac_one_sum K (n + 1) 4
    rw [sum_range_succ] at hsum
    have e4 : (2 : ℤ) ^ (n + 1) * 4 = 2 ^ (n + 3) := by ring
    have hlast : ¬ (3 : ℤ) ∣ 2 ^ (n + 1) * 4 - 2 ^ n := by
      rw [e4, three_dvd_two_pow_sub]
      omega
    rw [if_neg hlast, add_zero] at hsum
    have hc : ∀ j ∈ range n, (if (3 : ℤ) ∣ 2 ^ (n + 1) * 4 - 2 ^ j then (j.choose K : ℤ) else 0) =
        if j % 2 = (n + 3) % 2 then (j.choose K : ℤ) else 0 := by
      intro j _
      rw [e4]
      simp only [three_dvd_two_pow_sub]
    rw [sum_congr rfl hc] at hsum
    have h2 := two_par_sum K ((n + 3) % 2) n
    have hb := (gsum_bounds K ((n + 3) % 2) (Nat.mod_lt _ (by norm_num)) n).2 (by omega)
    have h3 : ((n + 1 - 1).choose (K + 1) : ℤ) ≤ 2 * (Ac (K + 1) 1 (n + 1) 4 : ℤ) := by
      rw [Nat.add_sub_cancel, hsum]
      linarith [hb.1]
    exact_mod_cast h3

/-- **Corollary 2.** For `k ≥ 2` and `m ≥ 24 k²`: `|3^(k-1) N(k, m) - W(k, m)| ≤ (9 k² / m) W(k, m)`. -/
theorem ratio_bound {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 24 * k ^ 2 ≤ m) :
    |Ec k m| ≤ 9 * (k : ℚ) ^ 2 / m * Wc k m := by
  have hE := E_explicit hk hm
  have hW := Wc_lower (by omega : 1 ≤ k) m
  obtain ⟨K, rfl⟩ : ∃ K, k = K + 1 := ⟨k - 1, by omega⟩
  have h24 : 24 * (K + 1) ≤ m := le_trans (Nat.mul_le_mul_left 24 (Nat.le_self_pow two_ne_zero _)) hm
  obtain ⟨d, rfl⟩ : ∃ d, m = d + K + 1 := ⟨m - K - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hE hW
  have hA : ((d + K + 1).choose K : ℚ) * ((d : ℚ) + 1) = ((d + K).choose K : ℚ) * ((d : ℚ) + K + 1) := by
    have h := Nat.choose_mul_succ_eq (d + K) K
    rw [show d + K + 1 - K = d + 1 by omega] at h
    exact_mod_cast h.symm
  have hB : ((d + K).choose (K + 1) : ℚ) * ((K : ℚ) + 1) = ((d + K).choose K : ℚ) * d := by
    have h := Nat.choose_succ_right_eq (d + K) K
    rw [Nat.add_sub_cancel] at h
    exact_mod_cast h
  have hc : (0 : ℚ) ≤ ((d + K).choose K : ℚ) := by positivity
  have hK : (0 : ℚ) ≤ K := by positivity
  have hd0 : (0 : ℚ) ≤ d := by positivity
  have hd23 : 23 * ((K : ℚ) + 1) ≤ d := by
    have : (24 * ((K : ℚ) + 1)) ≤ d + K + 1 := by exact_mod_cast h24
    linarith
  have q1 : 8 * ((d : ℚ) + (K + 1)) ^ 2 ≤ 9 * (d : ℚ) ^ 2 := by
    have ha : (0 : ℚ) ≤ d - 23 * (K + 1) := by linarith
    nlinarith [mul_nonneg ha ha, mul_nonneg (by positivity : (0 : ℚ) ≤ K + 1) ha, sq_nonneg ((K : ℚ) + 1)]
  have key : 8 * (K : ℚ) * (d + K + 1) ^ 2 ≤ 9 * (K + 1) * d * (d + 1) := by
    have := mul_le_mul_of_nonneg_left q1 hK
    nlinarith [mul_nonneg hK hd0, sq_nonneg (d : ℚ)]
  have main : 8 * (K : ℚ) * ((d + K + 1).choose K : ℚ) * (d + K + 1) ≤
      9 * ((K : ℚ) + 1) ^ 2 * ((d + K).choose (K + 1) : ℚ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℚ) < ((d : ℚ) + 1) * (K + 1))
    have e1 : 8 * (K : ℚ) * ((d + K + 1).choose K : ℚ) * (d + K + 1) * ((d + 1) * (K + 1)) =
        8 * K * (K + 1) * (d + K + 1) ^ 2 * ((d + K).choose K : ℚ) := by
      linear_combination (8 * (K : ℚ) * (K + 1) * (d + K + 1)) * hA
    have e2 : 9 * ((K : ℚ) + 1) ^ 2 * ((d + K).choose (K + 1) : ℚ) * ((d + 1) * (K + 1)) =
        9 * (K + 1) ^ 2 * (d + 1) * d * ((d + K).choose K : ℚ) := by
      linear_combination (9 * ((K : ℚ) + 1) ^ 2 * (d + 1)) * hB
    rw [e1, e2]
    have := mul_le_mul_of_nonneg_left key (mul_nonneg (by positivity : (0 : ℚ) ≤ K + 1) hc)
    nlinarith [this]
  push_cast
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have t1 := mul_le_mul_of_nonneg_right hE (by positivity : (0 : ℚ) ≤ (d : ℚ) + K + 1)
  have t2 := mul_le_mul_of_nonneg_left hW (by positivity : (0 : ℚ) ≤ 9 * ((K : ℚ) + 1) ^ 2)
  nlinarith [t1, t2, main]

/-- The same for the integers themselves, as a ratio. -/
theorem ratio_real {k : ℕ} (hk : 2 ≤ k) {m : ℕ} (hm : 24 * k ^ 2 ≤ m) :
    0 < Wc k m ∧ |3 ^ (k - 1) * ((realSet k m).card : ℚ) / Wc k m - 1| ≤ 9 * (k : ℚ) ^ 2 / m := by
  have hW := Wc_lower (by omega : 1 ≤ k) m
  have h24 : 24 * k ≤ m := le_trans (Nat.mul_le_mul_left 24 (Nat.le_self_pow two_ne_zero k)) hm
  have hkm : k ≤ m - 1 := by omega
  have hpos : (0 : ℚ) < ((m - 1).choose k : ℚ) := by exact_mod_cast Nat.choose_pos hkm
  have hWq : (0 : ℚ) < Wc k m := by linarith
  refine ⟨by exact_mod_cast hWq, ?_⟩
  rw [← Nc_eq_card_real (by omega)]
  have e : 3 ^ (k - 1) * (Nc k m : ℚ) / Wc k m - 1 = Ec k m / Wc k m := by
    unfold Ec
    field_simp
  rw [e, abs_div, abs_of_pos hWq, div_le_iff₀ hWq]
  exact ratio_bound hk hm

end Collatz
