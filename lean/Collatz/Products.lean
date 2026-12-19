import Collatz.Bounds
import Collatz.Tree

/-!
# The factor `P(n)` and the structure of `c`: theorems E1, E2 and E3

Section 2.6 of `research_notes.md`.

**E1.** `Pq x L = 2^m · col^[L] x / (3^k x)` for the first `L` steps of `x`. On level `L`
(`col^[L] n = 4`) this is `P(n) = 2^(m+2) / (3^k n) = 1 + c / (3^k n)` (`P_level`).
* `Pq_succ`: `Pq x (L+1) = fac x · Pq (col x) L`, with `fac y = 1 + 1/(3y)` at odd `y`, `1` at even
  `y`; so `Pq_eq_prod`: `P(n)` is the product of `1 + 1/(3x)` over the odd values `x` of the
  trajectory.
* `E1_even`, `E1_odd`: `P` is unchanged by an E-predecessor and grows strictly at an O-predecessor.
* `no_odd_pred`, `chain_of_dvd_three`: a multiple of 3 has no odd predecessor, so everything above it
  in the backward tree is a doubling `2^j y` (its branch ends there).
* `O1_iff`: `P(n) < 2` iff `2^(m+1) ≤ 3^k n < 2^(m+2)`, i.e. `m + 2` is the bit length of `3^k n`.

**E2.** `c` is a double-base chain.
* `cS_inj`: for a fixed number `k` of positions, `c` determines the e-sequence (peel off the lowest
  term: its power of 2 is the 2-adic valuation of `c`, `v2_cS`).
* `v2_real`: the same power of 2 divides `n` exactly.
* `c` alone does not determine `k`: `cS {0, 4} = cS {0, 1, 2} = 19`.

**E3.** How trajectories enter 4.
* `entry`: if `n ≥ 1` first reaches 4 after `L` steps and has an odd value before that, its last
  odd value `x` satisfies `3x + 1 = 4^j` with `j ≥ 1` (`j ≥ 2` if `n ≥ 3`), only halvings follow, and
  `x ≡ j (mod 3)`. `entry_of_real`: every `n` in `realSet k m` with `k ≥ 1` has such an entry.
* `dead_entry`: for `3 ∣ j` the entry `x` is a multiple of 3, so at most `log2 N + 1` of the
  `n ≤ N` pass through it.
-/

namespace Collatz

open Step Finset

/-! ## E1: the factor P -/

/-- The factor of one step: `1 + 1/(3y)` at an odd value `y`, `1` at an even one. -/
def fac (y : ℤ) : ℚ := if y % 2 = 1 then 1 + 1 / (3 * y) else 1

/-- `2^m · col^[L] x / (3^k x)` for the word of the first `L` steps of `x`. -/
def Pq (x : ℤ) (L : ℕ) : ℚ :=
  2 ^ mOf (wordOf x L) * (col^[L] x : ℚ) / (3 ^ kOf (wordOf x L) * x)

theorem Pq_zero {x : ℤ} (hx : x ≠ 0) : Pq x 0 = 1 := by
  have : (x : ℚ) ≠ 0 := by exact_mod_cast hx
  simp [Pq, wordOf, kOf, mOf, this]

theorem Pq_succ {x : ℤ} (hx : 0 < x) (L : ℕ) : Pq x (L + 1) = fac x * Pq (col x) L := by
  rcases Int.emod_two_eq_zero_or_one x with h | h
  · obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
    have hy : (y : ℚ) ≠ 0 := by exact_mod_cast (show y ≠ 0 by omega)
    have hp : parity (2 * y) = E := by simp [parity, h]
    simp only [Pq, wordOf, hp, kOf, mOf, fac, h, Function.iterate_succ_apply, col_two_mul]
    simp only [show ¬((0 : ℤ) = 1) by norm_num, ↓reduceIte]
    push_cast
    field_simp
    ring
  · have hx' : (x : ℚ) ≠ 0 := by exact_mod_cast (show x ≠ 0 by omega)
    have hx'' : (3 * (x : ℚ) + 1) ≠ 0 := by
      have : (0 : ℚ) < x := by exact_mod_cast hx
      linarith
    have hp : parity x = O := by simp [parity, h]
    simp only [Pq, wordOf, hp, kOf, mOf, fac, h, Function.iterate_succ_apply, col_of_odd h,
      ↓reduceIte]
    push_cast
    field_simp
    ring

/-- **The product formula.** `Pq x L` is the product of `1 + 1/(3y)` over the odd values `y` among
the first `L` values of the trajectory. -/
theorem Pq_eq_prod (L : ℕ) : ∀ x : ℤ, 0 < x → Pq x L = ∏ i ∈ range L, fac (col^[i] x) := by
  induction L with
  | zero => intro x hx; simp [Pq_zero hx.ne']
  | succ L ih =>
    intro x hx
    rw [Pq_succ hx, ih (col x) (col_pos hx), prod_range_succ', mul_comm]
    simp only [Function.iterate_succ_apply, Function.iterate_zero, id]

/-- On level `L`, `Pq n L` is `P(n) = 2^(m+2) / (3^k n) = 1 + c / (3^k n)`. -/
theorem P_level {L : ℕ} {n : ℤ} (hn : n ∈ level L) :
    Pq n L = 2 ^ (mOf (wordOf n L) + 2) / (3 ^ kOf (wordOf n L) * n) ∧
      Pq n L = 1 + cOf (wordOf n L) / (3 ^ kOf (wordOf n L) * n) := by
  obtain ⟨h0, h4, -⟩ := mem_level.mp hn
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast h0.ne'
  have hf := formula_wordOf n L
  rw [h4] at hf
  have hfq : (2 : ℚ) ^ mOf (wordOf n L) * 4 = 3 ^ kOf (wordOf n L) * n + cOf (wordOf n L) := by
    exact_mod_cast hf
  refine ⟨?_, ?_⟩
  · simp only [Pq, h4, pow_add]
    push_cast
    ring
  · simp only [Pq, h4]
    push_cast
    rw [hfq]
    field_simp

theorem fac_of_even {y : ℤ} (h : y % 2 = 0) : fac y = 1 := by simp [fac, h]

theorem one_lt_fac {y : ℤ} (hy : 0 < y) (h : y % 2 = 1) : 1 < fac y := by
  have : (0 : ℚ) < y := by exact_mod_cast hy
  simp only [fac, h, ↓reduceIte]
  have : 0 < 1 / (3 * (y : ℚ)) := by positivity
  linarith

theorem Pq_pos {x : ℤ} (hx : 0 < x) (L : ℕ) : 0 < Pq x L := by
  have h1 : (0 : ℚ) < col^[L] x := by exact_mod_cast (le_iterate L x hx).2
  have h2 : (0 : ℚ) < x := by exact_mod_cast hx
  unfold Pq
  positivity

/-- **E1, even step.** An E-predecessor has the same `P`. -/
theorem E1_even {n : ℤ} (hn : 0 < n) (he : n % 2 = 0) (L : ℕ) : Pq n (L + 1) = Pq (col n) L := by
  rw [Pq_succ hn, fac_of_even he, one_mul]

/-- **E1, odd step.** An O-predecessor `n` has `P(n) = (1 + 1/(3n)) P(3n + 1) > P(3n + 1)`. -/
theorem E1_odd {n : ℤ} (hn : 0 < n) (ho : n % 2 = 1) (L : ℕ) :
    Pq n (L + 1) = (1 + 1 / (3 * n)) * Pq (col n) L ∧ Pq (col n) L < Pq n (L + 1) := by
  have hP := Pq_pos (col_pos hn) L
  have hf := one_lt_fac hn ho
  refine ⟨by rw [Pq_succ hn]; simp [fac, ho], ?_⟩
  rw [Pq_succ hn]
  nlinarith

/-- A multiple of 3 has no odd predecessor (`3n + 1 ≡ 1 (mod 3)`). -/
theorem no_odd_pred {n y : ℤ} (hy : 3 ∣ y) (ho : n % 2 = 1) : col n ≠ y := by
  rw [col_of_odd ho]
  omega

/-- **Branches end at multiples of 3.** If `3 ∣ y` and `col^[j] n = y`, then `n = 2^j y`: above a
multiple of 3 the backward tree is a single doubling chain (and `P` is constant on it, `E1_even`). -/
theorem chain_of_dvd_three {y : ℤ} (hy : 3 ∣ y) (j : ℕ) : ∀ n : ℤ, col^[j] n = y → n = 2 ^ j * y := by
  induction j with
  | zero => intro n h; simpa using h
  | succ j ih =>
    intro n h
    rw [Function.iterate_succ_apply] at h
    have h1 := ih (col n) h
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · rw [col_of_even hn] at h1
      have h2 : n = 2 * (n / 2) := by omega
      rw [h2, h1, pow_succ]
      ring
    · exfalso
      have h3 : (3 : ℤ) ∣ col n := by
        rw [h1]
        exact Dvd.dvd.mul_left hy _
      exact no_odd_pred h3 hn rfl

theorem cOf_nonneg : ∀ w : Word, 0 ≤ cOf w
  | [] => le_refl _
  | O :: w => by have := cOf_nonneg w; simp only [cOf]; positivity
  | E :: w => by have := cOf_nonneg w; simp only [cOf]; omega

theorem cOf_pos : ∀ w : Word, 1 ≤ kOf w → 0 < cOf w
  | [], h => by simp [kOf] at h
  | O :: w, _ => by have := cOf_nonneg w; simp only [cOf]; positivity
  | E :: w, h => by
    have := cOf_pos w (by simpa [kOf] using h)
    simp only [cOf]
    omega

/-- **O1 restated.** For `n` on level `L` with `k ≥ 1`, `P(n) < 2` iff `2^(m+1) ≤ 3^k n < 2^(m+2)`,
i.e. iff `m + 2` is the bit length of `3^k n`. (`3^k n < 2^(m+2)` always holds, since `c > 0`.) -/
theorem O1_iff {L : ℕ} {n : ℤ} (hn : n ∈ level L) (hk : 1 ≤ kOf (wordOf n L)) :
    Pq n L < 2 ↔ 2 ^ (mOf (wordOf n L) + 1) ≤ 3 ^ kOf (wordOf n L) * n ∧
      3 ^ kOf (wordOf n L) * n < 2 ^ (mOf (wordOf n L) + 2) := by
  obtain ⟨h0, h4, -⟩ := mem_level.mp hn
  have hP := (P_level hn).1
  set k := kOf (wordOf n L)
  set m := mOf (wordOf n L)
  have hf := formula_wordOf n L
  rw [h4] at hf
  have hc := cOf_pos (wordOf n L) hk
  have hlt : 3 ^ k * n < 2 ^ (m + 2) := by rw [pow_add]; norm_num; linarith
  have hpos : (0 : ℚ) < 3 ^ k * n := by
    have : (0 : ℚ) < n := by exact_mod_cast h0
    positivity
  rw [hP, div_lt_iff₀ hpos]
  -- `3^k n ≠ 2^(m+1)`: 3 divides one side only
  have hne : 3 ^ k * n ≠ 2 ^ (m + 1) := by
    intro h
    have h3 : (3 : ℤ) ∣ 2 ^ (m + 1) := by
      rw [← h]
      exact Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
    have := two_pow_mod_three (m + 1)
    have h0 := Int.emod_eq_zero_of_dvd h3
    split_ifs at this <;> omega
  have h22 : (2 : ℚ) ^ (m + 2) = 2 ^ m * 2 * 2 := by ring
  constructor
  · intro h
    refine ⟨?_, hlt⟩
    have : (2 : ℤ) ^ (m + 1) < 3 ^ k * n := by
      have h' : ((2 ^ (m + 1) : ℤ) : ℚ) < ((3 ^ k * n : ℤ) : ℚ) := by
        push_cast
        rw [pow_succ]
        linarith
      exact_mod_cast h'
    exact this.le
  · rintro ⟨h1, -⟩
    have h1' : (2 : ℤ) ^ (m + 1) < 3 ^ k * n := lt_of_le_of_ne h1 (Ne.symm hne)
    have : ((2 ^ (m + 1) : ℤ) : ℚ) < ((3 ^ k * n : ℤ) : ℚ) := by exact_mod_cast h1'
    push_cast at this
    rw [pow_succ] at this
    linarith

/-! ## E2: `c` as a double-base chain -/

/-- Adding a new smallest position `e`: `c ↦ 3^(#r) 2^e + c`. -/
theorem cS_insert_min {e : ℕ} {r : Finset ℕ} (h : ∀ y ∈ r, e < y) :
    cS (insert e r) = 3 ^ r.card * 2 ^ e + cS r := by
  have he : e ∉ r := fun hm => lt_irrefl _ (h e hm)
  unfold cS
  rw [sum_insert he]
  have h1 : (insert e r).filter (fun y => e < y) = r := by
    ext y
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hy, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, h y hy⟩
  rw [h1]
  congr 1
  apply sum_congr rfl
  intro x hx
  have h2 : (insert e r).filter (fun y => x < y) = r.filter (fun y => x < y) := by
    ext y
    simp only [mem_filter, mem_insert]
    constructor
    · rintro ⟨rfl | hy, hlt⟩
      · exact absurd (h x hx) (not_lt.mpr hlt.le)
      · exact ⟨hy, hlt⟩
    · rintro ⟨hy, hlt⟩
      exact ⟨Or.inr hy, hlt⟩
  rw [h2]

theorem two_pow_dvd_cS {e : ℕ} {r : Finset ℕ} (h : ∀ y ∈ r, e < y) : (2 : ℤ) ^ (e + 1) ∣ cS r := by
  unfold cS
  apply dvd_sum
  intro x hx
  exact Dvd.dvd.mul_left (pow_dvd_pow 2 (h x hx)) _

theorem three_pow_odd (a : ℕ) : (3 : ℤ) ^ a % 2 = 1 :=
  Int.odd_iff.mp (Odd.pow (by decide))

theorem not_two_pow_dvd {a e : ℕ} {D : ℤ} (hD : (2 : ℤ) ^ (e + 1) ∣ D) :
    ¬ (2 : ℤ) ^ (e + 1) ∣ 3 ^ a * 2 ^ e + D := by
  intro h
  have h1 : (2 : ℤ) ^ (e + 1) ∣ 3 ^ a * 2 ^ e := by
    have := dvd_sub h hD
    rwa [add_sub_cancel_right] at this
  rw [pow_succ, mul_comm (3 ^ a)] at h1
  have h2 : (2 : ℤ) ∣ 3 ^ a := (mul_dvd_mul_iff_left (show (2 : ℤ) ^ e ≠ 0 by positivity)).mp h1
  have := three_pow_odd a
  have := Int.emod_eq_zero_of_dvd h2
  omega

/-- The 2-adic valuation of `c` is the lowest position `e_0`. -/
theorem v2_cS {s : Finset ℕ} (hs : s.Nonempty) :
    (2 : ℤ) ^ s.min' hs ∣ cS s ∧ ¬ (2 : ℤ) ^ (s.min' hs + 1) ∣ cS s := by
  set e := s.min' hs
  have hlt : ∀ y ∈ s.erase e, e < y := fun y hy => min'_lt_of_mem_erase_min' s hs hy
  have hD := two_pow_dvd_cS hlt
  rw [← insert_erase (min'_mem s hs), cS_insert_min hlt]
  refine ⟨dvd_add (Dvd.dvd.mul_left (dvd_refl _) _) (dvd_trans (pow_dvd_pow 2 (by omega)) hD),
    not_two_pow_dvd hD⟩

/-- **E2: for fixed `k`, `c` determines the e-sequence.** Two sets of positions of the same size
with the same `c` are equal. -/
theorem cS_inj (s : Finset ℕ) : ∀ t : Finset ℕ, s.card = t.card → cS s = cS t → s = t := by
  induction s using Finset.induction_on_min with
  | empty =>
    intro t hc _
    exact (card_eq_zero.mp hc.symm).symm
  | insert a s h ih =>
    intro t hc hcs
    have ha : a ∉ s := fun hm => lt_irrefl _ (h a hm)
    rw [card_insert_of_notMem ha] at hc
    have ht : t.Nonempty := card_pos.mp (by omega)
    set b := t.min' ht
    have hlt : ∀ y ∈ t.erase b, b < y := fun y hy => min'_lt_of_mem_erase_min' t ht hy
    have hbt : b ∈ t := min'_mem t ht
    have hc' : (t.erase b).card = s.card := by rw [card_erase_of_mem hbt]; omega
    rw [← insert_erase hbt, cS_insert_min hlt, cS_insert_min h, hc'] at hcs
    have hab : a = b := by
      rcases Nat.lt_trichotomy a b with hab | hab | hab
      · exfalso
        have hD := two_pow_dvd_cS h
        apply not_two_pow_dvd (a := s.card) hD
        rw [hcs]
        refine dvd_add (Dvd.dvd.mul_left (pow_dvd_pow 2 hab) _) ?_
        exact dvd_trans (pow_dvd_pow 2 (by omega)) (two_pow_dvd_cS hlt)
      · exact hab
      · exfalso
        have hD := two_pow_dvd_cS hlt
        apply not_two_pow_dvd (a := s.card) hD
        rw [← hcs]
        refine dvd_add (Dvd.dvd.mul_left (pow_dvd_pow 2 hab) _) ?_
        exact dvd_trans (pow_dvd_pow 2 (by omega)) (two_pow_dvd_cS h)
    subst hab
    have hss : cS s = cS (t.erase b) := by linarith
    rw [ih (t.erase b) hc'.symm hss, insert_erase hbt]

/-- `c` alone does not determine `k`: `19 = 3 · 1 + 16 = 9 + 3 · 2 + 4`. -/
example : cS {0, 4} = cS {0, 1, 2} := by decide

/-- **E2, base 2.** For `n` in `realSet k m`, the lowest position `e_0` of its e-sequence is also the
exact power of 2 dividing `n`. -/
theorem v2_real {k m : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : n ∈ realSet k m)
    (hs : (esOf (wordOf n (k + m))).Nonempty) :
    (2 : ℤ) ^ (esOf (wordOf n (k + m))).min' hs ∣ n ∧
      ¬ (2 : ℤ) ^ ((esOf (wordOf n (k + m))).min' hs + 1) ∣ n := by
  obtain ⟨hg, heq⟩ := real_eq hk hn
  set s := esOf (wordOf n (k + m))
  set e := s.min' hs
  have hem : e + 1 ≤ m + 2 := by
    have hadm := (mem_filter.mp hg).1
    simp only [admS, mem_filter, mem_powersetCard] at hadm
    have := mem_range.mp (hadm.1.1 (min'_mem s hs))
    omega
  obtain ⟨hd, hnd⟩ := v2_cS hs
  have h2m : (2 : ℤ) ^ (e + 1) ∣ 2 ^ (m + 2) := pow_dvd_pow 2 hem
  have hcop : IsCoprime ((2 : ℤ) ^ e) (3 ^ k) := IsCoprime.pow ⟨-1, 1, by norm_num⟩
  refine ⟨?_, ?_⟩
  · have : (2 : ℤ) ^ e ∣ 3 ^ k * n := by
      rw [show 3 ^ k * n = 2 ^ (m + 2) - cS s by linarith]
      exact dvd_sub (dvd_trans (pow_dvd_pow 2 (by omega)) h2m) hd
    exact hcop.dvd_of_dvd_mul_left this
  · intro h
    apply hnd
    rw [show cS s = 2 ^ (m + 2) - 3 ^ k * n by linarith]
    exact dvd_sub h2m (Dvd.dvd.mul_left h _)

/-! ## E3: how trajectories enter 4 -/

/-- `(4^j - 1)/3 = 1 + 4 + ... + 4^(j-1) ≡ j (mod 3)`. -/
theorem repunit_four (j : ℕ) : ∃ g : ℤ, 3 * g = 4 ^ j - 1 ∧ g % 3 = (j : ℤ) % 3 := by
  induction j with
  | zero => exact ⟨0, by norm_num, by norm_num⟩
  | succ j ih =>
    obtain ⟨g, hg, hg3⟩ := ih
    refine ⟨4 * g + 1, by rw [pow_succ]; linarith, ?_⟩
    push_cast
    omega

theorem entry_mod_three {x : ℤ} {j : ℕ} (h : 3 * x + 1 = 4 ^ j) : x % 3 = (j : ℤ) % 3 := by
  obtain ⟨g, hg, hg3⟩ := repunit_four j
  have : x = g := by linarith
  rw [this, hg3]

/-- A run of even values is a run of halvings. -/
theorem halvings (n : ℤ) (a : ℕ) :
    ∀ r, (∀ t, a ≤ t → t < a + r → col^[t] n % 2 = 0) → col^[a] n = 2 ^ r * col^[a + r] n := by
  intro r
  induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro h
    rw [ih (fun t h1 h2 => h t h1 (by omega))]
    have he := h (a + r) (by omega) (by omega)
    rw [show a + (r + 1) = (a + r) + 1 by omega, Function.iterate_succ_apply', col_of_even he,
      pow_succ]
    have h2 : col^[a + r] n = 2 * (col^[a + r] n / 2) := by omega
    rw [mul_assoc, ← h2]

/-- Only 1 and 2 reach 1 without passing through 4. -/
theorem reach_one : ∀ (i : ℕ) (n : ℤ), col^[i] n = 1 → (∀ j ≤ i, col^[j] n ≠ 4) → n = 1 ∨ n = 2
  | 0, n, h, _ => Or.inl (by simpa using h)
  | i + 1, n, h, hf => by
    rw [Function.iterate_succ_apply] at h
    have h0 : n ≠ 4 := by simpa using hf 0 (by omega)
    have h1 := reach_one i (col n) h (fun j hj => by
      have := hf (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · rw [col_of_even hn] at h1
      omega
    · rw [col_of_odd hn] at h1
      omega

/-- **E3: the entry into 4.** If `n` is on level `L` and has an odd value before reaching 4, then its
last odd value `x` (at step `i`) satisfies `3x + 1 = 4^j` with `j ≥ 1`, only halvings follow, and
`x ≡ j (mod 3)`; `j ≥ 2` when `n ≥ 3`. -/
theorem entry {L : ℕ} {n : ℤ} (hn : n ∈ level L) (hodd : ∃ i < L, col^[i] n % 2 = 1) :
    ∃ i < L, ∃ j : ℕ, col^[i] n % 2 = 1 ∧ 3 * col^[i] n + 1 = 4 ^ j ∧ 1 ≤ j ∧
      (∀ t, i < t → t < L → col^[t] n % 2 = 0) ∧ col^[i] n % 3 = (j : ℤ) % 3 ∧
      (3 ≤ n → 2 ≤ j) := by
  obtain ⟨h0, h4, hfirst⟩ := mem_level.mp hn
  obtain ⟨i0, hi0, hP0⟩ := hodd
  classical
  set i := Nat.findGreatest (fun i => col^[i] n % 2 = 1) (L - 1) with hi
  have hiL : i ≤ L - 1 := Nat.findGreatest_le _
  have hPi : col^[i] n % 2 = 1 := Nat.findGreatest_spec (P := fun i => col^[i] n % 2 = 1)
    (show i0 ≤ L - 1 by omega) hP0
  have hafter : ∀ t, i < t → t < L → col^[t] n % 2 = 0 := by
    intro t h1 h2
    have := Nat.findGreatest_is_greatest (P := fun i => col^[i] n % 2 = 1) h1 (by omega)
    rcases Int.emod_two_eq_zero_or_one (col^[t] n) with h | h
    · exact h
    · exact absurd h this
  set x := col^[i] n
  have hhalf := halvings n (i + 1) (L - (i + 1)) (fun t h1 h2 => hafter t (by omega) (by omega))
  rw [show i + 1 + (L - (i + 1)) = L by omega, h4, Function.iterate_succ_apply', col_of_odd hPi]
    at hhalf
  have hb : 3 * x + 1 = 2 ^ (L - i + 1) := by
    rw [hhalf, show L - i + 1 = (L - (i + 1)) + 2 by omega, pow_add]
    norm_num
  have hpar : (L - i + 1) % 2 = 0 % 2 := by
    apply parity_of_dvd
    exact ⟨x, by rw [← hb]; ring⟩
  obtain ⟨j, hj⟩ : ∃ j, L - i + 1 = 2 * j := ⟨(L - i + 1) / 2, by omega⟩
  have h4j : 3 * x + 1 = 4 ^ j := by rw [hb, hj, pow_mul]; norm_num
  refine ⟨i, by omega, j, hPi, h4j, by omega, hafter, entry_mod_three h4j, fun h3 => ?_⟩
  by_contra hj2
  have hj1 : j = 1 := by omega
  rw [hj1] at h4j
  have hx1 : x = 1 := by linarith
  rcases reach_one i n hx1 (fun j' hj' => hfirst j' (by omega)) with h | h <;> omega

theorem kOf_eq_zero_of_even (L : ℕ) :
    ∀ x : ℤ, (∀ i < L, col^[i] x % 2 = 0) → kOf (wordOf x L) = 0 := by
  induction L with
  | zero => intro x _; rfl
  | succ L ih =>
    intro x h
    have hx := h 0 (by omega)
    simp only [Function.iterate_zero, id] at hx
    have hp : parity x = E := by simp [parity, hx]
    simp only [wordOf, hp, kOf]
    exact ih (col x) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this)

theorem level_of_real {k m : ℕ} {n : ℤ} (hn : n ∈ realSet k m) : n ∈ level (k + m) := by
  simp only [realSet, mem_filter, mem_Icc] at hn
  exact mem_level.mpr ⟨by omega, hn.2.1, hn.2.2.1⟩

/-- **E3 for `realSet`.** Every `n ≥ 3` that first reaches 4 with `k ≥ 1` odd steps enters 4 through
`x = (4^j - 1)/3` with `j ≥ 2`, and `x ≡ j (mod 3)`. -/
theorem entry_of_real {k m : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : n ∈ realSet k m) :
    ∃ i < k + m, ∃ j : ℕ, col^[i] n % 2 = 1 ∧ 3 * col^[i] n + 1 = 4 ^ j ∧ 2 ≤ j ∧
      (∀ t, i < t → t < k + m → col^[t] n % 2 = 0) ∧ col^[i] n % 3 = (j : ℤ) % 3 := by
  have hlev := level_of_real hn
  have h3 : 3 ≤ n := by
    simp only [realSet, mem_filter, mem_Icc] at hn
    exact hn.1.1
  have hodd : ∃ i < k + m, col^[i] n % 2 = 1 := by
    by_contra hno
    push Not at hno
    have := kOf_eq_zero_of_even (k + m) n (fun i hi => by
      rcases Int.emod_two_eq_zero_or_one (col^[i] n) with h | h
      · exact h
      · exact absurd h (hno i hi))
    simp only [realSet, mem_filter] at hn
    omega
  obtain ⟨i, hi, j, h1, h2, -, h4, h5, h6⟩ := entry hlev hodd
  exact ⟨i, hi, j, h1, h2, h6 h3, h4, h5⟩

open Classical in
/-- **E3: entries `(4^j - 1)/3` with `3 ∣ j` (`j ≥ 1`) are dead.** Such an entry `x` is a multiple of 3, so
every `n` passing through it is `2^i x`, and at most `log2 N + 1` of the `n ≤ N` do. -/
theorem dead_entry {x : ℤ} {j : ℕ} (hx : 3 * x + 1 = 4 ^ j) (hj1 : 1 ≤ j) (hj : 3 ∣ j) (N : ℕ) :
    3 ∣ x ∧ ((Icc (1 : ℤ) N).filter (fun n => ∃ i, col^[i] n = x)).card ≤ Nat.log 2 N + 1 := by
  have h3 : (3 : ℤ) ∣ x := by
    have := entry_mod_three hx
    obtain ⟨q, rfl⟩ := hj
    have h0 : x % 3 = 0 := by rw [this]; omega
    exact Int.dvd_of_emod_eq_zero h0
  refine ⟨h3, ?_⟩
  have hx1 : 1 ≤ x := by
    have : (4 : ℤ) ≤ 4 ^ j := le_self_pow₀ (by norm_num) (by omega)
    omega
  calc ((Icc (1 : ℤ) N).filter (fun n => ∃ i, col^[i] n = x)).card
      ≤ ((range (Nat.log 2 N + 1)).image (fun i => (2 : ℤ) ^ i * x)).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_Icc] at hn
        obtain ⟨⟨-, hnN⟩, i, hi⟩ := hn
        have hnx := chain_of_dvd_three h3 i n hi
        simp only [mem_image, mem_range]
        refine ⟨i, ?_, hnx.symm⟩
        have h2N : (2 : ℤ) ^ i ≤ N := by
          have : (2 : ℤ) ^ i ≤ 2 ^ i * x := le_mul_of_one_le_right (by positivity) hx1
          omega
        have : 2 ^ i ≤ N := by exact_mod_cast h2N
        have := Nat.le_log_of_pow_le (by norm_num) this
        omega
    _ ≤ (range (Nat.log 2 N + 1)).card := card_image_le
    _ = Nat.log 2 N + 1 := card_range _

end Collatz
