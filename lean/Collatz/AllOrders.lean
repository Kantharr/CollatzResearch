import Collatz.Count

/-!
# The C4 error to all orders in m

Sections 2.20, 2.22 and 2.23 of `research_notes.md` (Theorem 3.8 of the note): for fixed `k` the error
`E(k, m) = 3^(k-1) N(k, m) - W(k, m)` is a polynomial in `m` whose coefficients in the basis `C(m, i)` do not depend
on `k`, plus a function of `m` with period `2 * 3^(k-1)`.

The proof here is elementary (no characters). `Ac K l m x` counts the `K`-subsets `s` of `[0, m)` with
`3^l ∣ 2^m x - c(s)`. Deciding whether `m` is in the set gives

    Ac (K+1) (l+1) (m+1) x = Ac (K+1) (l+1) m (2x) + Ac K l m ((2x-1)/3)     (last term only if 3 ∣ 2x - 1).

`Dc l = 3^(l+1) Ac (l+1) - 3^l Ac l` is the part that is new modulo `3^(l+1)`: it sums to 0 over the three lifts of a
class modulo `3^l`. That one property makes every sum over a cycle `x, 2x, 4x, ...` vanish, so nothing resonates.
-/

namespace Collatz

open Finset

/-! ## Functions that sum to zero over lifts -/

/-- `f` has period `3^(l+1)` and sums to 0 over the three lifts of each class modulo `3^l`. -/
structure Lft (l : ℕ) (f : ℤ → ℚ) : Prop where
  per : ∀ x, f (x + 3 ^ (l + 1)) = f x
  sum : ∀ x, f x + f (x + 3 ^ l) + f (x + 2 * 3 ^ l) = 0

theorem Lft.per_mul {l : ℕ} {f : ℤ → ℚ} (h : Lft l f) (x n : ℤ) : f (x + n * 3 ^ (l + 1)) = f x := by
  have hp : Function.Periodic f (3 ^ (l + 1)) := h.per
  simpa using hp.int_mul n x

theorem Lft.sum_unit {l : ℕ} {f : ℤ → ℚ} (h : Lft l f) (x v : ℤ) (hv : ¬ 3 ∣ v) :
    f x + f (x + v * 3 ^ l) + f (x + 2 * v * 3 ^ l) = 0 := by
  have h3 : v % 3 = 1 ∨ v % 3 = 2 := by omega
  have hq := Int.emod_add_mul_ediv v 3
  rcases h3 with h3 | h3 <;> rw [h3] at hq <;> generalize v / 3 = q at hq <;> subst hq
  · have e1 : x + (1 + 3 * q) * 3 ^ l = x + 3 ^ l + q * 3 ^ (l + 1) := by ring
    have e2 : x + 2 * (1 + 3 * q) * 3 ^ l = x + 2 * 3 ^ l + 2 * q * 3 ^ (l + 1) := by ring
    rw [e1, e2, h.per_mul, h.per_mul]
    exact h.sum x
  · have e1 : x + (2 + 3 * q) * 3 ^ l = x + 2 * 3 ^ l + q * 3 ^ (l + 1) := by ring
    have e2 : x + 2 * (2 + 3 * q) * 3 ^ l = x + 3 ^ l + (1 + 2 * q) * 3 ^ (l + 1) := by ring
    rw [e1, e2, h.per_mul, h.per_mul]
    linarith [h.sum x]

theorem Lft.zero (l : ℕ) : Lft l (fun _ => 0) := ⟨fun _ => rfl, fun _ => by norm_num⟩

theorem Lft.sub {l : ℕ} {f g : ℤ → ℚ} (hf : Lft l f) (hg : Lft l g) : Lft l (fun x => f x - g x) :=
  ⟨fun x => by simp only [hf.per, hg.per], fun x => by linarith [hf.sum x, hg.sum x]⟩

theorem Lft.mul {l : ℕ} {f : ℤ → ℚ} (hf : Lft l f) (a : ℚ) : Lft l (fun x => f x * a) :=
  ⟨fun x => by simp only [hf.per], fun x => by linear_combination a * hf.sum x⟩

theorem Lft.fsum {l : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℤ → ℚ} (hf : ∀ i ∈ s, Lft l (f i)) :
    Lft l (fun x => ∑ i ∈ s, f i x) :=
  ⟨fun x => sum_congr rfl (fun i hi => (hf i hi).per x), fun x => by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_eq_zero (fun i hi => (hf i hi).sum x)⟩

theorem not_three_dvd_two_pow (i : ℕ) : ¬ (3 : ℤ) ∣ 2 ^ i := fun h => by
  have := Int.Prime.dvd_pow' (p := 3) (by norm_num) h
  omega

theorem Lft.comp_two_pow {l : ℕ} {f : ℤ → ℚ} (hf : Lft l f) (i : ℕ) : Lft l (fun x => f (2 ^ i * x)) :=
  ⟨fun x => by
    show f (2 ^ i * (x + 3 ^ (l + 1))) = _
    rw [mul_add, hf.per_mul], fun x => by
    have := hf.sum_unit (2 ^ i * x) (2 ^ i) (not_three_dvd_two_pow i)
    simp only [mul_add]
    rw [show (2 : ℤ) ^ i * (2 * 3 ^ l) = 2 * 2 ^ i * 3 ^ l by ring]
    exact this⟩

/-- The step down the walk: `3 f((2x-1)/3)` if `3 ∣ 2x - 1`, else 0. -/
def stp (f : ℤ → ℚ) (x : ℤ) : ℚ := if (3 : ℤ) ∣ 2 * x - 1 then 3 * f ((2 * x - 1) / 3) else 0

theorem stp_of_dvd (f : ℤ → ℚ) {x : ℤ} (h : (3 : ℤ) ∣ x) : stp f x = 0 := by
  rw [stp, ite_eq_right]
  omega

theorem stp_sub (f g : ℤ → ℚ) (x : ℤ) : stp (fun y => f y - g y) x = stp f x - stp g x := by
  unfold stp
  split_ifs <;> ring

theorem Lft.stp {l : ℕ} {f : ℤ → ℚ} (hf : Lft l f) : Lft (l + 1) (stp f) := by
  constructor
  · intro x
    unfold Collatz.stp
    have e : 2 * (x + 3 ^ (l + 1 + 1)) - 1 = 2 * x - 1 + 3 * (2 * 3 ^ (l + 1)) := by ring
    rw [e, Int.add_mul_ediv_left _ _ (by norm_num), hf.per_mul]
    simp only [dvd_add_left (dvd_mul_right (3 : ℤ) _)]
  · intro x
    unfold Collatz.stp
    have e1 : 2 * (x + 3 ^ (l + 1)) - 1 = 2 * x - 1 + 3 * (2 * 3 ^ l) := by ring
    have e2 : 2 * (x + 2 * 3 ^ (l + 1)) - 1 = 2 * x - 1 + 3 * (2 * 2 * 3 ^ l) := by ring
    rw [e1, e2, Int.add_mul_ediv_left _ _ (by norm_num), Int.add_mul_ediv_left _ _ (by norm_num)]
    simp only [dvd_add_left (dvd_mul_right (3 : ℤ) _)]
    split_ifs
    · linear_combination 3 * hf.sum_unit ((2 * x - 1) / 3) 2 (by norm_num)
    · norm_num

/-! ## Sums over a cycle -/

/-- `2^(2 * 3^l) = 1 + 3^(l+1) u` with `3 ∤ u`. -/
theorem two_pow_cycle : ∀ l : ℕ, ∃ u : ℤ, (2 : ℤ) ^ (2 * 3 ^ l) = 1 + 3 ^ (l + 1) * u ∧ ¬ 3 ∣ u
  | 0 => ⟨1, by norm_num, by norm_num⟩
  | l + 1 => by
    obtain ⟨u, hu, h3⟩ := two_pow_cycle l
    refine ⟨u + 3 ^ (l + 1) * u ^ 2 + 3 ^ (2 * l + 1) * u ^ 3, ?_, ?_⟩
    · rw [show 2 * 3 ^ (l + 1) = 2 * 3 ^ l * 3 by ring, pow_mul, hu]
      ring
    · intro h
      apply h3
      have h1 : (3 : ℤ) ∣ 3 ^ (l + 1) * u ^ 2 := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
      have h2 : (3 : ℤ) ∣ 3 ^ (2 * l + 1) * u ^ 3 := Dvd.dvd.mul_right (dvd_pow_self 3 (by omega)) _
      omega

theorem triple_zero {l : ℕ} {f : ℤ → ℚ} (hf : Lft (l + 1) f) (hz : ∀ x, (3 : ℤ) ∣ x → f x = 0) (w : ℤ) :
    f w + f (2 ^ (2 * 3 ^ l) * w) + f (2 ^ (2 * (2 * 3 ^ l)) * w) = 0 := by
  obtain ⟨u, hu, h3⟩ := two_pow_cycle l
  by_cases hw : (3 : ℤ) ∣ w
  · rw [hz w hw, hz _ (Dvd.dvd.mul_left hw _), hz _ (Dvd.dvd.mul_left hw _)]
    norm_num
  · have hv : ¬ (3 : ℤ) ∣ u * w := fun h => by
      rcases Int.Prime.dvd_mul' (p := 3) (by norm_num) h with h | h
      · exact h3 h
      · exact hw h
    have e1 : (2 : ℤ) ^ (2 * 3 ^ l) * w = w + u * w * 3 ^ (l + 1) := by rw [hu]; ring
    have e2 : (2 : ℤ) ^ (2 * (2 * 3 ^ l)) * w =
        w + 2 * (u * w) * 3 ^ (l + 1) + 3 ^ l * u ^ 2 * w * 3 ^ (l + 1 + 1) := by
      rw [show 2 * (2 * 3 ^ l) = 2 * 3 ^ l * 2 by ring, pow_mul, hu]
      ring
    rw [e1, e2, hf.per_mul]
    exact hf.sum_unit w (u * w) hv

/-- **No resonance.** The sum of `H (n+i) (2^(L-1-i) x)` over `i < L = 2 * 3^(l+1)` is 0 when every `H n` sums to 0
over lifts modulo `3^(l+2)`, vanishes on the multiples of 3, and `H` has period `2 * 3^l` in `n`. -/
theorem cycle_sum {l : ℕ} {H : ℕ → ℤ → ℚ} (hH : ∀ n, Lft (l + 1) (H n))
    (hz : ∀ n x, (3 : ℤ) ∣ x → H n x = 0) (hp : ∀ n x, H (n + 2 * 3 ^ l) x = H n x) (n : ℕ) (x : ℤ) :
    ∑ i ∈ range (2 * 3 ^ (l + 1)), H (n + i) (2 ^ (2 * 3 ^ (l + 1) - 1 - i) * x) = 0 := by
  set B := 2 * 3 ^ l with hB
  have hL : 2 * 3 ^ (l + 1) = B + B + B := by rw [hB]; ring
  rw [hL, sum_range_add, sum_range_add, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_eq_zero
  intro i hi
  have hi := mem_range.mp hi
  have p1 : ∀ y, H (n + (B + i)) y = H (n + i) y := fun y => by
    rw [show n + (B + i) = n + i + B by omega, hp]
  have p2 : ∀ y, H (n + (B + B + i)) y = H (n + i) y := fun y => by
    rw [show n + (B + B + i) = n + i + B + B by omega, hp, hp]
  rw [p1, p2]
  have t := triple_zero (hH (n + i)) (hz (n + i)) (2 ^ (B - 1 - i) * x)
  rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, ← hB] at t
  rw [show B + B + B - 1 - i = 2 * B + (B - 1 - i) by omega,
    show B + B + B - 1 - (B + i) = B + (B - 1 - i) by omega,
    show B + B + B - 1 - (B + B + i) = B - 1 - i by omega]
  linarith

theorem orbit_sum {l : ℕ} {f : ℤ → ℚ} (hf : Lft (l + 1) f) (hz : ∀ x, (3 : ℤ) ∣ x → f x = 0) (x : ℤ) :
    ∑ i ∈ range (2 * 3 ^ (l + 1)), f (2 ^ i * x) = 0 := by
  rw [← cycle_sum (H := fun _ => f) (fun _ => hf) (fun _ => hz) (fun _ _ => rfl) 0 x]
  exact (sum_range_reflect (fun i => f (2 ^ i * x)) _).symm

theorem two_pow_per {l : ℕ} {f : ℤ → ℚ} (hf : Lft l f) (x : ℤ) : f (2 ^ (2 * 3 ^ l) * x) = f x := by
  obtain ⟨u, hu, -⟩ := two_pow_cycle l
  rw [hu, show (1 + 3 ^ (l + 1) * u) * x = x + u * x * 3 ^ (l + 1) by ring, hf.per_mul]

/-- The solution of `g(x) - g(2x) = r(x)` with sum 0 over the cycle. -/
def slv (L : ℕ) (r : ℤ → ℚ) (x : ℤ) : ℚ := ∑ i ∈ range L, r (2 ^ i * x) * (-(i : ℚ) / L)

theorem slv_eq {l : ℕ} {r : ℤ → ℚ} (hr : Lft (l + 1) r) (hz : ∀ x, (3 : ℤ) ∣ x → r x = 0) (x : ℤ) :
    slv (2 * 3 ^ (l + 1)) r x - slv (2 * 3 ^ (l + 1)) r (2 * x) = r x := by
  have h0 := orbit_sum hr hz x
  have hper := two_pow_per hr x
  have hLpos : 0 < 2 * 3 ^ (l + 1) := by positivity
  generalize 2 * 3 ^ (l + 1) = L at *
  have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hLpos.ne'
  have e : ∀ i : ℕ, r (2 ^ i * (2 * x)) = r (2 ^ (i + 1) * x) := fun i => by
    congr 1
    ring
  have key : ∀ n : ℕ, ∑ i ∈ range n, r (2 ^ i * x) * (-(i : ℚ) / L) -
      ∑ i ∈ range n, r (2 ^ (i + 1) * x) * (-(i : ℚ) / L) =
      (r x - ∑ i ∈ range n, r (2 ^ i * x)) / L + r (2 ^ n * x) * ((n : ℚ) - 1) / L := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [sum_range_succ, sum_range_succ, sum_range_succ]
      push_cast
      linear_combination ih
  unfold slv
  simp only [e]
  rw [key, h0, hper]
  field_simp
  ring

theorem Lft.slv {l : ℕ} {r : ℤ → ℚ} (hr : Lft l r) (L : ℕ) : Lft l (slv L r) :=
  Lft.fsum _ (fun i _ => (hr.comp_two_pow i).mul _)

/-! ## The coefficients -/

/-- `cf j l`: the coefficient of `C(m, K - j)` in `Dc l`. For `l = 0` explicit; for `l + 1` the solution of
`g(x) - g(2x) = 3 cf (j-1) l ((2x-1)/3) - cf (j-1) (l+1) x`. It does not depend on `K`. -/
def cf : ℕ → ℕ → ℤ → ℚ
  | 0, 0 => fun x => if (3 : ℤ) ∣ x then -1 else 1 / 2
  | j + 1, 0 => fun x => if (3 : ℤ) ∣ x then 0 else (if x % 3 = 1 then 3 / 2 else -3 / 2) * (-1 / 2) ^ (j + 1)
  | 0, _ + 1 => fun _ => 0
  | j + 1, l + 1 => slv (2 * 3 ^ (l + 1)) (fun x => stp (cf j l) x - cf j (l + 1) x)

theorem cf_zero_of_dvd : ∀ (j l : ℕ) (x : ℤ), (3 : ℤ) ∣ x → cf j (l + 1) x = 0
  | 0, _, _, _ => rfl
  | j + 1, l, x, hx => by
    simp only [cf, slv]
    apply sum_eq_zero
    intro i _
    have h : (3 : ℤ) ∣ 2 ^ i * x := Dvd.dvd.mul_left hx _
    rw [stp_of_dvd _ h, cf_zero_of_dvd j l _ h]
    ring

theorem cf_lft_zero : ∀ j : ℕ, Lft 0 (cf j 0)
  | 0 => by
    constructor
    · intro x
      simp only [cf]
      have : (3 : ℤ) ∣ x + 3 ^ (0 + 1) ↔ (3 : ℤ) ∣ x := by omega
      simp only [this]
    · intro x
      simp only [cf, pow_zero]
      split_ifs <;> first | omega | ring
  | j + 1 => by
    constructor
    · intro x
      simp only [cf]
      have h1 : (3 : ℤ) ∣ x + 3 ^ (0 + 1) ↔ (3 : ℤ) ∣ x := by omega
      have h2 : (x + 3 ^ (0 + 1)) % 3 = x % 3 := by omega
      simp only [h1, h2]
    · intro x
      simp only [cf, pow_zero]
      split_ifs <;> first | omega | ring

theorem cf_lft : ∀ j l : ℕ, Lft l (cf j l)
  | j, 0 => cf_lft_zero j
  | 0, _ + 1 => Lft.zero _
  | j + 1, l + 1 => ((cf_lft j l).stp.sub (cf_lft j (l + 1))).slv _

theorem cf_succ (j l : ℕ) (x : ℤ) :
    cf (j + 1) (l + 1) x - cf (j + 1) (l + 1) (2 * x) = stp (cf j l) x - cf j (l + 1) x :=
  slv_eq ((cf_lft j l).stp.sub (cf_lft j (l + 1)))
    (fun y hy => by rw [stp_of_dvd _ hy, cf_zero_of_dvd j l y hy, sub_zero]) x

/-- `cf j l = 0` for `j < l`: level `l` starts at order `l`. -/
theorem cf_eq_zero : ∀ (j l : ℕ) (x : ℤ), j < l → cf j l x = 0
  | 0, _ + 1, _, _ => rfl
  | j + 1, l + 1, x, h => by
    simp only [cf, slv]
    apply sum_eq_zero
    intro i _
    have h1 : stp (cf j l) (2 ^ i * x) = 0 := by
      unfold stp
      rw [cf_eq_zero j l _ (by omega)]
      simp
    rw [h1, cf_eq_zero j (l + 1) _ (by omega)]
    ring

/-! ## The polynomial part -/

/-- `∑ j ≤ K, c j x * C(m, K - j)`. -/
def pl (c : ℕ → ℤ → ℚ) (K m : ℕ) (x : ℤ) : ℚ := ∑ j ∈ range (K + 1), c j x * (m.choose (K - j) : ℚ)

theorem pl_step (c : ℕ → ℤ → ℚ) (h : ℕ → ℚ) (K m : ℕ) (x : ℤ) (h0 : c 0 (2 * x) = c 0 x)
    (hs : ∀ j, c (j + 1) x - c (j + 1) (2 * x) + c j x = h j) :
    pl c (K + 1) (m + 1) x = pl c (K + 1) m (2 * x) + ∑ j ∈ range (K + 1), h j * (m.choose (K - j) : ℚ) := by
  unfold pl
  rw [sum_range_succ' _ (K + 1), sum_range_succ' _ (K + 1), h0]
  simp only [← hs, Nat.add_sub_add_right, Nat.sub_zero]
  rw [Nat.choose_succ_succ' m K]
  have e : ∑ j ∈ range (K + 1), c (j + 1) x * ((m + 1).choose (K - j) : ℚ) + c 0 x * (m.choose K : ℚ) =
      ∑ j ∈ range (K + 1), c (j + 1) x * (m.choose (K - j) : ℚ) +
        ∑ j ∈ range (K + 1), c j x * (m.choose (K - j) : ℚ) := by
    rw [sum_range_succ' (fun j => c j x * (m.choose (K - j) : ℚ)) K, sum_range_succ _ K, sum_range_succ _ K]
    have : ∀ j ∈ range K, c (j + 1) x * ((m + 1).choose (K - j) : ℚ) =
        c (j + 1) x * (m.choose (K - j) : ℚ) + c (j + 1) x * (m.choose (K - (j + 1)) : ℚ) := by
      intro j hj
      have := mem_range.mp hj
      rw [show K - j = K - (j + 1) + 1 by omega, Nat.choose_succ_succ']
      push_cast
      ring
    rw [sum_congr rfl this, sum_add_distrib]
    simp
    ring
  have e2 : ∑ j ∈ range (K + 1), (c (j + 1) x - c (j + 1) (2 * x) + c j x) * (m.choose (K - j) : ℚ) =
      ∑ j ∈ range (K + 1), c (j + 1) x * (m.choose (K - j) : ℚ) -
        ∑ j ∈ range (K + 1), c (j + 1) (2 * x) * (m.choose (K - j) : ℚ) +
          ∑ j ∈ range (K + 1), c j x * (m.choose (K - j) : ℚ) := by
    rw [← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun j _ => by ring)
  rw [e2]
  push_cast
  linear_combination e

/-! ## The counts -/

/-- The number of `K`-subsets `s` of `[0, m)` with `3^l ∣ 2^m x - c(s)`. -/
def Ac (K l m : ℕ) (x : ℤ) : ℕ :=
  ((powersetCard K (range m)).filter (fun s => (3 : ℤ) ^ l ∣ 2 ^ m * x - cS s)).card

theorem Ac_level_zero (K m : ℕ) (x : ℤ) : Ac K 0 m x = m.choose K := by
  simp [Ac, card_powersetCard]

theorem Ac_succ (K l m : ℕ) (x : ℤ) :
    Ac (K + 1) (l + 1) (m + 1) x =
      Ac (K + 1) (l + 1) m (2 * x) + if (3 : ℤ) ∣ 2 * x - 1 then Ac K l m ((2 * x - 1) / 3) else 0 := by
  unfold Ac
  rw [range_add_one, powersetCard_succ_insert notMem_range_self, filter_union, card_union_of_disjoint]
  · congr 1
    · congr 1
      apply filter_congr
      intro s _
      rw [show (2 : ℤ) ^ (m + 1) * x = 2 ^ m * (2 * x) by ring]
    · rw [filter_image, card_image_of_injOn]
      · split_ifs with h
        · obtain ⟨z, hz⟩ := h
          rw [hz, Int.mul_ediv_cancel_left _ (by norm_num)]
          congr 1
          apply filter_congr
          intro s hs
          have hlt : ∀ y ∈ s, y < m := fun y hy => mem_range.mp ((mem_powersetCard.mp hs).1 hy)
          rw [cS_insert hlt, show (2 : ℤ) ^ (m + 1) * x - (2 ^ m + 3 * cS s) = 3 * (2 ^ m * z - cS s) by
            linear_combination (2 : ℤ) ^ m * hz, pow_succ', Int.mul_dvd_mul_iff_left (by norm_num)]
        · rw [card_eq_zero, filter_eq_empty_iff]
          intro s hs hd
          have hlt : ∀ y ∈ s, y < m := fun y hy => mem_range.mp ((mem_powersetCard.mp hs).1 hy)
          rw [cS_insert hlt] at hd
          have h3 : (3 : ℤ) ∣ 2 ^ (m + 1) * x - (2 ^ m + 3 * cS s) := dvd_trans (dvd_pow_self 3 (by omega)) hd
          have h4 : (3 : ℤ) ∣ 2 ^ m * (2 * x - 1) := by
            have := dvd_add h3 (dvd_mul_right 3 (cS s))
            rwa [show (2 : ℤ) ^ (m + 1) * x - (2 ^ m + 3 * cS s) + 3 * cS s = 2 ^ m * (2 * x - 1) by ring] at this
          rcases Int.Prime.dvd_mul' (p := 3) (by norm_num) h4 with h5 | h5
          · exact not_three_dvd_two_pow m h5
          · exact h h5
      · intro a ha b hb hab
        have ha' := (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp ha)).1).1
        have hb' := (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hb)).1).1
        have na : m ∉ a := fun h => notMem_range_self (ha' h)
        have nb : m ∉ b := fun h => notMem_range_self (hb' h)
        have hab' : insert m a = insert m b := hab
        rw [← erase_insert na, hab', erase_insert nb]
  · apply disjoint_filter_filter
    rw [disjoint_left]
    intro s hs hs'
    obtain ⟨t, _, rfl⟩ := mem_image.mp hs'
    exact notMem_range_self ((mem_powersetCard.mp hs).1 (mem_insert_self m t))

/-- The three lifts of a class modulo `3^l` share its count. -/
theorem Ac_lifts (K l m : ℕ) (x : ℤ) :
    Ac K (l + 1) m x + Ac K (l + 1) m (x + 3 ^ l) + Ac K (l + 1) m (x + 2 * 3 ^ l) = Ac K l m x := by
  unfold Ac
  simp only [card_filter]
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  have h2 := not_three_dvd_two_pow m
  by_cases h : (3 : ℤ) ^ l ∣ 2 ^ m * x - cS s
  · rw [ite_eq_left h]
    obtain ⟨d, hd⟩ := h
    have hp : (3 : ℤ) ^ l ≠ 0 := by positivity
    have e0 : (3 : ℤ) ^ (l + 1) ∣ 2 ^ m * x - cS s ↔ (3 : ℤ) ∣ d := by
      rw [hd, pow_succ, Int.mul_dvd_mul_iff_left hp]
    have e1 : (3 : ℤ) ^ (l + 1) ∣ 2 ^ m * (x + 3 ^ l) - cS s ↔ (3 : ℤ) ∣ d + 2 ^ m := by
      rw [show (2 : ℤ) ^ m * (x + 3 ^ l) - cS s = 3 ^ l * (d + 2 ^ m) by linear_combination hd, pow_succ,
        Int.mul_dvd_mul_iff_left hp]
    have e2 : (3 : ℤ) ^ (l + 1) ∣ 2 ^ m * (x + 2 * 3 ^ l) - cS s ↔ (3 : ℤ) ∣ d + 2 * 2 ^ m := by
      rw [show (2 : ℤ) ^ m * (x + 2 * 3 ^ l) - cS s = 3 ^ l * (d + 2 * 2 ^ m) by linear_combination hd, pow_succ,
        Int.mul_dvd_mul_iff_left hp]
    simp only [e0, e1, e2]
    clear e0 e1 e2 hd
    generalize (2 : ℤ) ^ m = t at h2 ⊢
    have ht : t % 3 = 1 ∨ t % 3 = 2 := by omega
    have hd3 : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
    rcases ht with ht | ht <;> rcases hd3 with hd3 | hd3 | hd3 <;> split_ifs <;> omega
  · rw [ite_eq_right h, ite_eq_right, ite_eq_right, ite_eq_right]
    · intro h'
      apply h
      have := dvd_sub (dvd_trans (pow_dvd_pow 3 (by omega : l ≤ l + 1)) h') (dvd_mul_left ((3 : ℤ) ^ l) (2 ^ m * 2))
      rwa [show (2 : ℤ) ^ m * (x + 2 * 3 ^ l) - cS s - 2 ^ m * 2 * 3 ^ l = 2 ^ m * x - cS s by ring] at this
    · intro h'
      apply h
      have := dvd_sub (dvd_trans (pow_dvd_pow 3 (by omega : l ≤ l + 1)) h') (dvd_mul_left ((3 : ℤ) ^ l) (2 ^ m))
      rwa [show (2 : ℤ) ^ m * (x + 3 ^ l) - cS s - 2 ^ m * 3 ^ l = 2 ^ m * x - cS s by ring] at this
    · exact fun h' => h (dvd_trans (pow_dvd_pow 3 (by omega : l ≤ l + 1)) h')

theorem Ac_per (K l m : ℕ) (x : ℤ) {n : ℤ} (hn : (3 : ℤ) ^ l ∣ n) : Ac K l m (x + n) = Ac K l m x := by
  unfold Ac
  congr 1
  apply filter_congr
  intro s _
  rw [show (2 : ℤ) ^ m * (x + n) - cS s = 2 ^ m * x - cS s + 2 ^ m * n by ring]
  exact dvd_add_left (Dvd.dvd.mul_left hn _)

/-- The part of the count that is new modulo `3^(l+1)`. -/
def Dc (l K m : ℕ) (x : ℤ) : ℚ := 3 ^ (l + 1) * (Ac K (l + 1) m x : ℚ) - 3 ^ l * (Ac K l m x : ℚ)

theorem Dc_lft (l K m : ℕ) : Lft l (Dc l K m) := by
  constructor
  · intro x
    unfold Dc
    rw [Ac_per _ _ _ _ (dvd_refl _), Ac_per _ _ _ _ (pow_dvd_pow 3 (by omega))]
  · intro x
    unfold Dc
    have h := Ac_lifts K l m x
    have hq : (Ac K (l + 1) m x : ℚ) + Ac K (l + 1) m (x + 3 ^ l) + Ac K (l + 1) m (x + 2 * 3 ^ l) =
        Ac K l m x := by exact_mod_cast h
    rw [Ac_per K l m x (dvd_refl _), Ac_per K l m x (dvd_mul_left _ 2)]
    rw [pow_succ]
    linear_combination (3 : ℚ) ^ l * 3 * hq

theorem Dc_zero_step (K m : ℕ) (x : ℤ) :
    Dc 0 (K + 1) (m + 1) x =
      Dc 0 (K + 1) m (2 * x) + ((if (3 : ℤ) ∣ 2 * x - 1 then 3 else 0) - 1) * (m.choose K : ℚ) := by
  unfold Dc
  rw [Ac_succ]
  simp only [Ac_level_zero]
  rw [Nat.choose_succ_succ' m K]
  split_ifs <;> push_cast <;> ring

theorem Dc_step (l K m : ℕ) (x : ℤ) :
    Dc (l + 1) (K + 1) (m + 1) x = Dc (l + 1) (K + 1) m (2 * x) + stp (Dc l K m) x := by
  unfold Dc stp
  rw [Ac_succ, Ac_succ]
  split_ifs <;> push_cast <;> ring

/-! ## The remainder is periodic -/

/-- What is left of `Dc l` after its polynomial part. -/
def Qc (l K m : ℕ) (x : ℤ) : ℚ := Dc l K m x - pl (fun j => cf j l) K m x

theorem Qc_lft (l K m : ℕ) : Lft l (Qc l K m) :=
  (Dc_lft l K m).sub (Lft.fsum _ (fun j _ => (cf_lft j l).mul _))

theorem Qc_zero_step (K m : ℕ) (x : ℤ) : Qc 0 (K + 1) (m + 1) x = Qc 0 (K + 1) m (2 * x) := by
  unfold Qc
  rw [Dc_zero_step, pl_step _ (fun j => if j = 0 then (if (3 : ℤ) ∣ 2 * x - 1 then 3 else 0) - 1 else 0)]
  · rw [sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
    simp only [ite_true, Nat.sub_zero]
    ring
  · simp only [cf]
    have : (3 : ℤ) ∣ 2 * x ↔ (3 : ℤ) ∣ x := by omega
    simp only [this]
  · intro j
    cases j with
    | zero =>
      simp only [cf, ite_true]
      split_ifs <;> first | omega | norm_num
    | succ j =>
      simp only [cf]
      rw [ite_eq_right (Nat.succ_ne_zero j)]
      split_ifs <;> first | omega | ring

theorem Qc_step (l K m : ℕ) (x : ℤ) :
    Qc (l + 1) (K + 1) (m + 1) x = Qc (l + 1) (K + 1) m (2 * x) + stp (Qc l K m) x := by
  unfold Qc
  rw [Dc_step, pl_step _ (fun j => stp (cf j l) x)]
  · rw [stp_sub]
    have : ∑ j ∈ range (K + 1), stp (cf j l) x * (m.choose (K - j) : ℚ) =
        stp (fun y => pl (fun j => cf j l) K m y) x := by
      unfold stp pl
      split_ifs
      · rw [mul_sum]
        exact sum_congr rfl (fun j _ => by ring)
      · simp
    rw [this]
    ring
  · rfl
  · intro j
    linear_combination cf_succ j l x

theorem Qc_iter (l K m n : ℕ) (x : ℤ) :
    Qc (l + 1) (K + 1) (m + n) x =
      Qc (l + 1) (K + 1) m (2 ^ n * x) + ∑ i ∈ range n, stp (Qc l K (m + i)) (2 ^ (n - 1 - i) * x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [← add_assoc, Qc_step, ih, sum_range_succ]
    have e : (2 : ℤ) ^ (n + 1) * x = 2 ^ n * (2 * x) := by ring
    rw [e, show n + 1 - 1 - n = 0 by omega, pow_zero, one_mul, add_assoc]
    congr 2
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    congr 1
    rw [show n + 1 - 1 - i = n - 1 - i + 1 by omega]
    ring

/-- **The remainder at level `l` has period `2 * 3^l` in `m`.** -/
theorem Qc_periodic : ∀ (l K : ℕ), l < K → ∀ (m : ℕ) (x : ℤ), Qc l K (m + 2 * 3 ^ l) x = Qc l K m x
  | 0, K + 1, _, m, x => by
    rw [show m + 2 * 3 ^ 0 = m + 1 + 1 by norm_num, Qc_zero_step, Qc_zero_step]
    have := two_pow_per (Qc_lft 0 (K + 1) m) x
    rwa [show (2 : ℤ) ^ (2 * 3 ^ 0) * x = 2 * (2 * x) by ring] at this
  | l + 1, K + 1, h, m, x => by
    rw [Qc_iter, two_pow_per (Qc_lft (l + 1) (K + 1) m),
      cycle_sum (H := fun n => stp (Qc l K n)) (fun n => (Qc_lft l K n).stp) (fun n y hy => stp_of_dvd _ hy), add_zero]
    intro n y
    have := funext (fun z => Qc_periodic l K (by omega) n z)
    show stp (Qc l K (n + 2 * 3 ^ l)) y = stp (Qc l K n) y
    rw [show Qc l K (n + 2 * 3 ^ l) = Qc l K n from this]

/-! ## Back to `N(k, m)` and `W(k, m)` -/

theorem Ac_eq_filter {k m : ℕ} (l : ℕ) (hl : 1 ≤ l) (hk : 1 ≤ k) :
    Ac k l m 4 = ((admS k m).filter (fun s => (3 : ℤ) ^ l ∣ 2 ^ (m + 2) - cS s)).card := by
  unfold Ac
  congr 1
  ext s
  simp only [mem_filter, admS, mem_powersetCard]
  rw [show (2 : ℤ) ^ m * 4 = 2 ^ (m + 2) by ring]
  constructor
  · rintro ⟨⟨hsub, hcard⟩, hd⟩
    have hne : s.Nonempty := card_pos.mp (by omega)
    have he := max'_mem s hne
    have hmax : ∀ y ∈ s, y ≤ s.max' hne := fun y hy => le_max' _ y hy
    have a := dvd_add (dvd_trans (dvd_pow_self 3 (by omega : l ≠ 0)) hd) (cS_mod_three he hmax)
    rw [show (2 : ℤ) ^ (m + 2) - cS s + (cS s - 2 ^ s.max' hne) = 2 ^ (m + 2) - 2 ^ s.max' hne by ring] at a
    have hpar := parity_of_dvd a
    have hem := mem_range.mp (hsub he)
    refine ⟨⟨⟨fun y hy => ?_, hcard⟩, _, he, hmax, by omega⟩, hd⟩
    have := hmax y hy
    exact mem_range.mpr (by omega)
  · rintro ⟨⟨⟨hsub, hcard⟩, _⟩, hd⟩
    refine ⟨⟨fun y hy => ?_, hcard⟩, hd⟩
    have := mem_range.mp (hsub hy)
    exact mem_range.mpr (by omega)

theorem Ac_eq_Nc {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : Ac k k m 4 = Nc k m := Ac_eq_filter k hk hk

theorem Ac_eq_Wc {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : Ac k 1 m 4 = Wc k m := by
  rw [Ac_eq_filter 1 (le_refl 1) hk, Wc]
  congr 1
  apply filter_true_of_mem
  intro s hs
  simp only [admS, mem_filter] at hs
  obtain ⟨-, e, he, hmax, hpar⟩ := hs
  have h1 := cS_mod_three he hmax
  have h2 := two_pow_mod_three (m + 2)
  have h3 := two_pow_mod_three e
  rw [show (m + 2) % 2 = e % 2 by omega] at h2
  rw [← h3] at h2
  rw [pow_one]
  generalize (2 : ℤ) ^ (m + 2) = a at *
  generalize (2 : ℤ) ^ e = b at *
  omega

/-- **The constants** `gam i`; the note calls them `γ_i`. -/
def gam (i : ℕ) : ℚ := (∑ l ∈ range (i + 1), cf (i + 1) (l + 1) 4) / 3

/-- The error `E(k, m) = 3^(k-1) N(k, m) - W(k, m)`. -/
def Ec (k m : ℕ) : ℚ := 3 ^ (k - 1) * (Nc k m : ℚ) - Wc k m

/-- The periodic part. -/
def pk (k m : ℕ) : ℚ :=
  (∑ l ∈ range (k - 1), (Qc (l + 1) k m 4 + cf k (l + 1) 4)) / 3

theorem Ec_eq_sum {k : ℕ} (hk : 1 ≤ k) (m : ℕ) : Ec k m = (∑ l ∈ range (k - 1), Dc (l + 1) k m 4) / 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := sum_range_sub (fun l => (3 : ℚ) ^ (l + 1) * (Ac (n + 1) (l + 1) m 4 : ℚ)) n
  simp only [Nat.add_sub_cancel, Dc, Ec]
  rw [h, Ac_eq_Nc hk, zero_add, Ac_eq_Wc hk]
  ring

/-- **Theorem 3.8, before evaluating `γ_0`.** -/
theorem Ec_eq {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Ec k m = ∑ i ∈ range (k - 1), gam i * (m.choose (k - 1 - i) : ℚ) + pk k m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Ec_eq_sum hk]
  simp only [Nat.add_sub_cancel, pk]
  have h1 : ∀ l ∈ range n, Dc (l + 1) (n + 1) m 4 =
      ∑ i ∈ range n, cf (i + 1) (l + 1) 4 * (m.choose (n - i) : ℚ) +
        (Qc (l + 1) (n + 1) m 4 + cf (n + 1) (l + 1) 4) := by
    intro l _
    have : pl (fun j => cf j (l + 1)) (n + 1) m 4 =
        ∑ i ∈ range n, cf (i + 1) (l + 1) 4 * (m.choose (n - i) : ℚ) + cf (n + 1) (l + 1) 4 := by
      unfold pl
      rw [sum_range_succ', sum_range_succ]
      simp [cf]
    unfold Qc
    rw [this]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, sum_comm, add_div, sum_div]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  rw [gam, ← sum_mul]
  have : ∑ l ∈ range n, cf (i + 1) (l + 1) 4 = ∑ l ∈ range (i + 1), cf (i + 1) (l + 1) 4 := by
    symm
    apply sum_subset (range_subset_range.mpr (by omega))
    intro l _ hl
    exact cf_eq_zero _ _ _ (by have := mt mem_range.mpr hl; omega)
  rw [this]
  ring

theorem pk_periodic (k m : ℕ) : pk k (m + 2 * 3 ^ (k - 1)) = pk k m := by
  unfold pk
  congr 1
  apply sum_congr rfl
  intro l hl
  have hl := mem_range.mp hl
  congr 1
  have hp : Function.Periodic (fun m => Qc (l + 1) k m 4) (2 * 3 ^ (l + 1)) :=
    fun m => Qc_periodic (l + 1) k (by omega) m 4
  have := hp.nat_mul (3 ^ (k - 1 - (l + 1))) m
  simp only [Nat.cast_id] at this
  rwa [show 3 ^ (k - 1 - (l + 1)) * (2 * 3 ^ (l + 1)) = 2 * 3 ^ (k - 1) by
    rw [mul_left_comm, ← pow_add]; congr 2; omega] at this

theorem gam_zero : gam 0 = 0 := by decide +kernel

theorem gam_one : gam 1 = -2 / 3 := by decide +kernel

/-- **Theorem 3.8 for `N` and `W`.** For `k ≥ 2` and every `m`,
`3^(k-1) N(k, m) - W(k, m) = γ_1 C(m, k-2) + ... + γ_(k-2) C(m, 1) + p_k(m)`. -/
theorem all_orders {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    3 ^ (k - 1) * (Nc k m : ℚ) - Wc k m =
      ∑ i ∈ range (k - 2), gam (i + 1) * (m.choose (k - 2 - i) : ℚ) + pk k m := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have h := Ec_eq (by omega : 1 ≤ n + 2) m
  simp only [Ec, show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h ⊢
  rw [h, sum_range_succ', gam_zero, zero_mul, add_zero]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [Nat.add_sub_add_right]

/-- **Theorem 3.8 for the numbers themselves.** There are rational constants `γ_1, γ_2, ...`, the same for every `k`,
such that for every `k ≥ 3` some `p` with period `2 * 3^(k-1)` satisfies, for every `m ≥ 0`,
`3^(k-1) #{n ≥ 3 first reaching 4 with k odd and m even steps} - W(k, m) = ∑_(j=1)^(k-2) γ_j C(m, k-1-j) + p(m)`. -/
theorem all_orders_real :
    ∃ γ : ℕ → ℚ, γ 1 = -2 / 3 ∧ ∀ k : ℕ, 3 ≤ k → ∃ p : ℕ → ℚ, (∀ m, p (m + 2 * 3 ^ (k - 1)) = p m) ∧
      ∀ m : ℕ, 3 ^ (k - 1) * ((realSet k m).card : ℚ) - Wc k m =
        ∑ j ∈ Icc 1 (k - 2), γ j * (m.choose (k - 1 - j) : ℚ) + p m := by
  refine ⟨gam, gam_one, fun k hk => ⟨pk k, pk_periodic k, fun m => ?_⟩⟩
  rw [← Nc_eq_card_real (by omega), all_orders (by omega) m]
  congr 1
  rw [← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [show k - 1 - (1 + i) = k - 2 - i by omega, add_comm 1 i]

end Collatz

