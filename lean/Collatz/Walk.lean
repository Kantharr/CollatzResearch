import Collatz.Cycles
import Collatz.WalkCertOK

/-!
# The walk in logarithmic scale: Hercher's Theorem 27 with `c = 0.723`, and the excursion lemma

Sections 2.11 and 2.14 of `research_notes.md`. Put `w = ln(x / X0)`. Along a trajectory whose values
stay `≥ X0 ≥ 10^6`, an odd value `x` at height `w` is followed by `3x + 1` and then `(3x + 1)/2`, at
height `w + δ` with `ln(3/2) ≤ δ ≤ ln(3/2) + 1/(3x)`, and a halving moves down by `ln 2`. The potential
of `WalkData.lean`, read through the cells `cell w = min nC ⌊w · 10^5⌋₊`, decreases by at least
`X0/x - 0.723` over each odd step and its halving (`up_step`) and does not increase over a further
halving (`down_step`); the destination cells are pinned by `0.40546 < ln(3/2) < 0.405466` and
`0.69314 < ln 2 < 0.69315`, and the reward bound `e^(-w) ≤ Ecert j / 2^64` by `e^D ≥ 1 + D + D^2/2`.

Telescoping gives, for every check-passing certificate (so far nothing is trusted):

* `walk_cycle`: around a cycle whose members are all `≥ X0`, `∑ X0/x ≤ 0.723 k` over its `k` odd
  members;
* `walk_excursion`: along a path that stays `≥ B` until it drops below `B` by a halving,
  `∑ B/x ≤ 0.723 k₁ + Rcap/2^64` over its `k₁` odd values, `Rcap/2^64 ≤ 0.81094`.

With `cert_ok` (proved by `native_decide`, so these also depend on the axiom it records):

* `thm27`: **Hercher's Theorem 27 with `0.723` in place of `3/4`**, for `X0 ≥ 10^6`;
* `thm27_cycle`: hence `2^m ≤ 3^k · exp(0.723 k / (3 X0))` for such a cycle, and `thm27_of_verified`,
  the same with D2's hypothesis that every `n ≤ X0` reaches 1;
* `excursion`, `excursion_Pq`: the excursion lemma, and the resulting bound
  `P ≤ exp((0.723 k₁ + 0.81094)/(3B))` for the product over the excursion.
-/

namespace Collatz.WalkCert

open Real Finset

/-! ## Constants -/

theorem log_three_halves_bounds :
    (40546 : ℝ) / 100000 < log (3 / 2) ∧ log (3 / 2) < 405466 / 1000000 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 3) (by norm_num [abs_of_pos]) 14
  have hl : log (1 - 1 / 3 : ℝ) = -log (3 / 2) := by
    rw [show (1 : ℝ) - 1 / 3 = (3 / 2)⁻¹ by norm_num, Real.log_inv]
  rw [hl] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  rw [abs_le] at h
  norm_num at h
  constructor <;> linarith [h.1, h.2]

theorem log_two_bounds : (69314 : ℝ) / 100000 < log 2 ∧ log 2 < 69315 / 100000 :=
  ⟨lt_trans (by norm_num) Real.log_two_gt_d9, lt_trans Real.log_two_lt_d9 (by norm_num)⟩

theorem sc_pos : (0 : ℝ) < sc := by
  have : 0 < sc := by norm_num [sc]
  exact_mod_cast this

theorem Q_spec : sc * 20000000000 ≤ Q * 20000200001 := by unfold Q sc; omega

/-- `e^(-D) ≤ Q / 2^64` for `D = 10^-5`, from `e^D ≥ 1 + D + D^2/2`. -/
theorem exp_neg_D_le : exp (-(1 / 100000)) ≤ (Q : ℝ) / sc := by
  have h1 := Real.quadratic_le_exp_of_nonneg (x := 1 / 100000) (by norm_num)
  have hQ : (sc : ℝ) * 20000000000 ≤ (Q : ℝ) * 20000200001 := by exact_mod_cast Q_spec
  rw [Real.exp_neg]
  have h2 : (exp (1 / 100000))⁻¹ ≤ 20000000000 / 20000200001 := by
    rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
    calc (20000000000 / 20000200001 : ℝ)⁻¹ = 1 + 1 / 100000 + (1 / 100000) ^ 2 / 2 := by norm_num
      _ ≤ _ := h1
  refine h2.trans ?_
  rw [div_le_div_iff₀ (by norm_num) sc_pos]
  linarith

theorem Rcap_le : (Rcap : ℝ) / sc ≤ 81094 / 100000 := by
  have h : Rcap * 100000 ≤ 81094 * sc := by unfold Rcap sc; omega
  have h' : (Rcap : ℝ) * 100000 ≤ 81094 * sc := by exact_mod_cast h
  rw [div_le_div_iff₀ sc_pos (by norm_num)]
  linarith

/-! ## Cells -/

/-- The cell of height `w ≥ 0`: `⌊w / 10^-5⌋`, or the tail cell `nC` for `w ≥ 3`. -/
noncomputable def cell (w : ℝ) : ℕ := min nC ⌊w * 100000⌋₊

theorem cell_le (w : ℝ) : cell w ≤ nC := min_le_left _ _

theorem cell_div_le {w : ℝ} (hw : 0 ≤ w) : (cell w : ℝ) / 100000 ≤ w := by
  have h1 : (cell w : ℝ) ≤ (⌊w * 100000⌋₊ : ℕ) := by exact_mod_cast min_le_right _ _
  have h2 := Nat.floor_le (show 0 ≤ w * 100000 by positivity)
  rw [div_le_iff₀ (by norm_num)]
  linarith

/-- An up-step lands in a cell of `[u0 j, u1 j]`. -/
theorem cell_up {w δ : ℝ} (hw : 0 ≤ w) (h1 : (40546 : ℝ) / 100000 ≤ δ) (h2 : δ < 40547 / 100000) :
    u0 (cell w) ≤ cell (w + δ) ∧ cell (w + δ) ≤ u1 (cell w) := by
  have hw' : 0 ≤ w * 100000 := by positivity
  have ha1 := Nat.floor_le hw'
  have ha2 := Nat.lt_floor_add_one (w * 100000)
  have hlo : ⌊w * 100000⌋₊ + 40546 ≤ ⌊(w + δ) * 100000⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hhi : ⌊(w + δ) * 100000⌋₊ < ⌊w * 100000⌋₊ + 40548 :=
    (Nat.floor_lt (by linarith)).2 (by push_cast; linarith)
  simp only [cell, u0, u1, nC, up0, up1]
  by_cases h : min 300000 ⌊w * 100000⌋₊ < 300000 <;> simp only [h, ↓reduceIte] <;> omega

/-- A down-step from a height `w ≥ ln 2` starts in a cell `j ≥ dnStart` and lands in `[d0 j, d1 j]`. -/
theorem cell_down {w : ℝ} (hw : 0 ≤ w - log 2) :
    dnStart ≤ cell w ∧ d0 (cell w) ≤ cell (w - log 2) ∧ cell (w - log 2) ≤ d1 (cell w) := by
  obtain ⟨l1, l2⟩ := log_two_bounds
  have hw0 : 0 ≤ w * 100000 := by linarith
  have ht1 := Nat.floor_le (mul_nonneg hw (by norm_num : (0 : ℝ) ≤ 100000))
  have ht2 := Nat.lt_floor_add_one ((w - log 2) * 100000)
  have hlo : ⌊(w - log 2) * 100000⌋₊ + 69314 ≤ ⌊w * 100000⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have hhi : ⌊w * 100000⌋₊ < ⌊(w - log 2) * 100000⌋₊ + 69316 :=
    (Nat.floor_lt hw0).2 (by push_cast; linarith)
  simp only [cell, d0, d1, dnStart, dn0, dn1, nC]
  by_cases h : min 300000 ⌊w * 100000⌋₊ < 300000 <;> simp only [h, ↓reduceIte] <;> omega

/-! ## The certificate in real terms -/

/-- The potential at height `w`. -/
noncomputable def pot (H : Array ℕ) (w : ℝ) : ℝ := (H[cell w]! : ℝ) / sc

section

variable {H E : Array ℕ} {lo : ℕ}

theorem pow_le_E (hE0 : E[0]! = sc) (hrec : ∀ j < nC, E[j]! * Q ≤ E[j + 1]! * sc) :
    ∀ j ≤ nC, ((Q : ℝ) / sc) ^ j ≤ (E[j]! : ℝ) / sc := by
  intro j
  induction j with
  | zero => intro _; rw [hE0, pow_zero, div_self sc_pos.ne']
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 : (E[j]! : ℝ) * Q ≤ (E[j + 1]! : ℝ) * sc := by exact_mod_cast hrec j (by omega)
    have hQ : (0 : ℝ) ≤ (Q : ℝ) / sc := by positivity
    rw [pow_succ]
    calc ((Q : ℝ) / sc) ^ j * (Q / sc) ≤ (E[j]! / sc) * (Q / sc) := mul_le_mul_of_nonneg_right h1 hQ
      _ = (E[j]! * Q) / sc / sc := by ring
      _ ≤ (E[j + 1]! * sc) / sc / sc := by gcongr
      _ = E[j + 1]! / sc := by rw [mul_div_assoc, div_self sc_pos.ne', mul_one]

/-- The reward bound: `e^(-w) ≤ Ecert (cell w) / 2^64`. -/
theorem exp_neg_le_E (hE0 : E[0]! = sc) (hrec : ∀ j < nC, E[j]! * Q ≤ E[j + 1]! * sc) {w : ℝ}
    (hw : 0 ≤ w) : exp (-w) ≤ (E[cell w]! : ℝ) / sc := by
  have hc := cell_div_le hw
  calc exp (-w) ≤ exp (-((cell w : ℝ) / 100000)) := exp_le_exp.2 (by linarith)
    _ = exp (-(1 / 100000)) ^ (cell w) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ ((Q : ℝ) / sc) ^ (cell w) := pow_le_pow_left₀ (exp_pos _).le exp_neg_D_le _
    _ ≤ _ := pow_le_E hE0 hrec _ (cell_le w)

theorem pot_bounds (hc : check H E lo = true) (w : ℝ) :
    (lo : ℝ) / sc ≤ pot H w ∧ pot H w ≤ ((lo : ℝ) + Rcap) / sc := by
  obtain ⟨-, -, -, hb, -⟩ := check_sound hc
  obtain ⟨h1, h2⟩ := hb (cell w) (cell_le w)
  have h1' : (lo : ℝ) ≤ H[cell w]! := by exact_mod_cast h1
  have h2' : (H[cell w]! : ℝ) ≤ lo + Rcap := by exact_mod_cast h2
  exact ⟨div_le_div_of_nonneg_right h1' sc_pos.le, div_le_div_of_nonneg_right h2' sc_pos.le⟩

/-- **The up-step.** An odd value `v ≥ X0 ≥ 10^6` and the halving after it lower the potential by
at least `X0/v - 0.723`. -/
theorem up_step (hc : check H E lo = true) {X0 v : ℝ} (hX0 : 1000000 ≤ X0) (hv : X0 ≤ v) :
    X0 / v - 723 / 1000 ≤ pot H (log (v / X0)) - pot H (log ((3 * v + 1) / 2 / X0)) := by
  obtain ⟨hE0, hup, -, -, hrec⟩ := check_sound hc
  have hX : 0 < X0 := by linarith
  have hv0 : 0 < v := by linarith
  set w := log (v / X0) with hwdef
  have hw : 0 ≤ w := Real.log_nonneg (by rw [le_div_iff₀ hX]; linarith)
  set δ := log ((3 * v + 1) / (2 * v)) with hδ
  have hsplit : log ((3 * v + 1) / 2 / X0) = w + δ := by
    rw [hwdef, hδ, ← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  obtain ⟨l1, l2⟩ := log_three_halves_bounds
  have hδ1 : log (3 / 2) ≤ δ :=
    Real.log_le_log (by norm_num) (by rw [le_div_iff₀ (by positivity)]; linarith)
  have hδ2 : δ ≤ log (3 / 2) + 1 / (3 * v) := by
    have e : (3 * v + 1) / (2 * v) = 3 / 2 * (1 + 1 / (3 * v)) := by field_simp
    rw [hδ, e, Real.log_mul (by norm_num) (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * v) by positivity)
    linarith
  have hinv : 1 / (3 * v) ≤ 1 / 3000000 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨hc1, hc2⟩ := cell_up (δ := δ) hw (by linarith) (by linarith)
  have hineq := hup (cell w) (cell_le w) (cell (w + δ)) hc1 hc2
  have hcast : 1000 * (E[cell w]! : ℝ) + 1000 * (H[cell (w + δ)]! : ℝ) ≤
      1000 * (H[cell w]! : ℝ) + 723 * sc := by exact_mod_cast hineq
  have hrew : X0 / v ≤ (E[cell w]! : ℝ) / sc := by
    have := exp_neg_le_E hE0 hrec hw
    rwa [hwdef, Real.exp_neg, Real.exp_log (by positivity), inv_div] at this
  rw [hsplit]
  simp only [pot]
  have key : (E[cell w]! : ℝ) ≤ (H[cell w]! : ℝ) - H[cell (w + δ)]! + 723 / 1000 * sc := by
    linarith
  have : (E[cell w]! : ℝ) / sc ≤
      ((H[cell w]! : ℝ) - H[cell (w + δ)]! + 723 / 1000 * sc) / sc :=
    div_le_div_of_nonneg_right key sc_pos.le
  rw [add_div, mul_div_assoc, div_self sc_pos.ne', mul_one, sub_div] at this
  linarith

/-- **The down-step.** A halving from `v` to `v/2 ≥ X0 > 0` does not raise the potential. -/
theorem down_step (hc : check H E lo = true) {X0 v : ℝ} (hX : 0 < X0) (hv : X0 ≤ v / 2) :
    0 ≤ pot H (log (v / X0)) - pot H (log (v / 2 / X0)) := by
  obtain ⟨-, -, hdn, -, -⟩ := check_sound hc
  have hv0 : 0 < v := by linarith
  have hsplit : log (v / 2 / X0) = log (v / X0) - log 2 := by
    rw [← Real.log_div (by positivity) (by norm_num)]
    congr 1
    ring
  have hw : 0 ≤ log (v / X0) - log 2 := by
    rw [← hsplit]
    exact Real.log_nonneg (by rw [le_div_iff₀ hX]; linarith)
  obtain ⟨h1, h2, h3⟩ := cell_down hw
  have := hdn (cell (log (v / X0))) (cell_le _) h1 _ h2 h3
  have h' : (H[cell (log (v / X0) - log 2)]! : ℝ) ≤ H[cell (log (v / X0))]! := by
    exact_mod_cast this
  rw [hsplit, sub_nonneg]
  exact div_le_div_of_nonneg_right h' sc_pos.le

/-! ## Telescoping along a trajectory -/

/-- The height of the `i`-th value. -/
noncomputable def wt (X0 : ℝ) (x : ℤ) (i : ℕ) : ℝ := log ((col^[i] x : ℝ) / X0)

/-- The potential at position `i + 1`: at a value `3y + 1` just reached from an odd `y` it is read at
the next value `(3y + 1)/2`, so that the odd step and its halving count as one up-step. -/
noncomputable def G (H : Array ℕ) (X0 : ℝ) (x : ℤ) (i : ℕ) : ℝ :=
  if col^[i] x % 2 = 1 then pot H (wt X0 x (i + 2)) else pot H (wt X0 x (i + 1))

/-- The reward of position `i`. -/
noncomputable def rew (X0 : ℝ) (x : ℤ) (i : ℕ) : ℝ :=
  if col^[i] x % 2 = 1 then X0 / (col^[i] x : ℝ) - 723 / 1000 else 0

theorem core_step (hc : check H E lo = true) {x : ℤ} {X0 : ℝ} (hX0 : 1000000 ≤ X0) (p : ℕ)
    (h0 : X0 ≤ col^[p] x) (h1 : col^[p] x % 2 = 0 → X0 ≤ col^[p + 1] x) :
    rew X0 x p ≤ pot H (wt X0 x p) - G H X0 x p := by
  have hX : (0 : ℝ) < X0 := by linarith
  rcases Int.emod_two_eq_zero_or_one (col^[p] x) with he | ho
  · have h2 : 2 * col^[p + 1] x = col^[p] x := by
      rw [Function.iterate_succ_apply', col_of_even he]
      omega
    have h2r : ((col^[p + 1] x : ℤ) : ℝ) = (col^[p] x : ℝ) / 2 := by
      have : (2 : ℝ) * (col^[p + 1] x : ℤ) = (col^[p] x : ℤ) := by exact_mod_cast h2
      linarith
    rw [rew, G, ite_eq_right (by omega), ite_eq_right (by omega)]
    simp only [wt]
    rw [h2r]
    exact down_step hc hX (by rw [← h2r]; exact h1 he)
  · have e1 : col^[p + 1] x = 3 * col^[p] x + 1 := by
      rw [Function.iterate_succ_apply', col_of_odd ho]
    have e1' : col^[p + 1] x % 2 = 0 := by rw [e1]; omega
    have h2 : 2 * col^[p + 2] x = 3 * col^[p] x + 1 := by
      rw [show p + 2 = (p + 1) + 1 from rfl, Function.iterate_succ_apply', col_of_even e1', e1]
      omega
    have h2r : ((col^[p + 2] x : ℤ) : ℝ) = (3 * (col^[p] x : ℝ) + 1) / 2 := by
      have : (2 : ℝ) * (col^[p + 2] x : ℤ) = 3 * (col^[p] x : ℤ) + 1 := by exact_mod_cast h2
      linarith
    rw [rew, G, ite_eq_left ho, ite_eq_left ho]
    simp only [wt]
    rw [h2r]
    exact up_step hc hX0 h0

theorem step_le (hc : check H E lo = true) {x : ℤ} {X0 : ℝ} (hX0 : 1000000 ≤ X0) (i : ℕ)
    (h1 : X0 ≤ col^[i + 1] x) (h2 : col^[i + 1] x % 2 = 0 → X0 ≤ col^[i + 2] x) :
    rew X0 x (i + 1) ≤ G H X0 x i - G H X0 x (i + 1) := by
  rcases Int.emod_two_eq_zero_or_one (col^[i] x) with he | ho
  · have := core_step (H := H) hc hX0 (i + 1) h1 h2
    rw [G, ite_eq_right (by omega)]
    exact this
  · have e1 : col^[i + 1] x = 3 * col^[i] x + 1 := by
      rw [Function.iterate_succ_apply', col_of_odd ho]
    have e1' : col^[i + 1] x % 2 = 0 := by rw [e1]; omega
    rw [rew, ite_eq_right (by omega), G, ite_eq_left ho, G, ite_eq_right (by omega)]
    show (0 : ℝ) ≤ pot H (wt X0 x (i + 2)) - pot H (wt X0 x (i + 2))
    simp

theorem sum_rew_le (hc : check H E lo = true) {x : ℤ} {X0 : ℝ} (hX0 : 1000000 ≤ X0) (N : ℕ)
    (hstep : ∀ i < N, X0 ≤ col^[i + 1] x ∧ (col^[i + 1] x % 2 = 0 → X0 ≤ col^[i + 2] x)) :
    ∑ i ∈ range N, rew X0 x (i + 1) ≤ G H X0 x 0 - G H X0 x N := by
  rw [← Finset.sum_range_sub' (G H X0 x) N]
  exact Finset.sum_le_sum fun i hi =>
    step_le hc hX0 i (hstep i (mem_range.1 hi)).1 (hstep i (mem_range.1 hi)).2

end

/-- `k` counts the odd values among the first `L`. -/
theorem kOf_wordOf_eq_sum (L : ℕ) : ∀ x : ℤ,
    (kOf (wordOf x L) : ℝ) = ∑ i ∈ range L, if col^[i] x % 2 = 1 then (1 : ℝ) else 0 := by
  induction L with
  | zero => intro x; simp [wordOf, kOf]
  | succ L ih =>
    intro x
    have hs : ∀ i ∈ range L, (if col^[i + 1] x % 2 = 1 then (1 : ℝ) else 0) =
        (if col^[i] (col x) % 2 = 1 then 1 else 0) := fun i _ => by
      rw [Function.iterate_succ_apply]
    rw [Finset.sum_range_succ', Finset.sum_congr rfl hs, ← ih (col x), Function.iterate_zero_apply]
    rcases Int.emod_two_eq_zero_or_one x with h | h
    · simp [wordOf, parity, kOf, h]
    · simp [wordOf, parity, kOf, h]

theorem sum_rew (X0 : ℝ) (x : ℤ) (N : ℕ) :
    ∑ i ∈ range N, rew X0 x i =
      ∑ i ∈ range N, (if col^[i] x % 2 = 1 then X0 / (col^[i] x : ℝ) else 0) -
        723 / 1000 * kOf (wordOf x N) := by
  rw [kOf_wordOf_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [rew]
  split_ifs <;> ring

/-! ## Cycles -/

/-- **The walk bound for cycles.** For a cycle through `x > 0` whose members are all `≥ X0 ≥ 10^6`,
the sum of `X0/y` over its odd members `y` is at most `0.723 k`, for any certificate passing the
check. -/
theorem walk_cycle {H E : Array ℕ} {lo : ℕ} (hc : check H E lo = true) {x : ℤ} {L : ℕ}
    (hL : 0 < L) (hcyc : col^[L] x = x) {X0 : ℝ} (hX0 : 1000000 ≤ X0)
    (hbig : ∀ i < L, X0 ≤ col^[i] x) :
    ∑ i ∈ range L, (if col^[i] x % 2 = 1 then X0 / (col^[i] x : ℝ) else 0) ≤
      723 / 1000 * kOf (wordOf x L) := by
  have hper : ∀ i, col^[i + L] x = col^[i] x := fun i => by
    rw [Function.iterate_add_apply, hcyc]
  have hall : ∀ i, X0 ≤ col^[i] x := by
    intro i
    have hp : Function.IsPeriodicPt col L x := hcyc
    rw [← hp.iterate_mod_apply i]
    exact hbig _ (Nat.mod_lt _ hL)
  have hsum := sum_rew_le (H := H) hc hX0 L (fun i _ => ⟨hall _, fun _ => hall _⟩)
  have hGL : G H X0 x L = G H X0 x 0 := by
    have e2 := hper 2
    have e1 := hper 1
    rw [Nat.add_comm 2 L] at e2
    rw [Nat.add_comm 1 L] at e1
    simp only [G, wt, e1, e2, hcyc, zero_add, Function.iterate_zero_apply]
  have hshift : ∑ i ∈ range L, rew X0 x (i + 1) = ∑ i ∈ range L, rew X0 x i := by
    have h1 := Finset.sum_range_succ' (rew X0 x) L
    have h2 := Finset.sum_range_succ (rew X0 x) L
    have h3 : rew X0 x L = rew X0 x 0 := by rw [rew, rew, hcyc, Function.iterate_zero_apply]
    linarith
  rw [hGL, sub_self, hshift, sum_rew] at hsum
  linarith

/-! ## Excursions -/

/-- **The walk bound for excursions.** If the values `col^[i] x`, `i < T`, are all `≥ B ≥ 10^6` and
`col^[T] x < B`, the sum of `B/y` over the odd values `y` among them is at most
`0.723 k₁ + Rcap/2^64`. -/
theorem walk_excursion {H E : Array ℕ} {lo : ℕ} (hc : check H E lo = true) {x : ℤ} {T : ℕ}
    (hT : 1 ≤ T) {B : ℝ} (hB : 1000000 ≤ B) (hbig : ∀ i < T, B ≤ col^[i] x)
    (hlt : (col^[T] x : ℝ) < B) :
    ∑ i ∈ range T, (if col^[i] x % 2 = 1 then B / (col^[i] x : ℝ) else 0) ≤
      723 / 1000 * kOf (wordOf x T) + Rcap / sc := by
  obtain ⟨S, rfl⟩ : ∃ S, T = S + 1 := ⟨T - 1, by omega⟩
  have hRc : (0 : ℝ) ≤ Rcap / sc := by positivity
  -- the last value before the drop is even
  have hSe : col^[S] x % 2 = 0 := by
    by_contra ho
    have ho' : col^[S] x % 2 = 1 := by omega
    have e : col^[S + 1] x = 3 * col^[S] x + 1 := by
      rw [Function.iterate_succ_apply', col_of_odd ho']
    have h1 := hbig S (by omega)
    have : ((col^[S + 1] x : ℤ) : ℝ) = 3 * (col^[S] x : ℝ) + 1 := by exact_mod_cast e
    linarith
  have hrS : rew B x S = 0 := by rw [rew, ite_eq_right (by omega)]
  have htot : ∑ i ∈ range (S + 1), rew B x i ≤ Rcap / sc := by
    rw [Finset.sum_range_succ, hrS, add_zero]
    rcases Nat.eq_zero_or_pos S with h0 | hpos
    · subst h0
      simpa using hRc
    obtain ⟨R, rfl⟩ : ∃ R, S = R + 1 := ⟨S - 1, by omega⟩
    rw [Finset.sum_range_succ']
    have h0 := core_step (H := H) hc hB 0 (hbig 0 (by omega)) (fun _ => hbig 1 (by omega))
    have hs := sum_rew_le (H := H) hc hB R (fun i hi => ⟨hbig (i + 1) (by omega),
      fun _ => hbig (i + 2) (by omega)⟩)
    have hp0 := (pot_bounds hc (wt B x 0)).2
    have hGR : (lo : ℝ) / sc ≤ G H B x R := by
      simp only [G]
      split_ifs
      · exact (pot_bounds hc _).1
      · exact (pot_bounds hc _).1
    have : ((lo : ℝ) + Rcap) / sc - lo / sc = Rcap / sc := by ring
    linarith
  rw [sum_rew] at htot
  linarith

/-! ## Products -/

theorem fac_le_exp {y : ℤ} (hy : 0 < y) :
    0 ≤ ((fac y : ℚ) : ℝ) ∧
      ((fac y : ℚ) : ℝ) ≤ exp (if y % 2 = 1 then 1 / (3 * (y : ℝ)) else 0) := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  unfold fac
  split_ifs
  · push_cast
    exact ⟨by positivity, by linarith [Real.add_one_le_exp (1 / (3 * (y : ℝ)))]⟩
  · simp

/-- `P ≤ exp (∑ 1/(3y))` over the odd values `y` among the first `L`. -/
theorem Pq_le_exp {x : ℤ} (hx : 0 < x) (L : ℕ) :
    ((Pq x L : ℚ) : ℝ) ≤
      exp (∑ i ∈ range L, if col^[i] x % 2 = 1 then 1 / (3 * (col^[i] x : ℝ)) else 0) := by
  rw [Pq_eq_prod L x hx, Real.exp_sum]
  push_cast
  exact Finset.prod_le_prod₀ (fun i _ => (fac_le_exp (le_iterate i x hx).2).1)
    (fun i _ => (fac_le_exp (le_iterate i x hx).2).2)

theorem sum_inv_eq {X0 : ℝ} (hX : 0 < X0) (x : ℤ) (N : ℕ) :
    (∑ i ∈ range N, if col^[i] x % 2 = 1 then 1 / (3 * (col^[i] x : ℝ)) else 0) =
      (∑ i ∈ range N, if col^[i] x % 2 = 1 then X0 / (col^[i] x : ℝ) else 0) / (3 * X0) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · field_simp
  · simp

/-! ## With the certificate -/

/-- **Hercher's Theorem 27 with `0.723`.** For a cycle through `x` whose members are all
`≥ X0 ≥ 10^6`, `∑ X0/y ≤ 0.723 k` over its `k` odd members `y` (Hercher: `3/4`). -/
theorem thm27 {x : ℤ} {L : ℕ} (hL : 0 < L) (hcyc : col^[L] x = x) {X0 : ℝ}
    (hX0 : 1000000 ≤ X0) (hbig : ∀ i < L, X0 ≤ col^[i] x) :
    ∑ i ∈ range L, (if col^[i] x % 2 = 1 then X0 / (col^[i] x : ℝ) else 0) ≤
      723 / 1000 * kOf (wordOf x L) :=
  walk_cycle cert_ok hL hcyc hX0 hbig

/-- **The cycle inequality.** For such a cycle with `k` odd and `m` even steps,
`2^m ≤ 3^k · exp(0.723 k / (3 X0))`. -/
theorem thm27_cycle {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 0 < L) (hcyc : col^[L] x = x) {X0 : ℝ}
    (hX0 : 1000000 ≤ X0) (hbig : ∀ i < L, X0 ≤ col^[i] x) :
    (2 : ℝ) ^ mOf (wordOf x L) ≤
      3 ^ kOf (wordOf x L) * exp (723 / 1000 * kOf (wordOf x L) / (3 * X0)) := by
  have hX : 0 < X0 := by linarith
  have hP := Pq_le_exp hx L
  have hxq : (x : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hPq : Pq x L = 2 ^ mOf (wordOf x L) / 3 ^ kOf (wordOf x L) := by
    simp only [Pq, hcyc]
    field_simp
  rw [hPq, sum_inv_eq hX] at hP
  push_cast at hP
  have h27 := thm27 hL hcyc hX0 hbig
  have hmono : exp ((∑ i ∈ range L, if col^[i] x % 2 = 1 then X0 / (col^[i] x : ℝ) else 0) /
      (3 * X0)) ≤ exp (723 / 1000 * kOf (wordOf x L) / (3 * X0)) :=
    exp_le_exp.2 (div_le_div_of_nonneg_right h27 (by positivity))
  rw [div_le_iff₀ (by positivity)] at hP
  linarith [mul_le_mul_of_nonneg_right hmono (by positivity : (0 : ℝ) ≤ 3 ^ kOf (wordOf x L))]

/-- **Theorem 27 under D2's hypothesis.** If every `n` with `1 ≤ n ≤ X0` reaches 1 (`X0 ≥ 10^6`),
every positive cycle other than `{1, 2, 4}` satisfies both bounds. -/
theorem thm27_of_verified (X0 : ℕ) (hX : 1000000 ≤ X0)
    (hver : ∀ n : ℤ, 1 ≤ n → n ≤ X0 → ∃ j, col^[j] n = 1)
    {x : ℤ} {L : ℕ} (hx : 0 < x) (hL : 1 ≤ L) (hcyc : col^[L] x = x)
    (hnt : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 4) :
    ∑ i ∈ range L, (if col^[i] x % 2 = 1 then (X0 : ℝ) / (col^[i] x : ℝ) else 0) ≤
        723 / 1000 * kOf (wordOf x L) ∧
      (2 : ℝ) ^ mOf (wordOf x L) ≤
        3 ^ kOf (wordOf x L) * exp (723 / 1000 * kOf (wordOf x L) / (3 * X0)) := by
  have hX0 : (1000000 : ℝ) ≤ X0 := by exact_mod_cast hX
  have hbig : ∀ i < L, (X0 : ℝ) ≤ col^[i] x := by
    intro i _
    by_contra hle
    push Not at hle
    have hle' : col^[i] x ≤ X0 := by
      have : (col^[i] x : ℝ) ≤ (X0 : ℤ) := by push_cast; linarith
      exact_mod_cast this
    obtain ⟨j, hj⟩ := hver _ (le_iterate i x hx).2 hle'
    rw [← Function.iterate_add_apply] at hj
    rcases cycle_reach_one hL hcyc hj with h | h | h
    · exact hnt.1 h
    · exact hnt.2.1 h
    · exact hnt.2.2 h
  exact ⟨thm27 hL hcyc hX0 hbig, thm27_cycle hx hL hcyc hX0 hbig⟩

/-- **The excursion lemma.** If `col^[i] x ≥ B ≥ 10^6` for `i < T` and `col^[T] x < B`, then
`∑ B/y ≤ 0.723 k₁ + 0.81094` over the `k₁` odd values `y` among the first `T`. -/
theorem excursion {x : ℤ} {T : ℕ} (hT : 1 ≤ T) {B : ℝ} (hB : 1000000 ≤ B)
    (hbig : ∀ i < T, B ≤ col^[i] x) (hlt : (col^[T] x : ℝ) < B) :
    ∑ i ∈ range T, (if col^[i] x % 2 = 1 then B / (col^[i] x : ℝ) else 0) ≤
      723 / 1000 * kOf (wordOf x T) + 81094 / 100000 := by
  have := walk_excursion cert_ok hT hB hbig hlt
  linarith [Rcap_le]

/-- **The excursion bound for `P`.** Under the hypotheses of `excursion`, the product over the
excursion is at most `exp((0.723 k₁ + 0.81094) / (3B))` (the second branch of `g` in the paper). -/
theorem excursion_Pq {x : ℤ} (hx : 0 < x) {T : ℕ} (hT : 1 ≤ T) {B : ℝ} (hB : 1000000 ≤ B)
    (hbig : ∀ i < T, B ≤ col^[i] x) (hlt : (col^[T] x : ℝ) < B) :
    ((Pq x T : ℚ) : ℝ) ≤ exp ((723 / 1000 * kOf (wordOf x T) + 81094 / 100000) / (3 * B)) := by
  have hB0 : 0 < B := by linarith
  refine (Pq_le_exp hx T).trans (exp_le_exp.2 ?_)
  rw [sum_inv_eq hB0]
  exact div_le_div_of_nonneg_right (excursion hT hB hbig hlt) (by positivity)

end Collatz.WalkCert
