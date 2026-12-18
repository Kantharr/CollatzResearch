import Collatz.ThreeAdic

/-!
# Theorem C4, summed over prefixes

Section 2.4 of `research_notes.md`. An admissible word with `k` odd steps and `m` even steps is
given by its *e-sequence* `0 ≤ e_0 < ... < e_(k-1) ≤ m - 2` with `e_(k-1) ≡ m (mod 2)`, where `e_i`
is the number of `E`'s before the `i`-th `O`. Here an e-sequence is a finite set of positions, and

    c = ∑ 3^(k-1-i) 2^(e_i) = ∑_(x ∈ s) 3^(#{y ∈ s | x < y}) 2^x      (`cS`).

* `Wc k m`: the number of admissible e-sequences.
* `Nc k m`: the number of those with `3^k ∣ 2^(m+2) - c`.
* `card_sum_prefix`: splitting off the largest position `e_(k-1)`, both are sums over the
  `C(m-2, k-1)` prefixes `{e_0, ..., e_(k-2)} ⊆ [0, m-3]`.
* `prefix_bound`: per prefix, with `P = 3^(k-1)`, the `A` allowed last positions and the `g` good ones
  satisfy `|P g - A| ≤ P - 1` (`C4_count` and its ceiling form `C4_count_le`).
* `C4_sum`: so `|P · Nc - Wc| ≤ (P - 1) · C(m-2, k-1)`, i.e.
  `|Nc - Wc / 3^(k-1)| ≤ (1 - 3^(1-k)) · C(m-2, k-1)` (`C4_sum_abs`), which is
  `< C(m-2, k-1)` when `m ≥ k + 1` (`C4_sum_lt`).
-/

namespace Collatz

open Finset

/-! ## The ceiling half of the per-prefix count -/

/-- **C4, the ceiling half.** Among `A` consecutive allowed positions, at most `⌈A / 3^(k-1)⌉`
satisfy the condition. -/
theorem C4_count_le {k : ℕ} (hk : 1 ≤ k) (e : ℕ) (T : ℤ) (hT : (3 : ℤ) ∣ T - 2 ^ e) (A s : ℕ) :
    ((Ico s (s + A)).filter (fun t => (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t))).card ≤
      (A + (3 ^ (k - 1) - 1)) / 3 ^ (k - 1) := by
  set P := 3 ^ (k - 1) with hP
  have hPpos : 0 < P := by positivity
  induction A using Nat.strong_induction_on generalizing s with
  | _ A ih =>
  by_cases hA : A < P
  · rcases Nat.eq_zero_or_pos A with h0 | h0
    · subst h0
      simp
    · have h1 : 1 ≤ (A + (P - 1)) / P := (Nat.le_div_iff_mul_le hPpos).2 (by omega)
      refine le_trans ?_ h1
      apply card_le_one.mpr
      intro x hx y hy
      simp only [mem_filter, mem_Ico] at hx hy
      exact (C4_window hk e T hT s).unique ⟨hx.1.1, by omega, hx.2⟩ ⟨hy.1.1, by omega, hy.2⟩
  · rw [not_lt] at hA
    have hsplit : Ico s (s + A) = Ico s (s + P) ∪ Ico (s + P) (s + P + (A - P)) := by
      rw [show s + P + (A - P) = s + A by omega]
      exact (Ico_union_Ico_eq_Ico (by omega) (by omega)).symm
    have hdisj : Disjoint (Ico s (s + P)) (Ico (s + P) (s + P + (A - P))) :=
      Ico_disjoint_Ico_consecutive _ _ _
    rw [hsplit, filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
    have hone : ((Ico s (s + P)).filter
        (fun t => (3 : ℤ) ^ k ∣ T - 2 ^ (e + 2 * t))).card = 1 := by
      obtain ⟨t, ht, huniq⟩ := C4_window hk e T hT s
      rw [card_eq_one]
      refine ⟨t, ?_⟩
      ext x
      simp only [mem_filter, mem_Ico, mem_singleton]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact huniq x ⟨h1, h2, h3⟩
      · rintro rfl
        exact ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩
    rw [hone]
    have hrest := ih (A - P) (by omega) (s + P)
    have hdiv : (A + (P - 1)) / P = (A - P + (P - 1)) / P + 1 := by
      conv_lhs => rw [show A + (P - 1) = (A - P + (P - 1)) + P by omega]
      exact Nat.add_div_right _ hPpos
    omega

/-! ## e-sequences as finite sets -/

/-- The constant `c` of an e-sequence given as a set of positions: the position `x` contributes
`3^(number of larger positions) · 2^x`. -/
def cS (s : Finset ℕ) : ℤ := ∑ x ∈ s, (3 : ℤ) ^ (s.filter (fun y => x < y)).card * 2 ^ x

/-- Adding a new largest position `e`: `c ↦ 2^e + 3 c` (the recursion of `cOf`, read from the end). -/
theorem cS_insert {e : ℕ} {r : Finset ℕ} (h : ∀ y ∈ r, y < e) :
    cS (insert e r) = 2 ^ e + 3 * cS r := by
  have he : e ∉ r := fun hm => lt_irrefl _ (h e hm)
  unfold cS
  rw [sum_insert he]
  congr 1
  · have : (insert e r).filter (fun y => e < y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact lt_irrefl _
      · exact not_lt.mpr (h y hy).le
    rw [this, card_empty, pow_zero, one_mul]
  · rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    have : (insert e r).filter (fun y => x < y) = insert e (r.filter (fun y => x < y)) := by
      simp only [filter_insert, h x hx, ↓reduceIte]
    rw [this, card_insert_of_notMem (fun hm => he (mem_filter.mp hm).1), pow_succ]
    ring

/-- Admissible e-sequences for `(k, m)`: `k` positions in `[0, m-2]` whose largest has the parity
of `m`. -/
def admS (k m : ℕ) : Finset (Finset ℕ) :=
  (powersetCard k (range (m - 1))).filter (fun s => ∃ e ∈ s, (∀ y ∈ s, y ≤ e) ∧ e % 2 = m % 2)

/-- `W(k, m)`: the number of admissible e-sequences. -/
def Wc (k m : ℕ) : ℕ := (admS k m).card

/-- `N(k, m)`: the number of admissible e-sequences meeting `3^k ∣ 2^(m+2) - c`. By A3 and C1 these
are exactly the `n ≥ 3` that first reach 4 with `k` odd and `m` even steps (`Nc_eq_card_real` in
`Count.lean`). -/
def Nc (k m : ℕ) : ℕ := ((admS k m).filter (fun s => (3 : ℤ) ^ k ∣ 2 ^ (m + 2) - cS s)).card

/-- The prefixes `{e_0, ..., e_(k-2)}`: `k - 1` positions in `[0, m-3]`. -/
def prefixes (k m : ℕ) : Finset (Finset ℕ) := powersetCard (k - 1) (range (m - 2))

theorem card_prefixes (k m : ℕ) : (prefixes k m).card = (m - 2).choose (k - 1) := by
  simp [prefixes, card_powersetCard]

/-- The first position above every element of `r`. -/
def lo (r : Finset ℕ) : ℕ := r.sup (fun y => y + 1)

theorem lt_iff_lo_le (r : Finset ℕ) (e : ℕ) : (∀ y ∈ r, y < e) ↔ lo r ≤ e := by
  simp only [lo, Finset.sup_le_iff, Nat.add_one_le_iff]

/-- The allowed last positions after the prefix `r`: above `r`, at most `m - 2`, parity of `m`. -/
def allowed (m : ℕ) (r : Finset ℕ) : Finset ℕ :=
  (range (m - 1)).filter (fun e => lo r ≤ e ∧ e % 2 = m % 2)

/-- The lowest allowed last position. -/
def e0 (m : ℕ) (r : Finset ℕ) : ℕ := lo r + (lo r + m) % 2

/-- The number of allowed last positions. -/
def nA (m : ℕ) (r : Finset ℕ) : ℕ := (m - e0 m r) / 2

theorem e0_parity (m : ℕ) (r : Finset ℕ) : e0 m r % 2 = m % 2 := by
  unfold e0
  omega

theorem allowed_eq (m : ℕ) (r : Finset ℕ) :
    allowed m r = (range (nA m r)).image (fun t => e0 m r + 2 * t) := by
  ext e
  simp only [allowed, nA, e0, mem_filter, mem_range, mem_image]
  generalize lo r = L
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨(e - (L + (L + m) % 2)) / 2, by omega, by omega⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨by omega, by omega, by omega⟩

theorem e0_add_inj (m : ℕ) (r : Finset ℕ) : Function.Injective (fun t => e0 m r + 2 * t) := by
  intro a b h
  simp only at h
  omega

theorem card_allowed_filter (m : ℕ) (r : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    ((allowed m r).filter p).card = ((range (nA m r)).filter (fun t => p (e0 m r + 2 * t))).card := by
  rw [allowed_eq, filter_image, card_image_of_injective _ (e0_add_inj m r)]

theorem card_allowed (m : ℕ) (r : Finset ℕ) : (allowed m r).card = nA m r := by
  rw [allowed_eq, card_image_of_injective _ (e0_add_inj m r), card_range]

/-- The good last positions after the prefix `r`. -/
def good (k m : ℕ) (r : Finset ℕ) : ℕ :=
  ((allowed m r).filter (fun e => (3 : ℤ) ^ k ∣ 2 ^ (m + 2) - (2 ^ e + 3 * cS r))).card

/-- **C4 per prefix, as one inequality.** With `P = 3^(k-1)`: `|P · good - allowed| ≤ P - 1`. -/
theorem prefix_bound {k : ℕ} (hk : 1 ≤ k) (m : ℕ) (r : Finset ℕ) :
    (allowed m r).card ≤ 3 ^ (k - 1) * good k m r + (3 ^ (k - 1) - 1) ∧
      3 ^ (k - 1) * good k m r ≤ (allowed m r).card + (3 ^ (k - 1) - 1) := by
  set P := 3 ^ (k - 1) with hP
  have hPpos : 0 < P := by positivity
  set T : ℤ := 2 ^ (m + 2) - 3 * cS r with hTdef
  have hT : (3 : ℤ) ∣ T - 2 ^ e0 m r := A4_target m (e0 m r) (cS r) (e0_parity m r)
  have hg : good k m r =
      ((Ico 0 (0 + nA m r)).filter (fun t => (3 : ℤ) ^ k ∣ T - 2 ^ (e0 m r + 2 * t))).card := by
    rw [good, card_allowed_filter, zero_add, ← range_eq_Ico]
    congr 1
    apply filter_congr
    intro t _
    rw [hTdef, show (2 : ℤ) ^ (m + 2) - (2 ^ (e0 m r + 2 * t) + 3 * cS r) =
      2 ^ (m + 2) - 3 * cS r - 2 ^ (e0 m r + 2 * t) by ring]
  have hlo : nA m r / P ≤ good k m r := by
    rw [hg]
    exact (C4_count hk (e0 m r) T hT (nA m r) 0).1
  have hhi : good k m r ≤ (nA m r + (P - 1)) / P := by
    rw [hg]
    exact C4_count_le hk (e0 m r) T hT (nA m r) 0
  rw [card_allowed]
  constructor
  · calc nA m r = P * (nA m r / P) + nA m r % P := (Nat.div_add_mod _ _).symm
      _ ≤ P * good k m r + (P - 1) := by
        have := Nat.mod_lt (nA m r) hPpos
        exact Nat.add_le_add (Nat.mul_le_mul_left P hlo) (by omega)
  · exact le_trans (Nat.mul_le_mul_left P hhi) (Nat.mul_div_le (nA m r + (P - 1)) P)

/-! ## Splitting off the last position -/

theorem sup_eq_of_max {s : Finset ℕ} {e : ℕ} (he : e ∈ s) (h : ∀ y ∈ s, y ≤ e) : s.sup id = e :=
  le_antisymm (Finset.sup_le h) (Finset.le_sup (f := id) he)

/-- The admissible e-sequences with prefix `r` are `r ∪ {e}` for the allowed `e`. -/
theorem fiber_eq {k m : ℕ} (hk : 1 ≤ k) {r : Finset ℕ} (hr : r ∈ prefixes k m) :
    (admS k m).filter (fun s => s.erase (s.sup id) = r) = (allowed m r).image (fun e => insert e r) := by
  rw [prefixes, mem_powersetCard] at hr
  ext s
  simp only [mem_filter, admS, mem_powersetCard, mem_image, allowed, mem_range]
  constructor
  · rintro ⟨⟨⟨hsub, hcard⟩, e, he, hmax, hpar⟩, hfib⟩
    rw [sup_eq_of_max he hmax] at hfib
    subst hfib
    refine ⟨e, ⟨mem_range.mp (hsub he), ?_, hpar⟩, insert_erase he⟩
    rw [← lt_iff_lo_le]
    intro y hy
    exact lt_of_le_of_ne (hmax y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
  · rintro ⟨e, ⟨he1, he2, hpar⟩, rfl⟩
    have hlt := (lt_iff_lo_le r e).mpr he2
    have hnot : e ∉ r := fun h => lt_irrefl _ (hlt e h)
    have hmax : ∀ y ∈ insert e r, y ≤ e := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact le_refl _
      · exact (hlt y hy).le
    refine ⟨⟨⟨?_, ?_⟩, e, mem_insert_self e r, hmax, hpar⟩, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_range.mpr he1
      · have := mem_range.mp (hr.1 hy)
        exact mem_range.mpr (by omega)
    · rw [card_insert_of_notMem hnot, hr.2]
      omega
    · rw [sup_eq_of_max (mem_insert_self e r) hmax, erase_insert hnot]

theorem card_fiber_filter {k m : ℕ} (hk : 1 ≤ k) {r : Finset ℕ} (hr : r ∈ prefixes k m)
    (Q : Finset ℕ → Prop) [DecidablePred Q] :
    (((admS k m).filter Q).filter (fun s => s.erase (s.sup id) = r)).card =
      ((allowed m r).filter (fun e => Q (insert e r))).card := by
  rw [filter_comm, fiber_eq hk hr, filter_image]
  apply card_image_of_injOn
  intro a ha b hb hab
  simp only [coe_filter, allowed, mem_filter, mem_range, Set.mem_ofPred_eq] at ha hb
  have hab' : insert a r = insert b r := hab
  have hlt := (lt_iff_lo_le r a).mpr ha.1.2.1
  have : a ∈ insert b r := hab' ▸ mem_insert_self a r
  rcases mem_insert.mp this with h | h
  · exact h
  · exact absurd (hlt a h) (lt_irrefl _)

/-- **Splitting by prefix.** Any filtered count of admissible e-sequences is a sum over prefixes of
a count of allowed last positions. -/
theorem card_sum_prefix {k m : ℕ} (hk : 1 ≤ k) (Q : Finset ℕ → Prop) [DecidablePred Q] :
    ((admS k m).filter Q).card =
      ∑ r ∈ prefixes k m, ((allowed m r).filter (fun e => Q (insert e r))).card := by
  rw [card_eq_sum_card_fiberwise (f := fun s => s.erase (s.sup id)) (t := prefixes k m)]
  · apply sum_congr rfl
    intro r hr
    exact card_fiber_filter hk hr Q
  · intro s hs
    simp only [coe_filter, admS, mem_filter, mem_powersetCard, Set.mem_ofPred_eq] at hs
    obtain ⟨⟨⟨hsub, hcard⟩, e, he, hmax, hpar⟩, _⟩ := hs
    show s.erase (s.sup id) ∈ (prefixes k m : Set (Finset ℕ))
    rw [sup_eq_of_max he hmax, mem_coe, prefixes, mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro y hy
      have h1 := hmax y (mem_of_mem_erase hy)
      have h2 := ne_of_mem_erase hy
      have h3 := mem_range.mp (hsub he)
      exact mem_range.mpr (by omega)
    · rw [card_erase_of_mem he, hcard]

theorem Wc_eq {k m : ℕ} (hk : 1 ≤ k) : Wc k m = ∑ r ∈ prefixes k m, (allowed m r).card := by
  have := card_sum_prefix (k := k) (m := m) hk (fun _ => True)
  rw [Wc]
  simpa using this

theorem Nc_eq {k m : ℕ} (hk : 1 ≤ k) : Nc k m = ∑ r ∈ prefixes k m, good k m r := by
  rw [Nc, card_sum_prefix hk]
  apply sum_congr rfl
  intro r _
  rw [good]
  congr 1
  apply filter_congr
  intro e he
  rw [cS_insert ((lt_iff_lo_le r e).mpr (mem_filter.mp he).2.1)]

/-! ## The global bound -/

/-- **Theorem C4, summed.** With `P = 3^(k-1)`: `|P · N(k, m) - W(k, m)| ≤ (P - 1) · C(m-2, k-1)`. -/
theorem C4_sum {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    Wc k m ≤ 3 ^ (k - 1) * Nc k m + (3 ^ (k - 1) - 1) * (m - 2).choose (k - 1) ∧
      3 ^ (k - 1) * Nc k m ≤ Wc k m + (3 ^ (k - 1) - 1) * (m - 2).choose (k - 1) := by
  rw [Wc_eq hk, Nc_eq hk, ← card_prefixes, mul_sum, mul_comm _ (prefixes k m).card,
    ← smul_eq_mul, ← sum_const]
  constructor
  · rw [← sum_add_distrib]
    exact sum_le_sum (fun r _ => (prefix_bound hk m r).1)
  · rw [← sum_add_distrib]
    exact sum_le_sum (fun r _ => (prefix_bound hk m r).2)

/-- **C4 summed, over `ℚ`:** `|N - W / 3^(k-1)| ≤ (1 - 1/3^(k-1)) · C(m-2, k-1)`. -/
theorem C4_sum_abs {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    |(Nc k m : ℚ) - Wc k m / 3 ^ (k - 1)| ≤ (1 - 1 / 3 ^ (k - 1)) * (m - 2).choose (k - 1) := by
  obtain ⟨h1, h2⟩ := C4_sum hk m
  have hP1 : 1 ≤ 3 ^ (k - 1) := Nat.one_le_pow _ _ (by norm_num)
  have hsub : ((3 ^ (k - 1) - 1 : ℕ) : ℚ) = (3 : ℚ) ^ (k - 1) - 1 := by
    rw [Nat.cast_sub hP1]
    push_cast
    ring
  have h1q := (Nat.cast_le (α := ℚ)).mpr h1
  have h2q := (Nat.cast_le (α := ℚ)).mpr h2
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, hsub] at h1q h2q
  push_cast at h1q h2q
  set P : ℚ := 3 ^ (k - 1)
  have hPpos : 0 < P := by positivity
  set N : ℚ := ((Nc k m : ℕ) : ℚ)
  set W : ℚ := ((Wc k m : ℕ) : ℚ)
  set C : ℚ := (((m - 2).choose (k - 1) : ℕ) : ℚ)
  have e1 : N - W / P = (P * N - W) / P := by field_simp
  have e2 : (1 - 1 / P) * C = ((P - 1) * C) / P := by field_simp
  rw [e1, e2, abs_div, abs_of_pos hPpos, div_le_div_iff_of_pos_right hPpos, abs_le]
  constructor <;> linarith

/-- **C4 summed, strict form** (section 2.4): `|N - W / 3^(k-1)| < C(m-2, k-1)` when `m ≥ k + 1`. -/
theorem C4_sum_lt {k m : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m) :
    |(Nc k m : ℚ) - Wc k m / 3 ^ (k - 1)| < (m - 2).choose (k - 1) := by
  refine lt_of_le_of_lt (C4_sum_abs hk m) ?_
  have hC : (0 : ℚ) < (m - 2).choose (k - 1) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hP : (0 : ℚ) < 1 / 3 ^ (k - 1) := by positivity
  nlinarith

end Collatz
