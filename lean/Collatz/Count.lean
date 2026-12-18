import Collatz.Realize
import Collatz.C4Sum

/-!
# N(k, m) counts numbers

`C4Sum.lean` counts e-sequences: `Nc k m` is the number of admissible e-sequences with
`3^k ∣ 2^(m+2) - c`. Here that count is tied to the trajectories themselves (sections 2.2 and 2.4 of
`research_notes.md`):

* `esOf w`: the e-sequence of a word (the number of `E`'s before each `O`); `mkW`: the word built
  from an e-sequence. Under `NoOO`, `card (esOf w) = k` and `cOf w = cS (esOf w)`.
* `realSet k m`: the integers `n ≥ 3` that first reach 4 after exactly `k + m` steps, `k` of them odd.
* `Nc_eq_card_real`: `Nc k m = #(realSet k m)`. The bijection is `s ↦ (2^(m+2) - c) / 3^k` (A3) with
  inverse `n ↦ esOf (wordOf n (k + m))` (`real_word`). That the last odd step sits at a position of
  the parity of `m`, at most `m - 2`, is not assumed: it follows from the congruence mod 3.
* `C4_real`: so `|#(realSet k m) - W(k, m) / 3^(k-1)| < C(m-2, k-1)` for `m ≥ k + 1`.
-/

namespace Collatz

open Step Finset

/-! ## Words and e-sequences -/

/-- The e-sequence of a word: for each `O`, the number of `E`'s before it. -/
def esOf : Word → Finset ℕ
  | [] => ∅
  | O :: w => insert 0 (esOf w)
  | E :: w => (esOf w).image (· + 1)

theorem kOf_add_mOf : ∀ w : Word, kOf w + mOf w = w.length
  | [] => rfl
  | O :: w => by
    simp only [kOf, mOf, List.length_cons]
    have := kOf_add_mOf w
    omega
  | E :: w => by
    simp only [kOf, mOf, List.length_cons]
    have := kOf_add_mOf w
    omega

theorem zero_notMem_esOf {w : Word} (h : NoOO (O :: w)) : 0 ∉ esOf w := by
  cases w with
  | nil => simp [esOf]
  | cons b w =>
    cases b with
    | O => rcases h.1 with h' | h' <;> exact absurd h' (by decide)
    | E => simp [esOf]

theorem card_esOf : ∀ (w : Word), NoOO w → (esOf w).card = kOf w
  | [], _ => rfl
  | O :: w, h => by
    simp only [esOf, kOf]
    rw [card_insert_of_notMem (zero_notMem_esOf h), card_esOf w h.tail]
  | E :: w, h => by
    simp only [esOf, kOf]
    rw [card_image_of_injective _ (add_left_injective 1), card_esOf w h.tail]

theorem cS_image_succ (s : Finset ℕ) : cS (s.image (· + 1)) = 2 * cS s := by
  unfold cS
  rw [sum_image (fun a _ b _ h => by simpa using h), mul_sum]
  apply sum_congr rfl
  intro x _
  have : (s.image (· + 1)).filter (fun y => x + 1 < y) =
      (s.filter (fun y => x < y)).image (· + 1) := by
    rw [filter_image]
    congr 1
  rw [this, card_image_of_injective _ (add_left_injective 1), pow_succ]
  ring

theorem cS_insert_zero {t : Finset ℕ} (h : 0 ∉ t) : cS (insert 0 t) = 3 ^ t.card + cS t := by
  unfold cS
  rw [sum_insert h]
  congr 1
  · have : (insert 0 t).filter (fun y => 0 < y) = t := by
      ext y
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | hy, hlt⟩
        · exact absurd hlt (lt_irrefl 0)
        · exact hy
      · intro hy
        exact ⟨Or.inr hy, Nat.pos_of_ne_zero (fun h0 => h (h0 ▸ hy))⟩
    rw [this, pow_zero, mul_one]
  · apply sum_congr rfl
    intro x _
    rw [filter_insert]
    simp

/-- **The two definitions of `c` agree**: `cOf w = cS (esOf w)` for words with no `OO`. -/
theorem cOf_eq_cS : ∀ (w : Word), NoOO w → cOf w = cS (esOf w)
  | [], _ => by simp [cOf, esOf, cS]
  | O :: w, h => by
    simp only [cOf, esOf]
    rw [cS_insert_zero (zero_notMem_esOf h), card_esOf w h.tail, cOf_eq_cS w h.tail]
  | E :: w, h => by
    simp only [cOf, esOf]
    rw [cS_image_succ, cOf_eq_cS w h.tail]

theorem pos_mOf : ∀ (w : Word), w ≠ [] → lastStep w ≠ some O → 0 < mOf w
  | [], h, _ => absurd rfl h
  | [O], _, hl => absurd rfl hl
  | O :: b :: w, _, hl => by
    rw [lastStep_cons O (by simp)] at hl
    simp only [mOf]
    exact pos_mOf (b :: w) (by simp) hl
  | E :: w, _, _ => by
    simp only [mOf]
    omega

/-- In a word not ending in `O`, every `O` has an `E` after it: all positions are `< m`. -/
theorem lt_mOf_of_mem : ∀ (w : Word), lastStep w ≠ some O → ∀ x ∈ esOf w, x < mOf w
  | [], _, x, hx => by simp [esOf] at hx
  | O :: w, hl, x, hx => by
    have hne : w ≠ [] := by
      rintro rfl
      exact hl rfl
    rw [lastStep_cons O hne] at hl
    simp only [esOf, mem_insert] at hx
    simp only [mOf]
    rcases hx with rfl | hx
    · exact pos_mOf w hne hl
    · exact lt_mOf_of_mem w hl x hx
  | E :: w, hl, x, hx => by
    simp only [esOf, mem_image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    simp only [mOf]
    have hne : w ≠ [] := by
      rintro rfl
      simp [esOf] at hy
    rw [lastStep_cons E hne] at hl
    have := lt_mOf_of_mem w hl y hy
    omega

/-! ## From an e-sequence to a word -/

/-- The word with `r` even steps whose `O`'s sit at the positions `x < r` with `f x`. -/
def mkW : (ℕ → Bool) → ℕ → Word
  | _, 0 => []
  | f, r + 1 => if f 0 then O :: E :: mkW (fun x => f (x + 1)) r else E :: mkW (fun x => f (x + 1)) r

theorem esOf_mkW : ∀ (f : ℕ → Bool) (r : ℕ), esOf (mkW f r) = (range r).filter (fun x => f x = true)
  | f, 0 => by simp [mkW, esOf]
  | f, r + 1 => by
    have ih := esOf_mkW (fun x => f (x + 1)) r
    ext x
    rcases x with _ | x
    · cases h0 : f 0 <;> simp [mkW, esOf, ih, h0]
    · cases h0 : f 0 <;> simp [mkW, esOf, ih, h0]

theorem mOf_mkW : ∀ (f : ℕ → Bool) (r : ℕ), mOf (mkW f r) = r
  | f, 0 => rfl
  | f, r + 1 => by
    have := mOf_mkW (fun x => f (x + 1)) r
    cases h0 : f 0 <;> simp [mkW, h0, mOf, this]

theorem noOO_E_cons {v : Word} (h : NoOO v) : NoOO (E :: v) := by
  cases v with
  | nil => trivial
  | cons b w => exact ⟨Or.inl rfl, h⟩

theorem noOO_mkW : ∀ (f : ℕ → Bool) (r : ℕ), NoOO (mkW f r)
  | f, 0 => trivial
  | f, r + 1 => by
    have hE := noOO_E_cons (noOO_mkW (fun x => f (x + 1)) r)
    simp only [mkW]
    split_ifs
    · exact ⟨Or.inr rfl, hE⟩
    · exact hE

theorem lastStep_E_cons {v : Word} (h : lastStep v ≠ some O) : lastStep (E :: v) ≠ some O := by
  cases v with
  | nil => simp [lastStep]
  | cons b w => exact h

theorem lastStep_mkW : ∀ (f : ℕ → Bool) (r : ℕ), lastStep (mkW f r) ≠ some O
  | f, 0 => by simp [mkW, lastStep]
  | f, r + 1 => by
    have hE := lastStep_E_cons (lastStep_mkW (fun x => f (x + 1)) r)
    simp only [mkW]
    split_ifs
    · exact hE
    · exact hE

/-- Every admissible e-sequence is the e-sequence of a word with no `OO`, not ending in `O`. -/
theorem of_adm {k m : ℕ} {s : Finset ℕ} (hs : s ∈ admS k m) :
    ∃ w : Word, NoOO w ∧ lastStep w ≠ some O ∧ esOf w = s ∧ kOf w = k ∧ mOf w = m ∧
      w.length = k + m ∧ cOf w = cS s := by
  simp only [admS, mem_filter, mem_powersetCard] at hs
  obtain ⟨⟨hsub, hcard⟩, -⟩ := hs
  set w := mkW (fun x => decide (x ∈ s)) m
  have hw : NoOO w := noOO_mkW _ _
  have hes : esOf w = s := by
    rw [esOf_mkW]
    ext x
    simp only [mem_filter, mem_range, decide_eq_true_eq]
    constructor
    · exact fun h => h.2
    · intro hx
      have := mem_range.mp (hsub hx)
      exact ⟨by omega, hx⟩
  have hk : kOf w = k := by rw [← card_esOf w hw, hes, hcard]
  have hm : mOf w = m := mOf_mkW _ _
  refine ⟨w, hw, lastStep_mkW _ _, hes, hk, hm, ?_, by rw [cOf_eq_cS w hw, hes]⟩
  rw [← kOf_add_mOf, hk, hm]

/-! ## Arithmetic facts -/

theorem cS_nonneg (s : Finset ℕ) : 0 ≤ cS s := sum_nonneg (fun _ _ => by positivity)

/-- `c ≡ 2^(e_(k-1)) (mod 3)`: every other term has a factor 3 (P4). -/
theorem cS_mod_three {s : Finset ℕ} {e : ℕ} (he : e ∈ s) (hmax : ∀ y ∈ s, y ≤ e) :
    (3 : ℤ) ∣ cS s - 2 ^ e := by
  have hlt : ∀ y ∈ s.erase e, y < e := fun y hy =>
    lt_of_le_of_ne (hmax y (mem_of_mem_erase hy)) (ne_of_mem_erase hy)
  rw [← insert_erase he, cS_insert hlt]
  exact ⟨cS (s.erase e), by ring⟩

theorem two_pow_mod_three (a : ℕ) : (2 : ℤ) ^ a % 3 = if a % 2 = 0 then 1 else 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, Int.mul_emod, ih]
    split_ifs with h1 h2 h2 <;> omega

theorem parity_of_dvd {a b : ℕ} (h : (3 : ℤ) ∣ 2 ^ a - 2 ^ b) : a % 2 = b % 2 := by
  have ha := two_pow_mod_three a
  have hb := two_pow_mod_three b
  generalize (2 : ℤ) ^ a = X at ha h
  generalize (2 : ℤ) ^ b = Y at hb h
  split_ifs at ha hb <;> omega

/-! ## The bijection -/

/-- The integers `n ≥ 3` that first reach 4 after exactly `k + m` steps, `k` of them odd. (Every such
`n` is below `2^(m+2)`, since `3^k n + c = 2^(m+2)`.) -/
def realSet (k m : ℕ) : Finset ℤ :=
  (Icc 3 (2 ^ (m + 2))).filter
    (fun n => col^[k + m] n = 4 ∧ (∀ j < k + m, col^[j] n ≠ 4) ∧ kOf (wordOf n (k + m)) = k)

/-- The good e-sequences of `Nc`. -/
def goodS (k m : ℕ) : Finset (Finset ℕ) :=
  (admS k m).filter (fun s => (3 : ℤ) ^ k ∣ 2 ^ (m + 2) - cS s)

/-- A3 direction: a good e-sequence gives a number in `realSet` whose word has that e-sequence. -/
theorem real_of_good {k m : ℕ} (hk : 1 ≤ k) {s : Finset ℕ} (hs : s ∈ goodS k m) :
    (2 ^ (m + 2) - cS s) / 3 ^ k ∈ realSet k m ∧
      esOf (wordOf ((2 ^ (m + 2) - cS s) / 3 ^ k) (k + m)) = s := by
  obtain ⟨hadm, hdvd⟩ := mem_filter.mp hs
  have hm2 : 2 ≤ m := by
    simp only [admS, mem_filter, mem_powersetCard] at hadm
    obtain ⟨⟨hsub, hcard⟩, e, he, -⟩ := hadm
    have := mem_range.mp (hsub he)
    omega
  obtain ⟨w, hw, hl, hes, hkw, hmw, hlen, hc⟩ := of_adm hadm
  have hdiv : (3 : ℤ) ^ kOf w ∣ 2 ^ (mOf w + 2) - cOf w := by
    rw [hkw, hmw, hc]
    exact hdvd
  obtain ⟨hpos, hword, h4, hfirst⟩ := A3 w hw hl hdiv
  rw [hkw, hmw, hc] at hpos
  rw [hkw, hmw, hc, hlen] at hword h4 hfirst
  set n := (2 ^ (m + 2) - cS s) / 3 ^ k with hn
  refine ⟨?_, by rw [hword, hes]⟩
  simp only [realSet, mem_filter, mem_Icc]
  refine ⟨⟨?_, ?_⟩, h4, hfirst, by rw [hword, hkw]⟩
  · have h1 : n ≠ 1 := fun h => hfirst 1 (by omega) (by rw [h]; norm_num [col])
    have h2 : n ≠ 2 := fun h => hfirst 2 (by omega) (by rw [h]; norm_num [col])
    omega
  · obtain ⟨d, hd⟩ := hdvd
    have hnd : n = d := by rw [hn, hd, Int.mul_ediv_cancel_left _ (by positivity)]
    have h3k : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
    have hc0 := cS_nonneg s
    rw [hnd] at hpos ⊢
    nlinarith

/-- `real_word` direction: a number in `realSet` has a good e-sequence, which gives it back. -/
theorem good_of_real {k m : ℕ} (hk : 1 ≤ k) {n : ℤ} (hn : n ∈ realSet k m) :
    esOf (wordOf n (k + m)) ∈ goodS k m ∧
      (2 ^ (m + 2) - cS (esOf (wordOf n (k + m)))) / 3 ^ k = n := by
  simp only [realSet, mem_filter, mem_Icc] at hn
  obtain ⟨⟨h3, -⟩, h4, hfirst, hkw⟩ := hn
  obtain ⟨hw, hl, hf⟩ := real_word n (k + m) h4 hfirst (by omega) (by omega) (by omega)
  set w := wordOf n (k + m) with hwdef
  have hlen : w.length = k + m := length_wordOf n (k + m)
  have hmw : mOf w = m := by
    have := kOf_add_mOf w
    omega
  rw [hkw, hmw, cOf_eq_cS w hw] at hf
  have hcard : (esOf w).card = k := by rw [card_esOf w hw, hkw]
  have hlt := lt_mOf_of_mem w (by simp [hl])
  rw [hmw] at hlt
  have hne : (esOf w).Nonempty := card_pos.mp (by omega)
  set e := (esOf w).max' hne
  have he : e ∈ esOf w := max'_mem _ hne
  have hmax : ∀ y ∈ esOf w, y ≤ e := fun y hy => le_max' _ y hy
  have hdvd : (3 : ℤ) ^ k ∣ 2 ^ (m + 2) - cS (esOf w) := ⟨n, by linarith⟩
  have h3e : (3 : ℤ) ∣ 2 ^ (m + 2) - 2 ^ e := by
    have a := dvd_trans (dvd_pow_self 3 (by omega : k ≠ 0)) hdvd
    have b := cS_mod_three he hmax
    have := dvd_add a b
    rwa [show (2 : ℤ) ^ (m + 2) - cS (esOf w) + (cS (esOf w) - 2 ^ e) = 2 ^ (m + 2) - 2 ^ e by
      ring] at this
  have hpar := parity_of_dvd h3e
  have hem := hlt e he
  refine ⟨mem_filter.mpr ⟨?_, hdvd⟩, ?_⟩
  · simp only [admS, mem_filter, mem_powersetCard]
    refine ⟨⟨?_, hcard⟩, e, he, hmax, by omega⟩
    intro y hy
    have := hmax y hy
    exact mem_range.mpr (by omega)
  · rw [show (2 : ℤ) ^ (m + 2) - cS (esOf w) = 3 ^ k * n by linarith]
    exact Int.mul_ediv_cancel_left _ (by positivity)

/-- **`N(k, m)` counts numbers.** The good e-sequences are in bijection with the `n ≥ 3` that first
reach 4 after `k + m` steps, `k` of them odd. -/
theorem Nc_eq_card_real {k m : ℕ} (hk : 1 ≤ k) : Nc k m = (realSet k m).card := by
  rw [Nc]
  exact card_bij' (fun s _ => (2 ^ (m + 2) - cS s) / 3 ^ k) (fun n _ => esOf (wordOf n (k + m)))
    (fun s hs => (real_of_good hk hs).1) (fun n hn => (good_of_real hk hn).1)
    (fun s hs => (real_of_good hk hs).2) (fun n hn => (good_of_real hk hn).2)

/-- **Theorem C4 for the numbers themselves** (section 2.4): for `m ≥ k + 1`,
`|#{n ≥ 3 first reaching 4 with k odd and m even steps} - W(k, m) / 3^(k-1)| < C(m-2, k-1)`. -/
theorem C4_real {k m : ℕ} (hk : 1 ≤ k) (hm : k + 1 ≤ m) :
    |((realSet k m).card : ℚ) - Wc k m / 3 ^ (k - 1)| < (m - 2).choose (k - 1) := by
  rw [← Nc_eq_card_real hk]
  exact C4_sum_lt hk hm

end Collatz
