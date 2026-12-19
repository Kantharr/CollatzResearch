import Collatz.Basic

/-!
# The tree of numbers leading into 4: theorem B1

Section 2.3 of `research_notes.md`. Level `L` is the set of positive integers whose trajectory first
reaches 4 after exactly `L` steps (level 0 is `{4}`).

* `mem_level_succ`: `n` is on level `L + 1` iff `n > 0`, `n ≠ 4` and `col n` is on level `L`.
* `level_succ`: for `L ≠ 2`, level `L + 1` is the disjoint union of the doubles `2y` of level `L`
  and the odd predecessors `(y - 1)/3` of its nodes `y ≡ 4 (mod 6)` (2 is the only node whose double,
  4, is not a new node, and 2 is on level 2).
* `card_four_mod_six`: for `L ≠ 2`, the nodes `≡ 4 (mod 6)` of level `L + 1` are the doubles of the
  nodes `≡ 2 (mod 3)` of level `L`.
* `B1`: `N_(L+1) = N_L + R2_(L-1)` for `L ≥ 4`, where `R2_j` counts the level-`j` nodes `≡ 2 (mod 3)`.
-/

namespace Collatz

open Finset

theorem col_pos {x : ℤ} (hx : 0 < x) : 0 < col x := by
  unfold col
  split_ifs <;> omega

theorem le_two_mul_col {x : ℤ} (hx : 0 < x) : x ≤ 2 * col x := by
  unfold col
  split_ifs <;> omega

/-- A positive value at most halves at each step. -/
theorem le_iterate (L : ℕ) : ∀ x : ℤ, 0 < x → x ≤ 2 ^ L * col^[L] x ∧ 0 < col^[L] x := by
  induction L with
  | zero => intro x hx; simpa using hx
  | succ L ih =>
    intro x hx
    obtain ⟨h1, h2⟩ := ih (col x) (col_pos hx)
    rw [Function.iterate_succ_apply, pow_succ]
    refine ⟨?_, h2⟩
    have := le_two_mul_col hx
    nlinarith

/-- Level `L`: the positive integers that first reach 4 after exactly `L` steps. (They are at most
`2^(L+2)`, by `le_iterate`.) -/
def level (L : ℕ) : Finset ℤ :=
  (Icc 1 (2 ^ (L + 2))).filter (fun n => col^[L] n = 4 ∧ ∀ j < L, col^[j] n ≠ 4)

theorem mem_level {L : ℕ} {n : ℤ} :
    n ∈ level L ↔ 0 < n ∧ col^[L] n = 4 ∧ ∀ j < L, col^[j] n ≠ 4 := by
  simp only [level, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨h1, -⟩, h4, hf⟩
    exact ⟨by omega, h4, hf⟩
  · rintro ⟨h0, h4, hf⟩
    have := (le_iterate L n h0).1
    rw [h4] at this
    have h2 : (2 : ℤ) ^ (L + 2) = 2 ^ L * 4 := by rw [pow_add]; norm_num
    exact ⟨⟨by omega, by rw [h2]; exact this⟩, h4, hf⟩

theorem mem_level_succ {L : ℕ} {n : ℤ} :
    n ∈ level (L + 1) ↔ 0 < n ∧ n ≠ 4 ∧ col n ∈ level L := by
  rw [mem_level, mem_level]
  constructor
  · rintro ⟨h0, h4, hf⟩
    refine ⟨h0, fun h => hf 0 (by omega) (by simpa using h), col_pos h0, ?_, fun j hj => ?_⟩
    · rwa [Function.iterate_succ_apply] at h4
    · have := hf (j + 1) (by omega)
      rwa [Function.iterate_succ_apply] at this
  · rintro ⟨h0, hn4, -, h4, hf⟩
    refine ⟨h0, by rwa [Function.iterate_succ_apply], fun j hj => ?_⟩
    cases j with
    | zero => simpa using hn4
    | succ j =>
      rw [Function.iterate_succ_apply]
      exact hf j (by omega)

/-- 2 is only on level 2 (2 → 1 → 4). -/
theorem two_mem_level {L : ℕ} (h : (2 : ℤ) ∈ level L) : L = 2 := by
  obtain ⟨-, h4, hf⟩ := mem_level.mp h
  rcases Nat.lt_trichotomy L 2 with hL | hL | hL
  · interval_cases L <;> simp [col] at h4
  · exact hL
  · exact absurd (by simp [col]) (hf 2 hL)

theorem col_two_mul (y : ℤ) : col (2 * y) = y := by
  rw [col_of_even (by omega)]
  omega

/-- **Level `L + 1` from level `L`** (for `L ≠ 2`): the doubles, and the odd predecessors of the nodes
`≡ 4 (mod 6)`. -/
theorem level_succ {L : ℕ} (hL : L ≠ 2) :
    level (L + 1) = (level L).image (fun y => 2 * y) ∪
      ((level L).filter (fun y => y % 6 = 4)).image (fun y => (y - 1) / 3) := by
  ext n
  simp only [mem_union, mem_image, mem_filter, mem_level_succ]
  constructor
  · rintro ⟨h0, hn4, hy⟩
    rcases Int.emod_two_eq_zero_or_one n with hn | hn
    · left
      refine ⟨col n, hy, ?_⟩
      rw [col_of_even hn]
      omega
    · right
      refine ⟨col n, ⟨hy, ?_⟩, ?_⟩ <;> rw [col_of_odd hn] <;> omega
  · rintro (⟨y, hy, rfl⟩ | ⟨y, ⟨hy, h6⟩, rfl⟩)
    · have hy0 := (mem_level.mp hy).1
      have hy2 : y ≠ 2 := fun h => hL (two_mem_level (h ▸ hy))
      exact ⟨by omega, by omega, by rwa [col_two_mul]⟩
    · have hy0 := (mem_level.mp hy).1
      have hodd : (y - 1) / 3 % 2 = 1 := by omega
      refine ⟨by omega, by omega, ?_⟩
      rw [col_of_odd hodd, show 3 * ((y - 1) / 3) + 1 = y by omega]
      exact hy

theorem card_level_succ {L : ℕ} (hL : L ≠ 2) :
    (level (L + 1)).card = (level L).card + ((level L).filter (fun y => y % 6 = 4)).card := by
  rw [level_succ hL, card_union_of_disjoint, card_image_of_injective _ (fun a b h => by simpa using h),
    card_image_of_injOn]
  · intro a ha b hb h
    have ha6 := (mem_filter.mp ha).2
    have hb6 := (mem_filter.mp hb).2
    simp only at h
    omega
  · rw [disjoint_left]
    simp only [mem_image, mem_filter, not_exists, not_and]
    rintro _ ⟨y, -, rfl⟩ z ⟨-, h6⟩ hz
    omega

/-- The nodes `≡ 4 (mod 6)` of level `L + 1` are the doubles of the nodes `≡ 2 (mod 3)` of level `L`
(for `L ≠ 2`). -/
theorem card_four_mod_six {L : ℕ} (hL : L ≠ 2) :
    ((level (L + 1)).filter (fun y => y % 6 = 4)).card =
      ((level L).filter (fun z => z % 3 = 2)).card := by
  have : (level (L + 1)).filter (fun y => y % 6 = 4) =
      ((level L).filter (fun z => z % 3 = 2)).image (fun z => 2 * z) := by
    ext y
    simp only [mem_filter, mem_image, mem_level_succ]
    constructor
    · rintro ⟨⟨h0, -, hy⟩, h6⟩
      refine ⟨y / 2, ?_, by omega⟩
      rw [col_of_even (by omega)] at hy
      exact ⟨hy, by omega⟩
    · rintro ⟨z, ⟨hz, h3⟩, rfl⟩
      have hz0 := (mem_level.mp hz).1
      have hz2 : z ≠ 2 := fun h => hL (two_mem_level (h ▸ hz))
      exact ⟨⟨by omega, by omega, by rwa [col_two_mul]⟩, by omega⟩
  rw [this, card_image_of_injective _ (fun a b h => by simpa using h)]

/-- **Theorem B1.** For `L ≥ 4`, `N_(L+1) = N_L + R2_(L-1)`, where `N_j` is the size of level `j` and
`R2_j` the number of its nodes `≡ 2 (mod 3)`. -/
theorem B1 {L : ℕ} (hL : 4 ≤ L) :
    (level (L + 1)).card = (level L).card + ((level (L - 1)).filter (fun z => z % 3 = 2)).card := by
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  rw [card_level_succ (by omega), card_four_mod_six (by omega), Nat.add_sub_cancel]

end Collatz
