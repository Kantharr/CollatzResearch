import Collatz.Basic

/-!
# Words and numbers: theorems A3 and C1

Sections 2.2 (A3) and 2.4 (C1) of `research_notes.md`.

A word is *admissible* here if it has no two consecutive `O`'s (`NoOO`) and does not end in `O`.

* `realize`: if an admissible word sends a rational `q` with `2q ∈ ℤ` to an integer, then `q` is an
  integer and its Collatz trajectory really follows the word. (The intermediate values lie in
  `ℤ[1/2] ∩ ℤ[1/3] = ℤ`, and the parities are then forced.)
* `A3`: if `3^k ∣ 2^(m+2) - c`, then `n = (2^(m+2) - c) / 3^k` is a **positive** integer (C1) whose
  trajectory has parity word `w` and reaches 4 after exactly `w.length` steps, **for the first
  time** (an earlier 4 would make the word end in `O`).
* Conversely (`real_word`): if `n ≠ 1, 2` first reaches 4 after `L` steps, its word is admissible,
  ends in `E`, and `3^k n + c = 2^(m+2)`.
* `cycle_realize`: the same argument for cycles (Böhm–Sontacchi): an admissible word starting with
  `O` and ending in `E` with `(2^m - 3^k) ∣ c` gives an integer cycle through `c / (2^m - 3^k)`.
-/

namespace Collatz

open Step

/-- No two consecutive odd steps. -/
def NoOO : Word → Prop
  | [] => True
  | [_] => True
  | a :: b :: w => (a = E ∨ b = E) ∧ NoOO (b :: w)

/-- The last letter of a word. -/
def lastStep : Word → Option Step
  | [] => none
  | [a] => some a
  | _ :: b :: w => lastStep (b :: w)

theorem NoOO.tail {a : Step} {w : Word} (h : NoOO (a :: w)) : NoOO w := by
  cases w with
  | nil => trivial
  | cons b w => exact h.2

theorem lastStep_cons (a : Step) {w : Word} (hw : w ≠ []) : lastStep (a :: w) = lastStep w := by
  cases w with
  | nil => exact absurd rfl hw
  | cons b w => rfl

theorem lastStep_append (u : Word) {v : Word} (hv : v ≠ []) : lastStep (u ++ v) = lastStep v := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.cons_append, lastStep_cons a (by simp [hv]), ih]

/-- `ℤ[1/2] ∩ ℤ[1/3] = ℤ`, in the form needed: `2q ∈ ℤ` and `3^k q ∈ ℤ` give `q ∈ ℤ`. -/
theorem int_of_two_three {q : ℚ} {k : ℕ} (h2 : ∃ t : ℤ, 2 * q = t) (h3 : ∃ s : ℤ, 3 ^ k * q = s) :
    ∃ n : ℤ, q = n := by
  obtain ⟨t, ht⟩ := h2
  obtain ⟨s, hs⟩ := h3
  have key : (3 ^ k * t : ℤ) = 2 * s := by
    have : ((3 ^ k * t : ℤ) : ℚ) = ((2 * s : ℤ) : ℚ) := by
      push_cast
      rw [← ht, ← hs]
      ring
    exact_mod_cast this
  have hcop : IsCoprime (2 : ℤ) (3 ^ k) := by
    apply IsCoprime.pow_right
    exact ⟨-1, 1, by norm_num⟩
  obtain ⟨u, rfl⟩ : (2 : ℤ) ∣ t := hcop.dvd_of_dvd_mul_left ⟨s, key⟩
  refine ⟨u, ?_⟩
  have : (2 : ℚ) * q = 2 * u := by rw [ht]; push_cast; ring
  linarith

/-- **Realization.** An admissible word that sends `q` (with `2q ∈ ℤ`) to an integer is followed by
`q`, which is an integer. -/
theorem realize : ∀ (w : Word) (q : ℚ), NoOO w → lastStep w ≠ some O →
    (∃ t : ℤ, 2 * q = t) → (∃ z : ℤ, runQ w q = z) → ∃ n : ℤ, q = n ∧ Follows w n := by
  intro w
  induction w with
  | nil =>
    intro q _ _ _ hz
    obtain ⟨z, hz⟩ := hz
    exact ⟨z, hz, trivial⟩
  | cons s w ih =>
    intro q hw hl h2 hz
    -- q is an integer: 3^k q = 2^m z - c by the formula
    have h3 : ∃ s' : ℤ, 3 ^ kOf (s :: w) * q = s' := by
      obtain ⟨z, hz⟩ := hz
      refine ⟨2 ^ mOf (s :: w) * z - cOf (s :: w), ?_⟩
      rw [runQ_formula] at hz
      have hpos : (2 : ℚ) ^ mOf (s :: w) ≠ 0 := by positivity
      field_simp at hz
      push_cast
      linarith
    obtain ⟨n, rfl⟩ := int_of_two_three h2 h3
    refine ⟨n, rfl, ?_⟩
    cases s with
    | O =>
      have hne : w ≠ [] := by
        rintro rfl
        exact hl rfl
      have hl' : lastStep w ≠ some O := by rwa [lastStep_cons O hne] at hl
      obtain ⟨z, hz⟩ := hz
      obtain ⟨n', hn', hf⟩ := ih (3 * n + 1 : ℤ) hw.tail hl' ⟨2 * (3 * n + 1), by push_cast; ring⟩
        ⟨z, by simpa [runQ, stepQ] using hz⟩
      have hn'' : n' = 3 * n + 1 := by exact_mod_cast hn'.symm
      subst hn''
      -- the next letter is E, so 3n + 1 is even and n is odd
      obtain ⟨b, w', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hb : b = E := by
        rcases hw.1 with h | h
        · exact absurd h (by decide)
        · exact h
      subst hb
      exact ⟨by have := hf.1; omega, hf⟩
    | E =>
      have hl' : lastStep w ≠ some O := by
        cases w with
        | nil => simp [lastStep]
        | cons b w => rwa [lastStep_cons E (by simp)] at hl
      obtain ⟨z, hz⟩ := hz
      obtain ⟨n', hn', hf⟩ := ih ((n : ℚ) / 2) hw.tail hl' ⟨n, by ring⟩
        ⟨z, by simpa [runQ, stepQ] using hz⟩
      have hn2 : n = 2 * n' := by
        have : (n : ℚ) = 2 * n' := by rw [← hn']; ring
        exact_mod_cast this
      subst hn2
      refine ⟨by omega, ?_⟩
      rwa [Int.mul_ediv_cancel_left _ (by norm_num)]

/-- C1: a followed word ending at a positive value starts at a positive value. -/
theorem pos_of_follows : ∀ (w : Word) (x : ℤ), Follows w x → 0 < runZ w x → 0 < x
  | [], _, _, h => h
  | O :: w, x, ⟨hx, hw⟩, h => by
    have := pos_of_follows w _ hw h
    omega
  | E :: w, x, ⟨hx, hw⟩, h => by
    have := pos_of_follows w _ hw h
    omega

theorem follows_append : ∀ (u v : Word) (x : ℤ),
    Follows (u ++ v) x ↔ Follows u x ∧ Follows v (runZ u x)
  | [], v, x => by simp [Follows, runZ]
  | O :: u, v, x => by
    simp only [List.cons_append, Follows, runZ, stepZ, follows_append u v, and_assoc]
  | E :: u, v, x => by
    simp only [List.cons_append, Follows, runZ, stepZ, follows_append u v, and_assoc]

theorem runZ_append : ∀ (u v : Word) (x : ℤ), runZ (u ++ v) x = runZ v (runZ u x)
  | [], _, _ => rfl
  | s :: u, v, x => runZ_append u v (stepZ s x)

/-- From 4 the trajectory is 4, 2, 1, 4, ...: a followed word that returns to 4 is empty or ends in
`O`. -/
theorem from_four : ∀ (u : Word), Follows u 4 → runZ u 4 = 4 → u = [] ∨ lastStep u = some O
  | [], _, _ => Or.inl rfl
  | O :: _, hf, _ => by simp [Follows] at hf
  | [E], _, hr => by simp [runZ, stepZ] at hr
  | E :: O :: _, hf, _ => by simp [Follows] at hf
  | [E, E], _, hr => by simp [runZ, stepZ] at hr
  | E :: E :: E :: _, hf, _ => by simp [Follows] at hf
  | [E, E, O], _, _ => Or.inr rfl
  | E :: E :: O :: a :: u, hf, hr => by
    have h4 : (3 * ((4 : ℤ) / 2 / 2) + 1) = 4 := by norm_num
    have hf' : Follows (a :: u) 4 := by
      obtain ⟨-, -, -, h⟩ := hf
      rwa [h4] at h
    have hr' : runZ (a :: u) 4 = 4 := by
      change runZ (a :: u) (3 * ((4 : ℤ) / 2 / 2) + 1) = 4 at hr
      rwa [h4] at hr
    rcases from_four (a :: u) hf' hr' with h | h
    · exact absurd h (by simp)
    · right
      simpa [lastStep] using h

/-- A trajectory that follows a word not ending in `O` and ends at 4 does not meet 4 earlier. -/
theorem no_early_four {w : Word} {x : ℤ} (hf : Follows w x) (hr : runZ w x = 4)
    (hl : lastStep w ≠ some O) : ∀ j < w.length, col^[j] x ≠ 4 := by
  intro j hj h4
  have hsplit := List.take_append_drop j w
  have hv : w.drop j ≠ [] := by
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [← hsplit] at hf hr hl
  rw [follows_append] at hf
  rw [runZ_append] at hr
  rw [lastStep_append _ hv] at hl
  have hu : runZ (w.take j) x = 4 := by
    rw [hf.1.runZ_eq_iterate, List.length_take, Nat.min_eq_left hj.le]
    exact h4
  rw [hu] at hf hr
  rcases from_four _ hf.2 hr with h | h
  · exact hv h
  · exact hl h

/-- **Theorem A3 (with C1).** If `w` has no `OO`, does not end in `O`, and `3^k ∣ 2^(m+2) - c`, then
`n = (2^(m+2) - c) / 3^k` is a positive integer whose Collatz trajectory has parity word `w` and
reaches 4 for the first time after exactly `w.length` steps. -/
theorem A3 (w : Word) (hw : NoOO w) (hl : lastStep w ≠ some O)
    (hdiv : (3 : ℤ) ^ kOf w ∣ 2 ^ (mOf w + 2) - cOf w) :
    let n := (2 ^ (mOf w + 2) - cOf w) / 3 ^ kOf w
    0 < n ∧ wordOf n w.length = w ∧ col^[w.length] n = 4 ∧ ∀ j < w.length, col^[j] n ≠ 4 := by
  intro n
  obtain ⟨d, hd⟩ := hdiv
  have hn : n = d := by
    show (2 ^ (mOf w + 2) - cOf w) / 3 ^ kOf w = d
    rw [hd, Int.mul_ediv_cancel_left _ (by positivity)]
  have hrun : runQ w (n : ℚ) = 4 := by
    rw [runQ_formula, hn]
    have hd' : ((3 : ℚ) ^ kOf w * d + cOf w) = 2 ^ (mOf w + 2) := by
      have : ((3 ^ kOf w * d + cOf w : ℤ) : ℚ) = ((2 ^ (mOf w + 2) : ℤ) : ℚ) := by
        congr 1
        rw [← hd]
        ring
      push_cast at this
      exact this
    rw [hd', pow_add]
    field_simp
    norm_num
  obtain ⟨n', hn', hf⟩ := realize w n hw hl ⟨2 * n, by push_cast; ring⟩ ⟨4, by rw [hrun]; norm_num⟩
  have hnn : n' = n := by exact_mod_cast hn'.symm
  rw [hnn] at hf
  have hz : runZ w n = 4 := by
    have := hf.cast_runZ
    rw [hrun] at this
    exact_mod_cast this
  refine ⟨pos_of_follows w n hf (by rw [hz]; norm_num), hf.wordOf_eq, ?_,
    no_early_four hf hz hl⟩
  rw [← hf.runZ_eq_iterate, hz]

/-- Real words have no `OO`: after an odd value comes an even one. -/
theorem noOO_wordOf (x : ℤ) (L : ℕ) : NoOO (wordOf x L) := by
  induction L generalizing x with
  | zero => trivial
  | succ L ih =>
    cases L with
    | zero => trivial
    | succ L =>
      refine ⟨?_, ih (col x)⟩
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · left; simp [parity, hx]
      · right
        have : (col x) % 2 = 0 := by rw [col_of_odd hx]; omega
        simp [parity, this]

theorem lastStep_wordOf (x : ℤ) (L : ℕ) :
    lastStep (wordOf x (L + 1)) = some (parity (col^[L] x)) := by
  induction L generalizing x with
  | zero => rfl
  | succ L ih =>
    rw [wordOf, lastStep_cons _ (by simp [wordOf]), ih, Function.iterate_succ_apply]

/-- **Converse of A3.** If `n ∉ {1, 2}` first reaches 4 after `L` steps, its word is admissible (no
`OO`, ends in `E`) and satisfies `3^k n + c = 2^(m+2)`, so `3^k ∣ 2^(m+2) - c`. -/
theorem real_word (n : ℤ) (L : ℕ) (h4 : col^[L] n = 4) (hfirst : ∀ j < L, col^[j] n ≠ 4)
    (h1 : n ≠ 1) (h2 : n ≠ 2) (hL : 0 < L) :
    NoOO (wordOf n L) ∧ lastStep (wordOf n L) = some E ∧
      3 ^ kOf (wordOf n L) * n + cOf (wordOf n L) = 2 ^ (mOf (wordOf n L) + 2) := by
  refine ⟨noOO_wordOf n L, ?_, ?_⟩
  · obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [lastStep_wordOf]
    set y := col^[L] n with hy
    rcases Int.emod_two_eq_zero_or_one y with hx | hx
    · simp [parity, hx]
    · exfalso
      have hcol : col y = 4 := by rw [hy, ← Function.iterate_succ_apply' col L n]; exact h4
      rw [col_of_odd hx] at hcol
      have hy1 : y = 1 := by omega
      -- 1 is only reached from 2, and 2 only from 4
      obtain _ | _ | L := L
      · simp [hy] at hy1; exact h1 hy1
      · have : col n = 1 := by rw [← hy1, hy]; rfl
        rcases Int.emod_two_eq_zero_or_one n with hn | hn
        · rw [col_of_even hn] at this; exact h2 (by omega)
        · rw [col_of_odd hn] at this; omega
      · have hz : col (col^[L + 1] n) = 1 := by
          rw [← Function.iterate_succ_apply' col (L + 1) n]; rw [← hy]; exact hy1
        have hz2 : col^[L + 1] n = 2 := by
          generalize col^[L + 1] n = z at hz
          rcases Int.emod_two_eq_zero_or_one z with hn | hn
          · rw [col_of_even hn] at hz; omega
          · rw [col_of_odd hn] at hz; omega
        have hw4 : col^[L] n = 4 := by
          rw [Function.iterate_succ_apply'] at hz2
          generalize col^[L] n = z at hz2
          rcases Int.emod_two_eq_zero_or_one z with hn | hn
          · rw [col_of_even hn] at hz2; omega
          · rw [col_of_odd hn] at hz2; omega
        exact hfirst L (by omega) hw4
  · have := formula_wordOf n L
    rw [h4] at this
    rw [pow_add]
    linarith

/-- **Cycles (Böhm–Sontacchi).** An admissible word that starts with `O` and ends with `E` (so it has
no `OO` even cyclically) with `(2^m - 3^k) ∣ c` gives an integer `n = c / (2^m - 3^k)` whose
trajectory follows the word and returns to `n`. -/
theorem cycle_realize (w : Word) (hw : NoOO (O :: w)) (hl : lastStep (O :: w) = some E)
    (hdiv : (2 : ℤ) ^ mOf (O :: w) - 3 ^ kOf (O :: w) ∣ cOf (O :: w))
    (hne : (2 : ℤ) ^ mOf (O :: w) ≠ 3 ^ kOf (O :: w)) :
    let n := cOf (O :: w) / (2 ^ mOf (O :: w) - 3 ^ kOf (O :: w))
    Follows (O :: w) n ∧ col^[w.length + 1] n = n := by
  intro n
  obtain ⟨d, hd⟩ := hdiv
  have hD : (2 : ℤ) ^ mOf (O :: w) - 3 ^ kOf (O :: w) ≠ 0 := sub_ne_zero.mpr hne
  have hn : n = d := by
    show cOf (O :: w) / _ = d
    rw [hd, Int.mul_ediv_cancel_left _ hD]
  have hrun : runQ (O :: w) (n : ℚ) = n := by
    rw [runQ_formula, hn]
    have : ((3 : ℚ) ^ kOf (O :: w) * d + cOf (O :: w)) = 2 ^ mOf (O :: w) * d := by
      have h' : ((3 ^ kOf (O :: w) * d + cOf (O :: w) : ℤ) : ℚ) = ((2 ^ mOf (O :: w) * d : ℤ) : ℚ) := by
        congr 1
        rw [hd]
        ring
      push_cast at h'
      exact h'
    rw [this]
    field_simp
  obtain ⟨n', hn', hf⟩ := realize (O :: w) n hw (by rw [hl]; simp)
    ⟨2 * n, by push_cast; ring⟩ ⟨n, by rw [hrun]⟩
  have hnn : n' = n := by exact_mod_cast hn'.symm
  rw [hnn] at hf
  refine ⟨hf, ?_⟩
  have hz : runZ (O :: w) n = n := by
    have := hf.cast_runZ
    rw [hrun] at this
    exact_mod_cast this
  have := hf.runZ_eq_iterate
  rw [List.length_cons] at this
  rw [← this, hz]

end Collatz
