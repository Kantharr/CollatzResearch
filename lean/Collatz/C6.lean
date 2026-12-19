import Collatz.Scale

/-!
# Theorem C6: the backward walk never meets a multiple of 3 before the last O-step

Section 2.8 of `research_notes.md`. Read a real word backwards from 4: `u_0 = 4`,
`u_(t+1) = (u_t 2^(h_t) - 1)/3`, `n = u_k 2^(e_0)`. The values `u_1, ..., u_k` are the odd values of the
trajectory, last to first: `u_1` is the entry `x` with `3x + 1 = 4^j` (E3) and `u_k` the first odd
value. **C6**: `u_j ≢ 0 (mod 3)` for `1 ≤ j < k`, i.e. every odd value except the first is a unit
mod 3. Forward, this is one line: an odd value reached after an odd step `3y + 1 = 2^a x` is not a
multiple of 3 (`C6`, from `kOf_zero_of_dvd_three`).

* `kOf_last_odd`, `prev_odd`: the structure of the walk. If `x = col^[i] n` has an odd step before it,
  the previous odd value `y` satisfies `3y + 1 = 2^h x` and has one odd step fewer before it.
* `C6_entry` (level 1): if `k ≥ 2`, the entry `x = (4^j - 1)/3` has `3 ∤ x`, so `3 ∤ j`. In the
  notation of 2.8 (`j = t + 2`), `t ≢ 1 (mod 3)`: the dead entries 21, 1365, ... of E3 are never used.
* `C6_level2` (level 2): if `k ≥ 3`, the next value up, `y` with `3y + 1 = 2^h x`, has `3 ∤ y`, so
  `2^h x ≢ 1 (mod 9)`. With `h = d - 2 - 2t` this excludes one more class of `t` mod 9.

For `n ∈ realSet k m` apply these with `level_of_real` (level `k + m`).

Not formalized: the 3-adic form for a whole residue class of last positions (2.8 uses it for classes
`t*` whose representative is not an allowed position), and the model built on C6 (C5).
-/

namespace Collatz

open Step Finset

/-- If `col^[i] n` is odd and only even values follow up to step `L`, the word of the first `L`
steps has exactly one odd step more than the word of the first `i`. -/
theorem kOf_last_odd {n : ℤ} {i L : ℕ} (hiL : i < L) (ho : col^[i] n % 2 = 1)
    (hafter : ∀ t, i < t → t < L → col^[t] n % 2 = 0) :
    kOf (wordOf n L) = kOf (wordOf n i) + 1 := by
  have h := kOf_wordOf_add i (L - i) n
  rw [show i + (L - i) = L by omega] at h
  have hp : parity (col^[i] n) = O := by simp [parity, ho]
  have h0 := kOf_eq_zero_of_even (L - i - 1) (col^[i + 1] n) (fun s hs => by
    rw [← Function.iterate_add_apply]
    exact hafter _ (by omega) (by omega))
  have hc : col (col^[i] n) = col^[i + 1] n := (Function.iterate_succ_apply' col i n).symm
  rw [h, show L - i = (L - i - 1) + 1 by omega]
  simp only [wordOf, hp, kOf]
  rw [hc, h0]

/-- **The previous odd value.** If there is an odd step among the first `i` steps of `n`, the last
one is at some `i' < i`, and `3 · col^[i'] n + 1 = 2^(i - i' - 1) · col^[i] n` (only halvings in
between), with one odd step fewer before `i'` than before `i`. -/
theorem prev_odd {n : ℤ} {i : ℕ} (hk : 1 ≤ kOf (wordOf n i)) :
    ∃ i' < i, col^[i'] n % 2 = 1 ∧ 3 * col^[i'] n + 1 = 2 ^ (i - i' - 1) * col^[i] n ∧
      kOf (wordOf n i) = kOf (wordOf n i') + 1 := by
  classical
  have hodd : ∃ t < i, col^[t] n % 2 = 1 := by
    by_contra hno
    push Not at hno
    have := kOf_eq_zero_of_even i n (fun t ht => by
      rcases Int.emod_two_eq_zero_or_one (col^[t] n) with h | h
      · exact h
      · exact absurd h (hno t ht))
    omega
  obtain ⟨t0, ht0, hP0⟩ := hodd
  set i' := Nat.findGreatest (fun t => col^[t] n % 2 = 1) (i - 1) with hi'
  have hle : i' ≤ i - 1 := Nat.findGreatest_le _
  have hPi : col^[i'] n % 2 = 1 := Nat.findGreatest_spec (P := fun t => col^[t] n % 2 = 1)
    (show t0 ≤ i - 1 by omega) hP0
  have hafter : ∀ t, i' < t → t < i → col^[t] n % 2 = 0 := by
    intro t h1 h2
    have := Nat.findGreatest_is_greatest (P := fun t => col^[t] n % 2 = 1) h1 (by omega)
    rcases Int.emod_two_eq_zero_or_one (col^[t] n) with h | h
    · exact h
    · exact absurd h this
  have hhalf := halvings n (i' + 1) (i - (i' + 1)) (fun t h1 h2 => hafter t (by omega) (by omega))
  rw [show i' + 1 + (i - (i' + 1)) = i by omega, Function.iterate_succ_apply', col_of_odd hPi]
    at hhalf
  refine ⟨i', by omega, hPi, ?_, kOf_last_odd (by omega) hPi hafter⟩
  rw [hhalf, show i - i' - 1 = i - (i' + 1) by omega]

/-- **C6.** A value of the trajectory with an odd step before it is not a multiple of 3. So every
odd value except the first (the backward-walk values `u_1, ..., u_(k-1)`) is a unit mod 3. -/
theorem C6 (n : ℤ) (i : ℕ) (hk : 1 ≤ kOf (wordOf n i)) : ¬ 3 ∣ col^[i] n := fun h3 => by
  have := kOf_zero_of_dvd_three i n h3
  omega

/-- **C6 at level 1.** If `n` on level `L` has `k ≥ 2` odd steps, its entry `x = (4^j - 1)/3` (the
last odd value, followed only by halvings) is not a multiple of 3, and `3 ∤ j`. -/
theorem C6_entry {L : ℕ} {n : ℤ} (hn : n ∈ level L) (hk : 2 ≤ kOf (wordOf n L)) :
    ∃ i < L, ∃ j : ℕ, col^[i] n % 2 = 1 ∧ 3 * col^[i] n + 1 = 4 ^ j ∧
      (∀ t, i < t → t < L → col^[t] n % 2 = 0) ∧ kOf (wordOf n L) = kOf (wordOf n i) + 1 ∧
      ¬ 3 ∣ col^[i] n ∧ ¬ 3 ∣ j := by
  have hodd : ∃ i < L, col^[i] n % 2 = 1 := by
    by_contra hno
    push Not at hno
    have := kOf_eq_zero_of_even L n (fun i hi => by
      rcases Int.emod_two_eq_zero_or_one (col^[i] n) with h | h
      · exact h
      · exact absurd h (hno i hi))
    omega
  obtain ⟨i, hi, j, h1, h2, -, h4, h5, -⟩ := entry hn hodd
  have hkk := kOf_last_odd hi h1 h4
  have hx3 := C6 n i (by omega)
  refine ⟨i, hi, j, h1, h2, h4, hkk, hx3, fun hj => hx3 ?_⟩
  have : (j : ℤ) % 3 = 0 := by omega
  exact Int.dvd_of_emod_eq_zero (by omega)

/-- **C6 at level 2.** If `n` on level `L` has `k ≥ 3` odd steps, with entry `x = (4^j - 1)/3`, then
the odd value `y` before it, `3y + 1 = 2^h x`, is not a multiple of 3, so `2^h x ≢ 1 (mod 9)`. -/
theorem C6_level2 {L : ℕ} {n : ℤ} (hn : n ∈ level L) (hk : 3 ≤ kOf (wordOf n L)) :
    ∃ i' i j h : ℕ, i' < i ∧ i < L ∧ 3 * col^[i] n + 1 = 4 ^ j ∧ ¬ 3 ∣ j ∧
      (∀ t, i < t → t < L → col^[t] n % 2 = 0) ∧
      3 * col^[i'] n + 1 = 2 ^ h * col^[i] n ∧ ¬ 3 ∣ col^[i'] n ∧ 2 ^ h * col^[i] n % 9 ≠ 1 := by
  obtain ⟨i, hi, j, -, h2, h4, hkk, -, hj⟩ := C6_entry hn (by omega)
  obtain ⟨i', hi', -, hrel, hkk'⟩ := prev_odd (n := n) (i := i) (by omega)
  have hy3 := C6 n i' (by omega)
  refine ⟨i', i, j, i - i' - 1, hi', hi, h2, hj, h4, hrel, hy3, fun h9 => hy3 ?_⟩
  generalize 2 ^ (i - i' - 1) * col^[i] n = z at hrel h9
  exact Int.dvd_of_emod_eq_zero (by omega)

end Collatz
