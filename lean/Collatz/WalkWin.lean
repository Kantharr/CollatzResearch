import Collatz.WalkData

/-!
# The walk certificate, checked window by window

`WalkData.lean` states what a certificate must satisfy (`Valid`). Here the certificate is a list of
chunks of 500 cells (`chunkCell C i` is entry `i % 500` of chunk `i / 500`), and the check is split into
one Boolean test per chunk, `winOK HC EC lo c`, which reads chunk `c` and the two chunks an up-step
(81 chunks ahead), a down-step (138 chunks ahead, read backwards) or the reward recursion (1 chunk
ahead) reaches. `valid_of_windows` proves that the 601 tests together give `Valid`.

Each test touches at most 2,000 numbers, so each is a small kernel evaluation; this is what lets
the external kernels of `lake check --paranoid` (lean4lean, nanoda, con-leche, con-ron) check the
certificate too: on the eleven whole-list checks used before, they ran out of time, stack or fuel.
-/

namespace Collatz.WalkCert

/-- Cell `i` of a list of chunks of 500 cells. -/
def chunkCell (C : List (List ℕ)) (i : ℕ) : ℕ := (C.getD (i / 500) []).getD (i % 500) 0

/-- The cells `500 c + a, 500 c + a + 1, ...`, read across a chunk boundary (up to 500 of them, fewer
at the end of the list). -/
def shifted (C : List (List ℕ)) (c a : ℕ) : List ℕ :=
  (C.getD (c + a / 500) [] ++ C.getD (c + a / 500 + 1) []).drop (a % 500)

/-- The expected length of chunk `c`: 500, except the last chunk (the tail cell `nC`). -/
def chunkLen (c : ℕ) : ℕ := if c < 600 then 500 else 1

/-- The value of the tail cell. -/
def tailVal (HC : List (List ℕ)) : ℕ := (HC.getD 600 []).getD 0 0

def wLen (HC EC : List (List ℕ)) (c : ℕ) : Bool :=
  (HC.getD c []).length == chunkLen c && (EC.getD c []).length == chunkLen c

def wRange (HC : List (List ℕ)) (lo c : ℕ) : Bool :=
  (HC.getD c []).all (fun h => decide (lo ≤ h) && decide (h ≤ lo + Rcap))

def wE0 (EC : List (List ℕ)) (c : ℕ) : Bool := decide (0 < c) || (EC.getD 0 []).getD 0 0 == sc

def upW (L M U : List ℕ) : Bool :=
  (List.zipWith (fun (p : ℕ × ℕ) h' => decide (1000 * p.1 + 1000 * h' ≤ 1000 * p.2 + 723 * sc))
    (List.zip M L) U).all (fun b => b)

def dnW (L D : List ℕ) : Bool := (List.zipWith (fun hi hj => decide (hi ≤ hj)) L D).all (fun b => b)

def wUp (HC EC : List (List ℕ)) (c : ℕ) : Bool :=
  decide (518 < c) ||
    (upW (HC.getD c []) (EC.getD c []) (shifted HC c up0) &&
      upW (HC.getD c []) (EC.getD c []) (shifted HC c up1))

/-- Up-steps from the cells `j ≥ nC - up0 = 259454` land in the tail cell. -/
def wTailUp (HC EC : List (List ℕ)) (c : ℕ) : Bool :=
  decide (c < 518) ||
    ((List.zip (EC.getD c []) (HC.getD c [])).drop (259454 - 500 * c)).all
      (fun p => decide (1000 * p.1 + 1000 * tailVal HC ≤ 1000 * p.2 + 723 * sc))

def wDn (HC : List (List ℕ)) (c : ℕ) : Bool :=
  decide (461 < c) ||
    (dnW (HC.getD c []) (shifted HC c dn0) && dnW (HC.getD c []) (shifted HC c dn1))

/-- Down-steps from the tail cell reach every cell `i ≥ nC - dn0 = 230685`. -/
def wTailDn (HC : List (List ℕ)) (c : ℕ) : Bool :=
  decide (c < 461) || ((HC.getD c []).drop (230685 - 500 * c)).all (fun h => decide (h ≤ tailVal HC))

def wErec (EC : List (List ℕ)) (c : ℕ) : Bool :=
  decide (599 < c) ||
    (List.zipWith (fun a b => decide (a * Q ≤ b * sc)) (EC.getD c []) (shifted EC c 1)).all
      (fun b => b)

/-- The test for chunk `c`. -/
def winOK (HC EC : List (List ℕ)) (lo c : ℕ) : Bool :=
  wLen HC EC c && wRange HC lo c && wE0 EC c && wUp HC EC c && wTailUp HC EC c && wDn HC c &&
    wTailDn HC c && wErec EC c

/-- `P 0 ∧ P 1 ∧ ... ∧ P n`, nested to the left; a proof is a chain of `And.intro`. Defined by
`Nat.rec` directly, so that unfolding it at a numeral is one step for every kernel. -/
def AllLe (P : ℕ → Prop) (n : ℕ) : Prop := Nat.rec (P 0) (fun k ih => ih ∧ P (k + 1)) n

theorem AllLe.get {P : ℕ → Prop} : ∀ {n}, AllLe P n → ∀ c ≤ n, P c
  | 0, h, c, hc => by rw [Nat.le_zero.1 hc]; exact h
  | n + 1, h, c, hc => by
    have h' : AllLe P n ∧ P (n + 1) := h
    rcases Nat.lt_or_ge c (n + 1) with hlt | hge
    · exact AllLe.get h'.1 c (by omega)
    · rw [show c = n + 1 by omega]; exact h'.2

/-! ## Soundness -/

theorem chunkCell_eq (C : List (List ℕ)) (c r : ℕ) (hr : r < (C.getD c []).length) (h5 : r < 500) :
    chunkCell C (500 * c + r) = (C.getD c [])[r] := by
  rw [chunkCell, show (500 * c + r) / 500 = c by omega, show (500 * c + r) % 500 = r by omega,
    List.getD_eq_getElem _ _ hr]

theorem shifted_length (C : List (List ℕ)) (c a : ℕ) :
    (shifted C c a).length =
      (C.getD (c + a / 500) []).length + (C.getD (c + a / 500 + 1) []).length - a % 500 := by
  simp [shifted]

theorem shifted_get (C : List (List ℕ)) (c a r : ℕ) (hA : (C.getD (c + a / 500) []).length = 500)
    (hr5 : r < 500) (hr : r < (shifted C c a).length) :
    (shifted C c a)[r] = chunkCell C (500 * c + r + a) := by
  have hr' := hr
  rw [shifted_length, hA] at hr'
  have hm : a % 500 < 500 := Nat.mod_lt _ (by norm_num)
  have ha : a = 500 * (a / 500) + a % 500 := (Nat.div_add_mod a 500).symm
  have e : (shifted C c a)[r] = (C.getD (c + a / 500) [] ++ C.getD (c + a / 500 + 1) [])[a % 500 + r]'(by
      rw [List.length_append]; omega) := by
    simp only [shifted, List.getElem_drop]
  rw [e, List.getElem_append]
  split
  · rename_i h
    rw [hA] at h
    rw [chunkCell, show (500 * c + r + a) / 500 = c + a / 500 by omega,
      show (500 * c + r + a) % 500 = a % 500 + r by omega]
    have hb : a % 500 + r < (C.getD (c + a / 500) []).length := by omega
    exact List.getElem_eq_getD 0
  · rename_i h
    rw [hA] at h
    simp only [hA]
    rw [chunkCell, show (500 * c + r + a) / 500 = c + a / 500 + 1 by omega,
      show (500 * c + r + a) % 500 = a % 500 + r - 500 by omega]
    have hb : a % 500 + r - 500 < (C.getD (c + a / 500 + 1) []).length := by omega
    exact List.getElem_eq_getD 0

theorem valid_of_windows {HC EC : List (List ℕ)} {lo : ℕ}
    (hw : ∀ c ≤ 600, winOK HC EC lo c = true) : Valid (chunkCell HC) (chunkCell EC) lo := by
  have W : ∀ c ≤ 600, wLen HC EC c = true ∧ wRange HC lo c = true ∧ wE0 EC c = true ∧
      wUp HC EC c = true ∧ wTailUp HC EC c = true ∧ wDn HC c = true ∧ wTailDn HC c = true ∧
      wErec EC c = true := by
    intro c hc
    have := hw c hc
    simp only [winOK, Bool.and_eq_true] at this
    tauto
  have hL : ∀ c ≤ 600, (HC.getD c []).length = chunkLen c := fun c hc => by
    have := (W c hc).1; simp only [wLen, Bool.and_eq_true, beq_iff_eq] at this; exact this.1
  have hM : ∀ c ≤ 600, (EC.getD c []).length = chunkLen c := fun c hc => by
    have := (W c hc).1; simp only [wLen, Bool.and_eq_true, beq_iff_eq] at this; exact this.2
  have h500 : ∀ c < 600, chunkLen c = 500 := fun c hc => by simp [chunkLen, hc]
  have h600 : chunkLen 600 = 1 := rfl
  -- every cell `j ≤ nC` sits at position `j % 500` of chunk `j / 500`, inside the chunk
  have hpos : ∀ j ≤ nC, j % 500 < chunkLen (j / 500) := fun j hj => by
    simp only [nC] at hj
    unfold chunkLen; split <;> omega
  have hdec : ∀ j, j = 500 * (j / 500) + j % 500 := fun j => (Nat.div_add_mod j 500).symm
  have hcH : ∀ j, (hj : j ≤ nC) → chunkCell HC j = (HC.getD (j / 500) [])[j % 500]'(by
      rw [hL _ (by simp only [nC] at hj; omega)]; exact hpos j hj) := fun j hj => by
    conv_lhs => rw [hdec j]
    exact chunkCell_eq _ _ _ _ (Nat.mod_lt _ (by norm_num))
  have hcE : ∀ j, (hj : j ≤ nC) → chunkCell EC j = (EC.getD (j / 500) [])[j % 500]'(by
      rw [hM _ (by simp only [nC] at hj; omega)]; exact hpos j hj) := fun j hj => by
    conv_lhs => rw [hdec j]
    exact chunkCell_eq _ _ _ _ (Nat.mod_lt _ (by norm_num))
  have htail : chunkCell HC 300000 = tailVal HC := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- e0
    have := (W 0 (by norm_num)).2.2.1
    simp only [wE0, lt_irrefl, decide_false, Bool.false_or, beq_iff_eq] at this
    exact this
  · -- up
    intro j hj i hi1 hi2
    have hjn : j ≤ 300000 := hj
    simp only [u0, u1, nC, up0, up1] at hi1 hi2
    set c := j / 500 with hc
    have hjc := hdec j
    by_cases hcase : j + 40547 ≤ 300000
    · have hj' : j < 300000 := by omega
      simp only [hj', ↓reduceIte] at hi1 hi2
      have hc518 : c ≤ 518 := by omega
      have hup := (W c (by omega)).2.2.2.1
      simp only [wUp, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hup
      rcases hup with hbad | ⟨hu0, hu1⟩
      · omega
      have key : ∀ a, (a = up0 ∨ a = up1) → upW (HC.getD c []) (EC.getD c []) (shifted HC c a) = true →
          j + a ≤ 300000 →
          1000 * chunkCell EC j + 1000 * chunkCell HC (j + a) ≤ 1000 * chunkCell HC j + 723 * sc := by
        intro a hav hw' hja
        have hq : a / 500 = 81 := by rcases hav with rfl | rfl <;> rfl
        have hs : a % 500 = 46 ∨ a % 500 = 47 := by rcases hav with rfl | rfl <;> simp [up0, up1]
        have hA : (HC.getD (c + a / 500) []).length = 500 := by
          rw [hq, hL _ (by omega), h500 _ (by omega)]
        have hB : (HC.getD (c + a / 500 + 1) []).length = chunkLen (c + 82) := by
          rw [hq, hL _ (by omega)]
        have hlen : j % 500 < (shifted HC c a).length := by
          rw [shifted_length, hA, hB]
          unfold chunkLen; split <;> omega
        have hLc : (HC.getD c []).length = 500 := by rw [hL _ (by omega), h500 _ (by omega)]
        have hMc : (EC.getD c []).length = 500 := by rw [hM _ (by omega), h500 _ (by omega)]
        have := all_zipWith hw' (j % 500) (by rw [List.length_zip, hLc, hMc]; omega) hlen
        simp only [List.getElem_zip, decide_eq_true_eq] at this
        rw [shifted_get _ _ _ _ hA (Nat.mod_lt _ (by norm_num)) hlen, ← hjc, ← hcH j hj, ← hcE j hj] at this
        exact this
      rcases (show i = j + 40546 ∨ i = j + 40547 by omega) with rfl | rfl
      · exact key up0 (Or.inl rfl) hu0 (by simp [up0]; omega)
      · exact key up1 (Or.inr rfl) hu1 (by simp [up1]; omega)
    · have hi : i = 300000 := by
        by_cases hj' : j < 300000 <;> simp only [hj', ↓reduceIte] at hi1 hi2 <;> omega
      subst hi
      have hc518 : 518 ≤ c := by omega
      have ht := (W c (by omega)).2.2.2.2.1
      simp only [wTailUp, Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with hbad | ht
      · omega
      have hZ : (List.zip (EC.getD c []) (HC.getD c [])).length = chunkLen c := by
        rw [List.length_zip, hL c (by omega), hM c (by omega), min_self]
      have := all_drop ht (j % 500) (by omega) (by rw [hZ]; exact hpos j hj)
      simp only [List.getElem_zip, decide_eq_true_eq] at this
      rw [htail, hcH j hj, hcE j hj]
      exact this
  · -- down
    intro j hj hjs i hi1 hi2
    have hjn : j ≤ 300000 := hj
    simp only [d0, d1, nC, dnStart, dn0, dn1] at hi1 hi2 hjs
    set c := i / 500 with hc
    have hic := hdec i
    by_cases hjlt : j < 300000
    · simp only [hjlt, ↓reduceIte] at hi2
      have hc461 : c ≤ 461 := by omega
      have hdn := (W c (by omega)).2.2.2.2.2.1
      simp only [wDn, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hdn
      rcases hdn with hbad | ⟨hd0, hd1⟩
      · omega
      have key : ∀ a, (a = dn0 ∨ a = dn1) → dnW (HC.getD c []) (shifted HC c a) = true →
          i + a < 300000 → chunkCell HC i ≤ chunkCell HC (i + a) := by
        intro a hav hw' hia
        have hq : a / 500 = 138 := by rcases hav with rfl | rfl <;> rfl
        have hs : a % 500 = 315 ∨ a % 500 = 314 := by
          rcases hav with rfl | rfl <;> simp [dn0, dn1]
        have hA : (HC.getD (c + a / 500) []).length = 500 := by
          rw [hq, hL _ (by omega), h500 _ (by omega)]
        have hB : (HC.getD (c + a / 500 + 1) []).length = chunkLen (c + 139) := by
          rw [hq, hL _ (by omega)]
        have hlen : i % 500 < (shifted HC c a).length := by
          rw [shifted_length, hA, hB]
          unfold chunkLen; split <;> omega
        have hLc : (HC.getD c []).length = 500 := by rw [hL _ (by omega), h500 _ (by omega)]
        have := all_zipWith hw' (i % 500) (by rw [hLc]; omega) hlen
        simp only [decide_eq_true_eq] at this
        rw [shifted_get _ _ _ _ hA (Nat.mod_lt _ (by norm_num)) hlen, ← hic, ← hcH i (by simp only [nC]; omega)] at this
        exact this
      rcases (show i + 69315 = j ∨ i + 69314 = j by omega) with h | h
      · rw [← h]; exact key dn0 (Or.inl rfl) hd0 (by simp [dn0]; omega)
      · rw [← h]; exact key dn1 (Or.inr rfl) hd1 (by simp [dn1]; omega)
    · simp only [hjlt, ↓reduceIte] at hi2
      have hj3 : j = 300000 := by omega
      subst hj3
      have hc461 : 461 ≤ c := by omega
      have ht := (W c (by omega)).2.2.2.2.2.2.1
      simp only [wTailDn, Bool.or_eq_true, decide_eq_true_eq] at ht
      rcases ht with hbad | ht
      · omega
      have hin : i ≤ nC := by simp only [nC]; omega
      have := all_drop ht (i % 500) (by omega) (by rw [hL c (by omega)]; exact hpos i hin)
      simp only [decide_eq_true_eq] at this
      rw [htail, hcH i hin]
      exact this
  · -- range
    intro j hj
    have hr := (W (j / 500) (by simp only [nC] at hj; omega)).2.1
    simp only [wRange] at hr
    have := (List.all_eq_true.1 hr) _ (List.getElem_mem (show j % 500 < (HC.getD (j / 500) []).length by
      rw [hL _ (by simp only [nC] at hj; omega)]; exact hpos j hj))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [hcH j hj]
    exact this
  · -- reward recursion
    intro j hj
    have hjn : j < 300000 := hj
    set c := j / 500 with hc
    have hjc := hdec j
    have her := (W c (by omega)).2.2.2.2.2.2.2
    simp only [wErec, Bool.or_eq_true, decide_eq_true_eq] at her
    rcases her with hbad | her
    · omega
    have hA : (EC.getD (c + 1 / 500) []).length = 500 := by
      rw [show c + 1 / 500 = c by norm_num, hM _ (by omega), h500 _ (by omega)]
    have hB : (EC.getD (c + 1 / 500 + 1) []).length = chunkLen (c + 1) := by
      rw [show c + 1 / 500 + 1 = c + 1 by norm_num, hM _ (by omega)]
    have hlen : j % 500 < (shifted EC c 1).length := by
      rw [shifted_length, hA, hB]
      unfold chunkLen; split <;> omega
    have hMc : (EC.getD c []).length = 500 := by rw [hM _ (by omega), h500 _ (by omega)]
    have := all_zipWith her (j % 500) (by rw [hMc]; omega) hlen
    simp only [decide_eq_true_eq] at this
    rw [shifted_get _ _ _ _ hA (Nat.mod_lt _ (by norm_num)) hlen, ← hjc, ← hcE j (by simp only [nC]; omega)] at this
    exact this

end Collatz.WalkCert
