import Mathlib

/-!
# The potential certificate of the walk (data and exact check)

Sections 2.11 and 2.14 of `research_notes.md`; `cyclebound.py` in Python. The walk lives in
`w = ln(x / X0) ≥ 0`: an odd value at height `w` earns `e^(-w)`, moves up by `ln(3/2)` plus at most
`10^-6`, and a halving moves down by `ln 2`. A potential `h`, constant on the cells
`[j·10^-5, (j+1)·10^-5)` of `[0, 3)` plus a tail cell `[3, ∞)` (cell `nC = 300000`), with

    h(j) ≥ e^(-j·10^-5) - 0.723 + h(j')   for every cell j' an up-step from cell j can reach,
    h(j) ≥ h(j')                         for every cell j' a down-step from cell j can reach,

telescopes along the walk (`Walk.lean`). Which cells a step can reach is a fixed offset
(`up0 = 40546`, `up1 = 40547`; `dn0 = 69315`, `dn1 = 69314`, down-steps only from cells
`j ≥ dnStart = 69314`), proved in `Walk.lean` from `0.40546 ≤ ln(3/2) ≤ 0.405469` and
`0.69314 ≤ ln 2 ≤ 0.69315`.

**This file.** `potential` finds `h` by the same floating-point Gauss–Seidel iteration as
`cyclebound.py` (rewards raised by `10^-9`); `Hcert` rounds it to integers at scale `2^64`. Nothing
about this computation is trusted: `WalkCertOK.lean` turns the values into kernel data and the
kernel checks them. `Valid H E lo` states what a certificate must satisfy: the up- and
down-inequalities, the reward recursion `E (j+1) · 2^64 ≥ E j · Q` with `E 0 = 2^64` (so that
`E j / 2^64 ≥ (Q / 2^64)^j ≥ e^(-j·10^-5)`, `Walk.lean`), and that all values lie in
`[lo, lo + Rcap]`, `Rcap / 2^64 ≤ 0.81094`. The check is split into eleven Boolean parts
(`part*`) on the list `L` of potential values and the list `M` of reward bounds; each part is a few
linear passes over the lists, so that the kernel can evaluate it by `decide +kernel`, and
`valid_of_parts` proves that together they give `Valid`.
-/

namespace Collatz.WalkCert

/-- Number of finite cells; cell `nC` is the tail `[3, ∞)`. -/
def nC : ℕ := 300000
def up0 : ℕ := 40546
def up1 : ℕ := 40547
def dnStart : ℕ := 69314
def dn0 : ℕ := 69315
def dn1 : ℕ := 69314
/-- `2^64`, the scale of the integer potential and rewards. -/
def sc : ℕ := 18446744073709551616

/-- Lowest cell an up-step from cell `j` can reach. -/
def u0 (j : ℕ) : ℕ := if j < nC then min nC (j + up0) else nC
/-- Highest cell an up-step from cell `j` can reach. -/
def u1 (j : ℕ) : ℕ := if j < nC then min nC (j + up1) else nC
/-- Lowest cell a down-step from cell `j` can reach. -/
def d0 (j : ℕ) : ℕ := j - dn0
/-- Highest cell a down-step from cell `j` can reach. -/
def d1 (j : ℕ) : ℕ := if j < nC then min nC (j - dn1) else nC

/-- `Q ≥ 2^64 / (1 + D + D^2/2)` with `D = 10^-5`, so `Q / 2^64 ≥ e^(-D)`. -/
def Q : ℕ := (sc * 20000000000 + 20000200001 - 1) / 20000200001

/-- `Rcap / 2^64 ≤ 0.81094`: the allowed range of the potential. -/
def Rcap : ℕ := 81094 * sc / 100000

/-! ## Finding the potential (floating point; not trusted) -/

def maxRange (h : Array Float) (a b : ℕ) : Float := Id.run do
  let mut m := h[a]!
  for i in [a + 1:b + 1] do
    if h[i]! > m then m := h[i]!
  return m

/-- Gauss–Seidel iteration for the potential, as in `cyclebound.certificate(0.7230, 1e-5, boost=1e-9)`. -/
def potential : Array Float := Id.run do
  let n := nC
  let ur : Array Float := (Array.range (n + 1)).map fun j =>
    Float.exp (-(j.toFloat * 1e-5)) * (1 + 1e-12) + 1e-9 - 0.723
  let mut h : Array Float := Array.replicate (n + 1) 0.0
  let mut changed := true
  let mut sweeps := 0
  while changed && sweeps < 100000 do
    changed := false
    sweeps := sweeps + 1
    for k in [0:n + 1] do
      let j := n - k
      let v := ur[j]! + maxRange h (u0 j) (u1 j)
      if v > h[j]! + 1e-14 then
        h := h.set! j v
        changed := true
    for j in [dnStart:n + 1] do
      let m := maxRange h (d0 j) (d1 j)
      if m > h[j]! + 1e-14 then
        h := h.set! j m
        changed := true
  return h

/-- The potential rounded to integers at scale `2^64` (all values lie in `[0, 1)`). -/
def Hcert : Array ℕ := potential.map fun x => (x * 18446744073709551616.0).round.toUInt64.toNat

/-- What a certificate must satisfy, with `H` and `E` read as functions. -/
structure Valid (H E : ℕ → ℕ) (lo : ℕ) : Prop where
  e0 : E 0 = sc
  up : ∀ j ≤ nC, ∀ i, u0 j ≤ i → i ≤ u1 j → 1000 * E j + 1000 * H i ≤ 1000 * H j + 723 * sc
  dn : ∀ j ≤ nC, dnStart ≤ j → ∀ i, d0 j ≤ i → i ≤ d1 j → H i ≤ H j
  range : ∀ j ≤ nC, lo ≤ H j ∧ H j ≤ lo + Rcap
  erec : ∀ j < nC, E j * Q ≤ E (j + 1) * sc

/-- The up-inequalities from every cell `j` to the cell `j + a`. -/
def upOK (L M : List ℕ) (a : ℕ) : Bool :=
  (List.zipWith (fun (p : ℕ × ℕ) h' => decide (1000 * p.1 + 1000 * h' ≤ 1000 * p.2 + 723 * sc))
    (List.zip M L) (L.drop a)).all (fun b => b)

/-- The down-inequalities from every cell `i + a` to the cell `i`. -/
def dnOK (L : List ℕ) (a : ℕ) : Bool :=
  (List.zipWith (fun hi hj => decide (hi ≤ hj)) L (L.drop a)).all (fun b => b)

def partLen (L M : List ℕ) : Bool := L.length == nC + 1 && M.length == nC + 1
def partE0 (M : List ℕ) : Bool := M.getD 0 0 == sc
/-- The reward recursion `M (j+1) · 2^64 ≥ M j · Q`. -/
def partErec (M : List ℕ) : Bool :=
  (List.zipWith (fun a b => decide (a * Q ≤ b * sc)) M (M.drop 1)).all (fun b => b)
def partUp0 (L M : List ℕ) : Bool := upOK L M up0
def partUp1 (L M : List ℕ) : Bool := upOK L M up1
def partDn0 (L : List ℕ) : Bool := dnOK L dn0
def partDn1 (L : List ℕ) : Bool := dnOK L dn1
/-- `hN` is the value of the tail cell. -/
def partLast (L : List ℕ) (hN : ℕ) : Bool := L.getD nC 0 == hN
/-- Up-steps from the cells `j ≥ nC - up0`, which all land in the tail cell `nC`. -/
def partTailUp (L M : List ℕ) (hN : ℕ) : Bool :=
  ((List.zip M L).drop (nC - up0)).all
    (fun p => decide (1000 * p.1 + 1000 * hN ≤ 1000 * p.2 + 723 * sc))
/-- Down-steps from the tail cell, which reach every cell `≥ nC - dn0`. -/
def partTailDn (L : List ℕ) (hN : ℕ) : Bool := (L.drop (nC - dn0)).all (fun h => decide (h ≤ hN))
def partRange (L : List ℕ) (lo : ℕ) : Bool :=
  L.all (fun h => decide (lo ≤ h) && decide (h ≤ lo + Rcap))

/-! ## Soundness -/

theorem all_zipWith {α β : Type} {f : α → β → Bool} {l1 : List α} {l2 : List β}
    (h : (List.zipWith f l1 l2).all (fun b => b) = true) (k : ℕ) (h1 : k < l1.length)
    (h2 : k < l2.length) : f l1[k] l2[k] = true := by
  rw [List.all_eq_true] at h
  have hk : k < (List.zipWith f l1 l2).length := by simp [h1, h2]
  have := h _ (List.getElem_mem hk)
  simpa using this

theorem all_drop {α : Type} {p : α → Bool} {l : List α} {m : ℕ} (h : (l.drop m).all p = true)
    (k : ℕ) (hm : m ≤ k) (hk : k < l.length) : p l[k] = true := by
  rw [List.all_eq_true] at h
  have hk' : k - m < (l.drop m).length := by simp; omega
  have := h _ (List.getElem_mem hk')
  simpa [List.getElem_drop, show m + (k - m) = k by omega] using this

theorem valid_of_parts {L M : List ℕ} {lo hN : ℕ} (hlen : partLen L M = true)
    (he0 : partE0 M = true) (her : partErec M = true) (hu0 : partUp0 L M = true)
    (hu1 : partUp1 L M = true) (hd0 : partDn0 L = true) (hd1 : partDn1 L = true)
    (hl : partLast L hN = true) (htu : partTailUp L M hN = true) (htd : partTailDn L hN = true)
    (hr : partRange L lo = true) : Valid (fun i => L.getD i 0) (fun i => M.getD i 0) lo := by
  simp only [partLen, partLast, partE0, Bool.and_eq_true, beq_iff_eq] at hlen hl he0
  obtain ⟨hlen, hlenM⟩ := hlen
  subst hl
  simp only [partUp0, partUp1, partDn0, partDn1, partTailUp, partTailDn, partRange, partErec] at *
  have hZ : (List.zip M L).length = nC + 1 := by simp [hlenM, hlen]
  have hG : ∀ j (hj : j < nC + 1), L.getD j 0 = L[j]'(by omega) := fun j hj => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < L.length by omega)]
  have hE : ∀ j (hj : j < nC + 1), M[j]'(by omega) = M.getD j 0 := fun j hj => by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < M.length by omega)]
  -- the up-inequality at offset `a`, read at cell `j`
  have hup : ∀ a, upOK L M a = true → ∀ j, j + a ≤ nC →
      1000 * M.getD j 0 + 1000 * L.getD (j + a) 0 ≤ 1000 * L.getD j 0 + 723 * sc := by
    intro a ha j hj
    have := all_zipWith ha j (by omega) (by simp; omega)
    simp only [List.getElem_zip, List.getElem_drop, decide_eq_true_eq] at this
    rw [hE j (by omega), ← hG j (by omega), ← hG (a + j) (by omega)] at this
    rwa [Nat.add_comm j a]
  have hdn : ∀ a, dnOK L a = true → ∀ i, i + a ≤ nC → L.getD i 0 ≤ L.getD (i + a) 0 := by
    intro a ha i hi
    have := all_zipWith ha i (by omega) (by simp; omega)
    simp only [List.getElem_drop, decide_eq_true_eq] at this
    rw [hG i (by omega), hG (i + a) (by omega)]
    simpa [Nat.add_comm] using this
  refine ⟨he0, ?_, ?_, ?_, ?_⟩
  · -- up
    intro j hj i hi1 hi2
    simp only [u0, u1, nC, up0, up1] at hi1 hi2 hj
    by_cases hc : j + 40547 ≤ 300000
    · have hj' : j < 300000 := by omega
      simp only [hj', ↓reduceIte] at hi1 hi2
      rcases (show i = j + 40546 ∨ i = j + 40547 by omega) with rfl | rfl
      · exact hup up0 hu0 j (by simp [up0, nC]; omega)
      · exact hup up1 hu1 j (by simp [up1, nC]; omega)
    · have hi : i = 300000 := by
        by_cases hj' : j < 300000 <;> simp only [hj', ↓reduceIte] at hi1 hi2 <;> omega
      subst hi
      have := all_drop htu j (by simp [nC, up0]; omega) (by rw [hZ]; simp [nC]; omega)
      simp only [List.getElem_zip, decide_eq_true_eq] at this
      rw [hE j (by simp [nC]; omega), ← hG j (by simp [nC]; omega)] at this
      exact this
  · -- down
    intro j hj hjs i hi1 hi2
    simp only [d0, d1, nC, dnStart, dn0, dn1] at hi1 hi2 hj hjs
    by_cases hjn : j < 300000
    · simp only [hjn, ↓reduceIte] at hi2
      rcases (show i + 69315 = j ∨ i + 69314 = j by omega) with h | h
      · rw [← h]; exact hdn dn0 hd0 i (by simp [dn0, nC]; omega)
      · rw [← h]; exact hdn dn1 hd1 i (by simp [dn1, nC]; omega)
    · simp only [hjn, ↓reduceIte] at hi2
      have hj3 : j = 300000 := by omega
      subst hj3
      have := all_drop (l := L) htd i (by simp [nC, dn0]; omega) (by rw [hlen]; simp [nC]; omega)
      simp only [decide_eq_true_eq] at this
      rw [hG i (by simp [nC]; omega)]
      exact this
  · -- range
    intro j hj
    have := (List.all_eq_true.1 hr) _ (List.getElem_mem (show j < L.length by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [hG j (by omega)]
    exact this
  · -- reward recursion
    intro j hj
    have := all_zipWith her j (by omega) (by simp; omega)
    simp only [List.getElem_drop, decide_eq_true_eq] at this
    rw [hE j (by omega), hE (1 + j) (by omega), Nat.add_comm 1 j] at this
    exact this

end Collatz.WalkCert
