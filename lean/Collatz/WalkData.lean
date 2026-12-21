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
`[lo, lo + Rcap]`, `Rcap / 2^64 ≤ 0.81094`. `WalkWin.lean` splits the check into one Boolean test
per chunk of 500 cells and proves that together they give `Valid`.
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

/-! ## Two list lemmas used by the window checks -/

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

end Collatz.WalkCert
