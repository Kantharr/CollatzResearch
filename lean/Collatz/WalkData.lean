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
`cyclebound.py` (rewards raised by `10^-9`). It is then rounded to integers `Hcert` at scale `2^64`,
and `check` verifies every inequality in exact natural-number arithmetic: the up- and
down-inequalities with the reward bounds `Ecert j`, the local reward recursion
`Ecert (j+1) · 2^64 ≥ Ecert j · Q` (so that `Ecert j / 2^64 ≥ (Q / 2^64)^j ≥ e^(-j·10^-5)`,
`Walk.lean`), and that all values lie in `[lo, lo + Rcap]`, `Rcap / 2^64 ≤ 0.81094`. Nothing about
the floating-point computation is trusted: only `check`'s verdict is used, through `check_sound`.

`cert_ok : check Hcert Ecert loCert = true` (in `WalkCertOK.lean`, so that the slow step is built
once) is proved by `native_decide`, i.e. by Lean's compiled evaluator: 300,001 cells are far beyond
kernel reduction. `native_decide` records the evaluation as an axiom
(`cert_ok._native.native_decide.ax_1_1`), so every theorem that uses the certificate depends on it, that
is on trusting the Lean compiler, in addition to the standard axioms. The theorems for an arbitrary
check-passing certificate (`walk_cycle`, `walk_excursion`) use only the standard axioms.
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

/-- Upper bounds for `2^64 · e^(-j·10^-5)`: `E 0 = 2^64`, `E (j+1) = ⌈E j · Q / 2^64⌉`. -/
def Ecert : Array ℕ := Id.run do
  let mut e : Array ℕ := Array.mkEmpty (nC + 1)
  let mut v := sc
  for _ in [0:nC + 1] do
    e := e.push v
    v := (v * Q + sc - 1) / sc
  return e

def loCert : ℕ := Hcert.foldl min sc

/-! ## The exact check -/

/-- All inequalities of cell `j`. -/
def cellOK (H E : Array ℕ) (lo j : ℕ) : Bool :=
  (List.range' (u0 j) (u1 j + 1 - u0 j)).all
      (fun i => 1000 * E[j]! + 1000 * H[i]! ≤ 1000 * H[j]! + 723 * sc) &&
    (if dnStart ≤ j then (List.range' (d0 j) (d1 j + 1 - d0 j)).all (fun i => H[i]! ≤ H[j]!)
      else true) &&
    (lo ≤ H[j]! && H[j]! ≤ lo + Rcap) &&
    (if j < nC then E[j]! * Q ≤ E[j + 1]! * sc else true)

def check (H E : Array ℕ) (lo : ℕ) : Bool :=
  E[0]! == sc && (List.range (nC + 1)).all (cellOK H E lo)

theorem check_sound {H E : Array ℕ} {lo : ℕ} (h : check H E lo = true) :
    E[0]! = sc ∧
    (∀ j ≤ nC, ∀ i, u0 j ≤ i → i ≤ u1 j → 1000 * E[j]! + 1000 * H[i]! ≤ 1000 * H[j]! + 723 * sc) ∧
    (∀ j ≤ nC, dnStart ≤ j → ∀ i, d0 j ≤ i → i ≤ d1 j → H[i]! ≤ H[j]!) ∧
    (∀ j ≤ nC, lo ≤ H[j]! ∧ H[j]! ≤ lo + Rcap) ∧
    (∀ j < nC, E[j]! * Q ≤ E[j + 1]! * sc) := by
  simp only [check, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hE0, hall⟩ := h
  have hc : ∀ j ≤ nC, cellOK H E lo j = true := fun j hj => hall j (by omega)
  simp only [cellOK, Bool.and_eq_true, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq] at hc
  refine ⟨hE0, fun j hj i h1 h2 => (hc j hj).1.1.1 i ⟨h1, by omega⟩, fun j hj hd i h1 h2 => ?_,
    fun j hj => (hc j hj).1.2, fun j hj => ?_⟩
  · have := (hc j hj).1.1.2
    simp only [hd, ↓reduceIte, List.all_eq_true, List.mem_range'_1, decide_eq_true_eq] at this
    exact this i ⟨h1, by omega⟩
  · have := (hc j hj.le).2
    simpa [hj] using this

end Collatz.WalkCert
