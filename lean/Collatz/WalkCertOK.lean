import Collatz.WalkWin

/-!
# The walk certificate holds (checked by the kernel, window by window)

`#emit_cert` evaluates `Hcert` (the floating-point potential of `WalkData.lean`, rounded to
integers) at elaboration time and adds its 300,001 values as the definition `HKchunks`, 601 chunks of
500 cells (the last chunk is the tail cell), with their minimum `loK`, and the reward bounds
`EKchunks` (`E 0 = 2^64`, `E (j+1) = ⌈E j · Q / 2^64⌉`). How these numbers were found is irrelevant.

`#check_windows` then proves `win_c : winOK HKchunks EKchunks loK c = true` for `c = 0, ..., 600`,
each by `decide +kernel` (a kernel evaluation over at most 2,000 numbers), and chains them into
`all_win`; `valid_of_windows` (`WalkWin.lean`) turns this into `cert_valid`. Only the standard
axioms are used, and the declarations are small enough for every kernel of `lake check --paranoid`.
-/

namespace Collatz.WalkCert

open Lean Elab Command

private partial def chunksOf {α : Type} (k : ℕ) (xs : List α) : List (List α) :=
  if xs.isEmpty then [] else xs.take k :: chunksOf k (xs.drop k)

private def mkListExpr (ty : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) ty x acc)
    (mkApp (mkConst ``List.nil [Level.zero]) ty)

private unsafe def evalHcertUnsafe : CommandElabM (Array ℕ) := do
  IO.ofExcept <| (← getEnv).evalConst (Array ℕ) (← getOptions) ``Hcert

@[implemented_by evalHcertUnsafe] private opaque evalHcert : CommandElabM (Array ℕ)

private def addData (n : Name) (ty val : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl
    { name := n, levelParams := [], type := ty, value := val, hints := .opaque, safety := .safe }

/-- The reward bounds `E 0, ..., E nC`. -/
private def rewardBounds : List ℕ := Id.run do
  let mut v := sc
  let mut out : Array ℕ := #[]
  for _ in [0:nC + 1] do
    out := out.push v
    v := (v * Q + sc - 1) / sc
  return out.toList

/-- Add `Hcert` as kernel data: `HKchunks` and `loK` (its minimum), and the reward bounds
`EKchunks`. -/
elab "#emit_cert" : command => do
  let h ← evalHcert
  let nat := mkConst ``Nat
  let listNat := mkApp (mkConst ``List [Level.zero]) nat
  let listListNat := mkApp (mkConst ``List [Level.zero]) listNat
  let chunked (xs : List ℕ) : Expr :=
    mkListExpr listNat ((chunksOf 500 xs).map fun c => mkListExpr nat (c.map mkRawNatLit))
  addData `Collatz.WalkCert.HKchunks listListNat (chunked h.toList)
  addData `Collatz.WalkCert.EKchunks listListNat (chunked rewardBounds)
  addData `Collatz.WalkCert.loK nat (mkRawNatLit (h.foldl min sc))

#emit_cert

/-- The window test as a predicate on `c`. -/
def WinP (c : ℕ) : Prop := winOK HKchunks EKchunks loK c = true

/-- Prove `win_c : WinP c` for `c ≤ 600` by `decide +kernel`, then `all_win : AllLe WinP 600` as a
chain of `And.intro`. -/
elab "#check_windows" : command => do
  for c in [0:601] do
    let id := mkIdent (Name.mkSimple s!"win_{c}")
    let n := Syntax.mkNumLit (toString c)
    let hk := mkIdent `Collatz.WalkCert.HKchunks
    let ek := mkIdent `Collatz.WalkCert.EKchunks
    let lo := mkIdent `Collatz.WalkCert.loK
    let wo := mkIdent ``Collatz.WalkCert.winOK
    elabCommand (← `(theorem $id : $wo $hk $ek $lo $n = true := by decide +kernel))
  let P := mkConst ``Collatz.WalkCert.WinP
  let allLe (n : ℕ) : Expr := mkApp2 (mkConst ``Collatz.WalkCert.AllLe) P (mkRawNatLit n)
  let mut prf := mkConst (Name.mkStr `Collatz.WalkCert "win_0")
  for c in [1:601] do
    prf := mkApp4 (mkConst ``And.intro) (allLe (c - 1)) (mkApp P (mkRawNatLit c)) prf
      (mkConst (Name.mkStr `Collatz.WalkCert s!"win_{c}"))
  liftCoreM <| addDecl <| .thmDecl
    { name := `Collatz.WalkCert.all_win, levelParams := [], type := allLe 600, value := prf }

#check_windows

/-- **The certificate is valid** (every window checked by the kernel). -/
theorem cert_valid : Valid (chunkCell HKchunks) (chunkCell EKchunks) loK :=
  valid_of_windows fun c hc => AllLe.get all_win c hc

end Collatz.WalkCert
