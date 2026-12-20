import Collatz.WalkData

/-!
# The walk certificate holds (checked by the kernel)

`#emit_cert` evaluates `Hcert` (the floating-point potential of `WalkData.lean`, rounded to
integers) at elaboration time and adds its 300,001 values as the definition `HKchunks`, in chunks of
500 so that no term is deep, together with the tail value `hNK` and the minimum `loK`; it also adds
the reward bounds `EKchunks` (`E 0 = 2^64`, `E (j+1) = ⌈E j · Q / 2^64⌉`). How these numbers were
found is irrelevant: each part of the check below is evaluated by the kernel (`decide +kernel`), so
`cert_valid` uses only the standard axioms. The parts are separate theorems so that each kernel
evaluation stays small (the slow step of this module is the floating-point iteration, run by Lean's
interpreter, a few minutes).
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

/-- Add `Hcert` as kernel data: `HKchunks`, `hNK` (its last value) and `loK` (its minimum), and the
reward bounds `EKchunks`. -/
elab "#emit_cert" : command => do
  let h ← evalHcert
  let nat := mkConst ``Nat
  let listNat := mkApp (mkConst ``List [Level.zero]) nat
  let listListNat := mkApp (mkConst ``List [Level.zero]) listNat
  let chunked (xs : List ℕ) : Expr :=
    mkListExpr listNat ((chunksOf 500 xs).map fun c => mkListExpr nat (c.map mkRawNatLit))
  addData `Collatz.WalkCert.HKchunks listListNat (chunked h.toList)
  addData `Collatz.WalkCert.EKchunks listListNat (chunked rewardBounds)
  addData `Collatz.WalkCert.hNK nat (mkRawNatLit h.back!)
  addData `Collatz.WalkCert.loK nat (mkRawNatLit (h.foldl min sc))

#emit_cert

/-- The potential values `H 0, ..., H nC` (scale `2^64`). -/
noncomputable def HK : List ℕ := HKchunks.flatten
/-- The reward bounds `E 0, ..., E nC` (scale `2^64`). -/
noncomputable def EK : List ℕ := EKchunks.flatten

theorem part_len : partLen HK EK = true := by decide +kernel
theorem part_e0 : partE0 EK = true := by decide +kernel
theorem part_erec : partErec EK = true := by decide +kernel
theorem part_up0 : partUp0 HK EK = true := by decide +kernel
theorem part_up1 : partUp1 HK EK = true := by decide +kernel
theorem part_dn0 : partDn0 HK = true := by decide +kernel
theorem part_dn1 : partDn1 HK = true := by decide +kernel
theorem part_last : partLast HK hNK = true := by decide +kernel
theorem part_tailUp : partTailUp HK EK hNK = true := by decide +kernel
theorem part_tailDn : partTailDn HK hNK = true := by decide +kernel
theorem part_range : partRange HK loK = true := by decide +kernel

/-- **The certificate is valid** (kernel-checked; standard axioms only). -/
theorem cert_valid : Valid (fun i => HK.getD i 0) (fun i => EK.getD i 0) loK :=
  valid_of_parts part_len part_e0 part_erec part_up0 part_up1 part_dn0 part_dn1 part_last
    part_tailUp part_tailDn part_range

end Collatz.WalkCert
