import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Identity
import proofs.Link.Molds.Nomm
import proofs.Link.Library.Keys
import proofs.Link.Library.MapOps
import proofs.Link.Library.TSet
import proofs.Link.Support.StdLib
import proofs.Link.Hoon.TreapKey
import proofs.Sound.Analysis.Analysis
import proofs.Link.Analysis.GitMi

/-!
# The molds `datum`, `callgraph`, `memo` of the analysis

Hoon lines 702..772 (`+$  datum`, `+$  callgraph`, `+$  memo`).  The model's types are those of `proofs/Sound/Analysis/Analysis.lean` at
the treap `FinMap`: `Ana.FDatum FinMap`, `Ana.Callgraph FinMap`, `Ana.Memo FinMap`, the encoders `FDatum.toNoun`,
`Treap.toNoun FDatum.toNoun`, `memoNoun`.  A map stays folded: the links of `+by` are stated on it.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler

/-- The noun of an empty map of the driver is `~`. -/
theorem fm_empty {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) :
    Treap.toNoun f (Treap.empty : FinMap κ ν) = A 0 := by
  show (FinMap.empty : FinMap κ ν).toNoun f = A 0
  unfold FinMap.toNoun
  generalize (FinMap.empty : FinMap κ ν).supp = l
  induction l with
  | nil => rfl
  | cons k l ih => simpa [List.foldl, FinMap.step, FinMap.empty] using ih

/-! ## `+git:mi`: its loop over the entries -/

/-- An element of `~(tap by (gut m f))`: `[code-requirement [identity datum]]`. -/
noncomputable def gitElem (e : Sock × (Ident × FDatum FinMap)) : Noun := C e.1.toNoun (entryNoun e.2)

/-- `gitLoop` with the test (`memoTest`) taken apart: the two calls of `+huge:so` in the Hoon's order. -/
def gitLoopR (s : Sock) : List (Sock × (Ident × FDatum FinMap)) → Option (Option (Ident × FDatum FinMap))
  | [] => some none
  | (_, (i, d)) :: es =>
    match So.huge d.less s with
    | none => none
    | some false => gitLoopR s es
    | some true =>
      match So.huge (Ca.app d.seek s) (Ca.app d.seek i.1) with
      | none => none
      | some false => gitLoopR s es
      | some true => some (some (i, { d with prod := (patchProd d.prod d.map s).sock, map := (patchProd d.prod d.map s).src }))

theorem gitLoopR_eq (s : Sock) : ∀ es : List (Sock × (Ident × FDatum FinMap)), gitLoop s es = gitLoopR s es
  | [] => rfl
  | (k, (i, d)) :: es => by
    have ih := gitLoopR_eq s es
    unfold gitLoop gitLoopR memoTest testUnder
    simp only [FDatum.core]
    cases h1 : So.huge d.less s with
    | none => rfl
    | some b1 =>
      cases b1 with
      | false => simpa using ih
      | true =>
        cases h2 : So.huge (Ca.app d.seek s) (Ca.app d.seek i.1) with
        | none => simp [h2]
        | some b2 => cases b2 <;> simp [h2, ih]

end Link
end Formalization
