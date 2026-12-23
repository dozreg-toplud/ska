import lemmas.Link.L2Base
import lemmas.Compiler.RecCall
import lemmas.Pill.Arm.Soft_spot
import lemmas.Total.RegFast

/-!
# Raw nouns: `*`, `^`, `spot`, and the arms that take one (helper k4)

`*`, `^` and `spot` need no Lean side: the model's type is `Noun`.  Here are two models on raw nouns.

* `softSpotN`: `+soft-spot`.  It is WORD FOR WORD `Compiler.softSpotF` with `atomList`, `pintShape`
  (`lemmas/Compiler/SoftSpot.lean`), which stands in a module that imports `Compiler/FolLoopLink.lean`, and that
  module does not build on this tree.  When it builds again the entry can name `softSpotF`.
* `safeR`: `+safe` with its product.  The model of the registration (`Total.safeN`) keeps only whether `+safe` gives
  a value; `safeN_eq` says that the two agree, so the link of `+safe` serves `+fast-parent`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Pill Hoon Compiler

/-! ## `+soft-spot` -/

/-- A list of atoms ending in `~` (`Compiler.atomList`). -/
def atomListN : Noun → Bool
  | Noun.atom 0 => true
  | Noun.cell (Noun.atom _) t => atomListN t
  | _ => false

/-- `?=(pint tel)`: `[[@ @] [@ @]]` (`Compiler.pintShape`). -/
def pintShapeN : Noun → Bool
  | Noun.cell (Noun.cell (Noun.atom _) (Noun.atom _)) (Noun.cell (Noun.atom _) (Noun.atom _)) => true
  | _ => false

/-- `+soft-spot` (`Compiler.softSpotF`). -/
def softSpotN : Noun → Option Noun
  | Noun.cell h t => if pintShapeN t && atomListN h then some (C h t) else none
  | Noun.atom _ => none

/-- The loop of `+soft-spot` over `hed` (`Compiler.soft_spot_loop`). -/
theorem softSpot_loop (x : Noun) : ∀ h : Noun,
    nock (C soft_spot.loop (C h x)) soft_spot.loop = some (if atomListN h then C (A 0) h else A 0)
  | Noun.atom 0 => by nock_open soft_spot.loop; simp [nock_exec, atomListN]
  | Noun.atom (k + 1) => by nock_open soft_spot.loop; simp [nock_exec, atomListN]
  | Noun.cell (Noun.cell a b) t => by nock_open soft_spot.loop; simp [nock_exec, atomListN]
  | Noun.cell (Noun.atom k) t => by
    have ih := softSpot_loop x t
    nock_open soft_spot.loop
    cases e : atomListN t with
    | false => rw [e] at ih; simp [nock_exec, atomListN, ih, e]
    | true => rw [e] at ih; simp [nock_exec, atomListN, ih, e]

/-- The same on `minkR`, for the script of `+soft-spot`. -/
theorem softSpotLoop_l2 (lib : Lib) (h x gul : Noun) (tr : Trace) :
    minkR lib gul tr (C soft_spot.loop (C h x)) soft_spot.loop
      = some (Tone.zero (if atomListN h then C (A 0) h else A 0)) :=
  minkR_of_nock lib gul tr (softSpot_loop x h)

/-! ## `+safe` -/

/-- `+safe` (Hoon 990): `[nomm prod]` of a formula that cannot crash and calls nothing. -/
def safeR : Noun → Option (Noun × Noun)
  | Noun.cell (Noun.cell a b) (Noun.cell c d) =>
    match safeR (Noun.cell a b) with
    | none => none
    | some p => match safeR (Noun.cell c d) with
      | none => none
      | some q => some (C p.1 q.1, C p.2 q.2)
  | Noun.cell (Noun.atom 1) p => some (C (A 1) p, p)
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom a) (Noun.cell x y)) =>
    if stopTag a then
      match safeR (Noun.cell x y) with
      | none => none
      | some p => some (C (A 11) (C (A a) (C p.1 (C x y))), p.2)
    else none
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom a) (Noun.cell u v)) (Noun.cell x y)) =>
    if stopTag a then
      match safeR (Noun.cell u v) with
      | none => none
      | some h => match safeR (Noun.cell x y) with
        | none => none
        | some p => some (C (A 11) (C (C (A a) h.1) (C p.1 (C x y))), p.2)
    else none
  | _ => none

/-- The model of the registration asks only whether `+safe` gives a value. -/
theorem safeN_eq (f : Noun) : Total.safeN f = (safeR f).isSome := by
  fun_induction safeR f <;> simp_all [Total.safeN]

end Link
end Formalization

#print axioms Formalization.Link.softSpotLoop_l2
#print axioms Formalization.Link.safeN_eq
