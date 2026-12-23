import lemmas.Link.L2Base
import lemmas.Ska.Types
import lemmas.Compiler.TreapMap

/-!
# The molds `straight`, `straight-out` (helper k8)

    +$  straight      [need=need-ordered n-args=@ud blocks=(map @uwoo blob)]       (Hoon line 2959)
    +$  straight-out  [need=need-ordered n-args=@ud blocks=(map @uwoo blob-out)]   (Hoon line 9537)

The model has ONE type for both (`lemmas/Ska/Types.lean`): the structure `Straight Map` with the encoder
`Straight.toNoun`, whose terminators `Termin` hold the `%lti` of `termin-out` too (the optimizer's model
`Opt.optimizeF`, `Opt.optimizeOnce`, `lemmas/Ska/OptDriver.lean`; `Comp.toStraightF` returns it).  The map is the
pill's treap `TreapMap Hoon.mugF`.  The encoder is not recursive: the entries of `tools/linkgen/molds-k8.txt` name
the equation by constructor (MOLD-KIT.md, (a)); `straight_fold` reads a tuple the Nock built as the encoding (d).
-/

namespace Formalization
namespace Link

open Nock SkaModel

variable {Map : Type → Type} [HoonMap Map]

/-- The encoder at the constructor. -/
theorem Straight.toNoun_mk (n : NeedOrd) (k : Nat) (bl : Map Blob) :
    (Straight.mk n k bl).toNoun = C n.toNoun (C (A k) (HoonMap.toNoun Blob.toNoun bl)) := rfl

/-- Every straight is a cell. -/
theorem Straight.wut_toNoun (s : Straight Map) : wut s.toNoun = A 0 := rfl

theorem Straight.toNoun_ne_atom (s : Straight Map) (k : Nat) : s.toNoun ≠ A k := by
  cases s; simp [Straight.toNoun, A, C]

theorem Straight.atom_ne_toNoun (s : Straight Map) (k : Nat) : A k ≠ s.toNoun :=
  fun h => Straight.toNoun_ne_atom s k h.symm

/-- A cell that the nomm built from the three parts is the noun of a straight. -/
theorem straight_fold (n : NeedOrd) (k : Nat) (bl : Map Blob) :
    C n.toNoun (C (A k) (HoonMap.toNoun Blob.toNoun bl)) = (Straight.mk n k bl).toNoun := rfl

end Link
end Formalization

#print axioms Formalization.Link.Straight.toNoun_mk
#print axioms Formalization.Link.Straight.toNoun_ne_atom
