import proofs.Link.Support.SecondFactBase
import proofs.Sound.Interpreter.Types
import proofs.Link.Hoon.TreapMap

/-!
# The molds `straight`, `straight-out`

    +$  straight      [need=need-ordered n-args=@ud blocks=(map @uwoo blob)]       (Hoon line 3045)
    +$  straight-out  [need=need-ordered n-args=@ud blocks=(map @uwoo blob-out)]  

The model has ONE type for both (`proofs/Sound/Interpreter/Types.lean`): the structure `Straight Map` with the encoder
`Straight.toNoun`, whose terminators `Termin` hold the `%lti` of `termin-out` too (the optimizer's model
`Opt.optimizeF`, `Opt.optimizeOnce`, `proofs/Sound/Optimizer/OptDriver.lean`; `Comp.toStraightF` returns it).  The map is the
pill's treap `TreapMap Hoon.mugF`.  The encoder is not recursive: the entries of `proofs/generated/tools/linkgen/molds.txt` name
the equation by constructor (`Straight.toNoun_mk`).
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

end Link
end Formalization
