import lemmas.Link.Mold.LazeMay

/-!
# `+inter2-fix-round`: its trap, the gate of its `+turn`, the gate of its `+roll` (helper k15)

    ++  inter2-fix-round
      |=  [prev=need-inter2 less=cape]
      =/  parent=need-ordered  none+~
      |-  ^-  need-inter2
      =*  round  $
      =.  parent  (uni-need-ord parent sure.prev)
      =/  kids=(list [y=need-inter2 n=need-inter2])
        %+  turn  fork.prev
        |=  [y=need-inter2 n=need-inter2]
        [round(prev y) round(prev n)]
      :_  kids
      %+  roll  kids
      |=  [[y=need-inter2 n=need-inter2] =_parent]
      (uni-need-ord parent (msg-need-ord sure.y sure.n less))

(Hoon line 8308 of `desk/lib/nock-compilation.hoon`.)  The model is the mutual pair `fixRound` / `fixKids` with
`rollMsg` (`lemmas/Run/Model/Ska/ShapeCollapse.lean` 403).  The trap calls itself through the gate of its `+turn`:
the trap's link is proved by the induction over the forks (`k12_I2_ind`, the parent generalized), the gate's link
takes the trap's link at its two items as premises, and the trap pays them from the induction hypotheses.  Here: the
models of the two gates (`k15_kidPair`, `k15_fixStep`), the trap's model under a name of its own (`k15_fixRoundT`),
and the trap's model at a constructor as the `+turn` and the `+roll` compute it (`k15_fixRound_mk`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The gate of the `+turn` of `+inter2-fix-round` (Hoon 8318): the item `[y n]`, the parent of the round. -/
def k15_kidPair (less : Cape) (par : NeedOrd) (y n : I2) : I2 × I2 := (fixRound less y par, fixRound less n par)

/-- The gate of the `+roll` of `+inter2-fix-round` (Hoon 8323): the item `[y n]`, the accumulator `parent`. -/
def k15_fixStep (less : Cape) (y n : I2) (acc : NeedOrd) : NeedOrd := uniOrd acc (msgOrd y.sure n.sure less)

/-- The trap's model under a name of its own: the script opens this name and finds `fixRound` as it stands, for
the induction over the forks that follows. -/
def k15_fixRoundT (less : Cape) (prev : I2) (parent : NeedOrd) : I2 := fixRound less prev parent

/-- `sure` at the constructor. -/
theorem k15_I2_sure_mk (s : NeedOrd) (f : List (I2 × I2)) : (I2.mk s f).sure = s := rfl

/-- `fixKids` is the `+turn` of `k15_kidPair`. -/
theorem k15_fixKids_map (less : Cape) : ∀ (f : List (I2 × I2)) (p : NeedOrd),
    fixKids less f p = f.map (fun q => k15_kidPair less p q.1 q.2)
  | [], p => by simp [fixKids]
  | (y, n) :: r, p => by simp [fixKids, k15_kidPair, k15_fixKids_map less r p]

/-- **The trap's model at a constructor, as the `+turn` and the `+roll` compute it.** -/
theorem k15_fixRound_mk (less : Cape) (s : NeedOrd) (f : List (I2 × I2)) (parent : NeedOrd) :
    fixRound less (I2.mk s f) parent =
      I2.mk ((f.map (fun q => k15_kidPair less (uniOrd parent s) q.1 q.2)).foldl
          (fun acc q => k15_fixStep less q.1 q.2 acc) (uniOrd parent s))
        (f.map (fun q => k15_kidPair less (uniOrd parent s) q.1 q.2)) := by
  simp only [fixRound, k15_fixKids_map, rollMsg, k15_fixStep]

end Link
end Formalization

#print axioms Formalization.Link.k15_fixKids_map
#print axioms Formalization.Link.k15_fixRound_mk
