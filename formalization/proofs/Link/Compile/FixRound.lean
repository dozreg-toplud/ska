import proofs.Link.Compile.LazeMay

/-!
# `+inter2-fix-round`: its trap, the gate of its `+turn`, the gate of its `+roll`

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

The model is the mutual pair `fixRound` / `fixKids` with
`rollMsg` (`proofs/Model/Ska/ShapeCollapse.lean`).  The trap calls itself through the gate of its `+turn`:
the trap's link is proved by the induction over the forks (`I2_ind`, the parent generalized), the gate's link
takes the trap's link at its two items as premises, and the trap gives them from the induction hypotheses.  Here: the
models of the two gates (`kidPair`, `fixStep`), the trap's model under a name of its own (`fixRoundT`),
and the trap's model at a constructor as the `+turn` and the `+roll` compute it (`fixRound_mk`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The gate of the `+turn` of `+inter2-fix-round`: the item `[y n]`, the parent of the round. -/
def kidPair (less : Cape) (par : NeedOrd) (y n : I2) : I2 × I2 := (fixRound less y par, fixRound less n par)

/-- The gate of the `+roll` of `+inter2-fix-round`: the item `[y n]`, the accumulator `parent`. -/
def fixStep (less : Cape) (y n : I2) (acc : NeedOrd) : NeedOrd := uniOrd acc (msgOrd y.sure n.sure less)

/-- The trap's model under a name of its own: the script opens this name and finds `fixRound` as it stands, for
the induction over the forks that follows. -/
def fixRoundT (less : Cape) (prev : I2) (parent : NeedOrd) : I2 := fixRound less prev parent

/-- `sure` at the constructor. -/
theorem I2_sure_mk (s : NeedOrd) (f : List (I2 × I2)) : (I2.mk s f).sure = s := rfl

/-- `fixKids` is the `+turn` of `kidPair`. -/
theorem fixKids_map (less : Cape) : ∀ (f : List (I2 × I2)) (p : NeedOrd),
    fixKids less f p = f.map (fun q => kidPair less p q.1 q.2)
  | [], p => by simp [fixKids]
  | (y, n) :: r, p => by simp [fixKids, kidPair, fixKids_map less r p]

/-- **The trap's model at a constructor, as the `+turn` and the `+roll` compute it.** -/
theorem fixRound_mk (less : Cape) (s : NeedOrd) (f : List (I2 × I2)) (parent : NeedOrd) :
    fixRound less (I2.mk s f) parent =
      I2.mk ((f.map (fun q => kidPair less (uniOrd parent s) q.1 q.2)).foldl
          (fun acc q => fixStep less q.1 q.2 acc) (uniOrd parent s))
        (f.map (fun q => kidPair less (uniOrd parent s) q.1 q.2)) := by
  simp only [fixRound, fixKids_map, rollMsg, fixStep]

end Link
end Formalization
