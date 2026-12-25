import proofs.Link.Compile.FixRound

/-!
# `+inter2-orig`: the gate and its trap, which call each other

    ++  inter2-orig
      |=  [intr=need-inter2 fix=need-inter2 less=cape]
      ^-  need-ordered
      =*  orig  .
      =/  acc=need-ordered  sure.intr
      =/  forks  fork.intr
      =/  fixes  fork.fix
      |-  ^-  need-ordered
      ?~  forks  acc
      ?>  ?=(^ fixes)
      =/  o-y  (orig y.i.forks y.i.fixes less)
      =/  o-n  (orig n.i.forks n.i.fixes less)
      =/  msg-special  (msg-need-ord-fix-aware o-y o-n sure.fix less)
      $(acc (uni-need-ord acc msg-special), forks t.forks, fixes t.fixes)

The model is the mutual pair `orig` / `origLoop`
(`proofs/Model/Ska/ShapeCollapse.lean`).  The cycle is cut at the link of the gate: the trap's model is the
restated function `origLoopH` that takes the gate's model as a parameter (no mutual block: `fun_induction` runs
over the forks alone), and both bells take the gate's link at every `need-inter2` of a smaller size as a premise
(`h_orig`). The link of the gate with no premise follows by the strong induction on the size (by hand, in the file
that uses it).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The trap of `+inter2-orig` with the gate's model `o` a parameter. -/
def origLoopH (o : I2 → I2 → Option NeedOrd) (less : Cape) (fs : NeedOrd) :
    List (I2 × I2) → List (I2 × I2) → NeedOrd → Option NeedOrd
  | [], _, acc => some acc
  | _ :: _, [], _ => Option.none
  | (y, n) :: r, (fy, fn) :: fr, acc =>
    (o y fy).bind fun oy => (o n fn).bind fun on => origLoopH o less fs r fr (uniOrd acc (msgFix oy on fs less))

/-- `origLoop` is its restated function at the gate's model. -/
theorem origLoop_eqH (less : Cape) (fs : NeedOrd) : ∀ (l fl : List (I2 × I2)) (acc : NeedOrd),
    origLoop less fs l fl acc = origLoopH (orig less) less fs l fl acc
  | [], _, acc => by simp [origLoop, origLoopH]
  | _ :: _, [], _ => by simp [origLoop, origLoopH]
  | (y, n) :: r, (fy, fn) :: fr, acc => by
      simp only [origLoop, origLoopH, origLoop_eqH less fs r fr]

/-- **The gate's model at the constructors**, as its trap computes it. -/
theorem orig_mk (less : Cape) (s fs : NeedOrd) (fk ffk : List (I2 × I2)) :
    orig less (I2.mk s fk) (I2.mk fs ffk) = origLoopH (orig less) less (I2.mk fs ffk).sure fk ffk s := by
  simp only [orig, origLoop_eqH, I2_sure_mk]

end Link
end Formalization
