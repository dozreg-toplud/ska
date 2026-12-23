import lemmas.Link.Mold.FixRound

/-!
# `+inter2-orig`: the gate and its trap, which call each other (helper k15)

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

(Hoon line 8327 of `desk/lib/nock-compilation.hoon`.)  The model is the mutual pair `orig` / `origLoop`
(`lemmas/Run/Model/Ska/ShapeCollapse.lean` 429).  The cycle is cut at the link of the gate: the trap's model is the
twin `k15_origLoopH` that takes the gate's model as a parameter (no mutual block: `fun_induction` runs over the
forks alone), and both bells take the gate's link at every `need-inter2` of a smaller size as a premise (`h_orig`).
The link of the gate with no premise follows by the strong induction on the size (`InterOrigClose`, by hand).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

/-- The trap of `+inter2-orig` with the gate's model `o` a parameter. -/
def k15_origLoopH (o : I2 → I2 → Option NeedOrd) (less : Cape) (fs : NeedOrd) :
    List (I2 × I2) → List (I2 × I2) → NeedOrd → Option NeedOrd
  | [], _, acc => some acc
  | _ :: _, [], _ => Option.none
  | (y, n) :: r, (fy, fn) :: fr, acc =>
    (o y fy).bind fun oy => (o n fn).bind fun on => k15_origLoopH o less fs r fr (uniOrd acc (msgFix oy on fs less))

/-- `origLoop` is its twin at the gate's model. -/
theorem k15_origLoop_eqH (less : Cape) (fs : NeedOrd) : ∀ (l fl : List (I2 × I2)) (acc : NeedOrd),
    origLoop less fs l fl acc = k15_origLoopH (orig less) less fs l fl acc
  | [], _, acc => by simp [origLoop, k15_origLoopH]
  | _ :: _, [], _ => by simp [origLoop, k15_origLoopH]
  | (y, n) :: r, (fy, fn) :: fr, acc => by
      simp only [origLoop, k15_origLoopH, k15_origLoop_eqH less fs r fr]

/-- **The gate's model at the constructors**, as its trap computes it. -/
theorem k15_orig_mk (less : Cape) (s fs : NeedOrd) (fk ffk : List (I2 × I2)) :
    orig less (I2.mk s fk) (I2.mk fs ffk) = k15_origLoopH (orig less) less (I2.mk fs ffk).sure fk ffk s := by
  simp only [orig, k15_origLoop_eqH, k15_I2_sure_mk]

end Link
end Formalization

#print axioms Formalization.Link.k15_origLoop_eqH
#print axioms Formalization.Link.k15_orig_mk
