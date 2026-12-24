import lemmas.Link.Mold.SoftWalk
import lemmas.Link.StdLib
import Lean

/-!
# `+soft-walk-emit`: the register that is fresh or kept (helper k23)

`=^  ph  gen  ?.((need-has-none h) [rh gen] re)`: in the model `if needHasNone h then re else pure rh`.  The script opens
the model's hypotheses before the run has decided the test; `re_if` gives the value and the state of the step with the
test inside.  The loop splits on that test when the run stands at it, with the case's fact in the context, and the
hypotheses of the later `+emit` still hold the test: `iteHyp` settles an `if` whose test stands in the context, so that
the loop's `l2_stuck` brings them to the values of the case (it reads the fact only, so the fact itself stays).
-/

namespace Formalization
namespace Link

open SkaModel SkaModel.Comp

theorem re_if {Map : Type → Type} [HoonMap Map] (c : Bool) (r : Nat) (g : Gen Map) :
    (if c = true then re else pure r : CM Map Nat) g
      = some (if c = true then g.re else r, { g with re := if c = true then g.re + 1 else g.re }) := by
  cases c <;> rfl

open Lean Meta in
/-- `if c then a else b` where the context has `c`, `¬ c` or, at `c := (b = true)`, `b = false`. -/
simproc_decl iteHyp (ite _ _ _) := fun e => do
  let_expr ite α c inst a b := e | return .continue
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t == c then
      return .visit { expr := a, proof? := some (← mkAppOptM ``if_pos #[c, inst, d.toExpr, α, a, b]) }
    if t == mkNot c then
      return .visit { expr := b, proof? := some (← mkAppOptM ``if_neg #[c, inst, d.toExpr, α, a, b]) }
    if let some (_, x, y) := c.eq? then
      if y.isConstOf ``Bool.true then
        if let some (_, x', y') := t.eq? then
          if x' == x && y'.isConstOf ``Bool.false then
            let hn ← mkAppM ``ne_true_of_eq_false #[d.toExpr]
            return .visit { expr := b, proof? := some (← mkAppOptM ``if_neg #[c, inst, hn, α, a, b]) }
  return .continue

open Lean Meta in
/-- A state written out whose mode is `g.drop`, where the context has `g.drop = false`: the mode is `false`, as the run
shows it.  The fact itself is no state, so it stays. -/
simproc_decl dropHyp (SkaModel.Comp.Gen.mk _ _ _ _ _ _ _) := fun e => do
  let args := e.getAppArgs
  let some i := args.findIdx? (fun a => a.isAppOf ``SkaModel.Comp.Gen.drop) | return .continue
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, x, y) := (← instantiateMVars d.type).eq? then
      if x == args[i]! && y.isConstOf ``Bool.false then
        let f ← withLocalDeclD `d (mkConst ``Bool) fun v => mkLambdaFVars #[v] (mkAppN e.getAppFn (args.set! i v))
        return .visit { expr := mkAppN e.getAppFn (args.set! i y), proof? := some (← mkCongrArg f d.toExpr) }
  return .continue

/-! `+weld` of two lists of at most one element, written out as the run of `[%hed src rh]~ / ~` builds them (the simp
set opens `listNoun`, so `weld_l2` does not meet them). -/
section
open Nock
theorem weld_lit11 (lib : Lib) (x y c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (C x (A 0)) (C y (A 0))) c)) Pill.weld.battery
      = some (Tone.zero (C x (C y (A 0)))) := weld_l2 lib id [x] [y] c gul tr
theorem weld_lit10 (lib : Lib) (x c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (C x (A 0)) (A 0)) c)) Pill.weld.battery
      = some (Tone.zero (C x (A 0))) := weld_l2 lib id [x] [] c gul tr
theorem weld_lit01 (lib : Lib) (y c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (A 0) (C y (A 0))) c)) Pill.weld.battery
      = some (Tone.zero (C y (A 0))) := weld_l2 lib id [] [y] c gul tr
theorem weld_lit00 (lib : Lib) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (A 0) (A 0)) c)) Pill.weld.battery
      = some (Tone.zero (A 0)) := weld_l2 lib id [] [] c gul tr
end

open Lean Meta in
/-- An annotation (`mdata`) dropped.  A `have` before the induction leaves `noImplicitLambda` on the goal (`refine_lift`
is `refine no_implicit_lambda% ..`), `fun_induction` copies it into the MIDDLE of each induction hypothesis
(`∀ rt pt con g, .. → [mdata] ∀ r, ..`), and there `l2_rec` does not see that the hypothesis ends in a run. -/
dsimproc_decl dropMdata (_) := fun e => do
  if e.isMData then return .visit e.consumeMData else return .continue

end Link
end Formalization

#print axioms Formalization.Link.re_if
#print axioms Formalization.Link.weld_lit11
