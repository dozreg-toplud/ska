import lemmas.Link.GrowSfCasA2

/-!
# Support of the direct call of `%2` at `mono` `&` (track PG, run seven)

Hoon 4018 to 4026 of `desk/lib/nock-compilation.hoon`: the test `sof` is computed by `=/` before `mono` is read, and
read only where `mono` is `|`.  At `&` a forward run would walk its five ways (`+sound`, `+need-soft`, `+hinted` at
`p`, `+hinted` at `q`) with the whole rest of the run behind each.  The loop step `l2_cutAt` cuts the value to ONE
variable: the rest of the run is walked once, the ways of the value in a side goal that needs no tie to the model
(only that each way returns: `soundFar_some`, `needSoft_some`, `hinted_of_sndD`).  `l2_cutEnd` ends a way.
`cutValue` is the logic of the step.  Used by the leaves `..$@Mn2d..` of `tools/linkgen/spec-pg.txt`
(`tools/linkgen/mkf.py`).
-/

namespace Formalization
namespace Link
open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill

/-- **The logic of the cut**: a computation that reaches every continuation that takes all values returns a value. -/
theorem cutValue {X : Option Tone} (h : ∀ Q : Option Tone → Prop, (∀ v, Q (some (Tone.zero v))) → Q X) :
    ∃ v, X = some (Tone.zero v) :=
  h (fun o => ∃ v, o = some (Tone.zero v)) (fun v => ⟨v, rfl⟩)

open Lean Elab Tactic Meta in
/-- **A pushed value that the rest of the run never reads, cut to ONE variable** (Hoon `=/  sof=?  ..` of the direct
call at `mono` `&`: computed, and read only where `mono` is `|`).  The run stands at a call of the formula `f` (the
first arm that the value's computation calls); `X` is the computation of the innermost push around that call (the
first argument of a `tbind` whose continuation is `fun a => some (Tone.zero (C a _))`).  Two goals:

* the run with `X` replaced by `some (Tone.zero v)` at a new variable `v` (ONCE, not once per way of `X`);
* "`X` returns some value", in the loop's own form: `l2cutQ X` under `l2cutK : ∀ v, l2cutQ (some (Tone.zero v))`
  with `l2cutQ` a VARIABLE (the loop's steps find where a run stands only under a variable), so the loop runs the
  ways of `X` without the rest of the run, and `l2_cutEnd` ends each.

Fails where the call stands under no push and inside the second goal (there the loop goes on with the link of the
arm). -/
elab "l2_cutAt " f:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isApp do throwError "l2_cutAt: the goal holds no run"
  if ((← getLCtx).findFromUserName? `l2cutK).isSome then throwError "l2_cutAt: the side goal of a cut"
  let fc ← realizeGlobalConstNoOverloadWithInfo f
  let mut e := t.appArg!.consumeMData
  let mut xs : Array (Expr × Expr) := #[]
  while e.isAppOfArity ``Formalization.SkaModel.tbind 2 do
    xs := xs.push (e.appFn!.appArg!, e.appArg!)
    e := e.appFn!.appArg!.consumeMData
  unless e.getAppFn.isConstOf ``Formalization.SkaModel.minkR && e.appArg!.isConstOf fc do
    throwError "l2_cutAt: the run does not stand at a call of {fc}"
  let isPush (k : Expr) : Bool :=
    match k.consumeMData with
    | .lam _ _ b _ =>
      b.isAppOfArity ``Option.some 2 && b.appArg!.isAppOfArity ``Formalization.SkaModel.Tone.zero 1 &&
        (let n := b.appArg!.appArg!
         n.getAppNumArgs == 2 && n.appFn!.appArg! == .bvar 0 && !n.appArg!.hasLooseBVars)
    | _ => false
  let some (X, _) := xs.reverse.find? (fun xk => isPush xk.2)
    | throwError "l2_cutAt: the call stands under no push"
  let tone := mkConst ``Formalization.SkaModel.Tone
  let otone := mkApp (mkConst ``Option [Level.zero]) tone
  let sideT ← withLocalDeclD `l2cutQ (← mkArrow otone (mkSort Level.zero)) fun q => do
    let kT ← withLocalDeclD `v (mkConst ``Nock.Noun) fun v => do
      mkForallFVars #[v] (mkApp q (← mkAppM ``Option.some #[mkApp (mkConst ``Formalization.SkaModel.Tone.zero) v]))
    mkForallFVars #[q] (← mkArrow kT (mkApp q X))
  let side ← mkFreshExprSyntheticOpaqueMVar sideT
  let goal ← getMainGoal
  -- the run at a value: from the second goal at `Q := fun o => ∃ v, o = some (Tone.zero v)`
  let exT ← withLocalDeclD `v (mkConst ``Nock.Noun) fun v => do
    mkAppM ``Exists #[← mkLambdaFVars #[v] (← mkEq X (← mkAppM ``Option.some #[mkApp (mkConst ``Formalization.SkaModel.Tone.zero) v]))]
  let qv ← withLocalDeclD `o otone fun o => do
    let b ← withLocalDeclD `v (mkConst ``Nock.Noun) fun v => do
      mkAppM ``Exists #[← mkLambdaFVars #[v] (← mkEq o (← mkAppM ``Option.some #[mkApp (mkConst ``Formalization.SkaModel.Tone.zero) v]))]
    mkLambdaFVars #[o] b
  let kpf ← withLocalDeclD `v (mkConst ``Nock.Noun) fun v => do
    let tv ← mkAppM ``Option.some #[mkApp (mkConst ``Formalization.SkaModel.Tone.zero) v]
    let p ← withLocalDeclD `w (mkConst ``Nock.Noun) fun w => do
      mkLambdaFVars #[w] (← mkEq tv (← mkAppM ``Option.some #[mkApp (mkConst ``Formalization.SkaModel.Tone.zero) w]))
    mkLambdaFVars #[v] (← mkAppOptM ``Exists.intro #[some (mkConst ``Nock.Noun), some p, some v, some (← mkEqRefl tv)])
  let expf := mkApp2 side qv kpf
  let g1 ← goal.assert `l2cut exT expf
  replaceMainGoal [g1, side.mvarId!]
  evalTactic (← `(tactic| (intro l2cut; obtain ⟨l2v, l2cut⟩ := l2cut; rw [l2cut]; clear l2cut)))
  -- the second goal: its variables under fixed names
  let gs ← getGoals
  let sg := gs.getLast!
  let (_, sg') ← sg.introN 2 [`l2cutQ, `l2cutK]
  setGoals (gs.dropLast ++ [sg'])

open Lean Elab Tactic Meta in
/-- **The end of a way of a cut value**: the side goal of `l2_cutAt` stands at a value `l2cutQ (some (Tone.zero v))`. -/
elab "l2_cutEnd" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? `l2cutK | throwError "l2_cutEnd: not the side goal of a cut"
  let t := (← instantiateMVars (← getMainTarget)).consumeMData
  unless t.isApp && t.appFn!.isFVar do throwError "l2_cutEnd: no run under a variable"
  let a := t.appArg!.consumeMData
  unless a.isAppOfArity ``Option.some 2 && a.appArg!.isAppOfArity ``Formalization.SkaModel.Tone.zero 1 do
    throwError "l2_cutEnd: the run does not stand at a value"
  let pf := mkApp d.toExpr a.appArg!.appArg!
  unless ← isDefEq (← inferType pf) t do throwError "l2_cutEnd: another continuation"
  (← getMainGoal).assign pf
  replaceMainGoal []

end Link
end Formalization

#print axioms Formalization.Link.cutValue
