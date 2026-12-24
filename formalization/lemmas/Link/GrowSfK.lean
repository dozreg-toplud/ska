import lemmas.Link.GrowSf
import lemmas.Link.Drv.RunForm
import lemmas.Run.Model.Ska.CollapseSpecSoft

/-!
# Support facts for the cases `%12`, `%10`, `%11` dynamic and cons of the trap of `+run` (helper k33)

* `armGrow_bind_past`: the composition of a branch over `+past`, a front part that READS the environment, but only its
  table of codes, which is the same in every environment of the law; `l2_growK` is `l2_growS` with this step.
* `l2_openSt`: a state that a callee returned and `+re` then reads, opened into its fields with the mode `|`.  `+re`
  is written out in the model's hypotheses, so the next state is `{ re := s.g.re + 1, .., drop := s.g.drop, .. }`,
  while the goal has `drop := false` there (the link of the callee before states its product so): the next callee's
  equation is then not found.  Opened, both have the literal.
* `l2_dropFix`: the open mode facts `w.drop = s.g.drop` finished.
* `l2_tagTest`: a test of a tag against constants, settled as one value.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp
open Formalization.SkaModel.Total (SLe)

section Past

variable {ε κ ι β : Type} {Map : Type → Type} [HoonMap Map] {S : Type} [HoonSet S]

/-- **A bind whose front part is `+past`**: it reads `(env e).cod` only, which the law keeps equal. -/
theorem armGrow_bind_past {Le : ε → ε → Prop} {R : κ → List ι → κ → Prop} {P : κ → Prop} {E : κ → ε}
    {B : List ι → κ → ε → Prop} (L : GrowLaws Le R E B) {env : ε → CallEnv} {e0 : ε} {cd : Bell → Option Bool}
    (W : RunLawsM Le P E env e0) (hcod : (env e0).cod = cd) {nex : NextL S} {nom : Nomm} {region : List Nat}
    {q : ε → NextL S → CMS Map β} {g g1 : Gen Map} {so : Map SoftCall} {sp : Map SoftPart} {c : κ} {x : NextL S}
    {r : β × GenSf Map} {run : κ → Prop} (he : pastL cd nex nom region g = some (x, g1)) (hP : P c)
    (hq : ArmGrow R P E B (fun e => q e x) ⟨g1, so, sp⟩ c r run) :
    ArmGrow R P E B (fun e => liftS (pastL (env e).cod nex nom region) >>= q e) ⟨g, so, sp⟩ c r run := by
  refine armGrow_bind L (p := fun e => liftS (pastL (env e).cod nex nom region)) (x := x) (g1 := ⟨g1, so, sp⟩)
    (run1 := fun c' => c' = c) ?_ ?_ (fun c' _ h => by subst h; exact hq)
  · intro e e' h
    show SLe (liftS (pastL (env e).cod nex nom region)) (liftS (pastL (env e').cod nex nom region))
    rw [(W.le e e' h).cod]; exact SLe.refl _
  · refine ⟨c, [], L.nil c, hP, ⟨?_, fun e2 h2 => (L.none c e2 h2).elim⟩, rfl⟩
    show liftS (pastL (env (E c)).cod nex nom region) ⟨g, so, sp⟩ = _
    rw [(W.drv c hP).cod, hcod]; exact liftS_some he

end Past

/-- `l2_growS` (lemmas/Link/GrowSf.lean) with one more step: a bind whose front part is `+past`.  And `rfl` is tried LAST for
a front part `liftS m`: `rfl` also proves the piece of an `emit`, but with the emitted state written out, and the next
piece (stated at the variable of the hypothesis) then does not fit; `rfl` is for `+re`, which has no hypothesis. -/
syntax "l2_growK " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| l2_growK ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           l2_growK ($L) ($mono))
        | (refine armGrow_bind_past $L (by assumption) (by assumption) (by assumption) (by assumption) ?_;
           l2_growK ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | (exact liftS_some (by assumption)) | rfl) (by assumption) ?_;
           l2_growK ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | (exact liftS_some (by assumption)) | rfl) ?_)
        | (l2_gmD; l2_growK ($L) ($mono))
        | (split <;> first | contradiction | (simp_all; done) | l2_growK ($L) ($mono))))

open Lean Elab Tactic Meta in
/-- **Open a returned state that the model reads field by field**: the first `hdrop : s.g.drop = false` (or
`g.drop = false`) of the context whose state is a variable and whose counter `re` occurs in another hypothesis. -/
elab "l2_openSt" : tactic => withMainContext do
  let mut found : Option (FVarId × FVarId × Bool) := none
  for d in ← getLCtx do
    if d.isImplementationDetail || found.isSome then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 && (t.getArg! 2).isConstOf ``Bool.false do continue
    let lhs := t.getArg! 1
    unless lhs.isAppOfArity ``Gen.drop 2 do continue
    let x := lhs.appArg!
    let w? : Option (FVarId × Bool) :=
      if x.isFVar then some (x.fvarId!, false)
      else if x.isAppOfArity ``GenSf.g 2 && x.appArg!.isFVar then some (x.appArg!.fvarId!, true) else none
    let some (w, sf) := w? | continue
    for d2 in ← getLCtx do
      if d2.isImplementationDetail || found.isSome then continue
      if ((← instantiateMVars d2.type).find? fun e => e.isAppOfArity ``Gen.re 2 && e.appArg! == x).isSome then
        found := some (d.fvarId, w, sf)
  let some (h, w, sf) := found | throwError "l2_openSt: no returned state is read by its counter"
  let goal ← (← getMainGoal).rename h `hOpen
  let goal ← goal.rename w `wOpen
  replaceMainGoal [goal]
  let hO := mkIdent `hOpen; let wO := mkIdent `wOpen; let dO := mkIdent `dOpen
  if sf then evalTactic (← `(tactic| obtain ⟨⟨_, _, _, $dO, _, _, _⟩, _, _⟩ := $wO:ident))
  else evalTactic (← `(tactic| obtain ⟨_, _, _, $dO, _, _, _⟩ := $wO:ident))
  evalTactic (← `(tactic| (dsimp only at $hO:ident; subst $hO:ident; (try dsimp only at *))))

open Lean Elab Tactic Meta in
/-- **The mode facts left open are finished**: `l2_drops` (before `l2_dropsS`) states `w.drop = s.g.drop` for a callee
on `gen` alone that runs at a state `s` whose own fact comes only later; a second `l2_drops` rewrites the new fact BY
the open one to `True` and drops it, so the open one stays.  Every such fact is rewritten by the facts of the context. -/
elab "l2_dropFix" : tactic => withMainContext do
  let mut hs : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Gen.drop 2 && (t.getArg! 2).isAppOfArity ``Gen.drop 2 then
      hs := hs.push d.fvarId
  let mut done := false
  for h in hs do
    let s ← saveState
    try
      let nm ← mkFreshUserName `hFix
      let goal ← (← getMainGoal).rename h nm
      replaceMainGoal [goal]
      evalTactic (← `(tactic| (simp only [*] at $(mkIdent nm):ident)))
      done := true
    catch _ => s.restore
  unless done do throwError "l2_dropFix: no open mode fact"

open Lean Elab Tactic Meta in
/-- **A test of a tag against a list of constants, settled as one value**: the run stands at `Q (tbind X K)`, `X` the
nested tests `if K1 = tag then .. else if K2 = tag ..` that call no arm, and `h : tag = K1 ∨ tag = K2 ∨ ..`.  `X` is `|`
for `true` (the atom 0) in each case, by evaluation; the run goes on ONCE, with the tag a variable (splitting on the
constant runs the rest of the branch once per constant: eleven times at `%11` dynamic). -/
elab "l2_tagTest " tag:ident h:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let arg := t.appArg!.consumeMData
  unless arg.getAppFn.isConstOf ``tbind && arg.getAppNumArgs ≥ 2 do
    throwError "l2_tagTest: the run does not stand at a bind but at {arg.getAppFn}"
  let X := arg.appFn!.appArg!
  let tg ← getFVarId tag
  unless X.containsFVar tg do throwError "l2_tagTest: the tag is not read here"
  if (X.find? fun e => e.isConstOf ``minkR).isSome then throwError "l2_tagTest: an arm is called here"
  let D ← instantiateMVars (← inferType (← elabTerm h none))
  let v ← elabTerm (← `((some (Tone.zero (A 0)) : Option Tone))) none
  let P ← mkForallFVars #[mkFVar tg] (← mkArrow D (← mkEq X v))
  let m ← mkFreshExprSyntheticOpaqueMVar P
  let gs ← evalTacticAt (← `(tactic| (intro t hd; repeat' (refine Or.elim hd ?_ ?_ <;> clear hd <;> intro hd)))) m.mvarId!
  for g in gs do
    let r ← evalTacticAt (← `(tactic| (subst_vars; rfl))) g
    unless r.isEmpty do throwError "l2_tagTest: a constant of the list does not settle the test"
  let goal ← getMainGoal
  let r ← goal.rewrite t (mkApp2 (← instantiateMVars m) (mkFVar tg) (← elabTerm h none))
  replaceMainGoal ((← goal.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)

end Link
end Formalization

#print axioms Formalization.Link.armGrow_bind_past
