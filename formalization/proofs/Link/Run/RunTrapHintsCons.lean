import proofs.Link.Support.GrowFormSoft
import proofs.Link.Compile.RunForm
import proofs.Model.Ska.CollapseSpecSoft

/-!
# Support facts for the cases `%10`, `%11` dynamic, `%12` and cons of the trap of `+run`

* `armGrow_bind_past`: the composition of a branch over `+past`, a front part that READS the environment, but only its
  table of codes, which is the same in every environment of the law; `link_grow_past` is `link_grow_soft` with this step.
* `link_open_state`: a state that a callee returned and `+re` then reads, opened into its fields with the mode `|`.  `+re`
  is written out in the model's hypotheses, so the next state is `{ re := s.g.re + 1, .., drop := s.g.drop, .. }`,
  while the goal has `drop := false` there (the link of the callee before states its product so): the next callee's
  equation is then not found.  Opened, both have the literal.
* `link_drop_fix`: the open mode facts `w.drop = s.g.drop` finished.
* `link_tag_test`: a test of a tag against constants, settled as one value.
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

open Lean Elab Tactic Meta in
/-- A test in front of `refine armGrow_bind_past ..`: a goal `ArmGrow R P E B (fun e => front >>= rest) ..` passes
only when `front` is written `liftS (pastL cod ..)` with a table `cod` that names `e`.  Without the test the unifier
compares another front part with `liftS (pastL (env e).cod ..)` by opening the definitions of both (0.1 s a try, 59
tries in a case of the trap of `+run`; a `+past` at a table that does not name `e` is a front part that does not
read the environment, the step after this one).  A goal whose model side is not written as a bind passes. -/
elab "link_goal_front_past" : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless t.isAppOf ``ArmGrow && t.getAppNumArgs ≥ 5 do return
  let m := (t.getArg! (t.getAppNumArgs - 5)).consumeMData
  unless m.isLambda do return
  let b := m.bindingBody!.consumeMData
  unless b.isAppOfArity ``Bind.bind 6 do return
  let f := (b.getArg! 4).consumeMData
  unless f.isAppOf ``liftS && f.getAppNumArgs ≥ 1 do throwError "link_goal_front_past: the front part is not `+past`"
  let c := f.appArg!.consumeMData
  unless c.isAppOf ``pastL && c.getAppNumArgs ≥ 4 do throwError "link_goal_front_past: the front part is not `+past`"
  unless (c.getArg! (c.getAppNumArgs - 4)).hasLooseBVars do
    throwError "link_goal_front_past: the table of `+past` does not name the environment"

/-- `link_grow_soft` (proofs/Link/Support/GrowFormSoft.lean) with one more step: a bind whose front part is `+past`.  And `rfl` is tried LAST for
a front part `liftS m`: `rfl` also proves the piece of an `emit`, but with the emitted state written out, and the next
piece (stated at the variable of the hypothesis) then does not fit; `rfl` is for `+re`, which has no hypothesis. -/
syntax "link_grow_past " "(" term ")" " (" tacticSeq ")" : tactic
macro_rules
  | `(tactic| link_grow_past ($L) ($mono)) => `(tactic|
      ((try subst_vars); (try dsimp only);
       first
        | (refine armGrow_bind_at $L (by assumption) (by assumption) (by assumption) (by $mono) ?_;
           link_grow_past ($L) ($mono))
        | (link_goal_front_past; refine armGrow_bind_past $L (by assumption) (by assumption) (by assumption) (by assumption) ?_;
           link_grow_past ($L) ($mono))
        | (refine armGrow_bind_const $L (by first | assumption | (exact liftS_some (by assumption)) | rfl) (by assumption) ?_;
           link_grow_past ($L) ($mono))
        | (refine armGrow_piece (by assumption) (by assumption) (by assumption) ?_)
        | (refine armGrow_const $L (by assumption) (by first | assumption | (exact liftS_some (by assumption)) | rfl) ?_)
        | (link_goal_match_soft; link_grow_past ($L) ($mono))
        | (split <;> first | contradiction | (simp_all; done) | link_grow_past ($L) ($mono))))

open Lean Elab Tactic Meta in
/-- **Open a returned state that the model reads field by field**: the first `hdrop : s.g.drop = false` (or
`g.drop = false`) of the context whose state is a variable and whose counter `re` occurs in another hypothesis. -/
elab "link_open_state" : tactic => withMainContext do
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
  let some (h, w, sf) := found | throwError "link_open_state: no returned state is read by its counter"
  let goal ← (← getMainGoal).rename h `hOpen
  let goal ← goal.rename w `wOpen
  replaceMainGoal [goal]
  let hO := mkIdent `hOpen; let wO := mkIdent `wOpen; let dO := mkIdent `dOpen
  if sf then evalTactic (← `(tactic| obtain ⟨⟨_, _, _, $dO, _, _, _⟩, _, _⟩ := $wO:ident))
  else evalTactic (← `(tactic| obtain ⟨_, _, _, $dO, _, _, _⟩ := $wO:ident))
  evalTactic (← `(tactic| (dsimp only at $hO:ident; subst $hO:ident; (try dsimp only at *))))

open Lean Elab Tactic Meta in
/-- **The mode facts left open are finished**: `link_drops` (before `link_drops_soft`) states `w.drop = s.g.drop` for a callee
on `gen` alone that runs at a state `s` whose own fact comes only later; a second `link_drops` rewrites the new fact BY
the open one to `True` and drops it, so the open one stays.  Every such fact is rewritten by the facts of the context. -/
elab "link_drop_fix" : tactic => withMainContext do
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
  unless done do throwError "link_drop_fix: no open mode fact"

/-- A tag that is no trace tag fails the five tests of `?=(hint-trace n)`, as the Nock writes them. -/
theorem traceTag?_none_iff (n : Nat) : SkaModel.traceTag? n = none ↔
    (¬ 1802401128 = n ∧ ¬ 1684955496 = n ∧ ¬ 1702063980 = n ∧ ¬ 1851876717 = n ∧ ¬ 1953460339 = n) := by
  unfold SkaModel.traceTag? SkaModel.Tag.hunk SkaModel.Tag.hand SkaModel.Tag.lose SkaModel.Tag.mean SkaModel.Tag.spot
  constructor
  · intro h
    by_cases h1 : n = 0x6b6e7568
    · rw [if_pos h1] at h; cases h
    by_cases h2 : n = 0x646e6168
    · rw [if_neg h1, if_pos h2] at h; cases h
    by_cases h3 : n = 0x65736f6c
    · rw [if_neg h1, if_neg h2, if_pos h3] at h; cases h
    by_cases h4 : n = 0x6e61656d
    · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4] at h; cases h
    by_cases h5 : n = 0x746f7073
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5] at h; cases h
    omega
  · intro h
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem traceTag?_hunk : SkaModel.traceTag? 1802401128 = some SkaModel.TraceTag.hunk := by decide
theorem traceTag?_hand : SkaModel.traceTag? 1684955496 = some SkaModel.TraceTag.hand := by decide
theorem traceTag?_lose : SkaModel.traceTag? 1702063980 = some SkaModel.TraceTag.lose := by decide
theorem traceTag?_mean : SkaModel.traceTag? 1851876717 = some SkaModel.TraceTag.mean := by decide
theorem traceTag?_spot : SkaModel.traceTag? 1953460339 = some SkaModel.TraceTag.spot := by decide

open Lean Elab Tactic Meta in
/-- **A test of a tag against a list of constants, settled as one value**: the run stands at `Q (tbind X K)`, `X` the
nested tests `if K1 = tag then .. else if K2 = tag ..` that call no arm, and `h : tag = K1 ∨ tag = K2 ∨ ..`.  `X` is `|`
for `true` (the atom 0) in each case, by evaluation; the run goes on ONCE, with the tag a variable (splitting on the
constant runs the rest of the branch once per constant: eleven times at `%11` dynamic). -/
elab "link_tag_test " tag:ident h:ident : tactic => withMainContext do
  let t := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  let arg := t.appArg!.consumeMData
  unless arg.getAppFn.isConstOf ``tbind && arg.getAppNumArgs ≥ 2 do
    throwError "link_tag_test: the run does not stand at a bind but at {arg.getAppFn}"
  let X := arg.appFn!.appArg!
  let tg ← getFVarId tag
  unless X.containsFVar tg do throwError "link_tag_test: the tag is not read here"
  if (X.find? fun e => e.isConstOf ``minkR).isSome then throwError "link_tag_test: an arm is called here"
  let D ← instantiateMVars (← inferType (← elabTerm h none))
  let v ← elabTerm (← `((some (Tone.zero (A 0)) : Option Tone))) none
  let P ← mkForallFVars #[mkFVar tg] (← mkArrow D (← mkEq X v))
  let m ← mkFreshExprSyntheticOpaqueMVar P
  let gs ← evalTacticAt (← `(tactic| (intro t hd; repeat' (refine Or.elim hd ?_ ?_ <;> clear hd <;> intro hd)))) m.mvarId!
  for g in gs do
    let r ← evalTacticAt (← `(tactic| (subst_vars; rfl))) g
    unless r.isEmpty do throwError "link_tag_test: a constant of the list does not settle the test"
  let goal ← getMainGoal
  let r ← goal.rewrite t (mkApp2 (← instantiateMVars m) (mkFVar tg) (← elabTerm h none))
  replaceMainGoal ((← goal.replaceTargetEq r.eNew r.eqProof) :: r.mvarIds)

end Link
end Formalization
