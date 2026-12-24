import lemmas.Link.L2Base

/-!
# A test of the model, settled in the model's hypotheses where the run decides it (track PS, 2026-12-24)

The loop of a generated script decides a test that the Nock makes by `l2_split_if`: by cases on the condition of
the `if` where the run stands.  That step moves the GOAL only.  In a recursive partial trap outside the door the
model's hypothesis has been taken apart before the loop (`Option.bind_eq_some_iff`, `l2_cases_hyp`), so what is
left of it is a nameless hypothesis `(if c then .. else ..) = some rs`, and after the split nothing reduces it with
the case's fact.  Two things then go wrong (first met at the trap of `+inlined`, helper k16):

* the next callee's link asks for `callee args = some r`, which sits unreduced under the `if`: the run stops;
* where the run ends instead, `rs` is still a variable, the product is a pair, the goal a conjunction
  `x = rs.fst.toNoun ∧ y = enc rs.snd`, and `l2_peek` reads the result equation as a `%5` test inside a run: it
  names `rs.fst` and splits it by its constructors, then its fields (602 goals at `+inlined`).

`l2_test [ts]` is the split that settles the hypotheses too: by cases on the closed test where the run stands,
PROVIDED that what the test is about occurs in a hypothesis that is no `∀` (so it is a test of the model, not a
test only the Nock makes: those stay with `l2_split_if`); in each case the hypotheses that hold it are opened by
`simp` with the case's fact and `ts` (the lemmas that open the model's hypothesis: `Option.bind_eq_some_iff`,
`Option.map_eq_some_iff`, the encoders), then `l2_hyps`.  It fails on a test that compares two nouns (`l2_peek`
opens the value first) and on a test that a hypothesis already settles (so it cannot fire twice at one test).

`l2_settle h [ts]` is the second half alone, for a split that an entry makes by a tactic of its own (`inl_one`):
the hypotheses that hold what the fact `h` is about are opened with `h`.

Use: an item of `alts` in the entry (the entry names this file in `imports`), e.g.
`'(l2_test [Option.bind_eq_some_iff, Option.map_eq_some_iff])'`.  The items of `alts` stand before `l2_peek`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Lean Elab Tactic Meta

/-- What a fact is about: `t` for `t = c` with `c` a constructor application or a literal (`x = true`,
`n = 0`), `p` for `¬p`, the fact itself otherwise. -/
partial def l2FactKey (env : Environment) (c : Expr) : Expr :=
  let c := c.consumeMData
  if c.isAppOfArity ``Not 1 then l2FactKey env c.appArg!
  else if c.isAppOfArity ``Eq 3 then
    let r := (c.getArg! 2).consumeMData
    let isCtor : Bool := match r.getAppFn with
      | .const n _ => (match env.find? n with | some (.ctorInfo _) => true | _ => false)
      | .lit _ => true
      | _ => r.isAppOfArity ``OfNat.ofNat 3
    if isCtor then (c.getArg! 1).consumeMData else c
  else c

/-- The hypotheses of the main goal that hold `key`: propositions that are no `∀`, the fact `skip` left out. -/
def l2Holders (key : Expr) (skip : Option FVarId) : TacticM (Array LocalDecl) := withMainContext do
  let mut hs : Array LocalDecl := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if skip == some d.fvarId then continue
    let ty ← instantiateMVars d.type
    if ty.isForall then continue
    unless ← isProp ty do continue
    if (ty.find? (· == key)).isNone then continue
    hs := hs.push d
  return hs

/-- The hypotheses that hold what the fact is about, opened with the fact.  `false`: there is none. -/
def l2SettleCore (fact : FVarId) (ts : Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",") : TacticM Bool :=
  withMainContext do
    let c ← instantiateMVars (← fact.getType)
    let key := l2FactKey (← getEnv) c
    let ds ← l2Holders key (some fact)
    if ds.isEmpty then return false
    let mut hs : Array Term := #[]
    for d in ds do hs := hs.push (← Term.exprToSyntax d.toExpr)
    let f ← Term.exprToSyntax (mkFVar fact)
    evalTactic (← `(tactic|
      ((try (simp +zetaDelta [-Bool.forall_bool, $f:term, $ts,*] at $hs*)) <;> (try l2_hyps))))
    return true

/-- **The hypotheses that hold what the fact `h` is about, opened with `h`** (after a split that an entry makes by
a tactic of its own). -/
elab "l2_settle " h:ident " [" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let some d := (← getLCtx).findFromUserName? h.getId
    | throwError "l2_settle: no hypothesis of this name"
  unless ← l2SettleCore d.fvarId ts do
    throwError "l2_settle: no hypothesis holds what the fact is about"

/-- **A test of the model decided where the run stands, in the goal and in the model's hypotheses** (see the head
of the file). -/
elab "l2_test " "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let g ← stuckAt (← instantiateMVars (← getMainTarget))
  let some x := g.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars)
    | throwError "l2_test: no closed test where the run stands"
  let c := x.getArg! 1
  if c.isAppOfArity ``Eq 3 && (c.getArg! 0).isConstOf ``Nock.Noun then
    throwError "l2_test: the test compares two nouns (`l2_peek` opens the value first)"
  let nc := mkNot c
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty == c || ty == nc then throwError "l2_test: a hypothesis settles the test already"
  let key := l2FactKey (← getEnv) c
  if (← l2Holders key none).isEmpty then
    throwError "l2_test: what the test is about occurs in no hypothesis (a test of the Nock alone: `l2_split_if`)"
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  let (a, b) ← goal.byCases c
  let mut out : List MVarId := []
  for sg in [a, b] do
    setGoals [sg.mvarId]
    discard <| l2SettleCore sg.fvarId ts
    out := out ++ (← getGoals)
  setGoals (out ++ others)

/-! ### The tactic at work -/

/-- The model's hypothesis takes its branch with the run; the callee's equation comes out of the bind. -/
example (f : Nat → Bool) (g : Nat → Option Nat) (q rs : Nat) (Q : Nat → Prop)
    (he : (if f q = true then (g q).bind fun s => some (s + 1) else some 0) = some rs)
    (h1 : ∀ s, g q = some s → Q (s + 1)) (h0 : Q 0) :
    (match (if f q = true then some (1 : Nat) else none) with | some _ => Q rs | none => Q rs) := by
  l2_test [Option.bind_eq_some_iff]
  all_goals (split <;> first | (apply h1; assumption) | exact h0)

/-- A test of the Nock alone is refused. -/
example (f : Nat → Bool) (q : Nat) (Q : Prop) (h : Q) :
    (match (if f q = true then some (1 : Nat) else none) with | some _ => Q | none => Q) := by
  fail_if_success l2_test []
  split <;> exact h

/-! ## The binders of an induction hypothesis that occur nowhere (`l2_unbind`) -/

open Lean Elab Tactic Meta in
/-- One hypothesis for `l2_unbind`: the new type and proof when a binder was dropped. -/
def l2UnbindOne (h : FVarId) : MetaM (Option (Name × Expr × Expr)) := do
  let d ← h.getDecl
  if d.isImplementationDetail then return none
  let ty ← instantiateMVars d.type
  unless ty.isForall do return none
  unless ← isProp ty do return none
  let outer := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
  forallTelescope ty fun xs body => do
    let mut args : Array Expr := #[]
    let mut keep : Array Expr := #[]
    let mut any := false
    for i in [0:xs.size] do
      let x := xs[i]!
      let xty ← instantiateMVars (← inferType x)
      let mut used := body.containsFVar x.fvarId!
      for j in [i+1:xs.size] do
        if (← instantiateMVars (← inferType xs[j]!)).containsFVar x.fvarId! then used := true
      -- a premise (a binder that is a proof) stays; a type that speaks of another binder has no value outside
      if used || (← isProp xty) || xs.any (fun y => xty.containsFVar y.fvarId!) then
        args := args.push x; keep := keep.push x
        continue
      let mut w : Option Expr := none
      for ld in outer do
        if (← instantiateMVars ld.type) == xty then w := some ld.toExpr
      if w.isNone then
        try
          let inst ← synthInstance (← mkAppM ``Inhabited #[xty])
          w := some (← mkAppOptM ``Inhabited.default #[xty, inst])
        catch _ => pure ()
      match w with
      | some v => args := args.push v; any := true
      | none => args := args.push x; keep := keep.push x
    unless any do return none
    return some (d.userName, ← mkForallFVars keep body, ← mkLambdaFVars keep (mkAppN d.toExpr args))

open Lean Elab Tactic Meta in
/-- **`l2_unbind`: the binders of a hypothesis that occur nowhere.**  `fun_induction` at a model that binds a pair
and reads one half (`let (a, b) ← f x; g b`) leaves an induction hypothesis `∀ (a : α) (b : β), g .. → ..` in which
`a` occurs in no premise and not in the conclusion: `l2_rec` cannot use it (the rewrite leaves `?a`, which nothing
fixes; `where.sh` names it "a binder that occurs in no premise and not in the conclusion").  In every hypothesis
that is a `∀` this tactic fills each such binder (by a local value of its type, else by `default`) and drops it.  A
binder whose type has neither stays.  It fails when no hypothesis changes (so `try l2_unbind` in `pre`). -/
elab "l2_unbind" : tactic => do
  let hs ← withMainContext do
    pure ((← getLCtx).decls.toArray.filterMap id |>.map (·.fvarId))
  let mut n := 0
  for h in hs do
    let goal ← getMainGoal
    let r ← goal.withContext (l2UnbindOne h)
    if let some (name, nty, pf) := r then
      let g1 ← goal.assert name nty pf
      let (_, g2) ← g1.intro1P
      let g3 ← try g2.clear h catch _ => pure g2
      replaceMainGoal [g3]
      n := n + 1
  if n == 0 then throwError "l2_unbind: no hypothesis has a binder that occurs nowhere and can be filled"

example (f : Nat → Option Nat) (P : Nat → Prop) (_l : List Bool) (h : ∀ (_a : List Bool) (b : Nat), f b = some 1 → P b)
    (h1 : f 3 = some 1) : P 3 := by
  l2_unbind
  exact h 3 h1

example (P : Nat → Prop) (h : ∀ (_a : String) (b : Nat), P b) : P 3 := by
  l2_unbind
  exact h 3

example (P : Nat → Prop) (h : ∀ (b : Nat), P b) : P 3 := by
  fail_if_success l2_unbind
  exact h 3

end Link
end Formalization

#print axioms Formalization.Link.l2FactKey
#print axioms Formalization.Link.l2UnbindOne
