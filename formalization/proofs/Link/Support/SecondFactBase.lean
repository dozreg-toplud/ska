import proofs.Link.Checker.Readable
import proofs.Link.Support.StoreNoun
import proofs.Sound.Interpreter.MinkExec
import proofs.Nock.KernelRfl
import proofs.Sound.Run.NoSubWalk

/-!
# The second fact of an arm: the tactics that every generated proof uses

The first fact of an arm (`proofs/generated/Link/*/FirstFact.lean`, generated) says: on a subject that fits the bell,
`+mink` on the arm's Nock is the nomm of the dump, run by `nommG`.  The second fact says: on the subject built from
typed arguments, that is the model function.  This
file holds what every generated second fact uses:

* `prove_fits`: "this noun fits this knowledge", by the shape of the knowledge: an unknown part is `trivial`, a
  hypothesis about the context is taken, a cell is split, and a literal (the knowledge "exactly the noun number
  `i` of the table's store") is closed from the facts of the table's first-fact files (`link_store_noun` of
  `proofs/Link/Support/StoreNoun.lean`) or, where they do not give it, by one kernel evaluation of the store's noun.
  Its first step is `link_fits_walk` of the same file, which does all of this in one walk with the kernel's evaluator; the
  steps above run only where that walk leaves a part open.
* `link_eval_encoded`: the simp set that runs a nomm on a subject of known shape.

WHY `proofs.Sound.Run.NoSubWalk` IS IMPORTED HERE (it is used by nothing below): a generated table splits the `match`es
of the model functions it links, and Lean makes the equation of a `match` (`f.match_1.congr_eq_1..`) on demand,
in the module that asks first.  The files `proofs/Sound/Run/NoSub*.lean` split 133 definitions of the walk;
a table that made the same equation by itself could not be imported together with them ("environment already
contains ..").  Every generated table and every mold file imports this file, so they all see the equations of those files.
-/

namespace Formalization
namespace Link

open Nock SkaModel

syntax "prove_fits" : tactic
macro_rules
  | `(tactic| prove_fits) => `(tactic| first
      | link_fits_walk
      | exact trivial
      | assumption
      | exact fits_lit (by link_store_noun)
      | exact fits_lit (by kernel_rfl)
      | exact rfl
      | exact le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) ‹fits _ _ _›
      | (apply fits_cellI <;> prove_fits)
      -- THE LAST ALTERNATIVE IS A PLAIN FAILURE: the last alternative of a `first` runs with the error
      -- recovery of its `by` block, and `<;>` then LOGS the failure of a part, admits the goal and lets the block
      -- end: a `try` or a `first` around the term never sees it (found at `+looks` under `+sure-require-look`)
      | fail "prove_fits: the noun does not fit the knowledge")

open Lean Meta in
/-- **The kernel's comparison of two terms, asked without waiting for the rest of the file.**

Lean elaborates the proof of every theorem of a file in a task of its own, so several proofs of one file run at
the same time.  `Kernel.isDefEq env ..` on the environment of a running proof first waits until every EARLIER
declaration of the file is elaborated and checked (it needs the "checked" environment), so a proof that asks
the kernel a question stops until all proofs before it are done, and the file runs on one core.

The questions of this file are about nouns and knowledge of a generated table (`st.env 12 = ..`,
`Knowledge.le st a b = true`): everything they name is imported, except abbreviations that the same file defines (the
`.._ctxK` of a generated second fact).  So the comparison is made in the environment as it was right after the
imports, which is complete from the start, after the file's own definitions are replaced by their values.  When
a term names something of the file that has no value to put in (a theorem, an inductive type), or the kernel
reports an error there, the comparison is made in the waiting way as before: the answer is the same, only later. -/
def linkKernelDefEq (lhs rhs : Expr) : MetaM Bool := do
  let env ← getEnv
  let lctx ← getLCtx
  -- the waiting way, run only where it is called
  let slow (_ : Unit) : Bool := match Kernel.isDefEq env lctx lhs rhs with
    | .ok true => true
    | _ => false
  let some ienv := env.importEnv? | return slow ()
  -- replace the definitions of this file by their values (`linkUnfoldOwn`)
  let (some l, some r) := (linkUnfoldOwn env ienv lhs, linkUnfoldOwn env ienv rhs) | return slow ()
  -- the local hypotheses may name the file's own declarations in their types: the kernel reads a type only for
  -- a few rules (unit types, proofs), and then answers with an error, which sends the question the waiting way
  match Kernel.isDefEq ienv lctx l r with
  | .ok b => return b
  | .error _ => return slow ()

open Lean Elab Tactic Meta in
/-- `kernel_rfl`, CHECKED where it stands: the kernel compares the two sides now, and the tactic fails when they
differ.  For a step that is a TEST (an alternative of `first`, a `try`): `kernel_rfl` itself leaves the comparison
to the end of the theorem, so it never fails, and a wrong alternative taken there is an error of the whole
theorem.  A goal `y = st.env i` about a table's store is first tried by the table's facts (`linkEnvProof`), which
proves it without building the store's noun. -/
elab "link_kernel_rfl" : tactic => withMainContext do
  let goal ← getMainGoal
  let type ← instantiateMVars (← goal.getType)
  let some (_, lhs, rhs) := type.eq? | throwError "link_kernel_rfl: the goal is not an equation"
  if type.hasMVar then throwError "link_kernel_rfl: a value is not fixed yet"
  if let .ok (pf, _) ← linkEnvProof type then
    goal.assign pf
    return
  if ← linkKernelDefEq lhs rhs then goal.assign (← mkEqRefl lhs)
  else throwError "link_kernel_rfl: the sides differ"

open Lean Elab Tactic Meta in
/-- "This noun fits this knowledge" from a hypothesis about THE SAME NOUN whose knowledge is within the goal's
(`le_sound`), the comparison checked by the kernel where it stands; every hypothesis about the noun is tried. -/
elab "prove_fits_weaker" : tactic => withMainContext do
  let goal ← getMainGoal
  let t ← instantiateMVars (← goal.getType)
  unless t.isAppOfArity ``Formalization.Link.fits 3 do throwError "prove_fits_weaker: the goal is no `fits`"
  if t.hasMVar then throwError "prove_fits_weaker: a value is not fixed yet"
  let st := t.getArg! 0
  let k2 := t.getArg! 1
  let x := t.getArg! 2
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let dt ← instantiateMVars d.type
    unless dt.isAppOfArity ``Formalization.Link.fits 3 && dt.getArg! 2 == x && dt.getArg! 0 == st do continue
    let le := mkApp3 (mkConst ``Formalization.Link.Knowledge.le) st (dt.getArg! 1) k2
    if ← linkKernelDefEq le (mkConst ``Bool.true) then
      let h ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| exact le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) $h))
      return
  throwError "prove_fits_weaker: no hypothesis about the noun gives the knowledge"

/-- `prove_fits` with every comparison checked where it stands: it FAILS when the noun does not fit (`prove_fits` leaves
the comparisons to the kernel at the end of the theorem).  For a use that is a test: the fact of a callee on the
caller's own context, which does not hold when the callee is called on a part of it. -/
syntax "prove_fits!" : tactic
macro_rules
  | `(tactic| prove_fits!) => `(tactic| first
      | exact trivial
      | assumption
      | exact fits_lit (by link_kernel_rfl)
      | exact rfl
      | prove_fits_weaker
      | (apply fits_cellI <;> prove_fits!)
      | fail "prove_fits!: the noun does not fit the knowledge")

/-- **The simp set that runs a nomm** on a subject of known shape: the semantics, the generated pieces of the
nomm (`link_gen`), the Nock operators, the hint tags, and whatever the arm adds (its nomm, the encoders of its
arguments, the facts about its callees).

`-implicitDefEqProofs`: the step from the folded run `nommG lib gul t x NOMM` to the expanded one is by
definitional rules only, and with the default (`implicitDefEqProofs := true`) `simp` leaves no proof term for it:
the kernel then checks "folded run = expanded run" by its own evaluation at the end of the theorem (`+forl`:
6.6 GB and 33 s there, 1.8 GB and 0.8 s with the proof term written out). The goal after
the step is the same either way. -/
syntax "link_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| link_simp [$ts,*]) => `(tactic| simp -implicitDefEqProofs [nommG, link_gen, nock_exec, mink_exec, eqCode, stopTag,
      Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot, flag, $ts,*, *])

open Lean Elab Tactic Meta in
/-- `link_keep h₁ h₂ ..` clears every hypothesis except the named ones (and those that they or the goal depend
on).  For a side condition that follows from one hypothesis alone and is closed by `simp_all`: `simp_all` rewrites
every hypothesis of the context with every other one, and the context of a generated proof holds the whole state of
the run.  (In a case of the trap of `+run` the two side conditions of `SndD.sub` took 10 s this way, and take 0.2 s
with only their own hypothesis.) -/
elab "link_keep" hs:(ppSpace colGt ident)* : tactic => withMainContext do
  let keep ← hs.mapM fun h => getFVarId h
  let mut drop : Array FVarId := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if keep.contains d.fvarId then continue
    drop := drop.push d.fvarId
  replaceMainGoal [← (← getMainGoal).tryClearMany drop]

open Lean Elab Tactic Meta in
/-- `assumption` for the model's equation of a call, `f a₁ .. aₙ = r`: a hypothesis `f b₁ .. bₙ = r'` closes it when
the arguments and the right sides agree one by one, and `f` is never opened.  (`assumption` on a hypothesis about
the same callee at another state compares the two calls with the definition of the callee opened on both sides
before it gives up: 0.6 s a try at `+soft-bond`.)  When no hypothesis is an equation at `f` (the model's equation is
stated at another name, as `monoTryCall` for `monoTryLoop`), and for a goal that is no equation at a constant, this
is `assumption`. -/
elab "link_call_hyp" : tactic => withMainContext do
  let goal ← getMainGoal
  let t := (← instantiateMVars (← goal.getType)).consumeMData
  let plain : TacticM Unit := do evalTactic (← `(tactic| assumption))
  let some (_, l, r) := t.eq? | plain
  let f := l.getAppFn
  unless f.isConst do plain; return
  let as := l.getAppArgs
  let mut atF := false
  for h in (← getLCtx).decls.toArray.reverse do
    let some h := h | continue
    if h.isImplementationDetail then continue
    let some (_, l', r') := (← instantiateMVars h.type).consumeMData.eq? | continue
    unless l'.getAppFn == f && l'.getAppNumArgs == as.size do continue
    atF := true
    let as' := l'.getAppArgs
    let ok ← checkpointDefEq do
      for i in [0:as.size] do
        unless ← isDefEq as[i]! as'[i]! do return false
      isDefEq r r'
    if ok then
      goal.assign h.toExpr
      replaceMainGoal []
      return
  if atF then throwError "link_call_hyp: no hypothesis is this call with these arguments"
  plain

open Lean Elab Tactic Meta in
/-- **The script's tail**, `try tac` with a BUDGET where the target still holds a run (`minkR`, or a `tbind` over
one): there `tac` gets `n` thousand heartbeats of its own, and a goal it does not close within them is left as it
stands, with a warning.

The tail's `simp_all` is for what the loop leaves behind a finished run (branch hypotheses that contradict each
other, equations of nouns), and it also finishes some runs that the loop left one step short (a callee's fact
that fires only once the hypotheses are rewritten into each other: seven arms of the committed tables close this
way, with at most a few thousand heartbeats).  On a goal where the loop stopped in the MIDDLE of a run the same
simp set rewrites the open run and the hypotheses into each other without end (`+soft-walk-emit`: killed at 14 GB
before it could say "unsolved goals").  A goal that holds no run is as before
(the limit of the theorem).  With `LINK_TAIL_HEARTBEATS` in the environment a closing run goal reports what it took. -/
elab "link_tail " n:num ppSpace tac:tacticSeq : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let run := (t.find? fun e => e.isConstOf ``Formalization.SkaModel.minkR
      || e.isConstOf ``Formalization.SkaModel.tbind).isSome
  let s ← saveState
  let hb0 ← IO.getNumHeartbeats
  let over ← tryCatchRuntimeEx
    (do
      if run then
        withTheReader Core.Context
          (fun c => { c with initHeartbeats := hb0, maxHeartbeats := n.getNat * 1000 }) (evalTactic tac)
        if (← IO.getEnv "LINK_TAIL_HEARTBEATS").isSome then
          logInfo m!"LINK_TAIL_HEARTBEATS {((← IO.getNumHeartbeats) - hb0) / 1000} thousand heartbeats (budget {n.getNat})"
      else evalTactic tac
      pure false)
    (fun e => do
      if e.isInterrupt then throw e
      if e.isRuntime && !(run && e.isMaxHeartbeat) then throw e
      s.restore
      pure (run && e.isMaxHeartbeat))
  if over then
    logWarning m!"link_tail: the goal still holds a run and the tail did not close it within {n.getNat} thousand heartbeats; it is left as it stands"

/-- At most `n` rounds of a step; it ends at the first round where the step fails (no goal moves).

The step of a generated proof is `(any_goals (first | link_simp [..] | A₂ | .. | Aₖ))`, and for a step written so the
loop does not run `link_simp` FIRST on a goal that `link_simp` itself left in the round before: there it tries
`A₂ .. Aₖ` first and `link_simp` after them.  `link_simp` rarely moves its own result, and a failed `link_simp` reads the
whole goal with all hypotheses as rules (0.08 s a try, 99 failed tries in a case of the trap of `+run`, 71 of them
right after a successful one).  The goals that move and the round where the loop ends are the same as with the plain
order unless `link_simp` does move its own result and another alternative applies too; then that alternative runs
first.  A step of any other text runs as it is written. -/
syntax "link_rounds " num ppSpace tacticSeq : tactic

open Lean Elab Tactic Meta in
elab_rules : tactic
  | `(tactic| link_rounds $n $seq:tacticSeq) => withoutRecover do
  let run (t : Syntax) : TacticM Bool := do
    let s ← saveState
    try evalTactic t; pure true
    catch e =>
      if e.isInterrupt || e.isRuntime then throw e
      s.restore; pure false
  let parts : Option (Syntax × Syntax) ← (match seq with
    | `(tacticSeq| (any_goals (first $[| $alts:tacticSeq]*))) => do
      if alts.size < 2 then return none
      match alts[0]! with
      | `(tacticSeq| link_simp [$_,*]) =>
        let rest := alts.extract 1 alts.size
        return some (alts[0]!.raw, (← `(tactic| first $[| $rest:tacticSeq]*)).raw)
      | _ => return none
    | _ => pure none)
  match parts with
  | none =>
    for _ in [0:n.getNat] do
      unless ← run seq do break
  | some (simpStep, others) =>
    -- the goals that `link_simp` left and nothing has touched since
    let mut fromSimp : Std.HashSet MVarId := {}
    for _ in [0:n.getNat] do
      let mut next : Array MVarId := #[]
      let mut moved := false
      for g in ← getGoals do
        if ← g.isAssigned then continue
        setGoals [g]
        let late := fromSimp.contains g
        if ← run (if late then others else simpStep) then
          let gs ← getUnsolvedGoals
          unless late do
            for g' in gs do fromSimp := fromSimp.insert g'
          next := next ++ gs
          moved := true
        else if ← run (if late then simpStep else others) then
          let gs ← getUnsolvedGoals
          if late then
            for g' in gs do fromSimp := fromSimp.insert g'
          next := next ++ gs
          moved := true
        else
          next := next.push g
      setGoals next.toList
      unless moved do break

/-- **Where the run of the nomm stands**: the term that the next step of the evaluation needs, found by walking
down the first argument of `tbind`, the scrutinee of a `match`, the argument of `okOr`, the left side of the goal's
equation and the content of a returned tone. -/
partial def stuckAt (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then return ← stuckAt (e.getArg! 1)
  -- the continuation form (`link_continuation`): the goal is `Q (run)`, `Q` a variable
  if e.isApp && e.appFn!.isFVar then return ← stuckAt e.appArg!
  if e.isAppOfArity ``Formalization.SkaModel.tbind 2 then return ← stuckAt (e.getArg! 0)
  if e.isAppOfArity ``Formalization.SkaModel.okOr 2 then return ← stuckAt (e.getArg! 1)
  if e.isAppOfArity ``Option.some 2 then return ← stuckAt (e.getArg! 1)
  if e.isAppOfArity ``Formalization.SkaModel.Tone.zero 1 then return ← stuckAt (e.getArg! 0)
  if let some m ← Lean.Meta.matchMatcherApp? e then
    if h : 0 < m.discrs.size then return ← stuckAt m.discrs[0]
  return e

open Lean Elab Tactic Meta in
/-- Name a computed value `e` by an equation `hv : e = v`, rewrite with it everywhere, split `v`.  With `keep` the
equation is rewritten in the goal and in every OTHER hypothesis and itself STAYS (`simp only [hv] at *` turns it
into `True`): it says what the model returned on this branch, for a statement about the model at the end of the
branch (the conjunct of the final-cache form). -/
def linkName (stx : Term) (keep : Bool) : TacticM Unit := do
  unless keep do
    evalTactic (← `(tactic|
      (obtain ⟨v, hv⟩ : ∃ v, $stx = v := ⟨_, rfl⟩
       try simp only [hv] at *
       cases v)))
    return
  evalTactic (← `(tactic| obtain ⟨v, hv⟩ : ∃ v, $stx = v := ⟨_, rfl⟩))
  withMainContext do
    let ds := (← getLCtx).decls.toArray.filterMap id |>.filter (!·.isImplementationDetail)
    unless ds.size ≥ 2 do throwError "link_peek: no equation"
    let hv := ds[ds.size - 1]!
    let mut hs : Array Term := #[]
    for d in ds.pop do
      unless ← isProp d.type do continue
      hs := hs.push (← Term.exprToSyntax d.toExpr)
    let h ← Term.exprToSyntax hv.toExpr
    let v ← Term.exprToSyntax ds[ds.size - 2]!.toExpr
    evalTactic (← `(tactic| try simp only [$h:term] at $hs* ⊢))
    evalTactic (← `(tactic| cases $v:term))

/-- The body of `link_peek` (`eager`: `link_peek!`; `keep`: `link_peek_continuation`). -/
def linkPeekCore (eager keep : Bool) : Lean.Elab.Tactic.TacticM Unit := Lean.Elab.Tactic.withMainContext do
  let g0 ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let g1 ← if eager then pure g0 else stuckAt g0
  -- an encoder of one argument, or the encoder of a unit over an encoder (`unitNoun f x`)
  let enc (e : Lean.Expr) : Bool := (e.isApp && e.appFn!.isConst && !(e.appFn!.constName! == ``Nock.Noun.atom)
    && !(e.appFn!.constName! == ``Nock.A)) || e.isAppOfArity ``Formalization.SkaModel.unitNoun 3
  let encVar (e : Lean.Expr) : Bool := enc e && e.appArg!.isFVar
  let hit (p : Lean.Expr → Bool) (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``Nock.slot? 2 && p e.appArg!) ||
    (e.isAppOfArity ``Nock.wut 1 && p e.appArg!) ||
    (e.isAppOfArity ``Eq 3 && p e.appArg! && e.appFn!.appFn!.appArg!.isConstOf ``Nock.Noun)
  -- a read through the cells that the nomm built: walk the axis down to the value it ends in
  let rec walk (bits : List Bool) (x : Lean.Expr) : Lean.MetaM (Option Lean.Expr) := do
    match bits with
    | [] => return none
    | b :: rest =>
      let x' ← Lean.Meta.whnfR x
      if x'.isAppOfArity ``Nock.Noun.cell 2 then walk rest (x'.getArg! (if b then 1 else 0))
      else return some x
  let bitsOf (n : Nat) : List Bool := ((Nat.toDigits 2 n).drop 1).map (· == '1')
  let mut g := g1
  if g.isAppOfArity ``Nock.slot? 2 then
    if let some n := (g.getArg! 0).nat? then
      if let some v ← walk (bitsOf n) (g.getArg! 1) then
        g := Lean.mkApp2 (Lean.mkConst ``Nock.slot?) (Lean.mkNatLit 2) v
  -- A NON-RECURSIVE ENCODER THAT THE RUN HAS TURNED INTO ITS `match` (the simproc `slotLit` leaves `whnfD` of the part
  -- it stops at: `slot? 2 (match k with | Sock.void => .. | Sock.mk c d => ..)`, for example at
  -- `Termin.toNoun w.fin`): the scrutinee is the encoded value; a variable is split, a computed value is named first
  let env ← Lean.getEnv
  let matchDiscr (e : Lean.Expr) : Option Lean.Expr := do
    let .const n _ := e.getAppFn | none
    let info ← Lean.Meta.getMatcherInfoCore? env n
    let args := e.getAppArgs
    if info.numDiscrs ≥ 1 && args.size > info.numParams + 1 then some args[info.numParams + 1]! else none
  let hitM (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``Nock.slot? 2 || e.isAppOfArity ``Nock.wut 1) && (matchDiscr e.appArg!).isSome
  if let some x := g.find? hitM then
    if let some d := matchDiscr x.appArg! then
      if d.isFVar then
        let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases d.fvarId!
        Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
        return
      else if !d.hasLooseBVars then
        let stx ← Lean.Elab.Term.exprToSyntax d
        linkName stx keep
        return
  -- a test `?=(^ x)` of a RAW noun of the sample (the `data=*` of a sock), a variable: it is split
  if let some x := g.find? (fun e => e.isAppOfArity ``Nock.wut 1 && e.appArg!.isFVar) then
    let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases x.appArg!.fvarId!
    Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
    return
  match g.find? (hit encVar) with
  | some x =>
    let fv := x.appArg!.appArg!.fvarId!
    let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases fv
    Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
  | none =>
    let some x := g.find? (hit fun e => enc e && !e.hasLooseBVars) | Lean.throwError "link_peek: the next step reads no encoded value"
    -- a computed value: name it by an equation `e = v` (kept: it says what the callee returned), rewrite with
    -- it everywhere (`simp` carries the instances along, `generalize` does not), split `v`
    let e := x.appArg!.appArg!
    let stx ← Lean.Elab.Term.exprToSyntax e
    -- a constructor application is no computed value: its encoder is not in the simp set, and a split would leave
    -- the same read in each case (`unitNoun f none` without `unitNoun_link_none`; the goals doubled each
    -- round until the heartbeats ran out)
    if let .const c _ := e.getAppFn then
      if let some (.ctorInfo _) := (← Lean.getEnv).find? c then
        Lean.throwError "link_peek: the next step reads the encoding of a constructor application: its encoder is not in the simp set"
    linkName stx keep

/-- **Open an encoded value where the Nock looks into it, and only there**: the next step of the run
(`stuckAt`) holds `slot? n (enc e)`, `wut (enc e)` or `_ = enc e` (the nomm reads a part of an encoded value whose
constructor is not known).  When `e` is a variable it is split by its constructors; when it is a computed value
(the result of a callee) it is named first, in the hypotheses too.  This is the decode by the mold, done where the
Nock asks for it: an argument that the taken branch does not read stays a variable.  `link_peek!` looks in the whole
goal instead (eager); `link_peek_continuation` keeps the equation that names a computed value (`linkName`). -/
syntax "link_peek" ("!")? : tactic
elab_rules : tactic
  | `(tactic| link_peek $[!%$eager]?) => linkPeekCore eager.isSome false

syntax "link_peek_continuation" : tactic
elab_rules : tactic
  | `(tactic| link_peek_continuation) => linkPeekCore false true

/-- **The hypotheses in the form the run meets them**: a conjunction is two hypotheses, an equation of a
variable is substituted (an induction hypothesis then speaks of the same terms as the goal), an equation of two
constructor applications is the equations of their fields, a witness is taken out (`link_cases_hyp`: a hypothesis
that is a conjunction or an existence AS WRITTEN; `fits` is not opened). -/
elab "link_cases_hyp" : tactic => Lean.Elab.Tactic.withMainContext do
  for d in ← Lean.getLCtx do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    if t.isAppOf ``Exists || t.isAppOf ``And then
      let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases d.fvarId
      Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
      return
  Lean.throwError "link_cases_hyp: no conjunction and no witness among the hypotheses"

/-- `injection` at the first hypothesis that is an equation of two constructor applications AS WRITTEN.  The
library's `injections` evaluates both sides first: it would run the model of a callee on a constructor and
drop the hypothesis `callee args g = some r` that the callee's link asks for. -/
elab "link_injection" : tactic => Lean.Elab.Tactic.withMainContext do
  let env ← Lean.getEnv
  for d in ← Lean.getLCtx do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    let isCtor (e : Lean.Expr) : Bool := match e.getAppFn with
      | .const n _ => (match env.find? n with | some (.ctorInfo _) => true | _ => false)
      | _ => false
    if t.isAppOfArity ``Eq 3 && isCtor (t.getArg! 1) && isCtor (t.getArg! 2) then
      match ← Lean.Meta.injection (← Lean.Elab.Tactic.getMainGoal) d.fvarId with
      | .solved => Lean.Elab.Tactic.replaceMainGoal []
      | .subgoal g _ _ => Lean.Elab.Tactic.replaceMainGoal [g]
      return
  Lean.throwError "link_injection: no equation of two constructor applications among the hypotheses"

syntax "link_hyps" : tactic
macro_rules
  | `(tactic| link_hyps) => `(tactic| ((repeat link_injection); (repeat link_cases_hyp); (try subst_vars)))

/-- **The hypotheses normalized to a fixed point**: `simp` with the encoders at every hypothesis, then `link_hyps`,
until neither moves (a substitution can make a test of another hypothesis decidable).  `Bool.forall_bool` is
kept out: it would turn an induction hypothesis `∀ r : Bool, model = some r → ..` into its two instances, which
`link_induction_hyp` no longer reads. -/
syntax "link_norm" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| link_norm [$ts,*]) => `(tactic|
      ((try link_hyps) <;> (repeat ((simp +zetaDelta [-Bool.forall_bool, $ts,*] at *) <;> (try link_hyps)))))

open Lean Elab Tactic Meta in
/-- **The hypotheses opened once more, where the loop stands still at an open run** (the last alternative of the
loop).  After a case split inside the loop the model's
hypotheses of the case are not in the form the callee steps read (`StateT.bind (emit ..) (fun os => emit ..) w =
some rs` unsplit, `(if c then re else pure x) w = some r` with `c` now decided), so the run stops at a callee
whose fact finds no `model args g = some r`.  This step is `simp +zetaDelta [..] at h..` over the hypotheses that
are no `∀` (the facts of the callees and the induction hypotheses keep their text), then `link_hyps`.  It fails
where the target holds no run, and where nothing moves (so the loop ends).

NO `*` in the simp set: hypotheses are opened by the lemmas given, never rewritten by each other (`simp only [*]
at *` turned two equal `drop = false` facts into `True`, and the link of the next callee lacked the mode). -/
elab "link_stuck " "[" ts:Lean.Parser.Tactic.simpLemma,* "]" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  unless (t.find? fun e => e.isConstOf ``Formalization.SkaModel.minkR
      || e.isConstOf ``Formalization.SkaModel.tbind).isSome do
    throwError "link_stuck: the goal holds no run"
  let mut hs : Array Term := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.isForall then continue
    unless ← isProp ty do continue
    hs := hs.push (← Term.exprToSyntax d.toExpr)
  if hs.isEmpty then throwError "link_stuck: no hypothesis to open"
  evalTactic (← `(tactic| ((simp +zetaDelta [-Bool.forall_bool, $ts,*] at $hs*) <;> (try link_hyps))))

/-- **Decide a test that the Nock makes and the hypotheses do not settle as written**: an `if c then _ else _` of
the goal whose condition is closed is split into the two cases of `c` (the hypotheses then settle one of them). -/
elab "link_split_if" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← stuckAt (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget))
  let some x := g.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars)
    | Lean.throwError "link_split_if: no closed test in the goal"
  let (a, b) ← (← Lean.Elab.Tactic.getMainGoal).byCases (x.getArg! 1)
  Lean.Elab.Tactic.replaceMainGoal [a.mvarId, b.mvarId]

open Lean Elab Tactic Meta in
/-- `link_split_if`, and the model's own test settled with it, for a model that is not opened by cases before the
run (the gate of a roll): the run stands at a closed test; by cases on it, and in each case the model's
hypothesis `he` (`(if axe = 1 then .. else ..) g = some rs`) takes its branch by the case's hypothesis, also
turned around where it is an equation (the Nock tests `=(1 axe)`, the model `axe = 1`).  Where the model does
not return in the case, the case is closed; where it returns a value, `rs` is that value. -/
elab "link_split_sym " "at " he:ident : tactic => withMainContext do
  let g ← stuckAt (← instantiateMVars (← getMainTarget))
  let some x := g.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars)
    | throwError "link_split_sym: no closed test in the goal"
  let (a, b) ← (← getMainGoal).byCases (x.getArg! 1)
  let others := (← getGoals).tail
  let mut out := []
  for sg in [a, b] do
    let (g', hasSym, isEq) ← sg.mvarId.withContext do
      let h := mkFVar sg.fvarId
      let t ← instantiateMVars (← inferType h)
      let pf? ← try
          if t.isAppOfArity ``Eq 3 then pure (some (← mkAppM ``Eq.symm #[h]))
          else if t.isAppOfArity ``Not 1 && (t.getArg! 0).isAppOfArity ``Eq 3 then pure (some (← mkAppM ``Ne.symm #[h]))
          else pure none
        catch _ => pure none
      let g0 ← sg.mvarId.rename sg.fvarId `link_case
      match pf? with
      | some pf =>
        let g1 ← g0.assert `link_case_sym (← inferType pf) pf
        let (_, g2) ← g1.intro1P
        pure (g2, true, t.isAppOfArity ``Eq 3)
      | none => pure (g0, false, false)
    setGoals [g']
    let here ← g'.withContext do pure ((← getLCtx).findFromUserName? he.getId).isSome
    if here then
      let c := mkIdent `link_case
      let sy := mkIdent `link_case_sym
      if isEq then
        -- an equation rewrites one way only (the two together would loop): the model's way
        evalTactic (← `(tactic| try simp only [$sy:ident, ↓reduceIte, pure, StateT.pure, Option.some.injEq,
          reduceCtorEq] at $he:ident))
      else if hasSym then
        evalTactic (← `(tactic| try simp only [$c:ident, $sy:ident, ↓reduceIte, ne_eq, pure, StateT.pure,
          Option.some.injEq, reduceCtorEq] at $he:ident))
      else
        evalTactic (← `(tactic| try simp only [$c:ident, ↓reduceIte, pure, StateT.pure, Option.some.injEq,
          reduceCtorEq] at $he:ident))
      evalTactic (← `(tactic| try subst $he:ident))
    if isEq then
      -- the two ways of one equation do not stay together (they loop as rewrite rules)
      let c := mkIdent `link_case
      let sy := mkIdent `link_case_sym
      unless (← getUnsolvedGoals).isEmpty do
        evalTactic (← `(tactic| first | subst $c:ident | clear $sy:ident))
    out := out ++ (← getGoals)
  setGoals (out ++ others)

/-- **Take the induction hypothesis of a partial model where the model returned**: for a hypothesis
`h : ∀ r, f = some r → P r` and a hypothesis `e : f = some a`, put `h a e : P a` in place of `h`. -/
elab "link_induction_hyp" : tactic => Lean.Elab.Tactic.withMainContext do
  let lctx ← Lean.getLCtx
  let mut done := false
  for h in lctx do
    if h.isImplementationDetail then continue
    -- `fun_induction` leaves the hypothesis under an annotation (`mdata`), or as the motive applied, where no
    -- `simp` has touched it (first met at `+sure-at`: a model into `Option Bool`)
    let ht := (← Lean.instantiateMVars h.type).consumeMData.headBeta.consumeMData
    unless ht.isForall && ht.bindingBody!.isForall do continue
    for e in lctx do
      if e.isImplementationDetail then continue
      let et ← Lean.instantiateMVars e.type
      unless et.isAppOfArity ``Eq 3 && et.appArg!.isAppOfArity ``Option.some 2 do continue
      let a := et.appArg!.appArg!
      let prem := ht.bindingBody!.instantiate1 a |>.bindingDomain!
      unless (← Lean.Meta.isDefEq (← Lean.Meta.inferType a) ht.bindingDomain!) do continue
      if ← Lean.Meta.withReducible (Lean.Meta.isDefEq prem et) then
        let pf := Lean.mkApp2 h.toExpr a e.toExpr
        let g ← Lean.Elab.Tactic.getMainGoal
        let g ← g.assert h.userName (← Lean.Meta.inferType pf) pf
        let (_, g) ← g.intro1P
        let g ← g.clear h.fvarId
        Lean.Elab.Tactic.replaceMainGoal [g]
        done := true
        break
    if done then break
  unless done do Lean.throwError "link_induction_hyp: no induction hypothesis to take"

open Lean Elab Tactic Meta in
/-- **The model's hypothesis is a `match` on its own recursive calls** (`orB (f a) (f b) = some r`, opened: `match f
a, f b with | some true, _ => some true | ..`): the run stands at the Nock's call and no hypothesis says what the
model's call returned.  The first hypothesis that is an equation AS WRITTEN whose left side is a `match` on a term
that is neither a variable nor a constructor application is split by the cases of that `match`; each case then
holds the equations `f a = some v` that an induction hypothesis asks for (`link_induction_hyp`). -/
elab "link_hyp_split" : tactic => withMainContext do
  let env ← getEnv
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := (t.getArg! 1).consumeMData
    let .const n _ := lhs.getAppFn | continue
    let some info := Lean.Meta.getMatcherInfoCore? env n | continue
    let args := lhs.getAppArgs
    unless args.size ≥ info.numParams + 1 + info.numDiscrs do continue
    let discrs := args.extract (info.numParams + 1) (info.numParams + 1 + info.numDiscrs)
    let isCtor (e : Expr) : Bool := match e.getAppFn with
      | .const c _ => (match env.find? c with | some (.ctorInfo _) => true | _ => false)
      | _ => false
    unless discrs.any (fun x => !x.isFVar && !isCtor x) do continue
    let some gs ← Lean.Meta.splitLocalDecl? goal d.fvarId | continue
    setGoals (gs ++ others)
    return
  throwError "link_hyp_split: no hypothesis is a match on a computed value"

open Lean Elab Tactic Meta in
/-- **A recursive call of the arm itself** (a trap that calls `$`): rewrite the goal with an induction hypothesis,
that is a local hypothesis that is a `∀` ending in `minkR .. = ..`.  Its premises are closed by `tac`, in their
order: the model's hypothesis (`model args g = some r`, by `assumption`) stands before the equations of the
nouns, so it fixes the values those speak of.  The hypotheses of `fun_induction` have no names: they are found by
their shape. -/
elab "link_rec " "(" tac:tacticSeq ")" : tactic => withMainContext do
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ht := (← instantiateMVars h.type).consumeMData.headBeta.consumeMData
    unless ht.isForall do continue
    let concl := ht.getForallBody
    unless concl.isAppOfArity ``Eq 3 && (concl.getArg! 1).isAppOf ``Formalization.SkaModel.minkR do continue
    let s ← saveState
    try
      let r ← goal.rewrite (← goal.getType) h.toExpr
      let goal' ← goal.replaceTargetEq r.eNew r.eqProof
      for m in r.mvarIds do
        if ← m.isAssigned then continue
        unless ← isProp (← m.getType) do continue
        setGoals [m]
        evalTactic tac
        unless (← getUnsolvedGoals).isEmpty do throwError "link_rec: a premise of the induction hypothesis is left"
      for m in r.mvarIds do
        unless ← m.isAssigned do throwError "link_rec: a value of the induction hypothesis is not fixed"
      setGoals (goal' :: others)
      return
    catch _ => s.restore
  throwError "link_rec: no induction hypothesis rewrites the goal"

open Lean Elab Tactic Meta in
/-- **A link with side conditions, used where the run stands** (a line `rw` of `proofs/generated/tools/linkgen/registry-lib.txt`):
rewrite the goal with the theorem `t` (its arguments fixed by the rewrite), then close each side condition by
`tac`.  A `(by omega)` written in the term would run before the rewrite has fixed the numbers. -/
elab "link_rw " "(" t:term ")" " (" tac:tacticSeq ")" : tactic => withMainContext do
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  let e ← elabTerm t none true
  let r ← goal.rewrite (← goal.getType) e
  let goal' ← goal.replaceTargetEq r.eNew r.eqProof
  for m in r.mvarIds do
    if ← m.isAssigned then continue
    unless ← isProp (← m.getType) do continue
    setGoals [m]
    evalTactic tac
    unless (← getUnsolvedGoals).isEmpty do throwError "link_rw: a side condition of the link is left"
  for m in r.mvarIds do
    unless ← m.isAssigned do throwError "link_rw: a value of the link is not fixed"
  setGoals (goal' :: others)

open Lean Elab Tactic Meta in
/-- The run of the continuation form has ended: the goal is `Q (some _)`, `Q` a variable.  (A `refine` of the
continuation against a goal `Q (minkR ..)` would ask the unifier to run the Nock.) -/
elab "link_at_end" : tactic => withMainContext do
  let gt := (← instantiateMVars (← (← getMainGoal).getType)).consumeMData
  unless gt.isApp && gt.appFn!.isFVar && gt.appArg!.isAppOf ``Option.some do
    throwError "link_at_end: the run has not ended"

/-- **From the continuation form to one witness for every scry gate and trace.**  `h` is used at the empty scry
gate `A 0`: a `%0` there is a product of `nock`, which `minkR` returns under every `gul`. -/
theorem link_kont_ex {α β : Type} (lib : Lib) {s f : Noun} (Good : α → β → Prop) (out : α → Noun)
    (h : ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
      (∀ a b, Good a b → Q (some (Tone.zero (out a)))) → Q (minkR lib gul tr s f)) :
    ∃ a b, Good a b ∧ ∀ (gul : Noun) (tr : Trace), minkR lib gul tr s f = some (Tone.zero (out a)) := by
  obtain ⟨a, b, hg, e⟩ := h (A 0) [] (fun t => ∃ a b, Good a b ∧ t = some (Tone.zero (out a)))
    (fun a b hg => ⟨a, b, hg, rfl⟩)
  exact ⟨a, b, hg, fun gul tr => minkR_of_nock lib gul tr (nock_of_minkR e)⟩

/-! ### A callee given in the `∃` text (the converse of `link_kont_ex`) -/

/-- From one witness for every scry gate and trace to the continuation form, two facts about the witness. -/
theorem link_kont_of_ex2 {α β : Type} {lib : Lib} {s f : Noun} {G1 G2 : α → β → Prop} {out : α → Noun}
    (h : ∃ a b, G1 a b ∧ G2 a b ∧ ∀ (gul : Noun) (tr : Trace), minkR lib gul tr s f = some (Tone.zero (out a))) :
    ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
      (∀ a b, G1 a b → G2 a b → Q (some (Tone.zero (out a)))) → Q (minkR lib gul tr s f) := by
  obtain ⟨a, b, h1, h2, e⟩ := h
  intro gul tr Q hk
  rw [e gul tr]
  exact hk a b h1 h2

/-- The same with three facts (the third: the conjunct of an entry, `Grow`). -/
theorem link_kont_of_ex3 {α β : Type} {lib : Lib} {s f : Noun} {G1 G2 G3 : α → β → Prop} {out : α → Noun}
    (h : ∃ a b, G1 a b ∧ G2 a b ∧ G3 a b ∧
      ∀ (gul : Noun) (tr : Trace), minkR lib gul tr s f = some (Tone.zero (out a))) :
    ∀ (gul : Noun) (tr : Trace) (Q : Option Tone → Prop),
      (∀ a b, G1 a b → G2 a b → G3 a b → Q (some (Tone.zero (out a)))) → Q (minkR lib gul tr s f) := by
  obtain ⟨a, b, h1, h2, h3, e⟩ := h
  intro gul tr Q hk
  rw [e gul tr]
  exact hk a b h1 h2 h3

open Lean Elab Tactic Meta in
/-- **A callee in the final-cache form** (an arm of the door through which `cache.gen` can grow): the goal is
`Q (.. minkR lib gul tr SUBJ fol ..)`, the run standing at the callee's call, and `t` is the callee's theorem (or a
hypothesis) in EITHER text: the continuation form, ending in `∀ gul tr Q, (∀ c' asks, R c asks c' → P c' → Q (some
(Tone.zero OUT))) → Q (minkR lib gul tr SUBJ fol)`, or the `∃` text (`ArmGrow` unfolds to it), which is
first turned into the continuation form by `link_kont_of_ex3` / `link_kont_of_ex2`.  The call is abstracted out of the
goal (that is the callee's `Q`), the theorem's other premises are closed by `tac` in their order, and the goal that
is left is the theorem's continuation: `∀ c' asks, R c asks c' → P c' → (the goal with the callee's product at the
cache c' in place of the call)`. -/
def linkKontCore (e : Expr) (tac : Syntax) : TacticM Unit := withMainContext do
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  let gt ← instantiateMVars (← goal.getType)
  let s ← stuckAt gt
  unless s.isAppOf ``Formalization.SkaModel.minkR do throwError "link_continuation: the run does not stand at a call"
  let et ← instantiateMVars (← inferType e)
  let (ms0, _, concl0) ← forallMetaTelescopeReducing et
  let mut ms := ms0
  let mut concl := concl0
  let mut pf := mkAppN e ms0
  unless concl.isApp && concl.appFn!.isMVar do
    -- the `∃` text: through the adaptor, whose own binders (`gul`, `tr`, `Q`, the continuation) come after
    let stx ← Term.exprToSyntax pf
    let e2 ← (do
        let r ← elabTerm (← `(link_kont_of_ex3 $stx)) none true
        pure r) <|> (elabTerm (← `(link_kont_of_ex2 $stx)) none true)
    let (ms2, _, concl2) ← forallMetaTelescopeReducing (← instantiateMVars (← inferType e2))
    ms := ms ++ ms2
    concl := concl2
    pf := mkAppN e2 ms2
  unless concl.isApp && concl.appFn!.isMVar && ms.size > 0 do
    throwError "link_continuation: the theorem is neither in the continuation form nor in the `∃` text"
  -- the formula first, by its text: two different formulas are two closed nouns, and the unifier would open both
  let fo ← instantiateMVars concl.appArg!.appArg!
  unless fo.hasExprMVar || fo == s.appArg! do throwError "link_continuation: the theorem's formula is not the formula of the call"
  unless ← isDefEq concl.appArg! s do throwError "link_continuation: the theorem's call is not the call of the run"
  let abst ← kabstract gt s
  unless abst.hasLooseBVars do throwError "link_continuation: the call is not found in the goal"
  let motive := Expr.lam `t (← inferType s) abst .default
  unless ← isDefEq concl.appFn! motive do throwError "link_continuation: the goal is no motive for the theorem"
  goal.assign pf
  let k := ms.back!.mvarId!
  for m in ms.pop do
    let m := m.mvarId!
    if ← m.isAssigned then continue
    unless ← isProp (← m.getType) do continue
    setGoals [m]
    evalTactic tac
    unless (← getUnsolvedGoals).isEmpty do throwError "link_continuation: a premise of the callee is left"
  for m in ms.pop do
    unless ← m.mvarId!.isAssigned do throwError "link_continuation: a value of the callee is not fixed"
  let kt ← instantiateMVars (← k.getType)
  let k ← k.replaceTargetDefEq (← Core.betaReduce kt)
  setGoals (k :: others)

open Lean Elab Tactic Meta in
/-- `link_continuation (t) (tac)`: the step `linkKontCore` at the term `t` (a theorem, a hypothesis of the entry). -/
elab "link_continuation " "(" t:term ")" " (" tac:tacticSeq ")" : tactic => withMainContext do
  linkKontCore (← elabTerm t none true) tac

/-- A part of the subject that the bell knows to be there (a definite read of its knowledge) is there. -/
theorem slot_some_of_fits {st : Store} (hS : st.OK) {ax : Nat} {p : List Bool} {k : Knowledge} {x : Noun}
    (hp : axisPath ax = some p) (e : (Knowledge.slotD st p k).isSome = true) (hx : fits st k x) :
    ∃ y, slot? ax x = some y ∧ fits st ((Knowledge.slotD st p k).get e) y := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp e
  obtain ⟨y, hy, hd⟩ := slotD_slot hS hp hr hx
  exact ⟨y, hy, by simpa [hr] using hd⟩

open Lean Elab Tactic Meta in
/-- **A read of the context that no hypothesis names**: the run stands at `slot? n v`, where `v` is a variable and
a part of the noun `X` of a hypothesis `fits st k X` (the context of the gate, the core of the door).  The bell's
knowledge says that the part is there (`slot_some_of_fits`, the test by evaluation), and it gets a name: the run
goes on with `slot? n v = some y`, and what the bell knows of the part stays as a hypothesis on `y` (for the
callee that is handed the part as its context: `prove_fits` by `le_sound`).  (An inlined arm of an outer core is built on that core: `+cons-need`.) -/
elab "link_context" : tactic => do
  -- a context that an earlier step opened by the bell's knowledge (a hypothesis `ctx = C h t ∧ fits .. h ∧ fits ..
  -- t` AS WRITTEN; no unification: `fits` is not to be unfolded): the equation is substituted
  let lctx ← withMainContext getLCtx
  for d in lctx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``And 2 && (t.getArg! 0).isAppOfArity ``Eq 3 && ((t.getArg! 0).getArg! 1).isFVar then
      let sub ← (← getMainGoal).cases d.fvarId
      replaceMainGoal (sub.map (·.mvarId)).toList
      evalTactic (← `(tactic| try subst_vars))
      break
  withMainContext do
  let g ← stuckAt (← instantiateMVars (← getMainTarget))
  unless g.isAppOfArity ``Nock.slot? 2 do throwError "link_context: the run does not stand at a read"
  let some n := (g.getArg! 0).nat? | throwError "link_context: the axis is not a numeral"
  let v := g.getArg! 1
  unless v.isFVar && n ≥ 1 do throwError "link_context: the read is not of a variable"
  let rec find (fuel : Nat) (x : Expr) (ax : Nat) : MetaM (Option Nat) := do
    if x == v then return some ax
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let x' ← whnfR x
      if x'.isAppOfArity ``Nock.Noun.cell 2 then
        if let some a ← find fuel (x'.getArg! 0) (2 * ax) then return some a
        return ← find fuel (x'.getArg! 1) (2 * ax + 1)
      return none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Formalization.Link.fits 3 do continue
    let some a ← find 12 (t.getArg! 2) 1 | continue
    let k := Nat.log2 n
    let m := a * 2 ^ k + (n - 2 ^ k)
    let h := mkIdent d.userName
    evalTactic (← `(tactic|
      (obtain ⟨y, hy, hyd⟩ := slot_some_of_fits (mkStore_ok _) (ax := $(quote m)) (by rfl) (by rfl) $h:ident
       try simp only [nock_exec] at hy)))
    return
  throwError "link_context: no hypothesis about the context holds the variable"

/-! ## A part of a part of the context -/

theorem slotAtPath_append : ∀ (p q : List Bool) (x : Noun),
    slotAtPath x (p ++ q) = (slotAtPath x p).bind fun y => slotAtPath y q
  | [], q, x => by cases x <;> simp [slotAtPath]
  | _ :: _, q, .atom _ => by simp [slotAtPath]
  | false :: p, q, .cell h _ => by simpa [slotAtPath] using slotAtPath_append p q h
  | true :: p, q, .cell _ t => by simpa [slotAtPath] using slotAtPath_append p q t

/-- A read of a part `y` of `x` is a read of `x` at the joined axis (the paths by evaluation). -/
theorem slot_part {x y : Noun} {a b m : Nat} {p q : List Bool} (hy : slot? a x = some y)
    (hp : axisPath a = some p) (hq : axisPath b = some q) (hm : axisPath m = some (p ++ q)) :
    slot? b y = slot? m x := by
  simp only [slot?, hp, hq, hm] at hy ⊢
  rw [slotAtPath_append, hy]; rfl

open Lean Elab Tactic Meta in
/-- One step of `link_part`: the goal is `slot? b y = _` and a hypothesis `slot? a x = some y` names `y` as a part of
`x` (left by `link_context`): the goal becomes the read of `x` at the joined axis. -/
elab "link_part_step" : tactic => withMainContext do
  let g ← instantiateMVars (← getMainTarget)
  unless g.isAppOfArity ``Eq 3 && (g.getArg! 1).isAppOfArity ``Nock.slot? 2 do throwError "link_part: the goal is no read"
  let rd := g.getArg! 1
  let some b := (rd.getArg! 0).nat? | throwError "link_part: the axis is not a numeral"
  let y := rd.getArg! 1
  unless b ≥ 1 do throwError "link_part: axis 0"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``Nock.slot? 2 && (t.getArg! 2).isAppOfArity ``Option.some 2 do continue
    unless (t.getArg! 2).appArg! == y do continue
    let some a := ((t.getArg! 1).getArg! 0).nat? | continue
    unless a ≥ 1 do continue
    let k := Nat.log2 b
    let m := a * 2 ^ k + (b - 2 ^ k)
    let h ← Term.exprToSyntax d.toExpr
    evalTactic (← `(tactic| rw [slot_part $h (m := $(quote m)) (by rfl) (by rfl) (by rfl)]))
    return
  throwError "link_part: no hypothesis names the noun as a part"

/-- **A hypothesis about the context, asked on a part of it** (a callee is handed a part `y` of the caller's
context and asks `slot? 131071 y = some Pill.layer1`; the caller has `slot? 2097151 ctx = some Pill.layer1` and
`link_context` left `slot? 31 ctx = some y`): the read is moved up until a hypothesis says it. -/
syntax "link_part" : tactic
macro_rules
  | `(tactic| link_part) => `(tactic| (link_part_step; first | assumption | link_part | (simp [nock_exec, *]; done)))

/-- **The time of one generated theorem** (wall, elaboration and kernel; the file sets `Elab.async false`): the
line `LINKTIME name ms` of the build log, which `proofs/generated/tools/linkgen/build.sh` prints. -/
elab "link_timed " n:str " in " c:command : command => do
  let t0 ← IO.monoMsNow
  Lean.Elab.Command.elabCommand c
  let t1 ← IO.monoMsNow
  Lean.logInfo m!"LINKTIME {n.getString} {t1 - t0} ms"

/-! ## The shapes of the encoders (a function of the mold) -/

@[simp] theorem NeedOrd.wut_toNoun (n : NeedOrd) : wut n.toNoun = A 0 := by cases n <;> rfl

@[simp] theorem NeedOrd.atom_ne_toNoun (n : NeedOrd) (k : Nat) : (A k = n.toNoun) = False := by
  cases n <;> simp [NeedOrd.toNoun, A, C]

@[simp] theorem NeedOrd.toNoun_ne_atom (n : NeedOrd) (k : Nat) : (n.toNoun = A k) = False := by
  cases n <;> simp [NeedOrd.toNoun, A, C]

/-- The encoder of `need-ordered` is injective: `=(a b)` on the nouns is `a = b`. -/
@[simp] theorem NeedOrd.toNoun_inj_iff : ∀ {a b : NeedOrd}, a.toNoun = b.toNoun ↔ a = b := by
  intro a
  induction a with
  | pair p q ihp ihq =>
    intro b; cases b <;> simp [NeedOrd.toNoun, Tag.both, Tag.this, Tag.none, Tag.lax, ihp, ihq]
  | both p q ihp ihq =>
    intro b; cases b <;> simp [NeedOrd.toNoun, Tag.both, Tag.this, Tag.none, Tag.lax, ihp, ihq]
  | lax p q ihp ihq =>
    intro b; cases b <;> simp [NeedOrd.toNoun, Tag.both, Tag.this, Tag.none, Tag.lax, ihp, ihq]
  | this => intro b; cases b <;> simp [NeedOrd.toNoun, Tag.both, Tag.this, Tag.none, Tag.lax]
  | none => intro b; cases b <;> simp [NeedOrd.toNoun, Tag.both, Tag.this, Tag.none, Tag.lax]

end Link
end Formalization
