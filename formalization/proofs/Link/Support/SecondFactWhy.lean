import proofs.Link.Support.SecondFactBase

/-!
# Why an alternative of the loop does not fire

The loop of a generated second fact is `link_rounds N (any_goals (first | A0 | A1 | ..))`.  An alternative that fails
is silent there: `first` takes the next one, and when all fail the goal just stays.  So an alternative whose text
does not even elaborate (a name out of scope), or whose side condition is left, looks the same as one that has
nothing to do.  And an error that `first` does NOT catch (the heartbeats, the recursion depth) ends the whole
theorem with a message that does not say which alternative it was.

`link_why R N (first | A0 | A1 | ..) then (STEPS)` is that loop, and the steps of the script after it, with a
report.  It is written into the DEBUG COPY of a table by `proofs/generated/tools/linkgen/trace-file.py` (run through
`proofs/generated/tools/linkgen/where-stops.sh`) and stands in no generated `SecondFact.lean`: no committed table imports this file.

1. THE LOOP, as the script runs it: at most `R` rounds; in a round every goal takes the first alternative that
   does not fail; the loop ends at the first round in which no goal moves.  An alternative that dies of a resource
   limit ends the loop where the script proper would end with that error; the state before it is kept.  An
   alternative that fires and LOGS an error (a `by` inside one of its terms that leaves its goal: the nested `by`
   logs `unsolved goals` and the alternative goes on) is named: the theorem fails with every goal closed.
   Then THE STEPS AFTER THE LOOP (the tail of the script: `link_tail`, `grind`), on each goal that the loop left:
   a goal that they close is no stop (the impossible branches of a split end there), and is not reported.
2. THE REPORT, for the first `N` goals that are LEFT after both: every alternative is run once more on the goal,
   with a budget of heartbeats of its own, and its error is printed: an elaboration error, a side condition that
   is left, a resource limit.  Under it, as a tree:
   * every `first` INSIDE the alternative (the discharger of an `link_rw`, of an `link_rec`) that fails says the goal
     it was asked and the error of each of its alternatives;
   * a tactic of the project that is one macro (`fits_door`, `prove_fits_gen`, `prove_fits`: a `first` behind a name) is
     opened, so its `first` reports too;
   * a side condition `by ..` inside a term (`rw [X.call lib (by prove_fits_door) (by assumption) ..]`) that fails says
     the goal it was asked;
   * an `link_rec` that finds no induction hypothesis says for each one where it stopped: the rewrite (with the
     FIRST DIFFERENCE between the hypothesis and the run of the goal), a premise, a value that nothing fixes, a
     binder that occurs nowhere.
   A goal whose hypotheses contradict each other is marked (an impossible branch that nothing closes).  The
   state is put back after, the heartbeats too.
3. The goals that are left are shown (`trace_state`), and then the tactic FAILS: it closes no goal, so a theorem
   whose script stops is an error of the debug copy, with the number of goals left in its message.  When nothing
   is left the tactic ends without an error.  Lean goes on with the next declaration after the error.  (After
   a death of the loop by the heartbeats they are spent, and the theorem ends with that error of the script
   proper in place of this one.)

The lines go to the standard error of the Lean process, each with `LINKWHY` in front (`lake build` shows them in the
log of the file under `stderr:`); they are not taken back when a `first` or a `catch` restores the state.
-/

namespace Formalization
namespace Link

open Lean Elab Tactic Meta

/-- A text on one line, the blanks joined, cut at `n` characters. -/
def whyFlat (n : Nat) (s : String) : String := Id.run do
  let mut out := ""
  let mut sp := false
  let mut k := 0
  for c in s.toList do
    if k ≥ n then return out ++ " .."
    if c.isWhitespace then sp := true
    else
      if sp && k > 0 then
        out := out.push ' '; k := k + 1
      sp := false
      out := out.push c; k := k + 1
  return out

def whySay (s : String) : IO Unit := IO.eprintln ("LINKWHY " ++ s)

/-- The lines that the `first`s inside an alternative leave while `link_why` explains it (a state that no `catch` of
a tactic restores); `link_why` prints them under the alternative's own line. -/
initialize whyBuf : IO.Ref (Array String) ← IO.mkRef #[]

def whyNote (s : String) : IO Unit := whyBuf.modify (·.push s)

/-- A message without what is the same in every line of it: the namespaces of the project; the target that a
failed rewrite prints after its pattern; the notes and the goal that a tactic prints after a blank line; of a goal
inside the message (`unsolved goals`) the hypotheses (its target stays).  The goal an alternative was asked is
printed once, by `link_why` and by the reporting `first`. -/
def whyShort (s : String) : String :=
  let s := (s.splitOn "in the target expression").headD s
  let s := (s.splitOn "\n\n").headD s
  let s := match s.splitOn "⊢" with
    | [_] | [] => s
    | parts => (s.splitOn "\n").headD "" ++ " ⊢" ++ parts.getLast!
  ["Formalization.SkaModel.Comp.", "Formalization.SkaModel.", "Formalization.Nock.", "Formalization.Compiler.",
   "Formalization.Link.Gen.", "Formalization.Link.", "Formalization."].foldl (fun s p => s.replace p "") s

/-- The text of an alternative as the file has it. -/
def whyAlt (n : Nat) (alt : Syntax) : String :=
  whyFlat n (alt.reprint.getD (toString alt))

/-- What a goal asks: where its run stands (`run`), or its target. -/
def whyGoal (n : Nat) (run : Bool) (g : MVarId) : MetaM String := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let e ← if run then (stuckAt t <|> pure t) else pure t
  let f ← withOptions (fun o => ((o.setBool `pp.deepTerms false).set `pp.deepTerms.threshold (7 : Nat)).setBool `pp.proofs false)
    (ppExpr e)
  return whyFlat n (f.pretty 100000)

/-- The errors of the message log. -/
def whyErrors : CoreM (List Message) := do
  return (← Core.getMessageLog).toList.filter (·.severity == .error)

/-- The message of an exception on one line.  An internal exception (a tactic that LOGGED its error and then gave
up, as a nested `by` with unsolved goals does) is the last error logged since `ne0` errors. -/
def whyErr (n : Nat) (ne0 : Nat) (ex : Exception) : MetaM String := do
  match ex with
  | .internal id _ =>
    let name ← id.getName
    match ((← whyErrors).drop ne0).getLast? with
    | some m => return whyFlat n (whyShort (← (m.data.toString : IO String))) ++ s!" (logged; then the tactic gave up: {name})"
    | none => return s!"internal exception {name}"
  | .error _ md =>
    let s ← ((← addMessageContext md).toString : IO String)
    return whyFlat n (whyShort s)

/-- The outcome of one alternative on one goal. -/
inductive WhyOut where
  /-- it did not fail; the error it logged all the same, if any; the number of goals after it -/
  | fired (logged : Option String) (goals : Nat)
  /-- it failed: the message; `limit`: a resource limit, which `first` does not catch -/
  | failed (msg : String) (limit : Bool)

/-- Run `tac` on the goals as an alternative of a `first` runs (no error recovery); the outcome and the heartbeats
it took.  The state is restored unless it fired and `keep` is set.  Width `n = 0`: the message of an ordinary failure
is not wanted and not made (the loop: 75 failed `rw` a step, each would print the goal). -/
def whyTry (tac : Syntax) (keep : Bool) (n0 : Nat) : TacticM (WhyOut × Nat) := do
  let n := if n0 == 0 then 300 else n0
  let s ← saveState
  let hb0 ← IO.getNumHeartbeats
  let ne0 := (← whyErrors).length
  let res ← tryCatchRuntimeEx (do withoutRecover (evalTactic tac); pure none) (fun ex => pure (some ex))
  let hb := (← IO.getNumHeartbeats) - hb0
  match res with
  | none =>
    let errs ← whyErrors
    let logged ← if errs.length > ne0 then
        match errs.getLast? with
        | some m => pure (some (whyFlat n (← (m.data.toString : IO String))))
        | none => pure none
      else pure none
    let goals := (← getUnsolvedGoals).length
    unless keep do s.restore
    return (.fired logged goals, hb)
  | some ex =>
    let limit := ex.isRuntime
    -- the message of a resource limit is made after the state is back (its own making needs heartbeats)
    -- the making of the message of an ordinary failure is NOT charged to the theorem: a
    -- failed `rw` prints the goal, and a case of the trap of `+run` has 75 such alternatives a step; the debug run
    -- of `..$@both-call-pure` spent the theorem's heartbeats by round 6 where the real build ran every round in 66 s
    let m ← if limit || n0 == 0 then pure "" else (do let m ← whyErr n ne0 ex; IO.setNumHeartbeats (hb0 + hb); pure m)
    s.restore
    let m ← if limit then (do IO.setNumHeartbeats hb0; let m ← whyErr n ne0 ex; IO.setNumHeartbeats (hb0 + hb); pure m) else pure m
    return (.failed m limit, hb)

/-- `first`, reporting: the same alternatives in the same order under the same rules (every alternative but the
last without error recovery, the state restored after a failure, a resource limit not caught); when ALL fail, a
line with the goal and one line per alternative with its error.  `link_why` writes it in place of every `first`
inside an alternative that it explains. -/
syntax (name := linkWhyFirst) "link_why_first " withPosition((ppDedent(ppLine) colGe "| " tacticSeq)+) : tactic

@[tactic linkWhyFirst] def evalLinkWhyFirst : Tactic := fun stx => do
  let tacs := stx[1].getArgs
  if tacs.isEmpty then throwUnsupportedSyntax
  let goal ← match ← getGoals with
    | g :: _ => whyGoal 300 false g
    | [] => pure "(no goal)"
  -- the lines are a tree: under each alternative the lines that the tactics inside it left; a `first` that does
  -- not fail leaves none (what failed inside it was no stop)
  let pre ← whyBuf.get
  let mut errs : Array String := #[]
  let mut last : Option Exception := none
  for i in [0:tacs.size] do
    let alt := tacs[i]![1]
    let s ← saveState
    let ne0 := (← whyErrors).length
    whyBuf.set #[]
    let r ← tryCatchRuntimeEx
      (do (if i + 1 == tacs.size then evalTactic alt else withoutRecover (evalTactic alt)); pure none)
      (fun ex => pure (some ex))
    let inner := (← whyBuf.get).map ("    " ++ ·)
    match r with
    | none =>
      whyBuf.set pre
      return
    | some ex =>
      if ex.isRuntime then
        s.restore
        whyBuf.set (pre ++ #[s!"a `first` was asked `{goal}`"] ++ errs
          ++ #[s!"  | {whyAlt 80 alt}: RESOURCE LIMIT, which `first` does not catch"] ++ inner)
        throw ex
      let m ← whyErr 400 ne0 ex
      let m := if m.startsWith "internal exception" && !inner.isEmpty then "fails (the lines under it)" else m
      s.restore
      errs := errs.push s!"  | {whyAlt 80 alt}: {m}" ++ inner
      last := some ex
  whyBuf.set (pre ++ #[s!"a `first` was asked `{goal}`: every alternative fails"] ++ errs)
  match last with
  | some ex => throw ex
  | none => throwError "link_why_first: no alternative"

/-- A side condition `by ..` inside a term of an alternative, reporting: when it fails or leaves a goal, a line
with the goal it was asked and the error.  `link_why` writes it around the tactics of every such `by`. -/
syntax (name := linkWhyBy) "link_why_by " tacticSeq : tactic

@[tactic linkWhyBy] def evalLinkWhyBy : Tactic := fun stx => do
  let seq := stx[1]
  let goal ← match ← getGoals with
    | g :: _ => whyGoal 300 false g
    | [] => pure "(no goal)"
  let pre ← whyBuf.get
  whyBuf.set #[]
  let ne0 := (← whyErrors).length
  let r ← tryCatchRuntimeEx (do evalTactic seq; pure none) (fun ex => pure (some ex))
  let inner ← whyBuf.get
  let head := s!"a side condition `by {whyAlt 80 seq}` was asked `{goal}`: "
  -- a `first` right under the `by` has said the goal and the errors
  let under (why : String) : Array String :=
    if (inner[0]?.map (·.startsWith s!"a `first` was asked `{goal}`")).getD false then inner
    else #[head ++ why] ++ inner.map ("  " ++ ·)
  match r with
  | none =>
    match ← getUnsolvedGoals with
    | [] => whyBuf.set pre
    | g :: _ => whyBuf.set (pre ++ under s!"it leaves `{← whyGoal 300 false g}`")
  | some ex =>
    let m ← if ex.isRuntime then pure "RESOURCE LIMIT, which `first` does not catch" else whyErr 400 ne0 ex
    whyBuf.set (pre ++ under m)
    throw ex

/-- A term on one line, deep subterms cut. -/
def whyPP (n : Nat) (e : Expr) : MetaM String := do
  let f ← withOptions (fun o => ((o.setBool `pp.deepTerms false).set `pp.deepTerms.threshold (7 : Nat)).setBool `pp.proofs false)
    (ppExpr e)
  return whyFlat n (f.pretty 100000)

/-- The first place where the pattern `p` (metavariables for the binders of a hypothesis) and the term `e` differ:
both are followed while they are applications of the same constant to as many arguments; where they are not, the
two count as the same when they are definitionally equal (asked with a small budget of its own). -/
partial def whyDiff (p e : Expr) : MetaM (Option (Expr × Expr)) := do
  let p := (← instantiateMVars p).consumeMData
  let e := (← instantiateMVars e).consumeMData
  if p.getAppFn.isMVar || p == e then return none
  if p.isApp && e.isApp && p.getAppNumArgs == e.getAppNumArgs then
    let same := match p.getAppFn, e.getAppFn with
      | .const a _, .const b _ => a == b
      | a, b => a == b
    if same then
      for (a, b) in p.getAppArgs.zip e.getAppArgs do
        if let some d ← whyDiff a b then return some d
      return none
  let now ← IO.getNumHeartbeats
  let eq ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with initHeartbeats := now, maxHeartbeats := 20000000 })
      (withoutModifyingState (isDefEq p e)))
    (fun _ => pure false)
  IO.setNumHeartbeats now
  return if eq then none else some (p, e)

/-- For a hypothesis `h : ∀ .., minkR .. = ..` whose rewrite fails: the first difference between its left side
and the run where the goal stands (or the first `minkR` of the goal). -/
def whyRecDiff (goal : MVarId) (h : LocalDecl) : MetaM String := goal.withContext do withoutModifyingState do
  let t ← instantiateMVars (← goal.getType)
  let e0 ← stuckAt t <|> pure t
  let e? := if e0.isAppOf ``Formalization.SkaModel.minkR then some e0
    else t.find? (·.isAppOf ``Formalization.SkaModel.minkR)
  let some e := e? | return ": the goal holds no `minkR`"
  let (_, _, body) ← forallMetaTelescopeReducing (← instantiateMVars h.type)
  let body := body.consumeMData
  unless body.isAppOfArity ``Eq 3 do return ""
  match ← whyDiff (body.getArg! 1) e with
  | none => return ""
  | some (a, b) =>
    return s!": FIRST DIFFERENCE from the run of the goal: the hypothesis has `{← whyPP 160 a}` where the goal has `{← whyPP 160 b}`"

/-- The binders of a hypothesis that are no premises and occur neither in a later binder nor in the conclusion:
no rewrite and no premise fixes such a value. -/
def whyUnused (t : Expr) : MetaM (Array String) := do
  forallTelescope (← instantiateMVars t) fun xs concl => do
    let mut out := #[]
    for i in [0:xs.size] do
      let x := xs[i]!
      let xt ← instantiateMVars (← inferType x)
      if ← isProp xt then continue
      let mut used := concl.containsFVar x.fvarId!
      for j in [i + 1:xs.size] do
        if (← instantiateMVars (← inferType xs[j]!)).containsFVar x.fvarId! then used := true
      unless used do out := out.push s!"{← ppExpr x} : {← whyPP 80 xt}"
    return out

/-- `link_rec` with one induction hypothesis; `none`: it rewrote the goal (the goals are set), else why not. -/
def whyRecOne (goal : MVarId) (others : List MVarId) (h : LocalDecl) (tac : Syntax) : TacticM (Option String) := do
  let ne0 := (← whyErrors).length
  let tgt ← goal.getType
  let r? ← try pure (Sum.inr (← goal.rewrite tgt h.toExpr)) catch ex => pure (Sum.inl ex)
  match r? with
  | .inl ex =>
    let m ← whyErr 400 ne0 ex
    return some s!"the rewrite fails{← whyRecDiff goal h}; the error: {m}"
  | .inr r =>
    let goal' ← goal.replaceTargetEq r.eNew r.eqProof
    let mut k := 0
    for m in r.mvarIds do
      if ← m.isAssigned then continue
      unless ← isProp (← m.getType) do continue
      k := k + 1
      let pt ← whyGoal 300 false m
      setGoals [m]
      let ne1 := (← whyErrors).length
      let ex? ← try (do evalTactic tac; pure none) catch ex => pure (some ex)
      if let some ex := ex? then
        return some s!"the rewrite is found; its premise {k} `{pt}` is not closed: {← whyErr 400 ne1 ex}"
      match ← getGoals with
      | g :: _ => return some s!"the rewrite is found; its premise {k} `{pt}` is not closed: the discharger leaves `{← whyGoal 300 false g}`"
      | [] => pure ()
    for m in r.mvarIds do
      unless ← m.isAssigned do
        return some s!"the rewrite is found and its {k} premise(s) close, but the value `{(← m.getDecl).userName} : {← whyGoal 200 false m}` of the hypothesis is fixed by none of them"
    setGoals (goal' :: others)
    return none

/-- `link_rec`, reporting: the same hypotheses in the same order under the same rules; when none rewrites the goal,
for each of them a line that says where it stopped: the rewrite itself (with the first difference between its
left side and the run of the goal), a premise that the discharger leaves (with the lines of the `first`s inside
the discharger), a value that nothing fixes; and the binders that occur nowhere (`fun_induction` gives such a
hypothesis when the model binds a pair and uses one half).  `link_why` writes it in place of every `link_rec` inside
an alternative that it explains. -/
syntax (name := linkWhyRec) "link_why_rec " "(" tacticSeq ")" : tactic

@[tactic linkWhyRec] def evalLinkWhyRec : Tactic := fun stx => withMainContext do
  let tac := stx[2]
  let goal ← getMainGoal
  let others := (← getGoals).drop 1
  let mut ihs : Array LocalDecl := #[]
  for h in ← getLCtx do
    if h.isImplementationDetail then continue
    let ht := (← instantiateMVars h.type).consumeMData.headBeta.consumeMData
    unless ht.isForall do continue
    let concl := ht.getForallBody
    unless concl.isAppOfArity ``Eq 3 && (concl.getArg! 1).isAppOf ``Formalization.SkaModel.minkR do continue
    ihs := ihs.push h
  let pre ← whyBuf.get
  let mut notes : Array String := #[]
  for i in [0:ihs.size] do
    let h := ihs[i]!
    let head := s!"`link_rec`, induction hypothesis {i + 1} of {ihs.size}: "
    let s ← saveState
    whyBuf.set #[]
    let r ← tryCatchRuntimeEx (whyRecOne goal others h tac) (fun ex => do
      if ex.isRuntime then
        s.restore
        whyBuf.set (pre ++ notes ++ #[head ++ "RESOURCE LIMIT, which `first` does not catch"]
          ++ (← whyBuf.get).map ("  " ++ ·))
        throw ex
      else pure (some s!"an error outside the rewrite and the premises: {← whyErr 400 0 ex}"))
    match r with
    | none =>
      whyBuf.set pre
      return
    | some why =>
      let inner ← whyBuf.get
      s.restore
      notes := notes.push (head ++ why) ++ inner.map ("  " ++ ·)
      for u in ← whyUnused h.type do
        notes := notes.push s!"  its binder `{u}` is no premise and occurs in no premise and not in the conclusion: nothing fixes it, so this hypothesis is never used as it stands (cure: an alternative that drops the binder, as `simp only [forall_needOrd_const] at *` of k13 at `sound-far`)"
  whyBuf.set (pre ++ notes)
  if ihs.isEmpty then
    whyNote "`link_rec`: no local hypothesis is a `∀ .., minkR .. = ..` (this branch has no induction hypothesis)"
  throwError "link_rec: no induction hypothesis rewrites the goal"

/-- How many macros `whyInstr` may still expand (a macro that names itself twice doubles at every level). -/
initialize whyFuel : IO.Ref Nat ← IO.mkRef 0

/-- A piece of syntax made reporting: every `first` and every `link_rec` the reporting one (the node's kind; its
text stays); the tactics of every `by` inside a term under `link_why_by`; and a tactic of the project that is ONE
macro and nothing else (`fits_door`, `prove_fits_gen`, `prove_fits`: a `first` behind a name) replaced by its expansion, to
`depth` levels, so that the `first` inside it reports too.  `evalTactic` would expand that macro in the same way
when it comes to it; a tactic with several macros or with an elaborator stays as it is. -/
partial def whyInstr (depth : Nat) (stx : Syntax) : TacticM Syntax := do
  match stx with
  | .node info kind args =>
    let env ← getEnv
    let isTac := match (Lean.Parser.parserExtension.getState env).categories.find? `tactic with
      | some c => c.kinds.contains kind
      | none => false
    -- `try t` is the macro `first | t | skip`: expanded, it takes back the lines of what failed inside it
    if depth > 0 && isTac && ((`Formalization).isPrefixOf kind || kind == ``Lean.Parser.Tactic.tacticTry_)
        && (← whyFuel.get) > 0
        && (macroAttribute.getEntries env kind).length == 1
        && (tacticElabAttribute.getEntries env kind).isEmpty then
      let stx'? ← try liftMacroM (Macro.expandMacro? stx) catch _ => pure none
      if let some stx' := stx'? then
        whyFuel.modify (· - 1)
        return ← whyInstr (depth - 1) stx'
    if kind == ``Lean.Parser.Term.byTactic && args.size == 2 then
      let seq : TSyntax ``Lean.Parser.Tactic.tacticSeq := ⟨← whyInstr depth args[1]!⟩
      let seq' ← `(Lean.Parser.Tactic.tacticSeq| link_why_by $seq:tacticSeq)
      return .node info kind #[args[0]!, seq'.raw]
    let mut kind' := kind
    if kind == ``Lean.Parser.Tactic.first then kind' := ``linkWhyFirst
    else if args.size == 4 then
      if let .atom _ v := args[0]! then
        if v == "link_rec" then kind' := ``linkWhyRec
    return .node info kind' (← args.mapM (whyInstr depth))
  | s => return s

structure WhyStat where
  fired : Nat := 0
  failed : Nat := 0
  hbFired : Nat := 0
  hbFailed : Nat := 0
  deriving Inhabited

/-- `link_why R N (first | A0 | A1 | ..) then (STEPS)`: the loop `link_rounds R (any_goals (first | A0 | A1 | ..))`
and the steps of the script after it, with a report (see the head of the file); then the goals that are left are
shown, and the tactic fails when there is one. -/
syntax (name := linkWhy) "link_why " num ppSpace num ppSpace "(" tacticSeq ")" (" then " "(" tacticSeq ")")? : tactic

@[tactic linkWhy] def evalLinkWhy : Tactic := fun stx => do
  let rounds := stx[1].isNatLit?.getD 0
  let nshow := stx[2].isNatLit?.getD 3
  let some fst := stx[4].find? (·.isOfKind ``Lean.Parser.Tactic.first)
    | throwError "link_why: no `first` to explain"
  let alts := fst[1].getArgs.map (·[1])
  let kHb (n : Nat) : Nat := n / 1000
  let mut stats : Array WhyStat := alts.map fun _ => {}
  let mut death : Option String := none
  let mut deadGoal : Option MVarId := none
  let mut logged : Array String := #[]
  let mut done := 0
  let mut why := "the round limit"
  -- 1. THE LOOP
  for r in [0:rounds] do
    let goals ← getGoals
    let mut new : Array MVarId := #[]
    let mut moved := false
    for g in goals do
      if ← g.isAssigned then continue
      if death.isSome then
        new := new.push g; continue
      setGoals [g]
      let mut fired := false
      for k in [0:alts.size] do
        let (out, hb) ← whyTry alts[k]! true 0
        match out with
        | .fired lg _ =>
          stats := stats.modify k fun st => { st with fired := st.fired + 1, hbFired := st.hbFired + hb }
          if let some t := lg then
            logged := logged.push s!"round {r + 1}: ALT {k} FIRES AND LOGS AN ERROR (the theorem fails though every goal may close): {t}"
          fired := true; moved := true
          new := new ++ (← getUnsolvedGoals)
          break
        | .failed m limit =>
          stats := stats.modify k fun st => { st with failed := st.failed + 1, hbFailed := st.hbFailed + hb }
          if limit then
            death := some s!"round {r + 1}: ALT {k} dies of a RESOURCE LIMIT after {kHb hb}k heartbeats of its own, and `first` does not catch that: the script proper ends HERE with this error: {m}"
            deadGoal := some g
            break
      unless fired do new := new.push g
    setGoals new.toList
    done := r + 1
    if death.isSome then
      why := "a resource limit"; break
    unless moved do
      why := "no goal moved"; break
  -- 1b. THE STEPS AFTER THE LOOP (the tail of the script), on each goal the loop left: a goal they close is no
  -- stop.  Each goal alone and without error recovery: the steps are `all_goals (..)`, and with recovery a step
  -- that fails logs its error and gives the goal up, which is a failure of the theorem all the same.
  let base := (← readThe Core.Context).initHeartbeats
  let hbLoop := (← IO.getNumHeartbeats) - base
  let afterLoop ← getUnsolvedGoals
  let tail? : Option Syntax := if stx[6].getNumArgs == 0 then none else some stx[6][2]
  let mut leftA : Array MVarId := #[]
  let mut tailNote : Array (MVarId × String) := #[]
  let mut tailHb := 0
  match tail? with
  | none => leftA := afterLoop.toArray
  | some tail =>
    for g in afterLoop do
      if death.isSome then
        leftA := leftA.push g; continue
      setGoals [g]
      let s ← saveState
      let (out, hb) ← whyTry tail true 300
      tailHb := tailHb + hb
      match out with
      | .fired none 0 => pure ()
      | .fired lg n =>
        s.restore
        leftA := leftA.push g
        tailNote := tailNote.push (g, match lg with
          | some t => s!"they LOG AN ERROR on it: {t}"
          | none => s!"they leave {n} goal(s) of it")
      | .failed m limit =>
        leftA := leftA.push g
        if limit then
          death := some s!"THE STEPS AFTER THE LOOP die of a RESOURCE LIMIT after {kHb hb}k heartbeats of their own on one goal: the script proper ends HERE with this error: {m}"
          deadGoal := some g
        else tailNote := tailNote.push (g, s!"they fail on it: {m}")
  let left := leftA.toList
  -- 2. THE REPORT; every piece of it starts with the heartbeats at the theorem's start (a budget of its own)
  let hbEnd ← IO.getNumHeartbeats
  IO.setNumHeartbeats base
  setGoals left
  whySay s!"THE LOOP: {done} round(s) of at most {rounds}, ended by {why}; {afterLoop.length} goal(s) left after it; {kHb hbLoop}k heartbeats of the theorem's {kHb (← readThe Core.Context).maxHeartbeats}k used so far"
  for l in logged do whySay s!"  {l}"
  for k in [0:alts.size] do
    let st := stats[k]!
    whySay s!"  ALT {k}: fired {st.fired} ({kHb st.hbFired}k hb), failed {st.failed} ({kHb st.hbFailed}k hb): {whyAlt 110 alts[k]!}"
  if tail?.isSome then
    whySay s!"THE STEPS AFTER THE LOOP close {afterLoop.length - left.length} of the {afterLoop.length} ({kHb tailHb}k hb); {left.length} goal(s) LEFT"
  if let some d := death then whySay s!"  {d}"
  if left.isEmpty then
    whySay "NOTHING IS LEFT: the loop and the steps after it close every goal of this theorem (if its build fails, the error is not a goal left: see `error` in LOG)"
  -- the goal where the loop died first, then the goals in their order
  let order := match deadGoal with
    | some g => g :: left.filter (· != g)
    | none => left
  let shown := order.take nshow
  let mut gi := 0
  -- the reports so far, without their heartbeats: a goal that stands at the same place with the same errors as an
  -- earlier one (the usual case: every branch stops at one callee) is one line
  let mut seen : Array (Nat × String) := #[]
  for g in shown do
    gi := gi + 1
    IO.setNumHeartbeats base
    let head := s!"the run stands at `{← whyGoal 300 true g}`"
    let mut lines : Array String := #[]
    let mut key := head
    if let some (_, t) := tailNote.find? (·.1 == g) then
      lines := lines.push s!"  the steps after the loop: {t}"
      key := key ++ "\n" ++ t
    -- an impossible branch: its hypotheses contradict each other
    setGoals [g]
    let (imp, _) ← whyTry (← `(tactic| first | contradiction | omega)) false 100
    IO.setNumHeartbeats base
    if let .fired none 0 := imp then
      lines := lines.push "  NOTE: the hypotheses of this goal CONTRADICT each other (`first | contradiction | omega` closes it): an impossible branch, which no alternative and no step after the loop closes"
      key := key ++ "\nimpossible"
    for k in [0:alts.size] do
      IO.setNumHeartbeats base
      setGoals [g]
      whyBuf.set #[]
      whyFuel.set 300
      let alt ← try whyInstr 10 alts[k]! catch _ => pure alts[k]!
      IO.setNumHeartbeats base
      let (out, hb) ← whyTry alt false 600
      IO.setNumHeartbeats base
      let notes := (← whyBuf.get).map ("      " ++ ·)
      let verdict := match out with
        | .fired lg n =>
          s!"FIRES here, {n} goal(s) after it{if death.isSome then "" else " (the loop ended at its round limit)"}{match lg with | some t => s!"; and it LOGS AN ERROR: {t}" | none => ""}"
        | .failed m true => s!"RESOURCE LIMIT, NOT caught by `first` (the theorem ends with this error): {m}"
        | .failed m false => s!"fails: {m}"
      lines := lines.push s!"  ALT {k} ({kHb hb}k hb) {verdict}"
      -- the lines of the `first`s inside it count when it fails or logs an error (a `try` around one that fails
      -- is no stop)
      let notes := match out with
        | .fired none _ => #[]
        | _ => notes
      lines := lines ++ notes
      key := key ++ s!"\n{k} {verdict}" ++ "\n".intercalate notes.toList
    let died := if deadGoal == some g then " (the loop died here)" else ""
    match seen.find? (·.2 == key) with
    | some (j, _) => whySay s!"GOAL {gi} of {left.length}{died}: as GOAL {j} (the run stands at the same place, every alternative gives the same error)"
    | none =>
      seen := seen.push (gi, key)
      whySay s!"GOAL {gi} of {left.length}{died}: {head}"
      for l in lines do whySay l
  whyBuf.set #[]
  if left.length > shown.length then
    whySay s!"({left.length - shown.length} more goal(s) not explained: LINKWHY=n in the environment of where-stops.sh explains the first n)"
  -- 3. the goals that are left are shown, then the heartbeats are as the loop left them, and the tactic fails
  -- with the number of goals that are left.  After a death of the loop by the heartbeats they are spent: the
  -- next check of Lean ends the theorem with the error of the script proper, as before, in place of this one.
  IO.setNumHeartbeats base
  setGoals left
  evalTactic (← `(tactic| all_goals trace_state))
  IO.setNumHeartbeats hbEnd
  unless left.isEmpty do
    throwError "link_why: the proof stops here, {left.length} goal(s) are left open (they are shown above)"

end Link
end Formalization
