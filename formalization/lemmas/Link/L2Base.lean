import lemmas.Link.Readable
import lemmas.Ska.MinkExec
import lemmas.KernelRfl

/-!
# Layer two, the part written once (track PIL)

Layer one (`lemmas/Link/Gen/*/Links.lean`, generated) says: on a subject that fits the bell, `+mink` on the
arm's Nock is the nomm of the dump, run by `nommG`.  Layer two says: on the subject built from typed
arguments, that is the model function.  This file holds what every generated layer two uses:

* `den_fit`: "this noun fits this knowledge", by the shape of the knowledge: an unknown part is `trivial`, a
  hypothesis about the context is taken, a literal is one kernel evaluation, a cell is split.
* `l2_run`: the simp set that runs a nomm on a subject of known shape.
-/

namespace Formalization
namespace Link

open Nock SkaModel

theorem den_lit {st : Store} {i : Nat} {y : Noun} (h : y = st.env i) : den st (K.lit i) y := h

theorem den_cellI {st : Store} {a b : K} {h t : Noun} (ha : den st a h) (hb : den st b t) :
    den st (K.cell a b) (C h t) := ⟨h, t, rfl, ha, hb⟩

syntax "den_fit" : tactic
macro_rules
  | `(tactic| den_fit) => `(tactic| first
      | exact trivial
      | assumption
      | exact den_lit (by kernel_rfl)
      | exact rfl
      | exact le_sound (mkStore_ok _) _ _ _ (by kernel_rfl) ‹den _ _ _›
      | (apply den_cellI <;> den_fit))

/-- **The simp set that runs a nomm** on a subject of known shape: the semantics, the generated pieces of the
nomm (`link_gen`), the Nock operators, the hint tags, and whatever the arm adds (its nomm, the encoders of its
arguments, the facts about its callees). -/
syntax "l2_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| l2_simp [$ts,*]) => `(tactic| simp [nommG, link_gen, nock_exec, mink_exec, eqCode, stopTag,
      Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot, flag, $ts,*, *])

/-- At most `n` rounds of a step; it ends at the first round where the step fails (no goal moves). -/
syntax "l2_rounds " num ppSpace tacticSeq : tactic
macro_rules
  | `(tactic| l2_rounds $n $seq:tacticSeq) => match n.1.toNat with
    | 0 => `(tactic| skip)
    | k+1 => `(tactic| first | (($seq:tacticSeq); l2_rounds $(Lean.quote k) $seq:tacticSeq) | skip)

/-- **Where the run of the nomm stands**: the term that the next step of the evaluation needs, found by walking
down the first argument of `tbind`, the scrutinee of a `match`, the argument of `okOr`, the left side of the goal's
equation and the content of a returned tone. -/
partial def stuckAt (e : Lean.Expr) : Lean.MetaM Lean.Expr := do
  let e := e.consumeMData
  if e.isAppOfArity ``Eq 3 then return ← stuckAt (e.getArg! 1)
  if e.isAppOfArity ``Formalization.SkaModel.tbind 2 then return ← stuckAt (e.getArg! 0)
  if e.isAppOfArity ``Formalization.SkaModel.okOr 2 then return ← stuckAt (e.getArg! 1)
  if e.isAppOfArity ``Option.some 2 then return ← stuckAt (e.getArg! 1)
  if e.isAppOfArity ``Formalization.SkaModel.Tone.zero 1 then return ← stuckAt (e.getArg! 0)
  if let some m ← Lean.Meta.matchMatcherApp? e then
    if h : 0 < m.discrs.size then return ← stuckAt m.discrs[0]
  return e

/-- **Open an encoded value where the Nock looks into it, and only there**: the next step of the run
(`stuckAt`) holds `slot? n (enc e)`, `wut (enc e)` or `_ = enc e` (the nomm reads a part of an encoded value whose
constructor is not known).  When `e` is a variable it is split by its constructors; when it is a computed value
(the result of a callee) it is named first, in the hypotheses too.  This is the decode by the mold, done where the
Nock asks for it: an argument that the taken branch does not read stays a variable.  `l2_peek!` looks in the whole
goal instead (eager). -/
syntax "l2_peek" ("!")? : tactic
elab_rules : tactic
  | `(tactic| l2_peek $[!%$eager]?) => Lean.Elab.Tactic.withMainContext do
  let g0 ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let g1 ← if eager.isSome then pure g0 else stuckAt g0
  let enc (e : Lean.Expr) : Bool := e.isApp && e.appFn!.isConst && !(e.appFn!.constName! == ``Nock.Noun.atom)
    && !(e.appFn!.constName! == ``Nock.A)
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
  match g.find? (hit encVar) with
  | some x =>
    let fv := x.appArg!.appArg!.fvarId!
    let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases fv
    Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
  | none =>
    let some x := g.find? (hit fun e => enc e && !e.hasLooseBVars) | Lean.throwError "l2_peek: the next step reads no encoded value"
    -- a computed value: name it by an equation `e = v` (kept: it says what the callee returned), rewrite with
    -- it everywhere (`simp` carries the instances along, `generalize` does not), split `v`
    let e := x.appArg!.appArg!
    let stx ← Lean.Elab.Term.exprToSyntax e
    Lean.Elab.Tactic.evalTactic (← `(tactic|
      (obtain ⟨v, hv⟩ : ∃ v, $stx = v := ⟨_, rfl⟩
       try simp only [hv] at *
       cases v)))

/-- **The hypotheses in the form the run meets them**: a conjunction is two hypotheses, an equation of a
variable is substituted (an induction hypothesis then speaks of the same terms as the goal), an equation of two
constructor applications is the equations of their fields, a witness is taken out (`l2_cases_hyp`: a hypothesis
that is a conjunction or an existence AS WRITTEN; `den` is not opened). -/
elab "l2_cases_hyp" : tactic => Lean.Elab.Tactic.withMainContext do
  for d in ← Lean.getLCtx do
    if d.isImplementationDetail then continue
    let t ← Lean.instantiateMVars d.type
    if t.isAppOf ``Exists || t.isAppOf ``And then
      let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases d.fvarId
      Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
      return
  Lean.throwError "l2_cases_hyp: no conjunction and no witness among the hypotheses"

/-- `injection` at the first hypothesis that is an equation of two constructor applications AS WRITTEN.  The
library's `injections` evaluates both sides first: it would run the model of a callee on a constructor and
drop the hypothesis `callee args g = some r` that the callee's link asks for. -/
elab "l2_inj" : tactic => Lean.Elab.Tactic.withMainContext do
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
  Lean.throwError "l2_inj: no equation of two constructor applications among the hypotheses"

syntax "l2_hyps" : tactic
macro_rules
  | `(tactic| l2_hyps) => `(tactic| ((repeat l2_inj); (repeat l2_cases_hyp); (try subst_vars)))

/-- **The hypotheses normalized to a fixed point**: `simp` with the encoders at every hypothesis, then `l2_hyps`,
until neither moves (a substitution can make a test of another hypothesis decidable). -/
syntax "l2_norm" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| l2_norm [$ts,*]) => `(tactic|
      ((try l2_hyps) <;> (repeat ((simp +zetaDelta [$ts,*] at *) <;> (try l2_hyps)))))

/-- **Decide a test that the Nock makes and the hypotheses do not settle as written**: an `if c then _ else _` of
the goal whose condition is closed is split into the two cases of `c` (the hypotheses then settle one of them). -/
elab "l2_split_if" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← stuckAt (← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget))
  let some x := g.find? (fun e => e.isAppOfArity ``ite 5 && !(e.getArg! 1).hasLooseBVars)
    | Lean.throwError "l2_split_if: no closed test in the goal"
  let (a, b) ← (← Lean.Elab.Tactic.getMainGoal).byCases (x.getArg! 1)
  Lean.Elab.Tactic.replaceMainGoal [a.mvarId, b.mvarId]

/-- **Take the induction hypothesis of a partial model where the model returned**: for a hypothesis
`h : ∀ r, f = some r → P r` and a hypothesis `e : f = some a`, put `h a e : P a` in place of `h`. -/
elab "l2_ih" : tactic => Lean.Elab.Tactic.withMainContext do
  let lctx ← Lean.getLCtx
  let mut done := false
  for h in lctx do
    if h.isImplementationDetail then continue
    let ht ← Lean.instantiateMVars h.type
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
  unless done do Lean.throwError "l2_ih: no induction hypothesis to take"

/-- **The time of one generated theorem** (wall, elaboration and kernel; the file sets `Elab.async false`): the
line `L2TIME name ms` of the build log, read by `tools/linkgen/progress.py`. -/
elab "l2_timed " n:str " in " c:command : command => do
  let t0 ← IO.monoMsNow
  Lean.Elab.Command.elabCommand c
  let t1 ← IO.monoMsNow
  Lean.logInfo m!"L2TIME {n.getString} {t1 - t0} ms"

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
