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

/-- **Open an encoded value where the Nock looks into it**: the goal holds `slot? n (enc e)`, `wut (enc e)` or
`_ = enc e` (the nomm reads a part of an encoded value whose constructor is not known).  When `e` is a variable it
is split by its constructors; when it is a computed value (the result of a callee) it is named first, in the
hypotheses too.  This is the decode by the mold, done where the Nock asks for it. -/
elab "l2_peek" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainTarget
  let enc (e : Lean.Expr) : Bool := e.isApp && e.appFn!.isConst && !(e.appFn!.constName! == ``Nock.Noun.atom)
    && !(e.appFn!.constName! == ``Nock.A)
  let encVar (e : Lean.Expr) : Bool := enc e && e.appArg!.isFVar
  let hit (p : Lean.Expr → Bool) (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``Nock.slot? 2 && p e.appArg!) ||
    (e.isAppOfArity ``Nock.wut 1 && p e.appArg!) ||
    (e.isAppOfArity ``Eq 3 && p e.appArg! && e.appFn!.appFn!.appArg!.isConstOf ``Nock.Noun)
  match g.find? (hit encVar) with
  | some x =>
    let fv := x.appArg!.appArg!.fvarId!
    let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases fv
    Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList
  | none =>
    let some x := g.find? (hit fun e => enc e && !e.hasLooseBVars) | Lean.throwError "l2_peek: the goal reads no encoded value"
    let e := x.appArg!.appArg!
    let hyps := (← Lean.getLCtx).foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d.fvarId
    let (_, vs, g') ← (← Lean.Elab.Tactic.getMainGoal).generalizeHyp #[{ expr := e }] hyps
    let subgoals ← g'.cases vs[0]!
    Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList

/-- **Decide a test that the Nock makes and the hypotheses do not settle as written**: an `if c then _ else _` of
the goal whose condition is closed is split into the two cases of `c` (the hypotheses then settle one of them). -/
elab "l2_split_if" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainTarget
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
