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

syntax "den_fit" : tactic
macro_rules
  | `(tactic| den_fit) => `(tactic| first
      | exact trivial
      | assumption
      | exact den_lit (by kernel_rfl)
      | exact rfl
      | (refine ⟨_, _, rfl, ?_, ?_⟩ <;> den_fit))

/-- **The simp set that runs a nomm** on a subject of known shape: the semantics, the generated pieces of the
nomm (`link_gen`), the Nock operators, the hint tags, and whatever the arm adds (its nomm, the encoders of its
arguments, the facts about its callees). -/
syntax "l2_simp" "[" Lean.Parser.Tactic.simpLemma,* "]" : tactic
macro_rules
  | `(tactic| l2_simp [$ts,*]) => `(tactic| simp [nommG, link_gen, nock_exec, mink_exec, eqCode, stopTag,
      Tag.hunk, Tag.hand, Tag.lose, Tag.mean, Tag.spot, flag, $ts,*, *])

/-- **Open an argument where the Nock looks into it**: the goal holds `slot? n (enc x)`, `wut (enc x)` or
`A k = enc x` with `x` a variable (the nomm reads a part of an encoded value whose constructor is not known):
split `x` by its constructors.  This is the decode by the mold, done where the Nock asks for it. -/
elab "l2_peek" : tactic => Lean.Elab.Tactic.withMainContext do
  let g ← Lean.Elab.Tactic.getMainTarget
  let encVar (e : Lean.Expr) : Bool := e.isApp && e.appArg!.isFVar && !e.appFn!.isFVar
  let hit (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``Nock.slot? 2 && encVar e.appArg!) ||
    (e.isAppOfArity ``Nock.wut 1 && encVar e.appArg!) ||
    (e.isAppOfArity ``Eq 3 && encVar e.appArg!)
  let some x := g.find? hit | Lean.throwError "l2_peek: the goal reads no encoded variable"
  let fv := x.appArg!.appArg!.fvarId!
  let subgoals ← (← Lean.Elab.Tactic.getMainGoal).cases fv
  Lean.Elab.Tactic.replaceMainGoal (subgoals.map (·.mvarId)).toList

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

end Link
end Formalization
