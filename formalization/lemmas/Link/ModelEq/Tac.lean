import Lean

/-!
# A tactic for the hypotheses of a partial model (track L2M)

A link of an arm whose model returns an `Option` is stated where the model returns (`∀ r, model args = some r →
..`, the SPEC key `partial`).  After `fun_induction model args <;> intros` a case of the model that calls itself
through `Option.bind` / `Option.map` has the hypothesis `((model p).bind fun a => (model q).map ..) = some r`, and
the induction hypotheses ask for `model p = some a`: nothing in the generated script takes the first apart, so no
recursive call is rewritten (`+count-args`).  `l2_opt` takes such hypotheses apart, in every goal: the equations
`model p = some a` become hypotheses, and the result is substituted.

In a SPEC entry: `open='fun_induction model args <;> intros <;> l2_opt'`, with this file in `imports`.
-/

open Lean Elab Tactic Meta in
/-- `cases` on every hypothesis of the main goal that is an `∃` or an `∧`, until none is left (at most 64). -/
elab "l2_split_hyps" : tactic => do
  for _ in [0:64] do
    let found ← withMainContext do
      let lctx ← getLCtx
      for d in lctx do
        if d.isImplementationDetail then continue
        let t ← instantiateMVars d.type
        if t.isAppOf ``Exists || t.isAppOf ``And then
          let g ← getMainGoal
          let subgoals ← g.cases d.fvarId
          replaceMainGoal (subgoals.toList.map (·.mvarId))
          return true
      return false
    if !found then break

/-- Take apart the hypotheses `x.bind f = some r`, `x.map f = some r`, `∃ a, ..`, `.. ∧ ..` of every goal. -/
macro "l2_opt" : tactic => `(tactic| (
  (try simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq, Option.pure_def,
    Option.bind_eq_bind, Option.map_eq_map, reduceCtorEq, false_and, exists_false, and_false] at *)
  <;> (try l2_split_hyps)
  <;> (try subst_vars)))

example (f : Nat → Option Nat) (p q r : Nat) (h : ((f p).bind fun a => (f q).map fun b => a + b) = some r)
    (ih : ∀ x, f p = some x → x = 0) : ∃ a b, f p = some a ∧ f q = some b ∧ r = a + b ∧ a = 0 := by
  l2_opt
  exact ⟨_, _, ‹f p = some _›, ‹f q = some _›, rfl, ih _ ‹_›⟩
