import lemmas.Link.GrowSf
import lemmas.Link.Mold.LerfArm
import lemmas.Total.RetRun

/-!
# Support facts for the cases `%1` and `%6` of the trap of `+run` (track CAS B)

* `liftS_bindC`, `liftS_pureC`.  The model of a case may reach the text of the plain run under ONE `liftS` (`stepS`
  at `Nomm.n1 k` on a goal that is not `%next`: `liftS (runLC env sup (Nomm.n1 k) g region)`).  The composition of a
  branch (`l2_growS` of lemmas/Link/GrowSf.lean) walks the binds of the model's text in the goal, one front part
  per callee, so the `liftS` is pushed through the binds there (the same statements as `RunSpec.liftS_bind` of
  lemmas/RunS/RunEquiv.lean and `RunSpec.liftS_pure'` of lemmas/Fin/FinCoSim.lean, at any map, so that a case
  module need not import those files).
* `%6`: the Hoon calls `$` at the same nomm with a new goal (Hoon 4205 after `+lerf`, 4207 after `+kerf`), and the
  model inlines that call as `sixNextSimpleCS`.  The case is two theorems: (A) at a goal `%next` whose test of line
  4201 comes out "no lazy need" (`noneEquivalentL ⟨Sure.bunt, laz.ents⟩ = true`), and (B) at any goal, which uses
  (A) at the two self-calls.  Here: `stepS_n6_simple` (at such a goal the model of the case IS `sixNextSimpleCS`),
  and how the hypothesis of (A) is closed at each self-call: `lerfS_some_ne` (what `lerfS` returns has no entry:
  the last line of its text, `some ⟨⟨⟨ned, lok⟩, []⟩, jmp0 o⟩`) and `ne_ofSure` (the goal built after `+kerf` is
  `ofSure ..`, no entry).
* The mode of `gen` through `lerfS`, `forkSure`, `sect` (for `l2_drops` / `l2_dropsS` at the states they return;
  `DK.ok_NAME` of lemmas/Run/DropDefs.lean in the form of the linking side, as `keepsDropS_softFrom`).

* `l2_nilTest`: a loop step for the two tests `?>  =(~ args.then.nex)` of `%6` at a goal that is not `%next`.

No premise is stated here.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp
open Lazy

variable {Map : Type → Type}

/-- `liftS` of a bind is the bind of the lifted parts. -/
theorem liftS_bindC {α β : Type} (x : CM Map α) (f : α → CM Map β) :
    liftS (x >>= f) = (liftS x >>= fun a => liftS (f a) : CMS Map β) := by
  funext s
  simp only [liftS, bind, StateT.bind]
  cases x s.g <;> rfl

/-- `liftS` of a `pure` is the `pure`. -/
theorem liftS_pureC {α : Type} (a : α) : liftS (pure a : CM Map α) = (pure a : CMS Map α) := by
  funext s; rfl

/-- Where a bind returns, its front part returned and the rest returned from there. -/
theorem bindS_some {σ α β : Type} {m : StateT σ Option α} {f : α → StateT σ Option β} {s : σ} {r : β × σ}
    (h : (m >>= f) s = some r) : ∃ x s', m s = some (x, s') ∧ f x s' = some r := by
  simp only [bind, StateT.bind] at h
  cases hm : m s with
  | none => simp [hm] at h
  | some p => exact ⟨p.1, p.2, rfl, by simpa [hm] using h⟩

section
variable {S : Type} [HoonSet S]

/-- A lazy need with the default sure need and no entry asks for nothing. -/
theorem ne_bunt_nil : noneEquivalentL (⟨Sure.bunt, []⟩ : Lazy S) = true := by
  have hs : HoonSet.small (HoonSet.empty : S) = true :=
    (HoonSet.small_iff _).2 fun x hx => absurd hx (HoonSet.mem_empty x)
  simp [noneEquivalentL, sureEmpty, Sure.bunt, hs]

/-- The goal built after `+kerf` (Hoon 4207, `(lazy-from-need this+pro)`) has no entry. -/
theorem ne_ofSure (s : Sure S) : noneEquivalentL (⟨Sure.bunt, (ofSure s).ents⟩ : Lazy S) = true :=
  ne_bunt_nil

variable [HoonMap Map]

/-- **What `lerfS` returns has no entry** (the last line of its text): the test of Hoon 4201 comes out "no lazy
need" at the goal of the self-call of Hoon 4205. -/
theorem lerfS_some_ne {nex : NextL S} {q r : Nomm} {g g' : GenSf Map} {n : NextL S}
    (he : lerfS nex q r g = some (some n, g')) :
    noneEquivalentL (⟨Sure.bunt, n.laz.ents⟩ : Lazy S) = true := by
  obtain ⟨w, a, b, -, -, -, h | h⟩ := lerfS_cases he
  · exact absurd h.2 (by simp)
  · have h2 := h.2
    unfold lerfRest at h2
    obtain ⟨l, s1, -, h2⟩ := bindS_some h2
    obtain ⟨o, s2, -, h2⟩ := bindS_some h2
    obtain ⟨s3, s4, -, h2⟩ := bindS_some h2
    dsimp only at h2
    split at h2
    all_goals first
      | (obtain ⟨⟨ned, ops⟩, s6, -, h2⟩ := bindS_some h2
         obtain ⟨u2, s7, -, h2⟩ := bindS_some h2
         simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h2
         obtain ⟨h3, -⟩ := h2
         subst h3
         exact ne_bunt_nil)
      | (obtain ⟨u, s5, -, h2⟩ := bindS_some h2
         obtain ⟨⟨ned, ops⟩, s6, -, h2⟩ := bindS_some h2
         obtain ⟨u2, s7, -, h2⟩ := bindS_some h2
         simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h2
         obtain ⟨h3, -⟩ := h2
         subst h3
         exact ne_bunt_nil)

local macro "dk_triv" : term => `((by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _))

/-- `+lerf` keeps the mode of `gen`. -/
instance keepsDropS_lerfS (nex : NextL S) (q r : Nomm) : KeepsDropS (lerfS nex q r : CMS Map (Option (NextL S))) :=
  ⟨fun s x h => (Formalization.SkaModel.DK.ok_lerfS nex dk_triv q dk_triv r dk_triv).keep s x.1 x.2 h⟩

/-- `+fork-sure` keeps the mode of `gen`. -/
instance keepsDrop_forkSure (sur : Sure S) (o o0 o1 : Nat) : KeepsDrop (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  ⟨fun g x h => (Formalization.SkaModel.DK.ok_forkSure sur dk_triv o dk_triv o0 dk_triv o1 dk_triv).keep g x.1 x.2 h⟩

/-- `+sect` keeps the mode of `gen`. -/
instance keepsDrop_sect [HoonMapKeys Map] (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) : KeepsDrop (sect nex0 nex1 o0 o1 rb cb cw : CM Map (Lazy S × Nat × Nat)) :=
  ⟨fun g x h => (Formalization.SkaModel.DK.ok_sect nex0 dk_triv nex1 dk_triv o0 dk_triv o1 dk_triv rb dk_triv
    cb dk_triv cw dk_triv).keep g x.1 x.2 h⟩

end

open Formalization.SkaModel.Total in
/-- **`%6` at a goal `%next` with no lazy need** (the test of Hoon 4201 is false): the model of the case is the
simple text.  This is the goal of the two self-calls of the Hoon (4205, 4207). -/
theorem stepS_n6_simple (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (R : RunFn) (sup : Option Nomm)
    (p q r : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat)
    (hne : noneEquivalentL (⟨Sure.bunt, laz.ents⟩ : Lazy LS) = true) :
    stepS env snd R sup (Nomm.n6 p q r) (CGoalL.next laz th) region =
      sixNextSimpleCS (R sup p) (R sup q) (R sup r) laz th region := by
  unfold stepS
  simp only [sixNextLCS, hne, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

/-- **The drop test of a direct call at a goal `%next` that says no, as ONE value** (Hoon 3984: `&(callee-pure
?=(%next -.goal) (none-equivalent laz.goal))`).  `e` is the pure flag of the callee, `n` the answer of
`+none-equivalent`; the loop has merged the paths of the Nock's test into this noun (`l2_iteMatch`, `ite_zero` of
`GrowSfCasC.lean`), and the run goes on once, in the branch behind the test. -/
theorem drop_noun_next (e n : Bool) (h : (e && n) = false) :
    (if e = true then (if n = true then (A 0 : Noun) else A 1) else A 1) = A 1 := by
  cases e <;> cases n <;> simp_all

open Lean Elab Tactic Meta in
/-- **A test `=(~ l)` of an encoded list that the model makes on the list itself** (the two `?>  =(~ args.then.nex)`
of the case `%6` at a goal that is not `%next`, Hoon 4241, 4242; the model: `if nex0.th.args ≠ [] then fun _ => none
else ..`).  The goal holds `_ = listNoun f l` with `l` no literal; by cases on `l = []`, and every hypothesis and
the goal simplified by the case: where `l = []` the Nock's test and the model's take their branch, where not the
model's hypothesis says `none = some _` and the goal is closed.  (`l2_split_sym` splits on the equation of the
NOUNS, which the model's hypothesis does not read, and the loop then rewrites the atom 0 by it.)  The step fires only where the case of a list that is not empty CLOSES. -/
elab "l2_nilTest" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let ok (e : Expr) : Bool :=
    e.isAppOfArity ``Eq 3 && (e.getArg! 2).isAppOfArity ``listNoun 3 && !(e.getArg! 2).hasLooseBVars
      && !((e.getArg! 2).getArg! 2).isAppOf ``List.nil && !((e.getArg! 2).getArg! 2).isAppOf ``List.cons
  let some x := t.find? ok
    | throwError "l2_nilTest: no test of an encoded list in the goal"
  let stx ← Term.exprToSyntax ((x.getArg! 2).getArg! 2)
  let p ← Tactic.elabTerm (← `($stx = [])) none
  let others := (← getGoals).tail
  let (a, b) ← (← getMainGoal).byCases p
  let h := mkIdent `hnil
  -- (`ne_eq`: the model's own test is `l ≠ []` until a `simp` of the loop has turned it)
  -- where the list is not empty the model does not return: the case must close, else the step does not fire (a
  -- step that splits and closes nothing fires again on the same test in the next round, without end)
  setGoals [← b.mvarId.rename b.fvarId `hnil]
  evalTactic (← `(tactic| simp only [$h:ident, ne_eq, not_false_eq_true, not_true_eq_false, ite_self, ↓reduceIte, reduceCtorEq] at *))
  unless (← getGoals).isEmpty do throwError "l2_nilTest: the model returns where the list is not empty"
  setGoals [← a.mvarId.rename a.fvarId `hnil]
  -- the fact `l = []` is kept (boxed while `simp .. at *` runs, which would rewrite it by itself to `True`): the
  -- composition at the end of the branch splits the model's test again and closes the other case by it
  evalTactic (← `(tactic| have hnilBox := PLift.up $h))
  evalTactic (← `(tactic| simp only [$h:ident, listNoun, ne_eq, eq_self, not_false_eq_true, not_true_eq_false, ite_self, ↓reduceIte, reduceCtorEq] at *))
  evalTactic (← `(tactic| have $h:ident := PLift.down hnilBox))
  evalTactic (← `(tactic| clear hnilBox))
  setGoals ((← getGoals) ++ others)

end Link
end Formalization

#print axioms Formalization.Link.liftS_bindC
#print axioms Formalization.Link.liftS_pureC
#print axioms Formalization.Link.lerfS_some_ne
#print axioms Formalization.Link.ne_ofSure
#print axioms Formalization.Link.keepsDropS_lerfS
#print axioms Formalization.Link.keepsDrop_forkSure
#print axioms Formalization.Link.keepsDrop_sect
#print axioms Formalization.Link.stepS_n6_simple
#print axioms Formalization.Link.drop_noun_next
