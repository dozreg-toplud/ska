import lemmas.Ska.CompRingRunHEq

/-!
# The asserts of `+run`: which cannot fire (track T, 2026-12-01, README Gaps 34)

`MonoRunTotal` (`Glue/Answers17.lean`) says that the model run of `+compile-unary` answers.  The
model's `none`s are the Hoon's asserts.  This file removes the first of them, for ONE run:
`runLCHR env snd mono sup` at every `env`, `snd`, `mono`, `sup`.  The hint-free run `runLCMR env
mono sup` is its instance on a hint-free nomm (`runLCHR_noHint`), the n-ary run its instance at
`mono` `|`, so nothing here is proved per run.

* `Ends Q m`: every result of `m` meets `Q` (the state is not read: `bind'` looks at the last
  step only), in any `StateT σ Option` (track W8: the soft run's `CMS` too).  The tactic `ends`.
* **Step 1, the `args` asserts** (`?> =(~ args.then.goal)` at `%4`, `%5`, the branches of `%6`,
  `+sect`, `+fork`, `+lazy-bound`, and the first line of `+collapse-lazy-atom`): `GoalNoArgs goal` (the
  goal's jumps pass no argument), `NoArgs nex` (the result's jump passes none), and
  **`runLCHR_args`**: from a goal with `GoalNoArgs` every run returns `NoArgs`.  Every case but four
  ends in `+copy`, `+bomb`, `+mede` or a fresh block (`jmp0 o`): `copyL_ends`, `sixNextLC_ends`
  (the whole case `%6` under `%next`, no hypothesis on the runs of its parts), `callLMR_ends` (the
  whole case `%2`).  The four that hand a jump on: `%1` under `%pick` (the goal's), `[0 axe]` under
  `%next` (the goal's), `[3 p]` at a goal that asks nothing and `[7 p q]` (a sub-run's), and a
  `%11` that is not kept.  The induction also shows that the goal of every sub-run has `GoalNoArgs`
  (each case hands its parts a fresh block, the goal's jump or a sub-run's).
* **Step 2, `?~ a !!` at `%3`**: `collapse_ne_none`: where the need is not none-equivalent,
  `+collapse-lazy-atom` never returns `~` (it crashes or returns a register), so the `none` of the
  case `%3` after it is dead code.
* **Step 4, `+from`**: `fromL_some`: at an axis of at least `2` `+from` returns on every lazy
  need, so `[0 axe]` has no assert of its own (`run_n0_some`: it returns from every state and
  goal, at every axis).
* **A cause the map of `Answers17.lean` did not have**: `needOrdAllocRegs_bad`,
  **`call_unalloc`**: a direct call whose callee's need is `[[%none ~] [%none ~]]` is `none` at
  once (the Hoon's `?<` in `+need-ord-alloc-regs`), under `%done`, at both `mono`.  No field of
  K's record bounds `env.need b`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## Every result meets `Q` -/

/-- **Every result of `m` meets `Q`**, in any state monad over `Option` (`CM` over `Gen`, `CMS`
over `GenSf`: track W8 generalized the state). -/
def Ends {σ α : Type} (Q : α → Prop) (m : StateT σ Option α) : Prop := ∀ g x g', m g = some (x, g') → Q x

namespace Ends

variable {σ : Type}

theorem pure' {α : Type} {Q : α → Prop} {a : α} (h : Q a) : Ends Q (pure a : StateT σ Option α) := by
  intro g x g' e; cases e; exact h

theorem fail {α : Type} {Q : α → Prop} : Ends Q (fun _ => Option.none : StateT σ Option α) := by
  intro g x g' e; cases e

theorem crash {α : Type} {Q : α → Prop} : Ends Q (crashM : CM Map α) := fail

/-- The last step decides. -/
theorem bind' {α β : Type} {Q : β → Prop} {m : StateT σ Option α} {f : α → StateT σ Option β}
    (hf : ∀ a, Ends Q (f a)) : Ends Q (m >>= f) := by
  intro g x g' h
  have h' : (m g).bind (fun p => f p.1 p.2) = some (x, g') := h
  obtain ⟨⟨a, g1⟩, -, h2⟩ := Option.bind_eq_some_iff.mp h'
  exact hf a g1 x g' h2

/-- The last step, with what the first returned. -/
theorem bindP {α β : Type} {P : α → Prop} {Q : β → Prop} {m : StateT σ Option α} {f : α → StateT σ Option β}
    (hm : Ends P m) (hf : ∀ a, P a → Ends Q (f a)) : Ends Q (m >>= f) := by
  intro g x g' h
  have h' : (m g).bind (fun p => f p.1 p.2) = some (x, g') := h
  obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h'
  exact hf a (hm g a g1 h1) g1 x g' h2

theorem ite' {α : Type} {Q : α → Prop} (c : Prop) [Decidable c] {a b : StateT σ Option α} (ha : Ends Q a)
    (hb : Ends Q b) : Ends Q (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem mono {α : Type} {P Q : α → Prop} {m : StateT σ Option α} (h : Ends P m) (hpq : ∀ a, P a → Q a) :
    Ends Q m :=
  fun g x g' e => hpq x (h g x g' e)

end Ends

/-! ## Step 1: no jump of a goal or of a result passes an argument -/

/-- **The jumps of a goal pass no argument.** -/
def GoalNoArgs : CGoalL S → Prop
  | CGoalL.next _ th => th.args = []
  | CGoalL.pick z o => z.args = [] ∧ o.args = []
  | CGoalL.done => True

/-- **The jump of a result passes no argument.** -/
abbrev NoArgs (nex : NextL S) : Prop := nex.th.args = []

theorem goalNoArgs_of {nex : NextL S} (h : NoArgs nex) : GoalNoArgs nex.goal := h

/-- `+copy` returns a fresh block. -/
theorem copyL_ends (first : NextL S) (second : Lazy S) : Ends NoArgs (copyL first second : CM Map (NextL S)) := by
  unfold copyL
  exact Ends.bind' fun _ => Ends.bind' fun _ => Ends.pure' rfl

/-- One step of the tactic `ends`: the arms that end in a fresh block, a crash, a bind (the last
step decides), a branch. -/
macro "ends_step" : tactic => `(tactic| first
  | exact Ends.fail | exact Ends.crash | exact copyL_ends _ _ | exact Ends.pure' rfl
  | refine Ends.bind' fun _ => ?_ | split)

/-- Prove `Ends NoArgs` of a computation whose every path ends in `+copy`, a fresh block or a
crash. -/
macro "ends" : tactic => `(tactic| repeat ends_step)

theorem bombL_ends (miss : Option Nat) : Ends NoArgs (bombL miss : CM Map (NextL S)) := by
  unfold bombL; ends

theorem lazyBound_ends (nex : NextL S) (region : List Nat) :
    Ends NoArgs (lazyBound nex region : CM Map (NextL S)) := by
  unfold lazyBound; ends

/-- `+simple-next` hands the goal's jump on, or returns a fresh block. -/
theorem simpleNextL_ends {goal : CGoalL S} (h : GoalNoArgs goal) : Ends NoArgs (simpleNextL goal : CM Map (NextL S)) := by
  cases goal with
  | next laz th => exact Ends.pure' h
  | done => unfold simpleNextL; ends
  | pick z o => unfold simpleNextL; ends

/-- `+past` hands the jump on, or returns a fresh block. -/
theorem pastL_ends (cod : Bell → Option Bool) {nex : NextL S} (h : NoArgs nex) (nom : Nomm) (region : List Nat) :
    Ends NoArgs (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL
  split
  · exact Ends.pure' h
  · split
    · exact Ends.fail
    · exact Ends.pure' h
    · ends

/-- `+past-if` hands the jump on, or returns a fresh block. -/
theorem pastIfL_ends (snd : Nomm → NeedOrd → Bool) {nex : NextL S} (h : NoArgs nex) (nom : Nomm)
    (region : List Nat) : Ends NoArgs (pastIfL snd nex nom region : CM Map (NextL S)) := by
  unfold pastIfL
  split
  · exact Ends.pure' h
  · ends

theorem copyAll_ends : ∀ (bys : List (Lazy S)) {nex : NextL S}, NoArgs nex →
    Ends NoArgs (copyAll nex bys : CM Map (NextL S))
  | [], _, h => by unfold copyAll; exact Ends.pure' h
  | b :: rest, _, _ => by
    unfold copyAll
    exact Ends.bindP (copyL_ends _ _) fun nex h => copyAll_ends rest h

section
variable [HoonMapKeys Map]

theorem sixNextForkC_ends (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S))
    (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    Ends NoArgs (sixNextForkC cod rp rq rr p laz th region : CM Map (NextL S)) := by
  unfold sixNextForkC; ends

theorem sixNextSimpleC_ends (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S))
    (p : Nomm) (laz : Lazy S) (th : Jmp) (region : List Nat) :
    Ends NoArgs (sixNextSimpleC cod rp rq rr p laz th region : CM Map (NextL S)) := by
  unfold sixNextSimpleC; ends

/-- **The case `%6` under `%next` returns a fresh block**, whatever the runs of its parts
return: every phase ends in `+copy` (phase L in `+copy` of each part, `copyAll_ends`). -/
theorem sixNextLC_ends (cod : Bell → Option Bool) (rp rq rr : CGoalL S → List Nat → CM Map (NextL S))
    (p q r : Nomm) : ∀ (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat),
      Ends NoArgs (sixNextLC cod rp rq rr p q r fuel laz th region : CM Map (NextL S))
  | 0, _, _, _ => by unfold sixNextLC; exact Ends.fail
  | fuel + 1, laz, th, region => by
    unfold sixNextLC
    split
    · exact Ends.fail
    · exact Ends.bindP (sixNextLC_ends cod rp rq rr p q r fuel _ _ _) fun nex h => copyAll_ends _ h
    · split
      · split
        · refine Ends.bind' fun x => ?_
          exact sixNextLC_ends cod rp rq rr p q r fuel _ _ _
        · exact sixNextForkC_ends cod rp rq rr p laz th region
      · exact sixNextSimpleC_ends cod rp rq rr p laz th region

end

/-- **The case `%2` returns a fresh block** (`mono` `|`), whatever the runs of its parts return. -/
theorem callLR_ends (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    Ends NoArgs (callLR env rp rq p q info sup goal region : CM Map (NextL S)) := by
  unfold callLR; ends

/-- **The direct call returns a fresh block** (`mono` `&`). -/
theorem callDMR_ends (env : CallEnv) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (b : Bell) (key : Option Noun) (goal : CGoalL S) (region : List Nat) :
    Ends NoArgs (callDMR env rp rq p q b key goal region : CM Map (NextL S)) := by
  unfold callDMR; ends

/-- **The case `%2` returns a fresh block.** -/
theorem callLMR_ends (env : CallEnv) (mono : Bool) (rp rq : CGoalL S → List Nat → CM Map (NextL S)) (p q : Nomm)
    (info : Option (Bell × Option Noun)) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat) :
    Ends NoArgs (callLMR env mono rp rq p q info sup goal region : CM Map (NextL S)) := by
  unfold callLMR
  split
  · exact callDMR_ends env rp rq p q _ _ goal region
  · exact callLR_ends env rp rq p q info sup goal region

/-- **Every run of `R` from a goal whose jumps pass no argument returns a jump that passes
none** (in any `StateT σ Option`: the soft run too, track W8). -/
def RunNoArgs {σ : Type} (R : CGoalL S → List Nat → StateT σ Option (NextL S)) : Prop :=
  ∀ (goal : CGoalL S) (region : List Nat), GoalNoArgs goal → Ends NoArgs (R goal region)

/-- **Step 1: the run never returns a jump with arguments from a goal that has none**, at every
`env`, `snd`, `mono`, `sup` and nomm.  So the asserts `?> =(~ args.then.goal)` (at `%4`, `%5`, the
branches of `%6`, `+sect`, `+fork`, `+lazy-bound`, `+collapse-lazy-atom`) do not fire in a run
from `%done`. -/
theorem runLCHR_args [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm), RunNoArgs (runLCHR (S := S) (Map := Map) env snd mono sup nm) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    ends
  | n0 ax =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · exact bombL_ends _
    · refine Ends.bindP (simpleNextL_ends hg) fun nex h => ?_
      split
      · exact Ends.pure' h
      · split
        · exact Ends.pure' h
        · exact Ends.fail
  | n1 k =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · ends
    · split
      · exact Ends.pure' hg.1
      · split
        · exact Ends.pure' hg.2
        · exact bombL_ends _
    · ends
  | n2 p q info ihp ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    exact callLMR_ends env mono _ _ p q info sup goal region
  | n3 p ihp =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · split
      · exact ihp sup _ region hg
      · refine Ends.bind' fun a => ?_
        split
        · exact Ends.fail
        · refine Ends.bind' fun x => Ends.bind' fun r' => Ends.bind' fun oc => ?_
          exact ihp sup _ region rfl
    · refine Ends.bind' fun r => Ends.bind' fun oc => ?_
      exact ihp sup _ region rfl
    · refine Ends.bind' fun x => Ends.bind' fun r => Ends.bind' fun oc => ?_
      exact ihp sup _ region rfl
  | n4 p ihp =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · refine Ends.bind' fun pro => Ends.bind' fun arg => Ends.bind' fun o => ?_
      exact ihp sup _ region rfl
    · refine Ends.bind' fun pro => Ends.bind' fun arg => Ends.bind' fun o => ?_
      exact ihp sup _ region rfl
    · refine Ends.bind' fun a => Ends.bind' fun x => Ends.bind' fun arg => Ends.bind' fun o => ?_
      exact ihp sup _ region rfl
  | n5 p q ihp ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    ends
  | n6 p q r ihp ihq ihr =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · exact sixNextLC_ends _ _ _ _ p q r 3 _ _ region
    · ends
  | n7 p q ihp ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    exact Ends.bindP (ihq (some p) goal region hg) fun nex h => ihp sup _ region h
  | n10 a v q ihv ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    ends
  | n11s tag q body ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · exact ihq sup goal region hg
    · ends
  | n11d tag h q body ihh ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    split
    · refine Ends.bindP (ihq sup goal region hg) fun nexFol hf => ?_
      split
      · exact Ends.pure' hf
      · ends
    · ends
  | n12 p q ihp ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    ends
  | mean p b q body k ihp ihq =>
    intro sup goal region hg
    unfold runLCHR runLCHG runLCX
    ends

/-! ## Step 2: `+collapse-lazy-atom` is not `~` where the need asks something -/

/-- **Step 2: where the need is not none-equivalent, `+collapse-lazy-atom` never returns `~`**:
it returns a register and a block, or crashes in its walk.  So the `?~ a !!` of the case `%3`
(reached only at such a need) is dead code. -/
theorem collapse_ne_none {nex : NextL S} (hn : noneEquivalentL nex.laz = false) :
    Ends (fun a => a ≠ Option.none) (collapseLazyAtomL nex : CM Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtomL
  refine Ends.ite' _ Ends.fail ?_
  split
  · rename_i h; rw [hn] at h; cases h
  · refine Ends.bind' fun ned => Ends.bind' fun x => Ends.bind' fun g => ?_
    split
    · exact Ends.pure' (fun h => by cases h)
    · exact Ends.bind' fun _ => Ends.pure' (fun h => by cases h)

/-! ## Step 4: `+from` returns -/

/-- `+from-sure` returns at an axis of at least `2`. -/
theorem fromSure_some {axe : Nat} (h : 2 ≤ axe) (s : Sure S) : ∃ s', fromSure axe s = some s' := by
  have h0 : axe ≠ 0 := by omega
  have h1 : axe ≠ 1 := by omega
  unfold fromSure
  simp only [h0, h1, if_false]
  split <;> exact ⟨_, rfl⟩

mutual
/-- **Step 4: `+from` returns on every lazy need at an axis of at least `2`.** -/
theorem fromL_some {axe : Nat} (h : 2 ≤ axe) : ∀ l : Lazy S, ∃ l', fromL axe l = some l'
  | mk s f b => by
    obtain ⟨s', hs⟩ := fromSure_some h s
    obtain ⟨f', hf⟩ := fromForks_some h f
    obtain ⟨b', hb⟩ := fromBonds_some h b
    unfold fromL
    split
    · exact ⟨_, by rw [hs]; rfl⟩
    · exact ⟨_, by rw [hs, hf, hb]; rfl⟩

theorem fromForks_some {axe : Nat} (h : 2 ≤ axe) : ∀ f : List ((Nat × Lazy S) × (Nat × Lazy S)),
    ∃ f', fromForks axe f = some f'
  | [] => ⟨[], by unfold fromForks; rfl⟩
  | ((oy, y), (on, n)) :: rest => by
    obtain ⟨y', hy⟩ := fromL_some h y
    obtain ⟨n', hn⟩ := fromL_some h n
    obtain ⟨r, hr⟩ := fromForks_some h rest
    exact ⟨_, by unfold fromForks; rw [hy, hn, hr]; rfl⟩

theorem fromBonds_some {axe : Nat} (h : 2 ≤ axe) : ∀ b : List (Nat × Lazy S), ∃ b', fromBonds axe b = some b'
  | [] => ⟨[], by unfold fromBonds; rfl⟩
  | (o, l) :: rest => by
    obtain ⟨l', hl⟩ := fromL_some h l
    obtain ⟨r, hr⟩ := fromBonds_some h rest
    exact ⟨_, by unfold fromBonds; rw [hl, hr]; rfl⟩
end

/-- `+simple-next` returns from every state. -/
theorem simpleNextL_some (goal : CGoalL S) (g : Gen Map) : ∃ nex g', (simpleNextL goal : CM Map (NextL S)) g = some (nex, g') := by
  cases goal <;> exact ⟨_, _, rfl⟩

/-- **`[0 axe]` returns from every state and goal, at every axis** (`run` has no assert of its
own there: `+bomb` at axis `0`, `+simple-next`, and `+from` at an axis of at least `2`). -/
theorem run_n0_some [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool)
    (sup : Option Nomm) (ax : Nat) (goal : CGoalL S) (region : List Nat) (g : Gen Map) :
    ∃ nex g', runLCHR (S := S) env snd mono sup (Nomm.n0 ax) goal region g = some (nex, g') := by
  unfold runLCHR runLCHG runLCX
  by_cases h0 : ax = 0
  · rw [if_pos h0]; exact ⟨_, _, rfl⟩
  · rw [if_neg h0]
    obtain ⟨nex, g', e⟩ := simpleNextL_some (Map := Map) goal g
    by_cases h1 : ax = 1
    · exact ⟨nex, g', by rw [bind_apply, e]; simp [h1, pure_apply]⟩
    · obtain ⟨l', hl⟩ := fromL_some (S := S) (axe := ax) (by omega) nex.laz
      exact ⟨⟨l', nex.th⟩, g', by rw [bind_apply, e]; simp [h1, hl, pure_apply]⟩

/-! ## A cause the map did not have: a callee's need that `+need-ord-alloc-regs` rejects -/

/-- `+need-ord-alloc-regs` crashes on `[[%none ~] [%none ~]]` (the Hoon's `?<`). -/
theorem needOrdAllocRegs_bad (g : Gen Map) :
    (needOrdAllocRegs (NeedOrd.pair NeedOrd.none NeedOrd.none) : CM Map Need) g = Option.none := rfl

/-- **A direct call whose callee's need is `[[%none ~] [%none ~]]` crashes at once**, under
`%done`, at both `mono`, with no memo key and (at `mono` `|`) `sof` false.  The environment's
`need` is free in `MonoRunTotal` up to K's record, and no field of the record excludes such a
need: it has to come from a state invariant of the cache (every need `+callee-need` hands out was
allocated once, at its own compile). -/
theorem call_unalloc [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool)
    (sup : Option Nomm) (p q : Nomm) (b : Bell) (region : List Nat) (g : Gen Map)
    (hn : env.need b = some (NeedOrd.pair NeedOrd.none NeedOrd.none))
    (hs : env.sof (made p sup) p q b (NeedOrd.pair NeedOrd.none NeedOrd.none) = false) :
    runLCHR (S := S) env snd mono sup (Nomm.n2 p q (some (b, Option.none))) CGoalL.done region g = Option.none := by
  unfold runLCHR runLCHG runLCX
  cases mono with
  | true => simp only [callLMR, callDMR, memoNeed_none, hn, bind_apply, needOrdAllocRegs_bad, Option.bind_none]
  | false =>
    simp only [callLMR, callLR, memoNeed_none, hn, Option.isNone_none, Bool.true_and, hs, Bool.false_eq_true,
      if_false, bind_apply, needOrdAllocRegs_bad, Option.bind_none]

end Comp
end SkaModel
end Formalization
