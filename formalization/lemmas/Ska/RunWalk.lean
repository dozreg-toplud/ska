import lemmas.Ska.ArmWalkPost

/-!
# One walk of the fork-free run (track M56)

`walk_run`: a step predicate `P E` (`ArmWalkNeed.lean`) with the laws of the need loops (`QuietSteps`), `+emit` and
`get`, at the label set `fun _ => True`, holds of every run of the fork-free model `run` (`CompModel.lean`): ONE
induction over the nomm.  Its helpers are walked here once: `+simple-next`, `+bomb`, the two blocks of `%done`,
`+forl`, `+past`, `+split`, `+into`, `+copy`, `+mede`, `+collapse-lazy-atom` (their need loops by `qs_*` of
`ArmWalkPost.lean`).  Instances: `up_run` (`GenUp.lean`), `kt_run` (`CompTagKeep.lean`), `kc_run` (`CompCond.lean`),
which were three copies of this walk.  The walk of the run with calls and hints, `runLCX`, is `RunWalkLC.lean`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

set_option hygiene false in
/-- One step of `walk_run`: a law, a need loop, a helper, the induction hypothesis, a bind, a split. -/
local macro "walk0_step" : tactic => `(tactic| first
  | with_reducible_and_instances first
    | exact ihp _ | exact ihq _
    | exact C.fail | exact C.pure _ | exact C.re | exact C.addOps _ trivial | exact hemit _ | exact hget
    | exact qs_splitSure C _ trivial | exact qs_intoSure C _ _ trivial | exact qs_copyNeed C _ _ _
    | exact qs_sureRequireLook C _ | exact qs_crashNeed C _ _ trivial | exact qs_medeLoop C trivial _ _
    | exact hsimple _ | exact hbomb _ | exact hdone | exact hforl _ _ | exact hpast _ _ _ | exact hsplit _
    | exact hinto _ _ | exact hcopy _ _ | exact hmede _ _ _ | exact hcollapse _
    | apply C.bind
  | split | intro _)

/-- **One walk of the fork-free run**: `P` with the laws of the need loops, `+emit` and `get` holds of `run` on every
nomm and goal. -/
theorem walk_run {P : (Nat → Prop) → (α : Type) → CM Map α → Prop} (C : QuietSteps P)
    (hemit : ∀ b, P (fun _ => True) Nat (emit b)) (hget : P (fun _ => True) (Gen Map) get) :
    ∀ (n : Nomm) (goal : CGoal S), P (fun _ => True) (Next S) (run n goal) := by
  have hsimple : ∀ goal : CGoal S, P (fun _ => True) _ (simpleNext goal) := fun _ => by unfold simpleNext; repeat walk0_step
  have hbomb : ∀ miss, P (fun _ => True) (Next S) (bomb miss) := fun _ => by unfold bomb; repeat walk0_step
  have hdone : P (fun _ => True) (Nat × Nat) doneBlocks := by unfold doneBlocks; repeat walk0_step
  have hforl : ∀ r o, P (fun _ => True) (Nat × Nat) (forl r o) := fun _ _ => by unfold forl; repeat walk0_step
  have hpast : ∀ cod (nex : Next S) nom, P (fun _ => True) _ (past cod nex nom) := fun _ _ _ => by
    unfold past; repeat walk0_step
  have hsplit : ∀ nex : Next S, P (fun _ => True) _ (split nex) := fun _ => by unfold split; repeat walk0_step
  have hinto : ∀ (nex : Next S) axe, P (fun _ => True) _ (into nex axe) := fun _ _ => by unfold into; repeat walk0_step
  have hcopy : ∀ (first : Next S) second, P (fun _ => True) _ (copy first second) := fun _ _ => by
    unfold copy copyLazy; repeat walk0_step
  have hmede : ∀ th som (laz : Sure S), P (fun _ => True) _ (mede th som laz) := fun _ _ _ => by
    unfold mede; repeat walk0_step
  have hcollapse : ∀ nex : Next S, P (fun _ => True) _ (collapseLazyAtom nex) := fun _ => by
    unfold collapseLazyAtom; repeat walk0_step
  intro n
  induction n with
  | n0 _ | n1 _ | n3 p ihp | n4 p ihp | cons p q ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq | n10 _ p q ihp ihq =>
    intro goal; simp only [run]; repeat walk0_step
  | _ => intro goal; simp only [run]; exact C.fail

end Comp
end SkaModel
end Formalization
