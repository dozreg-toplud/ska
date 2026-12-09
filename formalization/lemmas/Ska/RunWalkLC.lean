import lemmas.Ska.CompRunLC

/-!
# One walk of the run with calls and hints (track M56)

`walk_runLCX`: a predicate `P` of computations of `CM` that holds of `pure`, a crash and every helper the cases of
`runLCX env call hint` (`CompRunLC.lean`) call, and is closed under bind, holds of every run of `runLCX env call hint`
whose call law keeps it (and, at a hint law `some`, whose hint helpers keep it): ONE induction over the nomm, for the
seven runs of `CM` (`runLC`, `runLCM`, `runLCMR`, `runLCH`, `runLCHR` and the two generics are abbrevs of `runLCX`).

* The obligations, one per helper the cases call: `+re`, `+emit`, `+set-tag`, `liftO`, `+split`, `+into`, `+copy`,
  `+mede`, `+collapse-lazy-atom`, `+lazy-shut`, the phases of `%6` under `%next` (`sixNextLC`, at any runs of the
  three branches that keep `P`), the call law at `%2` (at any runs of `p` and `q` that keep `P`), and at a hint law
  `some` `+need-ord-alloc-regs` and `+kerf`.
* Walked here: `+simple-next`, `+bomb`, the two blocks of `%done`, `+forl`, `+past`, `+past-if`, `+lazy-bound`.

Instances: `up_runLCAll` (`Compiler/CompRunTags.lean`), whose class-free statement gives `up_runLC` (plain class) and
`up_runLC6` (`CompRunTagsSix.lean`, the class with `%6`).  The fork-free model `run` has its own walk, `RunWalk.lean`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

set_option hygiene false in
/-- One step of `walk_runLCX`: an obligation, a walked helper, the induction hypothesis, a bind, a split. -/
local macro "walk_step" : tactic => `(tactic| first
  | with_reducible_and_instances first
    | exact ihp _ _ _ | exact ihq _ _ _ | exact ihr _ _ _
    | exact hsix _ _ _ _ (fun _ _ => ihp _ _ _) (fun _ _ => ihq _ _ _) (fun _ _ => ihr _ _ _) _ _ _ _ _ _ _
    | exact hcall _ _ (fun _ _ => ihp _ _ _) (fun _ _ => ihq _ _ _) _ _ _ _ _ _
    | exact hfail | exact hpure _ | exact hre | exact hemit _ | exact hsetTag _ _ | exact hliftO _
    | exact hsplitL _ | exact hintoL _ _ | exact hcopyL _ _ | exact hmedeL _ _ _ | exact hcollapse _
    | exact hshut _ _ | exact hsimple _ | exact hbomb _ | exact hdone | exact hforl _ _ | exact hpast _ _ _ _
    | exact hpastIf _ _ _ _ | exact hbound _ _ | exact hnoar _ | exact hkerf _
    | apply hbind
  | split | intro _)

/-- **One walk of the run**: a predicate of computations closed under bind that holds of a crash and of the helpers
holds of `runLCX env call hint` on every nomm, `sup`, goal and region. -/
theorem walk_runLCX (env : CallEnv)
    (call : (CGoalL S → List Nat → CM Map (NextL S)) → (CGoalL S → List Nat → CM Map (NextL S)) → Nomm → Nomm →
      Option (Bell × Option Noun) → Option Nomm → CGoalL S → List Nat → CM Map (NextL S))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) {P : ∀ {α : Type}, CM Map α → Prop}
    (hpure : ∀ {α : Type} (a : α), P (pure a : CM Map α))
    (hbind : ∀ {α β : Type} {m : CM Map α} {f : α → CM Map β}, P m → (∀ a, P (f a)) → P (m >>= f))
    (hfail : ∀ {α : Type}, P (fun _ => Option.none : CM Map α))
    (hre : P (re : CM Map Nat)) (hemit : ∀ b, P (emit b : CM Map Nat))
    (hsetTag : ∀ o region, P (setTag o region : CM Map Unit)) (hliftO : ∀ {α : Type} (x : Option α), P (liftO x : CM Map α))
    (hsplitL : ∀ nex : NextL S, P (splitL nex)) (hintoL : ∀ (nex : NextL S) axe, P (intoL nex axe))
    (hcopyL : ∀ (first : NextL S) second, P (copyL first second)) (hmedeL : ∀ th som (laz : Lazy S), P (medeL th som laz))
    (hcollapse : ∀ nex : NextL S, P (collapseLazyAtomL nex)) (hshut : ∀ o (laz : Lazy S), P (lazyShut o laz))
    (hsix : ∀ cod (rp rq rr : CGoalL S → List Nat → CM Map (NextL S)), (∀ g r, P (rp g r)) → (∀ g r, P (rq g r)) →
      (∀ g r, P (rr g r)) → ∀ p q r fuel laz th region, P (sixNextLC cod rp rq rr p q r fuel laz th region))
    (hcall : ∀ rp rq : CGoalL S → List Nat → CM Map (NextL S), (∀ g r, P (rp g r)) → (∀ g r, P (rq g r)) →
      ∀ p q info sup goal region, P (call rp rq p q info sup goal region))
    (hhint : ∀ snd mono, hint = some (snd, mono) → (∀ ord, P (needOrdAllocRegs ord : CM Map Need)) ∧
      ∀ nex : NextL S, P (kerf nex)) :
    ∀ (n : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat), P (runLCX env call hint sup n goal region) := by
  have hsimple : ∀ goal : CGoalL S, P (simpleNextL goal) := fun goal => by unfold simpleNextL; repeat walk_step
  have hbomb : ∀ miss, P (bombL (S := S) miss : CM Map (NextL S)) := fun _ => by unfold bombL; repeat walk_step
  have hdone : P (doneBlocks : CM Map (Nat × Nat)) := by unfold doneBlocks; repeat walk_step
  have hforl : ∀ r o, P (forl r o : CM Map (Nat × Nat)) := fun _ _ => by unfold forl; repeat walk_step
  have hpast : ∀ cod (nex : NextL S) nom region, P (pastL cod nex nom region) := fun _ _ _ _ => by
    unfold pastL; repeat walk_step
  have hpastIf : ∀ snd (nex : NextL S) nom region, P (pastIfL snd nex nom region) := fun _ _ _ _ => by
    unfold pastIfL; repeat walk_step
  have hbound : ∀ (nex : NextL S) region, P (lazyBound nex region) := fun _ _ => by unfold lazyBound; repeat walk_step
  intro n
  induction n with
  | n11s _ q _ ihq | n11d _ p q _ ihp ihq | n12 p q ihp ihq | mean p _ q _ _ ihp ihq =>
    intro sup goal region
    rcases hint with _ | ⟨snd, mono⟩
    · exact hfail
    · obtain ⟨hnoar, hkerf⟩ := hhint snd mono rfl
      simp only [runLCX]; repeat walk_step
  | n6 p q r ihp ihq ihr => intro sup goal region; cases goal <;> simp only [runLCX] <;> repeat walk_step
  | n0 _ | n1 _ | n3 p ihp | n4 p ihp | cons p q ihp ihq | n2 p q _ ihp ihq | n5 p q ihp ihq | n7 p q ihp ihq
    | n10 _ p q ihp ihq => intro sup goal region; simp only [runLCX]; repeat walk_step

end Comp
end SkaModel
end Formalization
