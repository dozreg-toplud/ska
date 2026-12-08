import lemmas.Ska.CompGenPlaceInd

/-!
# The places at run level: every run of `runLC` on `shapeDeep` with cold tests (track B18)

The case helpers of the induction (`postPL_of_goal`, `simpleNextL_goal`, `postPL_of_sure`, `bombL_post`,
`sureOrRun_hm`).  NOT HERE YET: the induction `runPL_runLC` itself (a draft that does not build yet:
`scratch-2026-12-07/track-b1/b18/CompGenPlaceTop-wip.lean`, README Gaps 37).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A tree of the goal's labels, placed by the goal's ghost. -/
theorem postPL_of_goal {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} {l : Lazy S}
    (hP : PlacedL P [] l) (hn : (labsOf l).Nodup) (hl : ∀ x ∈ labsOf l, x ∈ goalLabs goal)
    (hf : l.fork ≠ [] → goalRF goal = true) : PostPL P b goal nm l :=
  ⟨hn, fun z hz _ => hP z hz, fun x hx _ => hl x hx, fun h => Or.inl (hf h)⟩

theorem simpleNextL_goal {P : Nat → Place} {b : Nat} {goal : CGoalL S} {g g1 : Gen Map} {nx : NextL S}
    (e : (simpleNextL goal : CM Map (NextL S)) g = some (nx, g1)) (hG : GoalPL P b goal) :
    PlacedL P [] nx.laz ∧ (labsOf nx.laz).Nodup ∧ (∀ x ∈ labsOf nx.laz, x ∈ goalLabs goal) ∧
      (nx.laz.fork ≠ [] → goalRF goal = true) := by
  have sure : ∀ (s : Sure S), PlacedL P [] (ofSure s) ∧ (labsOf (ofSure s)).Nodup ∧
      (∀ x ∈ labsOf (ofSure s), x ∈ goalLabs goal) ∧ ((ofSure s).fork ≠ [] → goalRF goal = true) := fun s =>
    ⟨placed_ofSure _ _, by rw [labsOf_ofSure]; exact List.nodup_nil, by simp [labsOf_ofSure],
      fun h => absurd (fork_ofSure s) h⟩
  unfold simpleNextL at e
  cases goal with
  | next laz th =>
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨hG.2.2, hG.1, fun x hx => hx, fun h => goalRF_next.mpr h⟩
  | done =>
    obtain ⟨r, g2, e2, f2⟩ := bind_some e
    obtain ⟨o, g3, e3, f3⟩ := bind_some f2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f3
    obtain ⟨rfl, rfl⟩ := f3
    exact sure _
  | pick z o =>
    obtain ⟨r, g2, e2, f2⟩ := bind_some e
    obtain ⟨o', g3, e3, f3⟩ := bind_some f2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f3
    obtain ⟨rfl, rfl⟩ := f3
    exact sure _

theorem postPL_of_sure {rp : CGoalL S → List Nat → CM Map (NextL S)} {p nm : Nomm} (hp : RunPL p rp)
    {s : Sure S} {th : Jmp} {region : List Nat} {g1 g' : Gen Map} {nex : NextL S} {P : Nat → Place} {b : Nat}
    {goal : CGoalL S} (hb : b ≤ g1.bo) (hsix : sixCount p ≠ 0 → sixCount nm ≠ 0)
    (e : rp (CGoalL.next (ofSure s) th) region g1 = some (nex, g')) : PostPL P b goal nm nex.laz :=
  let ⟨n, f, r⟩ := hp.sure e
  postPL_fresh n (fun x hx => Nat.le_trans hb (f x hx)) (fun h => Or.inr (hsix (r h)))

theorem bombL_post {P : Nat → Place} {b : Nat} {goal : CGoalL S} {nm : Nomm} {miss : Option Nat} {g g' : Gen Map}
    {nex : NextL S} (e : (bombL miss : CM Map (NextL S)) g = some (nex, g')) : PostPL P b goal nm nex.laz := by
  unfold bombL at e
  obtain ⟨o, g1, e1, f1⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at f1
  obtain ⟨rfl, rfl⟩ := f1
  exact postPL_ofSure _

theorem sureOrRun_hm {rq : CGoalL S → List Nat → CM Map (NextL S)} {q nm : Nomm} (hq : RunPL q rq) (jq : RunJO rq)
    (hsix : sixCount q ≠ 0 → sixCount nm ≠ 0) {c : Bool} {th th' : Jmp} {region : List Nat} {g0 : Gen Map} :
    ∀ nex2 g1, (if c = true then pure ⟨ofSure Sure.bunt, th⟩ else rq (CGoalL.next (ofSure Sure.bunt) th') region :
      CM Map (NextL S)) g0 = some (nex2, g1) → g0.bo ≤ g1.bo ∧ FreshIn nex2.laz g0.bo g1.bo ∧
      (nex2.laz.fork ≠ [] → sixCount nm ≠ 0) := fun nex2 g1 e => by
  split at e
  · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨Nat.le_refl _, freshIn_ofSure _ _ _, fun h => absurd (fork_ofSure _) h⟩
  · exact sureRun_hm hq jq hsix _ _ e

#check @postPL_of_goal
#check @simpleNextL_goal
#check @sureOrRun_hm

end Comp
end SkaModel
end Formalization
