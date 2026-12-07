import lemmas.Ska.DownParTree

/-!
# A witness: `hsimpleNext` is FALSE at `DI` as stated (track C10)

A rider of a `%done` goal has no root label (`gTgts CGoalL.done = []`), so `DI` bounds nothing of its
root.  `+simple-next` on `%done` makes a `%next` goal at the fresh `don` block, and the riders' roots move
there, where `DI.vlt` needs them below `re`.  `hleaf` (at `n0 1` on `%done`: `+simple-next`, then the
need as it is) and `hjoin` (the third element's goal `%done`, its riders moved to `y` and `n`) fail the
same way.  The fix is one field of `DI`: every rider's root registers are below `re` (report
`track-C10.md`, section 7).

* **`not_simpleNext_DI`**: the premise `hsimpleNext` of `kuStepsGS_of` fails at `DI`, at the start state
  `gen0` with one rider `this (re + 1)` on the `%done` goal.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`hsimpleNext` is FALSE at `DI` as stated** (any `S`, `Map`; ghost `Unit`). -/
theorem not_simpleNext_DI :
    ¬ ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : Unit) (Gs : List (GEl S Unit)), GoalJ NoA goal →
      ∀ (s : GenSf Map) x s', LG goal s.g → liftS (simpleNextL goal) s = some (x, s') →
      DI ((goal, R, γ) :: Gs) s → GXl s.g.re (sarG goal) → DI ((x.goal, R, γ) :: Gs) s' := by
  intro H
  let s : GenSf Map := GenSf.ofGen gen0
  let r : Lazy S := ofSure ⟨Need.this (s.g.re + 1), HoonSet.empty⟩
  have D : DI ((((CGoalL.done : CGoalL S)), [r], ()) :: []) s := by
    refine (di_gen0 (S := S) (Map := Map) ()).subEl (fun e' he' z q hw => ?_) (fun e' he' laz th hg => ?_)
    · rcases List.mem_singleton.mp he' with rfl
      obtain ⟨p, hp, -⟩ := hw
      simp [elEs, gTree, riderEs, gTgts, r, entries_ofSure] at hp
    · rcases List.mem_singleton.mp he' with rfl
      cases hg
  have e : liftS (simpleNextL (CGoalL.done : CGoalL S)) s =
      some (⟨ofSure (lazyReg s.g.re), jmp0 s.g.bo⟩,
        ⟨({ s.g with re := s.g.re + 1 } : Comp.Gen Map).emitted ⟨[], [], Termin.don s.g.re⟩, s.soft⟩) := by
    simp only [liftS, simpleNextL_done]; rfl
  have D' := H CGoalL.done [r] () [] goalJ_done s _ _ trivial e D ⟨List.nodup_nil, fun _ h => absurd h List.not_mem_nil⟩
  have hq := D'.vlt s.g.bo (s.g.re + 1)
    (Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., ⟨(s.g.bo, r), by simp [elEs, riderEs, gTgts, NextL.goal, jmp0], rfl,
      List.mem_singleton_self _⟩⟩))
  exact absurd hq (Nat.lt_irrefl _)

#check @not_simpleNext_DI

end Raw
end SkaModel
end Formalization
