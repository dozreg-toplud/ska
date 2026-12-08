import lemmas.Ska.DFEndTail

/-! # `DFG` through `leaf` (track O51u, first part)

The field `leaf` runs `%0 ax` at any goal or `%1 k` at a goal with no tree.  Here `%0 ax` with `ax ≠ 0`:
`+simple-next` (`dfG_simpleNext`), then the axis's subtree of the goal's lazy (`fromL`, the tree registers per label
kept: `dfG_fromL`).  OPEN: `%0 0` and `%1 k` at `%done` (a bomb block, an `imm` block after `+re`: `dfGS_tail` with
`sur := bunt`, its record `TailRun` NOT executed at those sites), `%1 k` at `%pick` (one target dropped, no block). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`leaf` at `%0 ax`, `ax ≠ 0`, keeps `DFG`** (track O51u): `dfG_simpleNext` (its premises: no rider at
`%done`, the targets entries, the soft entries' structural facts at `%done`), then `dfG_fromL` unless `ax = 1`. -/
theorem dfG_leafAxis [MapKeys Map] {Γ : Type} (env : CallEnv) (sup : Option Nomm) (ax : Nat) (goal : CGoalL S)
    (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hax : ax ≠ 0) (hg : GoalJ NoA goal)
    (s : GenSf Map) (x : NextL S) (s' : GenSf Map)
    (e : liftS (runLC env sup (Nomm.n0 ax) goal region : CM Map (NextL S)) s = some (x, s'))
    (D : DFG ((goal, R, γ) :: Gs) s) (St : DFSide ((goal, R, γ) :: Gs) s) (hR : goal = CGoalL.done → R = [])
    (hent : ∀ t ∈ gTgts goal, GEntry s.g.blocks ((goal, R, γ) :: Gs) t)
    (hss : goal = CGoalL.done → ∀ p c, HoonMap.get s.soft p = some c → ∃ t, SoftSese s.g.blocks t p c) :
    DFG ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  simp only [runLC, hax, if_false] at e'
  obtain ⟨nex, g1, e1, e2⟩ := bind_some e'
  have e1' : liftS (simpleNextL goal : CM Map (NextL S)) s = some (nex, ⟨g1, s.soft⟩) := by
    unfold liftS; rw [e1]; rfl
  have D1 := dfG_simpleNext goal R γ Gs hg s nex ⟨g1, s.soft⟩ e1' D St hR hent hss
  by_cases h1 : ax = 1
  · simp only [h1, if_true, pure, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    exact D1
  · simp only [h1, if_false] at e2
    cases hf : fromL ax nex.laz with
    | none => rw [hf] at e2; cases e2
    | some laz =>
      rw [hf] at e2
      simp only [pure, Option.some.injEq, Prod.mk.injEq] at e2
      obtain ⟨rfl, rfl⟩ := e2
      exact dfG_fromL (th := nex.th) hf D1

#check @dfG_leafAxis
#print axioms dfG_leafAxis

end Raw
end SkaModel
end Formalization
