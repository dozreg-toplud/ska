import lemmas.Ska.RunShape
import lemmas.Ska.CollapseRel

/-! # `+run-shape` only adds NEW identifiers to `sofs` (track M5)

`+run-shape` (lines 4405 to 4590) marks a soft bond by a fresh identifier: `=^ i gen id` then
`sofs.gen (~(put in sofs.gen) i)` (4474 to 4475, and 4572 to 4573 for a `%mean`).  So a run does
not lower `id-gen` and does not change `sofs` below the `id-gen` it started from: `SoLe st st'`.
`SoUp m`: every answer of the step `m` has it.  **`runShape_up`**: every run of `runShape` is
`SoUp`, on every nomm (hints and `%6` under `%next` included), goal and `sup`.

The simulation of `+run` by `+run-shape` (`Ska/CollapseRun.lean`) needs it at `%6`: `+run-shape`
tests `+laze-big` BEFORE it runs the test of the `%6`, `+run` tests `+lazy-big` of `+soft-less`
AFTER (lines 4170 to 4183), and the soft calls of the test are new. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

variable {S : Type} [HoonSet S]

/-- `st'` comes after `st`: `id-gen` is not lower, `sofs` is the same below the old `id-gen`. -/
def SoLe (st st' : RSt S) : Prop := st.idg ≤ st'.idg ∧ ∀ i, i < st.idg → sofsHas st'.sofs i = sofsHas st.sofs i

theorem SoLe.refl (st : RSt S) : SoLe st st := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem SoLe.trans {st st1 st2 : RSt S} (h1 : SoLe st st1) (h2 : SoLe st1 st2) : SoLe st st2 :=
  ⟨Nat.le_trans h1.1 h2.1, fun i hi => (h2.2 i (Nat.lt_of_lt_of_le hi h1.1)).trans (h1.2 i hi)⟩

/-- `(~(has in (~(put in sofs) i)) j)`. -/
theorem sofsHas_put (s : S) (i j : Nat) : sofsHas (HoonSet.put s i) j = (decide (j = i) || sofsHas s j) := by
  simp only [sofsHas, List.contains_eq_mem]
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, Bool.or_eq_true]
  exact HoonSet.mem_put s i j

/-- A step of `+run-shape` that only adds new identifiers. -/
structure SoUp {α : Type} (m : SM S α) : Prop where
  le : ∀ st a st', m st = some (a, st') → SoLe st st'

theorem SoUp.pure {α : Type} (a : α) : SoUp (pure a : SM S α) := ⟨fun st a' st' h => by cases st_pure h; exact SoLe.refl _⟩

theorem SoUp.crash {α : Type} : SoUp (fun _ => Option.none : SM S α) := ⟨fun st a st' h => by cases h⟩

theorem SoUp.bind {α β : Type} {m : SM S α} {f : α → SM S β} (hm : SoUp m) (hf : ∀ a, SoUp (f a)) : SoUp (m >>= f) :=
  ⟨fun st b st' h => by
    obtain ⟨a, s1, e1, e2⟩ := st_bind h
    exact (hm.le _ _ _ e1).trans ((hf a).le _ _ _ e2)⟩

theorem soUp_shLift {α : Type} (o : Option α) : SoUp (shLiftS o : SM S α) := ⟨fun st a st' h => by
  simp only [shLiftS] at h
  obtain ⟨a', -, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  exact SoLe.refl _⟩

theorem soUp_id : SoUp (idS : SM S Nat) := ⟨fun st a st' h => by
  cases h
  exact ⟨Nat.le_succ _, fun _ _ => rfl⟩⟩

theorem soUp_get : SoUp (get : SM S (RSt S)) := ⟨fun st a st' h => by cases h; exact SoLe.refl _⟩

/-- **A new soft identifier**: `=^ i gen id`, then `(~(put in sofs.gen) i)`. -/
theorem soUp_idPut {α : Type} {k : Nat → SM S α} (hk : ∀ i, SoUp (k i)) :
    SoUp (do let i ← idS; putSofs i; k i : SM S α) := ⟨fun st a st' h => by
  obtain ⟨i, s1, e1, h⟩ := st_bind h
  obtain ⟨u, s2, e2, h⟩ := st_bind h
  cases e1
  cases e2
  refine SoLe.trans ⟨Nat.le_succ _, fun j hj => ?_⟩ ((hk _).le _ _ _ h)
  show sofsHas (HoonSet.put st.sofs st.idg) j = sofsHas st.sofs j
  rw [sofsHas_put, decide_eq_false (Nat.ne_of_lt hj), Bool.false_or]⟩

/-- Take a goal `SoUp m` apart along the binds, the `if`s and the matches of `m`. -/
macro "so_up" : tactic => `(tactic| repeat' first
  | exact SoUp.pure _ | exact SoUp.crash | exact soUp_id | exact soUp_shLift _ | exact soUp_get
  | assumption
  | apply soUp_idPut | apply SoUp.bind
  | intro _ | split)

mutual
theorem soUp_lazeBranch : ∀ (l : Laze S), SoUp (lazeBranch l)
  | Laze.mk s f b => by
    simp only [lazeBranch]
    exact SoUp.bind (soUp_branchF f) (fun _ => SoUp.bind (soUp_branchB b) (fun _ => SoUp.pure _))
theorem soUp_branchF : ∀ (f : List ((Nat × Laze S) × (Nat × Laze S))), SoUp (branchF f)
  | [] => by simp only [branchF]; exact SoUp.pure _
  | ((_, y), (_, n)) :: rest => by
    simp only [branchF]
    have hy := soUp_lazeBranch y
    have hn := soUp_lazeBranch n
    have hr := soUp_branchF rest
    so_up
theorem soUp_branchB : ∀ (b : List (Nat × Laze S)), SoUp (branchB b)
  | [] => by simp only [branchB]; exact SoUp.pure _
  | (_, l) :: rest => by
    simp only [branchB]
    have hl := soUp_lazeBranch l
    have hr := soUp_branchB rest
    so_up
end

theorem soUp_lazeSect (l0 l1 : Laze S) : SoUp (lazeSect l0 l1) := by
  unfold lazeSect
  so_up

theorem soUp_lazePast (env : ShapeEnv) (laz : Laze S) (nom : Nomm) : SoUp (lazePast env laz nom) := by
  unfold lazePast
  so_up

theorem soUp_lazePastIf (env : ShapeEnv) (laz : Laze S) (nom : Nomm) : SoUp (lazePastIf env laz nom) := by
  unfold lazePastIf
  so_up

theorem soUp_sixBranch (env : ShapeEnv) {rp rq rr : GoalS S → SM S (Laze S)} (hp : ∀ g, SoUp (rp g))
    (hq : ∀ g, SoUp (rq g)) (hr : ∀ g, SoUp (rr g)) (p : Nomm) (gb : GoalS S) : SoUp (sixBranch env rp rq rr p gb) := by
  unfold sixBranch
  have h1 := hr gb
  have h2 := hq gb
  have h3 := hp GoalS.pick
  have h4 := soUp_lazeSect (S := S)
  so_up
  all_goals first | exact h4 _ _ | skip

theorem soUp_sixFork (env : ShapeEnv) {rp rq rr : GoalS S → SM S (Laze S)} (hp : ∀ g, SoUp (rp g))
    (hq : ∀ g, SoUp (rq g)) (hr : ∀ g, SoUp (rr g)) (p : Nomm) (laz : Laze S) : SoUp (sixFork env rp rq rr p laz) := by
  unfold sixFork
  have h0 := soUp_lazeBranch laz
  have h3 := hp (GoalS.next thisL)
  have h4 := soUp_lazeSect (S := S)
  so_up
  all_goals first | exact h4 _ _ | exact hq _ | exact hr _ | skip

theorem soUp_sixShape (env : ShapeEnv) {rp rq rr : GoalS S → SM S (Laze S)} (hp : ∀ g, SoUp (rp g))
    (hq : ∀ g, SoUp (rq g)) (hr : ∀ g, SoUp (rr g)) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Laze S), SoUp (sixShape env rp rq rr p q r fuel laz)
  | 0, _ => by simp only [sixShape]; exact SoUp.crash
  | fuel + 1, laz => by
    simp only [sixShape]
    have ih := soUp_sixShape env hp hq hr p q r fuel
    have hf := soUp_sixFork env hp hq hr p laz
    have hb := soUp_sixBranch env hp hq hr p
    so_up
    all_goals first | exact ih _ | exact hb _ | exact hp _ | exact hq _ | exact hr _ | exact soUp_lazeSect _ _ | skip

/-- **Every run of `+run-shape` only adds new identifiers to `sofs`.** -/
theorem runShape_up (env : ShapeEnv) : ∀ (n : Nomm) (sup : Option Nomm) (goal : GoalS S), SoUp (runShape env sup n goal) := by
  intro n
  induction n with
  | n0 a => intro sup goal; simp only [runShape]; so_up
  | n1 k => intro sup goal; simp only [runShape]; so_up
  | cons p q ihp ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePast (S := S) env
    unfold consNext
    so_up
    all_goals first | exact ihp _ _ | exact ihq _ _ | exact hl _ _ | skip
  | n2 p q info ihp ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePast (S := S) env
    so_up
    all_goals first | exact ihp _ _ | exact ihq _ _ | exact hl _ _ | skip
  | n3 p ihp => intro sup goal; simp only [runShape]; so_up; all_goals first | exact ihp _ _ | skip
  | n4 p ihp => intro sup goal; simp only [runShape]; exact ihp _ _
  | n5 p q ihp ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePast (S := S) env
    so_up
    all_goals first | exact ihp _ _ | exact ihq _ _ | exact hl _ _ | skip
  | n6 p q r ihp ihq ihr =>
    intro sup goal
    simp only [runShape]
    split
    · exact soUp_sixShape env (ihp sup) (ihq sup) (ihr sup) p q r _ _
    · exact soUp_sixBranch env (ihp sup) (ihq sup) (ihr sup) p _
  | n7 p q ihp ihq =>
    intro sup goal
    simp only [runShape]
    exact SoUp.bind (ihq _ _) (fun _ => ihp _ _)
  | n10 a v q ihv ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePast (S := S) env
    so_up
    all_goals first | exact ihv _ _ | exact ihq _ _ | exact hl _ _ | skip
  | n11s tag q body ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePastIf (S := S) env
    so_up
    all_goals first | exact ihq _ _ | exact hl _ _ | skip
  | n11d tag h q body ihh ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePast (S := S) env
    have hl2 := soUp_lazePastIf (S := S) env
    so_up
    all_goals first | exact ihh _ _ | exact ihq _ _ | exact hl _ _ | exact hl2 _ _ | skip
  | n12 p q ihp ihq =>
    intro sup goal
    simp only [runShape]
    have hl := soUp_lazePast (S := S) env
    so_up
    all_goals first | exact ihp _ _ | exact ihq _ _ | exact hl _ _ | skip
  | mean p b q body k ihp ihq =>
    intro sup goal
    simp only [runShape]
    have hl2 := soUp_lazePastIf (S := S) env
    so_up
    all_goals first | exact ihp _ _ | exact ihq _ _ | exact hl2 _ _ | skip

end Comp
end SkaModel
end Formalization
