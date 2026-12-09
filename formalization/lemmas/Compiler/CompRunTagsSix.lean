import lemmas.Compiler.CompRunTags
import lemmas.Compiler.CompRunAllSix

/-!
# The counters, the mode and the tags on the class with `%6`

`up_runLC6`: every run of `SixOk` goes up the order (`UpM`, `Ska/GenUp.lean`: the counters grow,
the mode and the tags stay), as `up_runLC` on the plain class.  The four phases of
`%6` under `%next` (`sixNextLC` and its fuel: `+leap` then phase L with
`copyAll`, `+kerf` of phase K, `sixNextForkC` with `+fork`, `sixNextSimpleC`
with `+fork-sure`, `+sect`, `+past-fork`, `+lazy-shut`), and the case under
`%done` and `%pick`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

theorem up_lazyShut (o : Nat) (laz : Lazy CSet) : UpM (lazyShut o laz : CM (TreapMap mugF) (Lazy CSet)) := by
  unfold lazyShut
  exact UpM.ite' _ (UpM.pure' _) (UpM.bind' (up_kern _ _) fun _ => UpM.pure' _)

theorem up_copyAll : ∀ (nex : NextL CSet) (bys : List (Lazy CSet)),
    UpM (copyAll nex bys : CM (TreapMap mugF) (NextL CSet))
  | nex, [] => by simp only [copyAll]; exact UpM.pure' _
  | nex, b :: rest => by simp only [copyAll]; exact UpM.bind' (up_copyL _ _) fun n => up_copyAll n rest

section
variable {rp rq rr : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)}
  (hp : ∀ g r, UpM (rp g r)) (hq : ∀ g r, UpM (rq g r)) (hr : ∀ g r, UpM (rr g r))
include hp hq hr

/-- Phase S under `%next`. -/
theorem up_sixNextSimpleC (cod : Bell → Option Bool) (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    UpM (sixNextSimpleC cod rp rq rr p laz th region) := by
  unfold sixNextSimpleC
  refine UpM.bind' UpM.oo' fun o0 => UpM.bind' UpM.oo' fun o1 => UpM.bind' (up_forkSure _ _ _ _) fun x => ?_
  obtain ⟨s0, s1⟩ := x
  refine UpM.bind' UpM.idM' fun rid => UpM.bind' UpM.getCond' fun cb => UpM.bind' (hr _ _) fun nex1 =>
    UpM.bind' UpM.getCond' fun cw => UpM.bind' (hq _ _) fun nex0 => UpM.bind' (up_sect _ _ _ _ _ _ _) fun y => ?_
  obtain ⟨lazy, yes, nuh⟩ := y
  exact UpM.bind' (UpM.liftO' _) fun lazy => UpM.bind' (hp _ _) fun nexCond => UpM.ite' _ (up_copyL _ _)
    (UpM.bind' (UpM.emit' _) fun o => UpM.bind' (up_lazyShut _ _) fun lz => up_copyL _ _)

/-- Phase F. -/
theorem up_sixNextForkC (cod : Bell → Option Bool) (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    UpM (sixNextForkC cod rp rq rr p laz th region) := by
  unfold sixNextForkC
  refine UpM.bind' UpM.re' fun rc => UpM.bind' (up_forkL _ _) fun x => ?_
  obtain ⟨g0, g1⟩ := x
  refine UpM.bind' UpM.idM' fun rid => UpM.bind' UpM.getCond' fun cb => UpM.bind' (hr _ _) fun nex1 =>
    UpM.bind' UpM.getCond' fun cw => UpM.bind' (hq _ _) fun nex0 => UpM.bind' (up_sect _ _ _ _ _ _ _) fun y => ?_
  obtain ⟨lazy, yes, nuh⟩ := y
  exact UpM.bind' (UpM.liftO' _) fun lazy => UpM.bind' (UpM.emit' _) fun o => UpM.bind' (up_lazyShut _ _) fun lz =>
    UpM.bind' (hp _ _) fun nexCond => up_copyL _ _

/-- The case `%6` under `%next`, at every fuel: phases L, K, F, S. -/
theorem up_sixNextLC (cod : Bell → Option Bool) (p q r : Nomm) : ∀ (fuel : Nat) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat), UpM (sixNextLC cod rp rq rr p q r fuel laz th region)
  | 0, _, _, _ => by simp only [sixNextLC]; exact UpM.fail
  | fuel + 1, laz, th, region => by
    simp only [sixNextLC]
    split
    · exact UpM.fail
    · exact UpM.bind' (up_sixNextLC cod p q r fuel _ _ _) fun nex => up_copyAll nex _
    · split
      · split
        · refine UpM.bind' (up_kerf _) fun x => ?_
          obtain ⟨out, pro⟩ := x
          exact up_sixNextLC cod p q r fuel _ _ _
        · exact up_sixNextForkC hp hq hr cod p laz th region
      · exact up_sixNextSimpleC hp hq hr cod p laz th region

end

/-- **Every run of the class with `%6` keeps the counters growing, the mode
and the tags.** -/
theorem up_runLC6 (env : CallEnv) : ∀ (n : Nomm), SixOk n = true → ∀ (msup : Option Nomm) (goal : CGoalL CSet)
    (region : List Nat), UpM (runLC env msup n goal region : CM (TreapMap mugF) (NextL CSet))
  | Nomm.cons p q, h, msup, goal, region => by
    simp only [SixOk, Bool.and_eq_true] at h
    have ihp := up_runLC6 env p h.1
    have ihq := up_runLC6 env q h.2
    simp only [runLC, runLCG, runLCX]
    refine UpM.bind' (by cases goal <;> gen_upx) fun goal' => ?_
    cases goal' with
    | pick z o =>
      exact UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (ihq _ _ _) fun _ => UpM.bind' (up_pastL _ _ _ _) fun _ =>
        UpM.bind' (ihp _ _ _) fun _ => up_copyL _ _
    | done => exact UpM.fail
    | next laz th =>
      refine UpM.bind' (up_splitL _) fun x => ?_
      obtain ⟨hed, tel, o⟩ := x
      exact UpM.bind' (up_pastL _ _ _ _) fun _ => UpM.bind' (ihq _ _ _) fun _ => UpM.bind' (up_pastL _ _ _ _) fun _ =>
        UpM.bind' (ihp _ _ _) fun _ => up_copyL _ _
  | Nomm.n0 ax, _, msup, goal, region => by
    simp only [runLC, runLCG, runLCX]
    refine UpM.ite' _ (up_bombL _) (UpM.bind' (up_simpleNextL _) fun nex => UpM.ite' _ (UpM.pure' _) ?_)
    split <;> gen_upx
  | Nomm.n1 k, _, msup, goal, region => by
    simp only [runLC, runLCG, runLCX]
    cases goal <;> gen_upx
  | Nomm.n2 p q Option.none, h, msup, goal, region => by
    simp only [SixOk, Bool.and_eq_true] at h
    have ihp := up_runLC6 env p h.1
    have ihq := up_runLC6 env q h.2
    simp only [runLC, runLCG, runLCX, callL, callPathL, callBlockL, callOp]
    refine UpM.bind' (up_simpleNextL _) fun nex => UpM.bind' (up_kerf _) fun x => ?_
    obtain ⟨out, pro⟩ := x
    exact UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ =>
      UpM.bind' (ihq _ _ _) fun _ => UpM.bind' (up_pastL _ _ _ _) fun _ => UpM.bind' (ihp _ _ _) fun _ => up_copyL _ _
  | Nomm.n3 p, h, msup, goal, region => by
    simp only [SixOk] at h
    have ih := up_runLC6 env p h
    simp only [runLC, runLCG, runLCX]
    cases goal with
    | next laz th =>
      refine UpM.ite' _ (ih _ _ _) (UpM.bind' (up_collapseLazyAtomL _) fun a => ?_)
      rcases a with _ | ⟨r, o⟩
      · exact UpM.fail
      · exact UpM.bind' (up_forl _ _) fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _ _ _
    | pick z o => exact UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _ _ _
    | done =>
      exact UpM.bind' up_doneBlocks fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _ _ _
  | Nomm.n4 p, h, msup, goal, region => by
    simp only [SixOk] at h
    have ih := up_runLC6 env p h
    simp only [runLC, runLCG, runLCX]
    cases goal with
    | next laz th =>
      refine UpM.bind' (up_collapseLazyAtomL _) fun a => UpM.bind' (by cases a <;> gen_upx) fun _ => ?_
      exact UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _ _ _
    | pick z o => exact UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _ _ _
    | done => exact UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' (UpM.emit' _) fun _ => ih _ _ _
  | Nomm.n5 p q, h, msup, goal, region => by
    simp only [SixOk, Bool.and_eq_true] at h
    have ihp := up_runLC6 env p h.1
    have ihq := up_runLC6 env q h.2
    simp only [runLC, runLCG, runLCX]
    refine UpM.bind' UpM.re' fun _ => UpM.bind' UpM.re' fun _ => UpM.bind' ?_ fun _ =>
      UpM.bind' (ihq _ _ _) fun _ => UpM.bind' (up_pastL _ _ _ _) fun _ => UpM.bind' (ihp _ _ _) fun _ => up_copyL _ _
    cases goal with
    | pick z o => exact UpM.emit' _
    | done => exact UpM.bind' up_doneBlocks fun _ => UpM.emit' _
    | next laz th =>
      refine UpM.bind' (up_collapseLazyAtomL _) fun a => ?_
      rcases a with _ | ⟨r, o⟩
      · exact UpM.ite' _ (UpM.emit' _) UpM.fail
      · exact UpM.bind' (up_forl _ _) fun _ => UpM.emit' _
  | Nomm.n7 p q, h, msup, goal, region => by
    simp only [SixOk, Bool.and_eq_true] at h
    simp only [runLC, runLCG, runLCX]
    exact UpM.bind' (up_runLC6 env q h.2 _ _ _) fun _ => up_runLC6 env p h.1 _ _ _
  | Nomm.n10 a v q, h, msup, goal, region => by
    simp only [SixOk, Bool.and_eq_true] at h
    have ihv := up_runLC6 env v h.1.2
    have ihq := up_runLC6 env q h.2
    simp only [runLC, runLCG, runLCX]
    refine UpM.bind' (up_simpleNextL _) fun nx => UpM.bind' (up_intoL _ _) fun x => ?_
    obtain ⟨don, rec, o⟩ := x
    exact UpM.bind' (up_pastL _ _ _ _) fun _ => UpM.bind' (ihv _ _ _) fun _ => UpM.bind' (up_pastL _ _ _ _) fun _ =>
      UpM.bind' (ihq _ _ _) fun _ => up_copyL _ _
  | Nomm.n6 p q r, h, msup, goal, region => by
    simp only [SixOk, Bool.and_eq_true] at h
    have ihp := up_runLC6 env p h.1.1
    have ihq := up_runLC6 env q h.1.2
    have ihr := up_runLC6 env r h.2
    cases goal with
    | next laz th =>
      simp only [runLC, runLCG, runLCX]
      exact up_sixNextLC (fun _ _ => ihp _ _ _) (fun _ _ => ihq _ _ _) (fun _ _ => ihr _ _ _) _ _ _ _ 3 laz th region
    | done =>
      simp only [runLC, runLCG, runLCX]
      exact UpM.bind' (ihr _ _ _) fun _ => UpM.bind' (ihq _ _ _) fun _ => UpM.bind' (UpM.emit' _) fun _ =>
        UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (UpM.setTag' _ _) fun _ => UpM.bind' (UpM.setTag' _ _) fun _ =>
        UpM.ite' _ UpM.fail (UpM.ite' _ UpM.fail (UpM.bind' (UpM.liftO' _) fun _ => UpM.bind' (ihp _ _ _) fun _ =>
        UpM.ite' _ (up_copyL _ _) (UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (up_lazyShut _ _) fun _ => up_copyL _ _)))
    | pick z o =>
      simp only [runLC, runLCG, runLCX]
      exact UpM.bind' (ihr _ _ _) fun _ => UpM.bind' (ihq _ _ _) fun _ => UpM.bind' (UpM.emit' _) fun _ =>
        UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (UpM.setTag' _ _) fun _ => UpM.bind' (UpM.setTag' _ _) fun _ =>
        UpM.ite' _ UpM.fail (UpM.ite' _ UpM.fail (UpM.bind' (UpM.liftO' _) fun _ => UpM.bind' (ihp _ _ _) fun _ =>
        UpM.ite' _ (up_copyL _ _) (UpM.bind' (UpM.emit' _) fun _ => UpM.bind' (up_lazyShut _ _) fun _ => up_copyL _ _)))
  | Nomm.n2 _ _ (some _), h, _, _, _ => by simp [SixOk] at h
  | Nomm.n11s _ _ _, h, _, _, _ => by simp [SixOk] at h
  | Nomm.n11d _ _ _ _, h, _, _, _ => by simp [SixOk] at h
  | Nomm.n12 _ _, h, _, _, _ => by simp [SixOk] at h
  | Nomm.mean _ _ _ _ _, h, _, _, _ => by simp [SixOk] at h

end Compiler
end Formalization
