import lemmas.Ska.DownParTreeSplit

/-!
# `+simple-next` at `DI` (track C10, after C9e's `ElOK`)

`kuStepsGS_of`'s `hsimpleNext`: a `%next` goal is kept; `%done` (no rider: `ElOK`) becomes a `%next`
goal at a fresh `%don` block, its one register fresh; `%pick` becomes a `%next` goal at a fresh `%brn`
block, its register fresh and its riders moved from the two targets to the block, which jumps to both.

* **`di_simpleNext`** (`hsimpleNext`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The root of `+simple-next`'s new goal: its one register is the fresh `r`. -/
theorem tw_lazyReg {r o z q : Nat} (hw : TW (treeEs (ofSure (lazyReg (S := S) r)) o) z q) : z = o ∧ q = r := by
  rcases tw_treeEs.mp hw with ⟨h1, hq⟩ | hw
  · exact ⟨h1, by simpa [ofSure, lazyReg, flattenNeed] using hq⟩
  · rw [entries_ofSure] at hw; exact absurd hw tw_nil

/-- **`hsimpleNext` of `kuStepsGS_of` at `DI`**. -/
theorem di_simpleNext {Γ : Type} (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hg : GoalJ NoA goal) (s : GenSf Map) (x : NextL S) (s' : GenSf Map) (hL : LG goal s.g)
    (e : liftS (simpleNextL goal) s = some (x, s')) (D : DI ((goal, R, γ) :: Gs) s)
    (hx : GXl s.g.re (sarG goal)) : DI ((x.goal, R, γ) :: Gs) s' := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  have hel0 := D.el _ (List.mem_cons_self ..)
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact D
  | done =>
    have hR : R = [] := hel0.2 rfl
    subst hR
    obtain ⟨hrg, -, hfit⟩ :=
      (hr_simpleNextL (T := fun _ => True) (A := fun _ => False) (CGoalL.done : CGoalL S)).run s.g x g' D.rg trivial e'
    have e0 := e'
    rw [simpleNextL_done] at e0
    simp only [Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    have D1 := di_neutral (nc_simpleNextL _ hg) e' (Nat.le_succ _) D hrg
    refine DI.retree (R := s.g.re) D1 (argLt_nc (nc_simpleNextL _ hg) e' D.rg.lab D.arg) (fun z q hw => Or.inr ?_)
      (fun laz th h => ?_) (elOK_next _ _ _ _ _)
    · simp only [NextL.goal] at hw
      rw [elEs_nextF] at hw
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      rcases List.mem_singleton.mp hl with rfl
      obtain ⟨rfl, rfl⟩ := tw_lazyReg hwl
      exact ⟨Or.inl (Nat.le_refl _), Nat.lt_succ_self _, Nat.lt_succ_self _⟩
    · injection h with h1 h2; subst h2; exact hfit
  | pick y n =>
    have hy := hel0.1 y n rfl
    have hyn := goalJ_pick_iff.mp hg
    obtain ⟨hrg, -, hfit⟩ :=
      (hr_simpleNextL (T := fun _ => True) (A := fun _ => False) (CGoalL.pick y n)).run s.g x g' D.rg
        ⟨⟨hy.1, trivial⟩, ⟨hy.2, trivial⟩, hyn.1, hyn.2⟩ e'
    have e0 := e'
    simp only [simpleNextL] at e0
    obtain ⟨r, g1, e1, e0⟩ := bind_some e0
    rw [re_apply, Option.some.injEq, Prod.mk.injEq] at e1
    obtain ⟨rfl, rfl⟩ := e1
    obtain ⟨o', g2, e2, e0⟩ := bind_some e0
    rw [emit_apply, Option.some.injEq, Prod.mk.injEq] at e2
    obtain ⟨rfl, rfl⟩ := e2
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e0
    obtain ⟨rfl, rfl⟩ := e0
    have D1 := di_neutral (nc_simpleNextL _ hg) e' (Nat.le_succ _) D hrg
    have hpath : ∀ (j : Jmp), j = y → RFrom (({ s.g with re := s.g.re + 1 } : Comp.Gen Map).emitted
        ⟨[], [], Termin.brn s.g.re y n⟩).blocks s.g.bo j.there := fun j hj =>
      RFrom.one (j := j) (emitted_get _ _ D.rg.drop) (by rw [hj]; simp [getJmps])
    refine DI.retree (R := s.g.re) D1 (argLt_nc (nc_simpleNextL _ hg) e' D.rg.lab D.arg) (fun z q hw => ?_)
      (fun laz th h => ?_) (elOK_next _ _ _ _ _)
    · simp only [NextL.goal] at hw
      rw [elEs_nextF] at hw
      obtain ⟨l, hl, hwl⟩ := tw_fEs.mp hw
      rcases List.mem_cons.mp hl with rfl | hl
      · obtain ⟨rfl, rfl⟩ := tw_lazyReg hwl
        exact Or.inr ⟨Or.inl (Nat.le_refl _), Nat.lt_succ_self _, Nat.lt_succ_self _⟩
      · have old : ∀ z', TW (riderEs (CGoalL.pick y n) l) z' q →
            TW (elEs ((CGoalL.pick y n, R, γ) : GEl S Γ)) z' q := fun z' h' => by
          obtain ⟨p, hp, h1, h2⟩ := h'
          exact ⟨p, by simp only [elEs, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨l, hl, hp⟩, h1, h2⟩
        rcases tw_treeEs.mp hwl with ⟨rfl, hq⟩ | ⟨p, hp, h1, h2⟩
        · exact Or.inl ⟨y.there, hpath y rfl, old _ ⟨(y.there, l), by simp [riderEs, gTgts], rfl, hq⟩⟩
        · exact Or.inl ⟨z, RFrom.refl _, old _ ⟨p, by simp only [riderEs, List.mem_append]; exact Or.inr hp, h1, h2⟩⟩
    · injection h with h1 h2; subst h2; exact hfit

#check @tw_lazyReg
#check @di_simpleNext

end Raw
end SkaModel
end Formalization
