import lemmas.Ska.DownParVRun
import lemmas.Ska.CollapseArms

/-!
# The `+fork` field of `DI`: its `DPV` part (track C9)

`kuStepsGS_of`'s `hfork` at `DI`: from `DI` at `(nex.goal, R, γ) :: Gs`, after `+fork`, `DPV` at the two
kids with no rider on top of the tree-less goal `%next bunt nex.th` that carries the riders `R`.  This is
C8's `downParV_forkStack` read on the stack elements: the riders and the stack below go into its `Vs`.
The other components of `DI` after `+fork` (`RG`, `AB`, `ArgLt`, the kids' registers below `re` and their
labels below `bo`, `JFit` of the kids' jumps) are not written here (see the report of track C9).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- The riders of a `%next` goal are read at its target whatever its tree. -/
theorem elEs_next_riders {Γ : Type} {a b : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ γ' : Γ} {z r : Nat}
    (hw : TW (elEs ((CGoalL.next b th, R, γ') : GEl S Γ)) z r) :
    TW (gTree (CGoalL.next b th)) z r ∨ TW (elEs ((CGoalL.next a th, R, γ) : GEl S Γ)) z r := by
  refine (TW.split (fun x hx => ?_) hw).imp id fun h => h
  simp only [elEs, List.mem_append] at hx
  rcases hx with hx | hx
  · exact Or.inl hx
  · refine Or.inr (List.mem_append_right _ ?_)
    have e : riderEs (CGoalL.next a th) = riderEs (CGoalL.next b th) := rfl
    show x ∈ R.flatMap (riderEs (CGoalL.next a th))
    rw [e]; exact hx

/-- **The `DPV` part of the `+fork` field at `DI`** (`downParV_forkStack` on the stack elements). -/
theorem di_fork_dpv {Γ : Type} (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    {s : GenSf Map} {x : NextL S × NextL S} {s' : GenSf Map} (hL : LL nex.laz s.g)
    (e : liftS (forkL nex rc) s = some (x, s')) (D : DI ((nex.goal, R, γ) :: Gs) s) :
    DownParV s'.g.blocks (fun z => softV s'.soft z ++
      elsV ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) z) := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  let Vs : Nat → List Nat := fun z => softV s.soft z ++ elsV ((CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) z
  have hin : ∀ z r, r ∈ Vs z ∨ r ∈ stackV [CGoalL.next nex.laz nex.th] z →
      r ∈ softV s.soft z ∨ r ∈ elsV ((nex.goal, R, γ) :: Gs) z := by
    intro z r hr
    rcases hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl hr
      · obtain ⟨e1, he1, hw⟩ := mem_elsV.mp hr
        rcases List.mem_cons.mp he1 with rfl | he1
        · rcases elEs_next_riders (a := nex.laz) (γ := γ) hw with hw | hw
          · exact absurd hw tw_bunt_nil
          · exact Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., hw⟩)
        · exact Or.inr (mem_elsV.mpr ⟨e1, List.mem_cons_of_mem _ he1, hw⟩)
    · obtain ⟨G, hG, hw⟩ := mem_stackV.mp hr
      rw [List.mem_singleton] at hG; subst hG
      exact Or.inr (mem_elsV.mpr ⟨_, List.mem_cons_self .., TW.mono (fun y hy => List.mem_append_left _ hy) hw⟩)
  have hVR : ∀ z q, q ∈ Vs z ∨ q ∈ stackV [CGoalL.next nex.laz nex.th] z → q < s.g.re :=
    fun z q hq => D.vlt z q (hin z q hq)
  have hVB : ∀ z, s.g.bo ≤ z → Vs z = [] ∧ stackV [CGoalL.next nex.laz nex.th] z = [] := fun z hz =>
    ⟨List.eq_nil_iff_forall_not_mem.mpr fun q hq => (hin z q (Or.inl hq)).elim (D.vbo z q hz).1 (D.vbo z q hz).2,
     List.eq_nil_iff_forall_not_mem.mpr fun q hq => (hin z q (Or.inr hq)).elim (D.vbo z q hz).1 (D.vbo z q hz).2⟩
  have hd : DownParV s.g.blocks (fun z => Vs z ++ stackV [CGoalL.next nex.laz nex.th] z) :=
    D.dpv.mono fun z r hr => List.mem_append.mpr (hin z r (List.mem_append.mp hr))
  have hE : ∀ y, y ∈ Labs (entries nex.laz) → y < s.g.bo := fun y hy => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy
    exact hL.2 p hp
  refine (downParV_forkStack (Vs := Vs) (Gs := []) nex rc D.rg (ab_iff.mp D.ab).2 D.arg hd hVR hVB
    (D.fit _ (List.mem_cons_self ..) nex.laz nex.th rfl) hE e').mono fun z r hr => ?_
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_left _ hr)
  · obtain ⟨e1, he1, hw⟩ := mem_elsV.mp hr
    simp only [List.mem_cons] at he1
    rcases he1 with rfl | rfl | he1
    · refine List.mem_append_right _ (mem_stackV.mpr ⟨_, List.mem_cons_self .., ?_⟩)
      exact TW.mono (fun y hy => by simp only [elEs, List.flatMap_nil, List.append_nil] at hy; exact hy) hw
    · refine List.mem_append_right _ (mem_stackV.mpr ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), ?_⟩)
      exact TW.mono (fun y hy => by simp only [elEs, List.flatMap_nil, List.append_nil] at hy; exact hy) hw
    · exact List.mem_append_left _ (List.mem_append_right _ (mem_elsV.mpr ⟨e1, List.mem_cons.mpr he1, hw⟩))

#check @elEs_next_riders
#check @di_fork_dpv
#print axioms di_fork_dpv

end Raw
end SkaModel
end Formalization
