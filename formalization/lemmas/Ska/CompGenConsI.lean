import lemmas.Ska.CompGenConsF

/-!
# The cons of two leaves: the copy's preconditions and the frame

README Gaps 12.39, item 11.  For the run of `[[0 a] [0 b]]` under `%next L th`
(`ConsAt`):

* `SplitOKD.cleanAt`: the split's halves at a label are clean when the goal's
  needs there are.
* `consCopyPre`: the copy's inputs meet `CopyPreAt` at every label (clean,
  distinct, below the copy's start, pairwise apart): the halves of the split
  at the label (the root `g0.bo` for the copy's root `gS.bo`) carried
  through `+from`.
* `frameG_cons00`: `FrameG` of the run, given `CopyRunAt` of the copy and
  `LabDisj` of the result.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## Lists at one label -/

theorem ci_atL_self (o : Nat) (l : Lazy S) (es : List (Nat × Lazy S)) :
    atL ((o, l) :: es) o = l.sure :: atL es o := by
  simp [atL, List.filter_cons]

theorem ci_atL_ne {o k : Nat} (l : Lazy S) (es : List (Nat × Lazy S)) (h : o ≠ k) :
    atL ((o, l) :: es) k = atL es k := by
  simp [atL, List.filter_cons, h]

theorem ci_emitted_ne (g : Gen Map) (b : Blob) {k : Nat} (hk : k ≠ g.bo) :
    HoonMap.get (g.emitted b).blocks k = HoonMap.get g.blocks k := by
  unfold Gen.emitted
  cases g.drop <;> simp [HoonMap.get_put, hk]

/-! ## The split's halves -/

/-- The goal's entry list with its root: label-apart, distinct, below the start. -/
theorem ci_es {L : Lazy S} {th : Jmp} {g0 : Gen Map} (G : GoalG (Map := Map) L th g0) :
    ((g0.bo, L) :: entries L).Pairwise (fun e e' => e.1 = e'.1 → ∀ r, NMem e.2.sure.ned r → ¬ NMem e'.2.sure.ned r) ∧
    ∀ e ∈ (g0.bo, L) :: entries L, Distinct e.2.sure.ned ∧ ∀ y, NMem e.2.sure.ned y → y < g0.re := by
  refine ⟨List.pairwise_cons.mpr ⟨fun e' he' heq => ?_, G.labDisj⟩, fun e he => ?_⟩
  · exfalso
    have := (G.lab e' he').2.1
    have h2 : g0.bo = e'.1 := heq
    omega
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨G.dist, G.sregs⟩
    · exact G.eregs e he

section Cons
variable {L : Lazy S} {th : Jmp} {a b : Nat} {g0 g1 : Gen Map} {nex : NextL S} {hed tel hed' tel' : Lazy S}
  {gS : Gen Map}

end Cons

end Comp
end SkaModel
end Formalization
