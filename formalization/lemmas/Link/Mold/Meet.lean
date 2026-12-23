import lemmas.Link.L2Base
import lemmas.Link.L2Fold
import lemmas.Link.MoldsGen
import lemmas.Link.Mold.KernNeed
import lemmas.Run.Model.Ska.CompLazyRun

/-!
# `+meet`, `+meet-lax`, `+whole-into` (helper k14): the mutual block

The three arms (Hoon `desk/lib/nock-compilation.hoon`, `++  meet`, `++  whole-into`, `++  meet-lax`) call each other:
`+meet` calls `+meet-lax` and `+whole-into`, `+whole-into` calls `+meet-lax`, `+meet-lax` calls `+meet`.  The model
has them as one `mutual` block (`lemmas/Run/Model/Ska/CompLazyRun.lean`), by the measure `Need.lsize`.

The links of the scripts are one theorem per bell.  The cycle is cut at the link of `+meet`: each of the three
theorems takes the link of `+meet` at every need of a SMALLER `lsize` than its own need as a premise (`h_meet`), and
the link of `+meet` follows by the strong induction on `lsize` (the closing step, by hand).  Here:
- `wholeIntoH`: `+whole-into` by its own recursion (structural), `+meet-lax` a callee; `wholeInto_eqH`;
- the mode of `gen` through the block (`KeepsDrop`), by a mutual theorem on the block's measure, and of the callees
  that no file states it for (`copyTag`, `insertHop`, `forkNeed`, `meetMoves`, `kernNeed`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {Map : Type → Type} [HoonMap Map]

/-- `+whole-into` with its own recursion only: the `%lax` case is the callee `+meet-lax`. -/
def wholeIntoH (o : Nat) : Need → Nat → CM Map Unit
  | Need.none, _ => fun _ => Option.none
  | Need.both _ _ _, _ => fun _ => Option.none
  | Need.lax g r h tt, d => meetLax o g r h tt (Need.this d)
  | Need.this r, d => do
      let s ← proxy r o
      addOps o [Pole.mov s d]
  | Need.pair p q, d => do
      let h ← re
      let t ← re
      addOps o [Pole.con h t d]
      wholeIntoH o p h
      wholeIntoH o q t

theorem wholeInto_eqH : ∀ (l : Need) (o d : Nat), (wholeInto o l d : CM Map Unit) = wholeIntoH o l d
  | Need.none, o, d => by rw [wholeInto, wholeIntoH]
  | Need.both _ _ _, o, d => by rw [wholeInto, wholeIntoH]
  | Need.lax g r h tt, o, d => by rw [wholeInto, wholeIntoH]
  | Need.this r, o, d => by rw [wholeInto, wholeIntoH]
  | Need.pair p q, o, d => by
      rw [wholeInto, wholeIntoH]
      simp only [wholeInto_eqH p, wholeInto_eqH q]

instance keepsDrop_copyTag (frm : Nat) (tos : List Nat) : KeepsDrop (copyTag frm tos : CM Map Unit) :=
  ⟨fun g r h => by
    unfold copyTag at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      rfl⟩

instance keepsDrop_insertHop (a o1 o2 : Nat) : KeepsDrop (insertHop a o1 o2 : CM Map Unit) :=
  ⟨fun g r h => by
    unfold insertHop at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨b, _, h⟩ := h
      split at h
      · split at h
        · simp at h
        · simp only [Option.some.injEq] at h; subst h; rfl
      · simp at h⟩

instance keepsDrop_forkNeedGoM (ned : Need) : KeepsDrop (forkNeedGo ned : CM Map (Need × Need)) := by
  fun_induction forkNeedGo ned <;> keeps_drop

instance keepsDrop_forkNeedM (ned : Need) (o o0 o1 : Nat) : KeepsDrop (forkNeed ned o o0 o1 : CM Map (Need × Need)) := by
  unfold forkNeed; keeps_drop

instance keepsDrop_meetMovesM (o : Nat) (l t : Need) : KeepsDrop (meetMoves o l t : CM Map (List Pole)) := by
  fun_induction @meetMoves Map _ o l t <;> keeps_drop

instance keepsDrop_kernNeedM (r : Nat) (ned : Need) : KeepsDrop (kernNeed r ned : CM Map (List Pole)) := by
  unfold kernNeed; rw [kernLoop_eq]; infer_instance

mutual
/-- `+meet` keeps the mode of `gen`. -/
theorem keepsDrop_meet (o : Nat) (l t : Need) : KeepsDrop (meet o l t : CM Map Unit) := by
  cases l <;> unfold meet <;> dsimp only
  case pair p q =>
    have h1 := fun o' t' => keepsDrop_meet o' p t'
    have h2 := fun o' t' => keepsDrop_meet o' q t'
    have h3 := fun o' d => keepsDrop_wholeInto o' (Need.pair p q) d
    keeps_drop
  case lax g r h tt =>
    have h1 := fun o' t' => keepsDrop_meetLax o' g r h tt t'
    keeps_drop
  all_goals keeps_drop
termination_by (l.lsize, 2)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Need.lsize]
  all_goals omega

/-- `+whole-into` keeps the mode of `gen`. -/
theorem keepsDrop_wholeInto (o : Nat) (l : Need) (d : Nat) : KeepsDrop (wholeInto o l d : CM Map Unit) := by
  cases l <;> unfold wholeInto <;> (try dsimp only)
  case pair p q =>
    have h1 := fun o' d' => keepsDrop_wholeInto o' p d'
    have h2 := fun o' d' => keepsDrop_wholeInto o' q d'
    keeps_drop
  case lax g r h tt =>
    have h1 := fun o' t' => keepsDrop_meetLax o' g r h tt t'
    keeps_drop
  all_goals keeps_drop
termination_by (l.lsize, 1)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Need.lsize]
  all_goals omega

/-- `+meet-lax` keeps the mode of `gen`. -/
theorem keepsDrop_meetLax (o g r : Nat) (h tt t : Need) : KeepsDrop (meetLax o g r h tt t : CM Map Unit) := by
  have h1 := fun o' t' => keepsDrop_meet o' (Need.this r) t'
  have h2 := fun o' t' => keepsDrop_meet o' (Need.pair h tt) t'
  unfold meetLax
  keeps_drop
termination_by ((Need.lax g r h tt).lsize, 0)
decreasing_by
  all_goals simp_wf
  all_goals simp only [Need.lsize]
  all_goals omega
end

attribute [instance] keepsDrop_meet keepsDrop_wholeInto keepsDrop_meetLax

instance keepsDrop_wholeIntoH (o : Nat) (l : Need) (d : Nat) : KeepsDrop (wholeIntoH o l d : CM Map Unit) := by
  rw [← wholeInto_eqH]; infer_instance

end Link
end Formalization

#print axioms Formalization.Link.wholeInto_eqH
#print axioms Formalization.Link.keepsDrop_meet
#print axioms Formalization.Link.keepsDrop_wholeIntoH
#print axioms Formalization.Link.keepsDrop_insertHop
