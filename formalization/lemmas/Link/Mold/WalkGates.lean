import lemmas.Link.SfForm
import lemmas.Link.ModelAux
import lemmas.Link.Mold.WalkLazy
import lemmas.Link.Mold.Meet
import lemmas.Link.Mold.PoleList
import lemmas.Run.Model.Ska.MedeSpec

/-!
# The gates that `+kern`, `+mede`, `+lerf`, `+collapse-lazy-atom` hand to `+walk-lazy` (helper k18)

Each model gate (`kernGateS`, `medeGateS`, `lerfGateS`, `collapseGateS`) keeps the mode of `gen`: this is the
invariant "not dropping" with which the callers use the link of `+walk-lazy` (`hI` of its entry), and what the
gate's own script needs of its callees.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The state of an arm that does not read `soft.gen`, `sofp.gen` (a name for the text of the entries). -/
abbrev GenP := Gen (Compiler.TreapMap Hoon.mugF)

/-- The product of the arm `+walk-lazy` read as an arm (the core of the gate, `^=` its bunt sample): `wb` the gate's
battery, `ctx` the door's core, `gN` the noun of `gen` in it.  The sample is `[o=0 laz=*need-lazy f=*GATE]`, the bunt of
the mold `$-([@uwoo sure _gen] _gen)` a gate: battery `[0 15]`, sample `[0 *sure gen]`.  Every caller
overwrites the sample. -/
def walkLazyArm (wb ctx gN : Noun) : Noun :=
  C wb (C (C (A 0) (C (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))
    (C (C (A 0) (A 15)) (C (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) gN))
      (C (C (A 0) (C (C (C (A 1701736302) (A 0)) (A 0)) gN)) gN))))) ctx)

instance keepsDrop_lookPathW (axe : Nat) (ned : Need) (lop : List Pole) :
    KeepsDrop (lookPath ned axe lop : CM Map (Need × List Pole)) := by
  fun_induction lookPath ned axe lop <;> keeps_drop

theorem foldlM_look_drop : ∀ (L : List Nat) (s r : (Need × List Pole) × Gen Map),
    L.foldlM (fun s axe => lookStep axe s.1.1 s.1.2 s.2) s = some r → r.2.drop = s.2.drop
  | [], s, r, h => by simp only [List.foldlM_nil, pure, Option.some.injEq] at h; rw [h]
  | a :: L, s, r, h => by
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨s1, h1, h2⟩ := h
    have hk : KeepsDrop (lookStep a s.1.1 s.1.2 : CM Map (Need × List Pole)) := by
      unfold lookStep; keeps_drop
    exact (foldlM_look_drop L s1 r h2).trans (hk.keeps _ _ h1)

instance keepsDrop_sureRequireLookW (sur : Sure S) :
    KeepsDrop (sureRequireLook sur : CM Map (Need × List Pole)) :=
  ⟨fun g r h => by rw [sureRequireLook_eq] at h; exact foldlM_look_drop _ _ _ h⟩

/-- `+kern-need` in the text its link speaks of. -/
instance keepsDrop_kernLoopNil (r : Nat) (ned : Need) : KeepsDrop (kernLoop r ned [] : CM Map (List Pole)) := by
  rw [kernLoop_eq]; infer_instance

instance keepsDrop_meetW (o : Nat) (l t : Need) : KeepsDrop (meet o l t : CM Map Unit) := keepsDrop_meet o l t

instance keepsDrop_crashNeedW (o : Nat) (atom : Sum Nat Nat) (ned : Need) :
    KeepsDrop (crashNeed o atom ned : CM Map Unit) := by
  unfold crashNeed; keeps_drop

instance keepsDropS_softLookA (sof : Option SoftPart) (lok : S) : KeepsDropS (softLookA sof lok : CMS Map Unit) := by
  unfold softLookA; keeps_dropS

instance keepsDropS_crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) (x : Nat) :
    KeepsDropS (crashNeedS o atom ned x : CMS Map Unit) := by
  unfold crashNeedS; keeps_dropS

instance keepsDropS_kernGateS (r o l : Nat) (sur : Sure S) : KeepsDropS (kernGateS r o l sur : CMS Map Unit) := by
  unfold kernGateS
  have hb : KeepsDrop (if l = o then pure r else proxy r l : CM Map Nat) := by keeps_drop
  have hc : ∀ (ned : Need) (lop : List Pole), KeepsDrop (do
      addOps l lop
      let src ← (if l = o then pure r else proxy r l : CM Map Nat)
      let ops ← kernNeed src ned
      addOps l ops : CM Map Unit) := fun _ _ => by keeps_drop
  keeps_dropS

instance keepsDropS_medeLoopS (o blk : Nat) (soft : Bool) (som : Noun) (ned : Need) (x : Nat) :
    KeepsDropS (medeLoopS o blk soft som ned x : CMS Map Unit) := by
  fun_induction @medeLoopS Map _ o blk soft som ned x <;> keeps_dropS

instance keepsDropS_medeGateS (som : Noun) (l : Nat) (sur : Sure S) :
    KeepsDropS (medeGateS som l sur : CMS Map Unit) := by
  unfold medeGateS; keeps_dropS

instance keepsDropS_lerfGateS (l : Need) (o : Nat) (sur : Sure S) :
    KeepsDropS (lerfGateS l o sur : CMS Map Unit) := by
  unfold lerfGateS; keeps_dropS

instance keepsDropS_collapseGateS (r o l : Nat) (sur : Sure S) :
    KeepsDropS (collapseGateS r o l sur : CMS Map Unit) := by
  unfold collapseGateS; keeps_dropS

end Link
end Formalization

#print axioms Formalization.Link.keepsDropS_kernGateS
#print axioms Formalization.Link.keepsDropS_medeGateS
#print axioms Formalization.Link.keepsDropS_lerfGateS
#print axioms Formalization.Link.keepsDropS_collapseGateS
