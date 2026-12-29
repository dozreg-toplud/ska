import proofs.Link.Workers.Entry
import proofs.Total.EntRun
import proofs.Total.ColDone

namespace Formalization.SkaModel.Total
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec

theorem FinS.rebuildS (o blk : Nat) (sof : Option SoftPart) (x : Nat) (p q tgt : Need) :
    FinS (rebuildS o blk sof x p q tgt : CMS TM Unit) := by
  unfold Comp.rebuildS
  refine FinS.bind (FinS.liftS (FinC.of_nob (NoB.softConsM _ _ _ _))) fun _ => ?_
  repeat (first | exact FinS.sureLoopS _ _ _ _ _ _ _ | fins_step | dsimp only)

theorem FinS.workerLoopS (o blk : Nat) (sof : Option SoftPart) (x : Nat) (nd tgt : Need) :
    FinS (workerLoopS o blk sof x nd tgt : CMS TM Unit) := by
  induction nd generalizing x tgt with
  | pair p q hp hq =>
    cases tgt <;> simp only [Comp.workerLoopS]
    all_goals repeat (first | exact hp _ _ | exact hq _ _ | exact FinS.rebuildS _ _ _ _ _ _ _ | fins_step)
  | _ => simp only [Comp.workerLoopS]; exact FinS.sureLoopS _ _ _ _ _ _ _

theorem FinS.workerSureS (ned : Need) (o : Nat) (sur : Sure LS) (less : Cape) :
    FinS (workerSureS ned o sur less : CMS TM Unit) := by
  have hlok : FinS (Comp.liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS) :
      CMS TM LS) :=
    FinS.liftS (FinC.of_nob fun g a g' h => by
      have h' : (coerceLok sur.lok less ned).map (fun l => (l, g)) = some (a, g') := h
      cases hc : coerceLok sur.lok less ned with
      | none => rw [hc] at h'; cases h'
      | some l => rw [hc] at h'; cases h'; exact ⟨rfl, rfl, rfl⟩)
  have hreq : ∀ su : Sure LS, FinS (Comp.liftS (sureRequireLook su) : CMS TM (Need × List Pole)) := fun su =>
    FinS.liftS (FinC.of_nob (NoB.sureRequireLook su))
  unfold Comp.workerSureS
  repeat (first | exact hlok | exact hreq _ | exact FinS.workerLoopS _ _ _ _ _ _ | fins_step | dsimp only)

theorem FinS.workerLazyS (ned : Need) (less : Cape) (o : Nat) (laz : Lazy LS) :
    FinS (workerLazyS ned less o laz : CMS TM Unit) :=
  FinS.bind (FinS.workerSureS ned o laz.sure less) fun _ =>
    FinS.walkEntsS (fun o s => FinS.workerSureS ned o s less) laz.ents


theorem FinC.proxy (r o : Nat) : FinC (proxy r o : CM TM Nat) := by
  intro g a g' h
  unfold Comp.proxy at h
  dsimp only at h
  split at h
  · cases h; exact SameFin.refl _
  · obtain ⟨_,_,e⟩ := Option.map_eq_some_iff.mp h
    cases e
    exact SameFin.refl _

theorem FinS.kernGateS (r o z : Nat) (sur : Sure LS) : FinS (kernGateS r o z sur : CMS TM Unit) := by
  unfold Comp.kernGateS
  repeat (first
    | exact FinS.softLookA _ _ | exact FinS.liftS (FinC.of_nob (NoB.sureRequireLook _))
    | exact FinS.softEnd _ | exact FinS.liftS (FinC.proxy _ _) | fins_step | dsimp only)
  all_goals apply FinS.liftS
  all_goals refine FinC.bind (FinC.addOps _ _) fun _ => ?_
  all_goals refine FinC.bind ?_ fun src => FinC.bind (FinC.of_nob (NoB.kernLoop _ src [])) fun _ => FinC.addOps _ _
  all_goals first | exact FinC.pure _ | exact FinC.proxy _ _

theorem FinS.kernS (o : Nat) (laz : Lazy LS) : FinS (kernS o laz : CMS TM Nat) := by
  unfold Comp.kernS
  refine FinS.bind (FinS.liftS (FinC.of_nob NoB.re)) fun r => ?_
  refine FinS.bind (FinS.of_same fun s a s' h => ?_) fun t => ?_
  · have e : some (s,s) = some (a,s') := h
    cases e; rfl
  · split
    · exact FinS.pure _
    · exact FinS.bind (FinS.walkLazyS (FinS.kernGateS r o) o laz) fun _ => FinS.pure _

theorem kerfS_noTarget {nx : NextL LS} {s u : GenSf TM} {o r : Nat} (hp : ThOK s nx.th)
    (ht : TermOK s.g) (hk : kerfS nx s = some ((o,r),u)) : ¬ Tgt u.g.blocks o := by
  unfold kerfS at hk
  obtain ⟨x,v,he,hv⟩ := st_bind_inv hk
  obtain ⟨g,he',rfl⟩ := liftS_inv he
  obtain ⟨z,w,hw,e⟩ := st_bind_inv hv
  have e' : some ((x,z),w) = some ((o,r),u) := e
  cases e'
  rw [(emit_tgt he').1] at *
  exact fun h => emit_head he' ht hp.hop ((FinS.kernS _ _ _ _ _ hw).tgt h)

end Formalization.SkaModel.Total
