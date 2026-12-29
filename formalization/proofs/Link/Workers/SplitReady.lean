import proofs.Link.Workers.Ready
import proofs.Sound.Workers.WorkerMid
import proofs.Total.BakeMid

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 180000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {b : Bell}
    {mode : Bool} {n : Nomm} {t : NeedOrd} {nx : NextL LS} {s : GenSf TM}


theorem Generated.split (hL : Valid L) (hb : ∃ m, realOf L.code b = some m)
    (h : Generated L j b false n t nx s) (w : WorkerWalk (env L j).need s nx)
    (ht : TreeEnts s.sofp nx.laz.ents) (hcel : Opt.CelBodyW s.g) :
    ∃ y, Final b t s false nx y ∧
      ∃ d imm u H F, AtEntry b t nx s false nx.th.there d imm u ∧
        softDone softEmit TreapMap.tap u = some H ∧ addOps nx.th.there (loads imm) H = some ((),F) ∧
        MidN F nx.th.there (flattenNeed d) (fun _ => []) ∧ StraightPre F nx.th.there ∧
        toStraightF F.cond F.blocks d nx.th.there = some y := by
  obtain ⟨o,d,imm,u,he,hn,_⟩ := h.atEntry hL hb
  cases he with
  | @split _ _ nd G _ _ _ hb ha hd hl =>
    obtain ⟨_,_,ha',ho,hnd,hr,_,_,ht'⟩ := allocRegs_ret t s.g (shape_complete h.complete)
    rw [ha] at ha'
    cases ha'
    have hc : Complete (needToOrd nd) := ht'.symm ▸ h.complete
    have ready := w.splitReady ht (hL.stat j (sndOf (codeTabOf L.code).nomm)).nolax hc ho hr hl
    have mid := w.splitMid ht hcel h.post hc ho hnd hr hl ready
    have E : AtEntry b t nx s false nx.th.there d imm u := .split hb ha hd hl
    obtain ⟨H,hs,hm,hp⟩ := (h.graph E).finishSoft ready mid
    obtain ⟨_,F,hf,_⟩ := addOps_retRR (Or.inr hp.blk) (loads imm)
    have hp' := hp.keep (addOps_gkeep hf)
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (toStraightF_ret hp' hn)
    refine ⟨y,?_,d,imm,u,H,F,E,hs,hf,bakeMid _ _ _ _ _ _ hm hd hf,hp',hy⟩
    rw [h.jump]
    exact .split hb ha hd hl hs hf hy

end
end Formalization.Link.Workers.Run
