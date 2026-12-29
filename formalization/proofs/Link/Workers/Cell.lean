import proofs.Link.Workers.SplitReady
import proofs.Sound.Workers.PairedDefs

namespace Formalization.SkaModel.WorkerCel
open Nock Formalization.SkaModel Formalization.SkaModel.Comp NS
open Formalization.Link.Workers.Run
open Raw.RawStGenCheck Total

theorem ok_writeSoft : Ok.ok writeSoft := by pair_def writeSoft

theorem ok_jumpBlob : Ok.ok jumpBlob := by
  repeat intro _
  exact Paired.nil

theorem ok_callBlob : Ok.ok callBlob := by
  repeat intro _
  exact Paired.cons (head_callR _ _ _ _ _ _) .nil

theorem ok_blocks : Ok.ok blocks := by pair_def blocks
theorem ok_argStep : Ok.ok argStep := by pair_def argStep
theorem ok_invoke : Ok.ok Link.Workers.Run.invoke := by pair_def Link.Workers.Run.invoke

set_option maxHeartbeats 3200000 in
theorem ok_stepS : Ok.ok stepS := by
  intro env _ snd _ R ih nm _
  cases nm <;> intro goal _ region _ <;> simp only [stepS] <;> pair_run

set_option maxHeartbeats 800000 in
theorem ok_step : Ok.ok step := by
  intro L _ j _ mode _ R ih offer _ nm _ goal _ region _
  unfold step
  dsimp only
  pair_run

theorem ok_run : Ok.ok run := by
  intro L _ j _ mode _ k _
  induction k with
  | zero => simp only [run]; pair_run
  | succ k ih => simp only [run]; exact ok_step L trivial j trivial mode trivial _ (ih trivial)

end Formalization.SkaModel.WorkerCel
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

theorem Generated.paired (h : Generated L j b mode n t nx s) : WorkerCel.Bodies s.g.blocks := by
  have k := WorkerCel.ok_run L trivial j trivial mode trivial (Total.nsz n) trivial (input mode t) trivial
    n trivial .done trivial [] (NS.OkTriv.triv _)
  exact (k.keep start nx s h.built (fun o bb h => by
    change HoonMap.get (HoonMap.empty : TM Blob) o = some bb at h
    rw [HoonMap.get_empty] at h; cases h)).1

theorem Generated.cell (h : Generated L j b mode n t nx s)
    (w : WorkerWalk (env L j).need s nx) : Opt.CelBodyW s.g :=
  WorkerCel.guarded (w.post.shape blkShape_gen0).cel h.paired

end
end Formalization.Link.Workers.Run
