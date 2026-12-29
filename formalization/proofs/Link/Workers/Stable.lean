import proofs.Link.Workers.Closure
import proofs.Link.Workers.Growth
namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 550000
open Lazy SkaModel.RunSpec SkaModel.Raw
open AtLayout
variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {b : Bell} {t : NeedOrd}
variable {libS : Lib} [LibAt libS] {gul : Noun}
open SkaModel.QRet Drv PokeM
variable {n : Nomm}
variable {L' : LongB FinMap} {j' : JX FinMap Total.Regs} {c : CacheX}
    {m : Bool} {y : Straight TM}

namespace Extension
variable (h : Extension L j L' j')
include h

theorem has (hb : Has L b) : Has L' b := by
  obtain ⟨n,hn⟩ := hb
  exact ⟨n,h.code hn⟩

theorem memo (hc : Memo L j c) : Memo L' j' c :=
  ⟨hc.plans.scan h.old.inv h.old.inside h.new.inv h.new.cover h.new.inside h.grow.code j',
   hc.reads.scan h.old.inv h.old.inside h.new.inv h.new.cover h.new.inside h.grow.code j'⟩

theorem same (hb : Has L b) (mode) : build L j b mode = build L' j' b mode := by
  obtain ⟨n,t,nx,s,hg⟩ := generate h.old (memoEmpty L j) hb mode
  have he : bodyRun L' j' mode n t = bodyRun L j mode n t := by
    unfold bodyRun
    rw [h.run_eq _ _ _ _ hg.closed]
  simp [build,h.model hb,hg.inlined,hg.plan,he]

theorem live (stat : StaticCode L) (stat' : StaticCode L') (hb : Has L b) :
    (network L j).live b = (network L' j').live b := by
  apply (network L j).stable (network L' j') (Has L) _ _ _ _ b hb
  · intro a ha
    exact ⟨fun _ => ⟨stat',h.new,h.has ha⟩,fun _ => ⟨stat,h.old,ha⟩⟩
  · intro a ha _
    exact congrArg Product.raw (h.same ha false)
  · intro a ha _
    exact (built stat h.old ha j false).closed
  · intros; rfl

theorem layout (stat : StaticCode L) (stat' : StaticCode L') (hb : Has L b) :
    logical L j b = logical L' j' b := by
  unfold logical
  rw [h.live stat stat' hb,h.same hb]

theorem scans (stat : StaticCode L) (stat' : StaticCode L') (hb : Has L b) (mode) :
    (build L j b mode).raw.scans (network L j).live =
    (build L' j' b mode).raw.scans (network L' j').live := by
  rw [← h.same hb]
  exact Worker.Raw.scans_congr _ fun a ha =>
    h.live stat stat' ((built stat h.old hb j mode).closed a ha)

theorem trimmed (stat : StaticCode L) (stat' : StaticCode L') (hb : Has L b)
    (hy : Trimmed (network L j).live (build L j b m) m y) :
    Trimmed (network L' j').live (build L' j' b m) m y := by
  obtain ⟨bl,seen,hs,ht⟩ := hy
  refine ⟨bl,seen,(h.scans stat stat' hb m).symm.trans hs,?_⟩
  rwa [← h.same hb]

end Extension
end
end Formalization.Link.Workers.Run
