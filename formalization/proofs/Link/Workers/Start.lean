import proofs.Link.Workers.Walk
import proofs.Link.Poke.OptimizeLink

namespace Formalization.Link.Workers.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Worker SkaModel.Opt
open SkaModel.Raw.RawStGenCheck Gen.OptimizeOnce
attribute [local irreducible] optimizeContext layer2
noncomputable section

def topoArm := (slot? armtab.«s5/bb-topo».cax optimizeContext).getD (A 0)
def topoFol := fastBody topoArm

theorem topo_at : slot? armtab.«s5/bb-topo».cax optimizeContext = some topoArm := by
  unfold topoArm optimizeContext
  kernel_rfl

theorem topo_gate : nock optimizeContext topoArm =
    some (C topoFol (C (fastBunt topoArm) optimizeContext)) := by
  apply fastArm_nock
  unfold FastArm fastBody fastBunt topoArm optimizeContext
  kernel_rfl

theorem topo_formula : topoFol = store.env «s5/bb-topo/$».row.f := by
  unfold topoFol topoArm fastBody optimizeContext
  kernel_rfl

set_option maxRecDepth 100000 in
theorem topo_context : fits store bb_topo_context optimizeContext := by
  unfold optimizeContext; prove_fits

theorem topo_link {bl : TM Blob} {fuel : Nat} {ks : List Nat} (nl : NoLti bl)
    (h : bbTopo fuel bl = some ks) :
    nock (C topoFol (C (blN bl) optimizeContext)) topoFol = some (listNoun A ks) := by
  rw [topo_formula,bb_topo_formula]
  exact nock_of_minkR («s5/bb-topo».link libP topo_context fuel bl optimizeContext_layer2 ks
    ((bbTopoC_eq fuel bl nl).trans h) (A 0) [])

def sample (s : Straight TM) (l : Live) (m : Noun) := C s.toNoun (C (liveN l) m)

theorem start (s : Straight TM) (l : Live) (m : Noun) {fuel : Nat} {ks : List Nat}
    (nl : NoLti s.blocks) (h : bbTopo fuel s.blocks = some ks) :
    nock (C trimFol (C (sample s l m) optimizeContext)) trimFol =
      walkRun s l m ks.reverse HoonSet.empty HoonMap.empty := by
  have ht := topo_link nl h
  have hr := nock_of_minkR (flop_link libP A ks (A 0) [])
  have empty : FinMap.setNoun (HoonSet.empty : SetN) = A 0 :=
    HoonSet.toNoun_empty (S := SetN)
  rw [congrArg (nock _) trim_body]
  unfold blN at ht
  simp [trimBody,sample,nock_exec,Straight.toNoun,optimizeContext_layer2,
    flop.arm_at,topo_at,topo_gate,ht,hr,walkRun,walkFrame,actGate,context,blN,
    empty,HoonMap.toNoun_empty]

theorem scan {raw s : Straight TM} {ks : List Nat} (opt : Optimized raw s ks)
    (l : Live) (m : Noun) {out : TM Blob} {t : List Nat}
    (hw : walk (masks l) s.blocks ks.reverse HoonMap.empty [] = some (out,t)) :
    ∃ v, mask v = observed t ∧
      nock (C trimFol (C (sample s l m) optimizeContext)) trimFol = walkRun s l m [] v out := by
  obtain ⟨fuel,ht⟩ := opt.order
  have hu : mask HoonSet.empty = observed [] := by
    funext i
    simp [mask,observed,HoonSet.mem_empty]
  rw [start s l m opt.plain ht]
  exact walk_link s l m opt.plain hu hw

theorem mono {raw s : Straight TM} {ks : List Nat} (opt : Optimized raw s ks) (l : Live) :
    ∃ out seen, walk (masks l) s.blocks ks.reverse HoonMap.empty [] = some (out,seen) ∧
      returns trimFol (sample s l (A 0)) optimizeContext
        (C (A 0) ({s with blocks := out} : Straight TM).toNoun) := by
  obtain ⟨out,t,hw⟩ := opt.scan (masks l)
  obtain ⟨v,_,he⟩ := scan opt l (A 0) hw
  exact ⟨out,t,hw,he.trans (walk_mono_exit s l out v)⟩

end
end Formalization.Link.Workers.Trim
