import proofs.Sound.Workers.TrimPath
import proofs.Sound.Workers.Extend
import proofs.Sound.Compile.FinExec
import proofs.Sound.Optimizer.OptSwitchWalkAll

namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open Formalization.SkaModel.Raw.RawStGenCheck RunSpec
variable {σ : Type} {O O' : Oracle σ} {l : Masks} {F : Frame → Frame}
    {R : Trace → Trace → Prop} {lib : Lib} {gul : Noun} {st st' : σ}
    {m m' r : Map (Option Noun)} {t t' : Trace} {a : Tone} {s : List Nat}
variable {x : Noun} {vs : List Noun} {seen : List Nat} {out : TM Blob} {c : Straight TM}

theorem Sim.unary (H : Sim l F R O O' gul) (order : OrderOK c.blocks ks)
    (plain : NoLti c.blocks)
    (hw : walk l c.blocks ks.reverse HoonMap.empty [] = some (out,seen))
    (h : execEntry lib O st c vs t gul = some (a,st')) :
    ∃ a', execEntry lib O' st { c with blocks := out } vs (t.map F) gul = some (a',st') ∧
      Result R a a' := by
  obtain ⟨_,scan⟩ := order.scan hw
  exact H.entry (c' := {c with blocks := out}) scan plain h (fun _ _ => rfl)

variable {libS : Lib} [LibAt libS]

theorem Sim.split_run (H : Sim l F R O O' gul) (order : OrderOK c.blocks ks)
    (plain : NoLti c.blocks)
    (hw : walk l c.blocks ks.reverse HoonMap.empty [] = some (out,seen))
    {cut : Cut} (hc : cutInput (observed seen) c.need 0 = some cut)
    (hs : SkaModel.split c.need x = some vs)
    (h : execEntry libT O st c vs t gul = some (a,st')) :
    ∃ a', execEntry libT O' st ⟨cut.need,cut.keys.length,mapVals (renBlob cut.rename) out⟩
      (select (observed seen) 0 vs) (t.map F) gul = some (a',st') ∧ Result R a a' := by
  obtain ⟨_,scan⟩ := order.scan hw
  obtain ⟨m,ha,hr⟩ := Cut.selected hc hs
  obtain ⟨a',e,h'⟩ := H.entry (c' := {c with blocks := out}) scan plain h ha
  refine ⟨_,?_,h'⟩
  change execAt O' {c with blocks := out} gul st m (t.map F) (jmp0 0) = some (a',st') at e
  have sup := (supported_walk (by intro _ _ h; rw [HoonMap.get_empty] at h; cases h) hw).2
  rw [execAt_runFrom] at e
  rw [execEntry_runFrom]
  exact (runFrom_ren (Cut.extend_inj hc) O' out _ gul (Cut.ren_supported hc sup) st _ _ _
    (jmp0 0) hr).symm.trans e


theorem switch_preserves {z : Straight Map} [MapKeys Map] {fuel : Nat} {out : Map Blob}
    (ha : Acyclic z.blocks) (hs : switchChains fuel z.blocks = some out) :
    Opt.Keeps z (withBlocks z out) := by
  obtain ⟨topo,ht,hw⟩ := Option.bind_eq_some_iff.mp hs
  exact switchWalk_all z (bbTopo_ok ha ht) topo [] [] z.blocks [] _ out rfl
    (fun _ h => absurd h List.not_mem_nil) (swi_nil _ _) (keeps_refl z) hw

theorem exec_switch {z : Straight Map} [MapKeys Map] {fuel : Nat} {out : Map Blob}
    (ha : Acyclic z.blocks) (hs : switchChains fuel z.blocks = some out)
    (h : execEntry lib O st z vs t gul = some (a,st')) :
    execEntry lib O st (withBlocks z out) vs t gul = some (a,st') :=
  ((switch_preserves ha hs).2.2.2 _ _ _ _ _ _ _ (successful_entry h)).1.trans h

end Formalization.SkaModel.Worker
