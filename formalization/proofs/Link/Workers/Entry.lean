import proofs.Link.Workers.Generated
import proofs.Sound.Workers.CoerceTotal
import proofs.Total.ColMember

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX} {b : Bell}
    {mode : Bool} {n : Nomm} {t : NeedOrd} {nx : NextL LS} {s : GenSf TM}


theorem shape_complete (h : Complete t) : ShapeOK t := by
  induction h with
  | leaf => trivial
  | pair ha _ ih jh =>
    refine ⟨fun h => ?_,ih,jh⟩
    have e := h.1
    rw [e] at ha
    cases ha

theorem Generated.noTarget (h : Generated L j b mode n t nx s) : ¬ Tgt s.g.blocks nx.th.there := by
  apply h.entry.2
  left
  rcases h.entry.1 with e|e
  · exact e
  · simp [goalTh] at e

theorem Generated.jump (h : Generated L j b mode n t nx s) : nx = ⟨nx.laz,jmp0 nx.th.there⟩ := by
  have ha := h.post.th.args
  obtain ⟨l,⟨a,o⟩⟩ := nx
  change a = [] at ha
  subst a
  rfl

theorem coerce (P : RunPost start .done nx s) {cape : Cape} {nd : Need} {G : Comp.Gen TM}
    (hc : Complete (needToOrd nd)) (ho : OnlyRe s.g G) (hnl : noLax nd = true)
    (hr : ∀ x ∈ flattenNeed nd, s.g.re ≤ x ∧ x < G.re) :
    Ret (workerLazyS nd cape nx.th.there nx.laz : CMS TM Unit) {s with g := G}
      (fun _ s' => KeepsL {s with g := G} s') := by
  have k : KeepsL s {s with g := G} := keepsL_onlyRe ho
  have gate : GateOK s nx.th.there nx.laz.sure :=
    ⟨P.need.look, P.need.regs,
      ⟨fun _ => P.th.blk, fun sp hs => by rw [P.th.plain] at hs; cases hs⟩,
      fun sp hs => by rw [P.th.plain] at hs; cases hs⟩
  have shape : ∀ sur : Sure LS, NeedOK s.g.re sur.ned → WorkerShape {s with g := G} cape nd sur := by
    intro sur hreg
    exact ⟨hnl, fun r hr' => ⟨(hr r hr').2, fun hin =>
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hreg.2 r hin) (hr r hr').1)⟩, hc⟩
  exact workerLazyS_ret (gate.keep k.keepsM fun h => h) (shape _ P.need.regs)
    (fun e he => (P.need.ents.1 e he).keep k.keepsM fun h => h)
    (fun e he => shape _ (P.need.ents.1 e he).regs)

inductive AtEntry (b : Bell) (t : NeedOrd) (nx : NextL LS) (s : GenSf TM) :
    Bool → Nat → Need → List (Nat × Noun) → GenSf TM → Prop where
  | unary {o r u} (hk : kerfS nx s = some ((o,r),u)) :
      AtEntry b t nx s true o (.this r) [] u
  | split {cape dat nd G d imm u}
      (hb : b.less = .mk cape dat)
      (ha : needOrdAllocRegs t s.g = some (nd,G))
      (hbake : bakeNeed nd b.less = some (d,imm))
      (hl : workerLazyS nd cape nx.th.there nx.laz {s with g := G} = some ((),u)) :
      AtEntry b t nx s false nx.th.there d imm u

theorem Generated.atEntry (hL : Valid L) (hb : ∃ m, realOf L.code b = some m)
    (h : Generated L j b mode n t nx s) :
    ∃ o d imm u, AtEntry b t nx s mode o d imm u ∧ noLax d = true ∧ Total.Blk u.g o := by
  cases mode with
  | true =>
    obtain ⟨⟨o,r⟩,u,hk,_,_,hu⟩ := kerfS_keeps h.post.fresh h.post.need h.post.th
    exact ⟨_,_,_,_,.unary hk,rfl,hu⟩
  | false =>
    obtain ⟨m,hm⟩ := hb
    cases hk : b.less with
    | void => exact absurd hk (scan_less hL.inv b m hm)
    | mk cape dat =>
      obtain ⟨nd,G,ha,ho,_,hr,_,hnl,ht⟩ := allocRegs_ret t s.g (shape_complete h.complete)
      obtain ⟨⟨d,imm⟩,hd,hd'⟩ := bakeGo_some nd b.less [] hnl
      obtain ⟨_,u,hl,k⟩ := coerce (cape := cape) h.post (ht.symm ▸ h.complete) ho hnl hr
      exact ⟨_,_,_,_,.split hk ha hd hl,hd',(h.post.th.blk.keep ho.keepsR.keep).keep k.g.keep⟩

end
end Formalization.Link.Workers.Run
