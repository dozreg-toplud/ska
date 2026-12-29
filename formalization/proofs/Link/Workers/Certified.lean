import proofs.Link.Workers.Drop

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open Lazy SkaModel.RunSpec SkaModel.Raw

structure Valid (L : LongB FinMap) : Prop where
  inv : InvB libP L
  cover : CallsCover L.code
  inside : CallsIn L.code

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c : CacheX} {who : Bell}
  {p q : Nomm} {offer : Lay} {key : Option Noun} {a : Sock}
  {z : Worker.Entry} {sur : NeedOrd} {sf : Bool}

def Certified (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX)
    (p q : Nomm) (offer : Lay) (who : Bell) (key : Option Noun) (a : Sock)
    (z : Worker.Entry) (sur : NeedOrd) (sf : Bool) : Prop :=
  ∃ v plan baked need hp hq,
    who.less ≠ .void ∧ layOf p offer = some v ∧ planFor L j who = some plan ∧
    bakeNeedOrd plan who.less = some baked ∧ Body.Reads L j who sur ∧
    route key v plan baked sur who.less = some z ∧ Selected L j c who key p offer v sur z ∧
    needSoft z.need sur who.less = some need ∧ hinted (codeTabOf L.code).pure p = some hp ∧
    hinted (codeTabOf L.code).pure q = some hq ∧ sf = softResult v z a need hp hq

theorem prepare_total (hL : Valid L) (hc : Memo L j c) (hx : ∃ m, realOf L.code who = some m)
    (ha : Axis10 p) (h1 : Hinted (codeTabOf L.code).pure p) (h2 : Hinted (codeTabOf L.code).pure q)
    (offer : Lay) (key : Option Noun) (a : Sock) :
    ∃ z sur sf, prepareArgs L j p q offer who key a = some (z,sur,sf) ∧
      Certified L j c p q offer who key a z sur sf := by
  obtain ⟨v,n,plan,baked,sur,z,hv,hm,ht,_,hb,hs,hz,sel⟩ :=
    select_call hL.inv hL.cover hL.inside hc hx ha offer key
  obtain ⟨m,hx⟩ := hx
  have hk := scan_less hL.inv who m hx
  obtain ⟨need,hn⟩ := needSoft_some z.need sur _ hk
  obtain ⟨hp,h1⟩ := h1.some
  obtain ⟨hq,h2⟩ := h2.some
  have hp' : planFor L j who = some plan := by simp [planFor,hm,ht]
  refine ⟨z,sur,_,?_,v,plan,baked,need,hp,hq,hk,hv,hp',hb,hs,hz,sel,hn,h1,h2,rfl⟩
  simp [prepareArgs,hv,hp',bakedFor,hb,readFor_eq L j hs,hz,hn,h1,h2]

theorem invoke_total {R : RunFn} (pR : RunKeepsR (env L j) R p) (qR : RunKeepsR (env L j) R q)
    (h1 : Hinted (codeTabOf L.code).pure p) (h2 : Hinted (codeTabOf L.code).pure q)
    (cert : Certified L j c p q offer who key a z sur sf)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM) (hf : Fresh s) (h0 : GoalPre s goal) :
    Ret (invoke L j R p q who key goal region z sur sf) s (fun r u => RunPost s goal r u ∧ EntG s goal r u) := by
  obtain ⟨v,plan,baked,need,hp,hq,hk,_,_,hb,_,hz,_,_,_,_,hsf⟩ := cert
  have sh := (routed hk hb hz).1
  unfold invoke
  refine Ret.bind (Ret.liftS (allocRegs_ret z.need s.g sh)) fun n sA hA => ?_
  obtain ⟨⟨hor,hnd,hrg,hnp,hnl,hto⟩,hsoft,hsofp⟩ := hA
  have kA : KeepsL s sA := ⟨hor.keepsR,hsofp,SoftHeads.of_eq hsoft⟩
  have hne : sf = true → n ≠ Need.none := by
    rintro ht rfl
    simp [softResult,← hto,needToOrd,cellSound,ht] at hsf
  refine Ret.bind (blocks_total goal who key _ z sf sur n (hf.keepM kA.keepsM) (h0.keepL kA))
    fun o s6 hcb => ?_
  exact (call_rest pR qR h1 h2 region hf kA hcb hne hnd hrg hnp hnl).mono fun _ _ h => ⟨h.1,h.2.ent⟩

end
end Formalization.Link.Workers.Run
