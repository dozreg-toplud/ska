import proofs.Link.Workers.Certified

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 380000
open Lazy SkaModel.RunSpec SkaModel.Raw

def LinkedAt (L : LongB FinMap) (j : JX FinMap Total.Regs) (mode : Bool) (offer : Lay) (n : Nomm)
    (goal : CGoalL LS) (region : List Nat) (op : CMS TM (NextL LS)) :=
  ∀ {c} {g : GenSf TM} {r u}, Memo L j c → g.g.drop = false → op g = some (r,u) →
    ∀ pend b, ∃ d, Memo L j d ∧ Keeps c d ∧
      nock (frame mode n goal region offer (door g (cacheNoun c) (args L j pend) b)) trap =
        some (C (nextNoun r) (state u (cacheNoun d)))

def Linked (L : LongB FinMap) (j : JX FinMap Total.Regs) (mode : Bool) (k : Nat) (offer : Lay) (n : Nomm) :=
  ∀ goal region, LinkedAt L j mode offer n goal region (run L j mode k offer n goal region)

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c : CacheX} {who : Bell}
  {p q : Nomm} {offer : Lay} {key : Option Noun} {a : Sock}
  {z : Worker.Entry} {sur : NeedOrd} {sf mode : Bool} {k : Nat}
  {goal : CGoalL LS} {region : List Nat} {g u : GenSf TM} {r : NextL LS}

theorem formula_link (qR : Linked L j mode k offer q) (th : Jmp)
    (hc : Memo L j c) (hd : g.g.drop = false)
    (h : (if safeFolFol q then pure ⟨ofSure Sure.bunt,th⟩
      else run L j mode k offer q (.next (ofSure Sure.bunt) th) region : CMS TM (NextL LS)) g = some (r,u)) :
    ∀ pend b, ∃ d, Memo L j d ∧ Keeps c d ∧ u.g.drop = false ∧
      formulaStep mode q th region offer (door g (cacheNoun c) (args L j pend) b) (state g (cacheNoun c)) =
        some (C (nextNoun r) (state u (cacheNoun d))) := by
  intro pend b
  unfold formulaStep
  split at h
  next hs =>
    change some (_,g) = some (r,u) at h
    cases h
    exact ⟨c,hc,.refl _,hd, ite_eq_left hs⟩
  next hs =>
    obtain ⟨d,hm,hk,hq⟩ := qR _ _ hc hd h pend b
    exact ⟨d,hm,hk,(drop_ofS h).trans hd,(ite_eq_right hs).trans hq⟩

theorem invoke_link (pR : Linked L j mode k offer p) (qR : Linked L j mode k offer q)
    (cert : Certified L j c p q offer who key a z sur sf) (hd : g.g.drop = false)
    (h : invoke L j (run L j mode k offer) p q who key goal region z sur sf g = some (r,u)) :
    ∀ pend b, ∃ d, Memo L j d ∧ Keeps c d ∧ ∀ pu,
      nock (C pu (frame mode (.n2 p q (some (who,key,a))) goal region offer
        (door g (cacheNoun c) (args L j pend) b))) setup = some (C (nextNoun r) (state u (cacheNoun d))) := by
  intro pend b
  obtain ⟨v,t,baked,need,hp,hq,hk,hv,_,hb,_,hz,sel,hn,h1,h2,hsf⟩ := cert
  simp only [invoke,bind,StateT.bind,liftS,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.exists,
    Prod.mk.injEq] at h
  obtain ⟨_,_,⟨n,G,ha,rfl,rfl⟩,o,s,hblk,arg,s1,har,fol,s2,hfol,_,_,⟨past,H,ht,rfl,rfl⟩,sub,s3,hsub,hc⟩ := h
  obtain ⟨d,hm,hk1,hstart⟩ := direct_start hk hv hb hz sel hn h1 h2 hsf hd ha hblk
  have hG : G.drop = false := (DK.ok_needOrdAllocRegs z.need trivial).keep _ _ _ ha |>.trans hd
  have hs : s.g.drop = false :=
    ((DK.ok_blocks goal trivial who trivial key trivial (Treap.get j.cole who) trivial z trivial sf trivial sur trivial n trivial).keep
      {g with g := G} o s hblk).trans hG
  have hs1 : s1.g.drop = false :=
    ((DK.ok_argStep n trivial o trivial region trivial).keep _ _ _ har).trans hs
  obtain ⟨e,he,hk2,hs2,heq⟩ := formula_link qR (g := s1) (region := region) arg.th hm hs1 hfol pend b
  have hH : H.drop = false := (drop_of ht).trans hs2
  obtain ⟨f,hf,hk3,hep⟩ := pR _ _ (g := {s2 with g := H}) he hH hsub pend b
  have hs3 : s3.g.drop = false := (drop_ofS hsub).trans hH
  refine ⟨f,hf,hk1.trans (hk2.trans hk3),?_⟩
  intro pu
  apply hstart mode region pend b pu
  have hf' := copy_link (args L j pend) b (cacheNoun f) hs3 hc
  have hend := end_run mode p q goal region offer pu who key a (Treap.get j.cole who) z sf
    (calleeSureX d who) n b (cacheNoun d) o j pend (arg := arg) heq hs2 ht hep hf'
  exact tail_run mode p q goal region offer pu who key a (Treap.get j.cole who) z sf (calleeSureX d who)
    n (args L j pend) b (cacheNoun d) o {g with g := G} hs har hend

end
end Formalization.Link.Workers.Run
