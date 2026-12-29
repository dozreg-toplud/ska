import proofs.Link.Workers.CallFrame

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
attribute [local irreducible] trap simple runFol battery gate compileSccContext layer2
variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat)
  (offer : Lay) (b : Noun) (g : GenSf TM) (c d : CacheX)
  (pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (z : Worker.Entry) (n : Need) (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun)
  (sf : Bool)

def blocksFrame :=
  C (flag sf) (C (calleeSureX d who).toNoun
    (sureFrame mode p q goal region offer b g d (Treap.get j.cole who) pu who key a z
      (needNoun n) (listNoun A (flattenNeed n)) L j pend))

theorem setup_run {G : Comp.Gen TM} {res out : Noun} (hd : g.g.drop = false) (hG : G.drop = false)
    (hp : nock (pickFrame mode p q goal region offer (args L j pend) b g (cacheNoun c)
      (unitNoun Ring.toNoun (Treap.get j.cole who)) pu who key a)
        pickBody = some (C (decision z) (state g (cacheNoun d))))
    (ha : needOrdAllocRegs z.need g.g = some (n,G))
    (hs : nock (C (calleeSureX d who).toNoun
      (sureFrame mode p q goal region offer b {g with g := G} d (Treap.get j.cole who) pu who key a z
        (needNoun n) (listNoun A (flattenNeed n)) L j pend)) softBody = some (flag sf))
    (hb : nock (blocksFrame mode p q goal region offer b {g with g := G} d pu who key a z n L j pend sf)
      blocksBody = some res)
    (ht : nock (C res (blocksFrame mode p q goal region offer b {g with g := G} d pu who key a z n L j pend sf))
      tailBody = some out) :
    nock (C pu (frame mode (.n2 p q (some (who,key,a))) goal region offer
      (door g (cacheNoun c) (args L j pend) b))) setup = some out := by
  have hg := nock_of_minkR (getByB_link libP Ring.toNoun j.cole who (A 0) [])
  have hr := sure_read mode p q goal region offer b {g with g := G} d
    (Treap.get j.cole who) pu who key a z (needNoun n) (listNoun A (flattenNeed n)) L j pend
  have hal := alloc_link (args L j pend) b (cacheNoun d) hd ha
  have hf := flat_link n {g with g := G} (cacheNoun d) (args L j pend) b hG
  obtain ⟨f,he⟩ := decision_eq z
  simp only [returns,blocksFrame,sureFrame,pickFrame,frame,door,pay,args,jetsNoun,
    Nomm.toNoun,he] at hp hr hs hb ht hal hf ⊢
  simp [setup,nock_exec,layer_at,by.arm_at,by_arm,by.get.arm_at,hg,biff.arm_at,biff.arm,
    Work.cold,hp,alloc_at,alloc_gate,hal,flat_at,flat_gate,hf,hr,hs,hb,ht]

end
end Formalization.Link.Workers.Run
