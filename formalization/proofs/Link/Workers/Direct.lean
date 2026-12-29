import proofs.Total.DrvFinal
import proofs.Link.Workers.CallBlocks

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000
open SkaModel.RunSpec SkaModel.Raw

variable {goal : CGoalL LS} {who : Bell} {key : Option Noun} {z : Worker.Entry}
    {sf : Bool} {sur : NeedOrd} {n : Need} {v offer : Lay} {plan baked : NeedOrd}
    {p q : Nomm} {a : Sock} {need hp hq : Bool}

theorem routed (hk : who.less ≠ .void) (hb : bakeNeedOrd plan who.less = some baked)
    (hz : route key v plan baked sur who.less = some z) :
    ShapeOK z.need ∧ (z = .whole ∨ plainKey key) := by
  have aux (hn : choose v plan baked sur who.less = some z) : ShapeOK z.need := by
    obtain ⟨_,he,h⟩ := choose_total v plan baked sur hk
    rw [hn] at he
    cases he
    rcases h with rfl|rfl
    · exact trivial
    · exact snormO_shapeOK _ (bakeNeedOrd_norm _ _ _ hb)
  rcases key with _|(_|⟨x,y⟩)
  · exact ⟨aux hz,.inr (.inl rfl)⟩
  · exact ⟨aux hz,.inr (.inr ⟨_,rfl⟩)⟩
  · change some Worker.Entry.whole = some z at hz
    cases hz
    exact ⟨trivial,.inl rfl⟩

theorem alloc_head (hk : z = .whole ∨ plainKey key) {g G : Comp.Gen TM}
    (ha : needOrdAllocRegs z.need g = some (n,G)) : HasHead z key (flattenNeed n) := by
  intro h
  have hn : z ≠ .whole := by
    rintro rfl
    change some (Need.this g.re, {g with re := g.re+1}) = some (n,G) at ha
    cases ha
    contradiction
  exact ⟨hn,hk.resolve_left hn⟩

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {c d : CacheX}
    {g u : GenSf TM} {G : Comp.Gen TM} {o : Nat}

theorem blocks_cached (hc : z.reads v = true → Treap.get d.rest.sure who = some sur)
    (hf : sf = softResult v z a need hp hq) (rin : Option Ring) :
    blocks goal who key rin z sf (calleeSureX d who) n = blocks goal who key rin z sf sur n := by
  cases sf with
  | false => simp [blocks,writeSoft]
  | true =>
    have hr : z.reads v = true := by
      cases he : z.reads v
      · simp [softResult,he] at hf
      · rfl
    simp [calleeSureX,hc hr]

/-- All cache-dependent execution up to the continuation. The emitted
block uses the semantic read summary, including on a cache miss. -/
theorem direct_start
    (hk : who.less ≠ .void) (hv : layOf p offer = some v)
    (hb : bakeNeedOrd plan who.less = some baked)
    (hz : route key v plan baked sur who.less = some z)
    (sel : Selected L j c who key p offer v sur z)
    (hn : needSoft z.need sur who.less = some need)
    (h1 : hinted (codeTabOf L.code).pure p = some hp) (h2 : hinted (codeTabOf L.code).pure q = some hq)
    (hf : sf = softResult v z a need hp hq)
    (hd : g.g.drop = false) (ha : needOrdAllocRegs z.need g.g = some (n,G))
    (hblk : blocks goal who key (Treap.get j.cole who) z sf sur n {g with g := G} = some (o,u)) :
    ∃ d, Memo L j d ∧ Keeps c d ∧
      ∀ mode region pend b pu out,
      nock (C (C (A o) (state u (cacheNoun d)))
        (blocksFrame mode p q goal region offer b {g with g := G} d pu who key a z n L j pend sf)) tailBody = some out →
      nock (C pu (frame mode (.n2 p q (some (who,key,a))) goal region offer
        (door g (cacheNoun c) (args L j pend) b))) setup = some out := by
  obtain ⟨d,hm,hk',hc,hs⟩ := sel
  obtain ⟨sh,plain⟩ := routed hk hb hz
  have hG : G.drop = false := by
    obtain ⟨_,_,he,hkeep,_⟩ := allocRegs_ret _ g.g sh
    rw [ha] at he
    cases he
    exact hkeep.keepsR.keep.drop.trans hd
  rw [← blocks_cached hc hf] at hblk
  refine ⟨d,hm,hk',?_⟩
  intro mode region pend b pu out ht
  have hs' := soft_cached mode p q goal region offer b {g with g := G} d (Treap.get j.cole who) pu who
    key a z (needNoun n) (listNoun A (flattenNeed n)) L j pend hv hc hn h1 h2 hk
  rw [← hf] at hs'
  have he := blocks_link goal who key (Treap.get j.cole who) z sf (calleeSureX d who) n mode p q
    region offer pu a (args L j pend) b (cacheNoun d) (g := {g with g := G}) hG (alloc_head plain ha) hblk
  exact setup_run mode p q goal region offer b g c d pu who key a z n L j pend sf hd hG
    (hs mode q goal region pend b g _ pu a) ha hs' he ht

end
end Formalization.Link.Workers.Run
