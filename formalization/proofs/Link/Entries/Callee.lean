import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.ColdCache
import proofs.Link.Entries.Discovery

namespace Formalization.Link.Entries.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Nary Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def calleeArm := (slot? armtab.«s6/comp/$/callee-need».bax battery).getD (A 0)
def calleeFol := plainBody calleeArm

theorem callee_eq : calleeFol = calleeBody := by
  unfold calleeFol plainBody calleeArm battery calleeBody
  kernel_rfl

theorem dropping_at (d : Noun) : slot? armtab.«s6/comp/$/dropping».cax (C battery d) = some dropping := by
  have h : slot? armtab.«s6/comp/$/dropping».bax battery = some dropping := by unfold battery dropping; kernel_rfl
  exact h

def ordArm := (slot? armtab.«s6/bake-need-ord».cax compileSccContext).getD (A 0)
def ordFol := fastBody ordArm
theorem ord_at : slot? armtab.«s6/bake-need-ord».cax compileSccContext = some ordArm := by
  unfold ordArm compileSccContext; kernel_rfl
theorem ord_gate : nock compileSccContext ordArm = some (C ordFol (C (fastBunt ordArm) compileSccContext)) := by
  apply fastArm_nock
  unfold FastArm fastBunt fastBody ordArm compileSccContext
  kernel_rfl

theorem ord_link {t r : NeedOrd} {k : Sock} (h : bakeNeedOrd t k = some r) :
    returns ordFol (C t.toNoun k.toNoun) compileSccContext r.toNoun := by
  have he : ordFol = Gen.NeedFits.formula2 := by
    unfold ordFol fastBody ordArm compileSccContext
    kernel_rfl
  have hf : fits Gen.NeedFits.store Gen.NeedFits.bake_need_ord_context compileSccContext := by
    unfold compileSccContext
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.NeedFits.«s6/bake-need-ord».link libP hf t k r h (A 0) [])

attribute [local irreducible] compileSccContext battery gate layer2

variable {g : GenSf TM} (ca ls b : Noun) (who : Bell)

theorem callee_drop (hd : g.g.drop = true) :
    returns calleeFol who.toNoun (door g ca ls b) (C NeedOrd.this.toNoun (state g ca)) := by
  unfold returns door state
  rw [callee_eq]
  simp [calleeBody,nock_exec,genSfNoun,genNoun,dropping_at,dropping,modeNoun,hd,NeedOrd.toNoun,Tag.this]

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} (pend : Noun)

theorem callee_live {out : Noun} {t r : NeedOrd} (hd : g.g.drop = false)
    (hp : returns shapeFol who.toNoun (door g ca (args L j pend) b)
      (C t.toNoun (state g out))) (hr : bakeNeedOrd t who.less = some r) :
    returns calleeFol who.toNoun (door g ca (args L j pend) b) (C r.toNoun (state g out)) := by
  have hg := nock_of_minkR (getByB_link libP Ring.toNoun j.cole who (A 0) [])
  have hb := ord_link hr
  unfold returns at hp hb ⊢
  rw [callee_eq]
  simp only [door,pay,args,jetsNoun,state,genSfNoun,genNoun,softFrame,modeNoun,hd,Bool.false_eq_true,ite_false] at hp ⊢
  simp [calleeBody,nock_exec,dropping_at,dropping,layer_at,by.arm_at,by_arm,by.get.arm_at,hg,
    biff.arm_at,biff.arm,Work.cold,shape_at,shape_gate,hp,ord_at,ord_gate,hb]

structure Tables (c d : CacheX) : Prop where
  mono : d.mono = c.mono
  nary : d.nary = c.nary
  sure : d.rest.sure = c.rest.sure
  live : d.rest.live = c.rest.live

theorem Tables.refl (c : CacheX) : Tables c c := ⟨rfl,rfl,rfl,rfl⟩

variable {c : CacheX} {n : Nomm} {t : NeedOrd}

theorem fetch (hin : CallsIn L.code) (hc : Cold.Facts L j c)
    (hm : Cold.model L j who = some n) (ht : inputShape who n = some t) (hB : InvB libP L) :
    ∃ d, Cold.Facts L j d ∧ Tables c d ∧ Treap.get d.rest.shapes who = some t ∧
      ∀ pend caller g, returns shapeFol who.toNoun (door g (cacheNoun c) (args L j pend) caller)
        (C t.toNoun (state g (cacheNoun d))) := by
  cases he : Treap.get c.rest.shapes who with
  | some r =>
    obtain rfl := hc.unique hm ht r he
    exact ⟨c,hc,.refl _,he,fun _ _ _ => shape_hit _ _ _ _ _ he⟩
  | none =>
    obtain ⟨d,hd,hv,-⟩ := Cold.run_spec hB hin (Nat.le_refl _) hc.valid hm
    have h := (hc.after hv).write hm ht
    have hh : Treap.get d.rest.shapes who = Option.none := hv.shapes ▸ he
    simp only [remember,hh,Option.isSome_none,Bool.false_eq_true,ite_false] at h
    refine ⟨cacheShape d who t,h,⟨hv.mono,hv.nary,hv.sure,hv.live⟩,?_,fun p _ _ => ?_⟩
    · simp [cacheShape,Treap.get_put]
    · exact shape_miss _ _ _ _ _ he (Cold.link L j p hin hd) ht

theorem callee (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Cold.Facts L j c) (hb : ∃ n, realOf L.code who = some n) :
    ∃ d n t r, Cold.model L j who = some n ∧ inputShape who n = some t ∧ Complete t ∧
      bakeNeedOrd t who.less = some r ∧ Tree r ∧ Cold.Facts L j d ∧ Tables c d ∧
      ∀ pend caller (g : GenSf TM), g.g.drop = false →
        returns calleeFol who.toNoun (door g (cacheNoun c) (args L j pend) caller)
          (C r.toNoun (state g (cacheNoun d))) := by
  obtain ⟨n,hm,ha,-⟩ := Cold.model_total hB hcov hin hb j
  obtain ⟨t,ht,hw⟩ := shape_total who ha
  obtain ⟨r,hr,hs⟩ := hw.tree.baked who.less
  obtain ⟨d,hv,hf,-,hp⟩ := fetch who hin hc hm ht hB
  exact ⟨d,n,t,r,hm,ht,hw,hr,hs,hv,hf,fun p caller g hd =>
    callee_live _ _ _ _ hd (hp p caller g) hr⟩

end
end Formalization.Link.Entries.Body
