import proofs.Link.Workers.ColdCache
import proofs.Link.Workers.Discovery

namespace Formalization.Link.Workers.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Worker Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

def calleeBody : Noun :=
  (C (A 6) (C (C (A 9) (C (A 12026) (C (A 0) (A 7)))) (C (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 0) (A 30))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 130238))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 2042))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 47870) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 8) (C (C (A 9) (C (A 5596) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 252)))) (C (A 0) (A 2)))))))) (C (A 0) (A 254))))))))))) (C (C (A 0) (A 5)) (C (A 0) (A 126)))))))))))))

def calleeArm := (slot? 8056814 battery).getD (A 0)
def calleeFol := plainBody calleeArm

theorem callee_eq : calleeFol = calleeBody := by
  unfold calleeFol plainBody calleeArm battery calleeBody
  kernel_rfl

def dropping := C (A 5) (C (C (A 1) (A 1886351972)) (C (A 0) (A 110)))
theorem dropping_at (d : Noun) : slot? 12026 (C battery d) = some dropping := by
  have h : slot? 7930 battery = some dropping := by unfold battery dropping; kernel_rfl
  rw [← h]; simp [slot?,axisPath,axisPathFuel,slotAtPath]

def ordArm := (slot? 5596 compileSccContext).getD (A 0)
def ordFol := fastBody ordArm
theorem ord_at : slot? 5596 compileSccContext = some ordArm := by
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
    (hp : returns planFol who.toNoun (door g ca (args L j pend) b)
      (C t.toNoun (state g out))) (hr : bakeNeedOrd t who.less = some r) :
    returns calleeFol who.toNoun (door g ca (args L j pend) b) (C r.toNoun (state g out)) := by
  have hg := nock_of_minkR (getByB_link libP Ring.toNoun j.cole who (A 0) [])
  have hb := ord_link hr
  unfold returns at hp hb ⊢
  rw [callee_eq]
  simp only [door,pay,args,jetsNoun,state,genSfNoun,genNoun,softFrame,modeNoun,hd,Bool.false_eq_true,ite_false] at hp ⊢
  simp [calleeBody,nock_exec,dropping_at,dropping,layer_at,by.arm_at,by_arm,by.get.arm_at,hg,
    biff.arm_at,biff.arm,Work.cold,plan_at,plan_gate,hp,ord_at,ord_gate,hb]

structure Tables (c d : CacheX) : Prop where
  mono : d.mono = c.mono
  nary : d.nary = c.nary
  sure : d.rest.sure = c.rest.sure
  live : d.rest.live = c.rest.live

theorem Tables.refl (c : CacheX) : Tables c c := ⟨rfl,rfl,rfl,rfl⟩

variable {c : CacheX} {n : Nomm} {t : NeedOrd}

theorem fetch (hin : CallsIn L.code) (hc : Cold.Facts L j c)
    (hm : Cold.model L j who = some n) (ht : inputPlan n = some t) (hB : InvB libP L) :
    ∃ d, Cold.Facts L j d ∧ Tables c d ∧ Treap.get d.rest.plans who = some t ∧
      ∀ pend caller g, returns planFol who.toNoun (door g (cacheNoun c) (args L j pend) caller)
        (C t.toNoun (state g (cacheNoun d))) := by
  cases he : Treap.get c.rest.plans who with
  | some r =>
    obtain rfl := hc.unique hm ht r he
    exact ⟨c,hc,.refl _,he,fun _ _ _ => plan_hit _ _ _ _ _ he⟩
  | none =>
    obtain ⟨d,hd,hv,-⟩ := Cold.run_spec hB hin (Nat.le_refl _) hc.valid hm
    have h := (hc.after hv).write hm ht
    have hh : Treap.get d.rest.plans who = Option.none := hv.plans ▸ he
    simp only [remember,hh,Option.isSome_none,Bool.false_eq_true,ite_false] at h
    refine ⟨planned d who t,h,⟨hv.mono,hv.nary,hv.sure,hv.live⟩,?_,fun p _ _ => ?_⟩
    · simp [planned,Treap.get_put]
    · exact plan_miss _ _ _ _ _ he (Cold.link L j p hin hd) ht

theorem callee (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Cold.Facts L j c) (hb : ∃ n, realOf L.code who = some n) :
    ∃ d n t r, Cold.model L j who = some n ∧ inputPlan n = some t ∧ Complete t ∧
      bakeNeedOrd t who.less = some r ∧ Tree r ∧ Cold.Facts L j d ∧ Tables c d ∧
      ∀ pend caller (g : GenSf TM), g.g.drop = false →
        returns calleeFol who.toNoun (door g (cacheNoun c) (args L j pend) caller)
          (C r.toNoun (state g (cacheNoun d))) := by
  obtain ⟨n,hm,ha,-⟩ := Cold.model_total hB hcov hin hb j
  obtain ⟨t,ht,hw⟩ := plan_total ha
  obtain ⟨r,hr,hs⟩ := hw.tree.baked who.less
  obtain ⟨d,hv,hf,-,hp⟩ := fetch who hin hc hm ht hB
  exact ⟨d,n,t,r,hm,ht,hw,hr,hs,hv,hf,fun p caller g hd =>
    callee_live _ _ _ _ hd (hp p caller g) hr⟩

end
end Formalization.Link.Workers.Body
