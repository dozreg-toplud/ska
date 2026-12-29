import proofs.Link.Workers.Decision

namespace Formalization.Link.Workers.Run
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total Body SkaModel.Worker
noncomputable section
set_option maxRecDepth 32000
set_option maxHeartbeats 2400000

def sureBody : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 536870911)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 131066))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 536870911)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 67100638))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 261982)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))))))))

def softBody : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 0) (A 62)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 60)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 1372) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 191222) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65514)) (C (A 0) (A 65519)))) (C (A 0) (A 2)))))))))) (C (A 0) (A 125)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 5982) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1048255)) (C (A 0) (A 125)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 5461) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 125)) (C (C (A 0) (A 6)) (C (A 0) (A 1048252))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24412) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65514)) (C (A 0) (A 262136)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24412) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 131030)) (C (A 0) (A 262136)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

def hintedArm := (slot? 24412 compileSccContext).getD (A 0)
def hintedFol := fastBody hintedArm
theorem hinted_at : slot? 24412 compileSccContext = some hintedArm := by
  unfold hintedArm compileSccContext; kernel_rfl
theorem hinted_gate : nock compileSccContext hintedArm =
    some (C hintedFol (C (fastBunt hintedArm) compileSccContext)) := by
  apply fastArm_nock
  unfold FastArm fastBunt fastBody hintedArm compileSccContext
  kernel_rfl

theorem hinted_link {L : LongB FinMap} {n : Nomm} {u : Bool}
    (h : hinted (codeTabOf L.code).pure n = some u) :
    returns hintedFol (C n.toNoun (codeNoun L.code)) compileSccContext (flag u) := by
  have he : hintedFol = Gen.RunShape.formula49 := by
    unfold hintedFol fastBody hintedArm compileSccContext
    kernel_rfl
  have hf : fits Gen.RunShape.store Gen.RunShape.hinted_context compileSccContext := by
    unfold compileSccContext
    prove_fits
  rw [he,codeNoun_tab]
  exact nock_of_minkR (Gen.RunShape.«s6/hinted».link libP hf n _ layer_at lower_at _ h (A 0) [])

attribute [local irreducible] trap simple runFol battery gate compileSccContext layer2
variable (mode : Bool) (p q : Nomm) (goal : CGoalL LS) (region : List Nat)
  (offer : Lay) (b : Noun) (g : GenSf TM) (c : CacheX)
  (rin : Option Ring) (pu : Noun) (who : Bell) (key : Option Noun) (a : Sock)
  (z : Worker.Entry) (nd vs : Noun) (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun)

def sureFrame :=
  C vs (C nd (C (decision z) (pickFrame mode p q goal region offer (args L j pend) b g (cacheNoun c)
    (unitNoun Ring.toNoun rin) pu who key a)))

theorem sure_read :
    nock (sureFrame mode p q goal region offer b g c rin pu who key a z nd vs L j pend) sureBody =
      some (calleeSureX c who).toNoun := by
  have hg := nock_of_minkR (gutByB_link libP NeedOrd.toNoun c.rest.sure who (C (A 1701736302) (A 0)) (A 0) [])
  rw [calleeSureX_noun]
  simp [sureBody,sureFrame,pickFrame,frame,door,pay,args,state,genSfNoun,genNoun,softFrame,
    cacheNoun,nock_exec,Nomm.toNoun,layer_at,biff.arm_at,biff.arm,Work.cold,by.arm_at,by_arm,
    by.get.arm_at,by.gut.arm_at,hg]

def softResult (v : Lay) (z : Worker.Entry) (a : Sock) (need hp hq : Bool) :=
  z.reads v && !cellSound a z.need && (need || hp || hq)

theorem soft_whole (sur : NeedOrd) :
    nock (C sur.toNoun (sureFrame mode p q goal region offer b g c rin pu who key a
      .whole nd vs L j pend)) softBody = some (A 1) := by
  simp [softBody,sureFrame,pickFrame,decision,nock_exec]

theorem soft_split {v : Lay} {t sur : NeedOrd} {need hp hq : Bool} (hv : layOf p offer = some v)
    (hn : needSoft t sur who.less = some need) (h1 : hinted (codeTabOf L.code).pure p = some hp)
    (h2 : hinted (codeTabOf L.code).pure q = some hq) :
    nock (C sur.toNoun (sureFrame mode p q goal region offer b g c rin pu who key a
      (.split t) nd vs L j pend)) softBody =
      some (flag (softResult v (.split t) a need hp hq)) := by
  have hl := lay_link g (cacheNoun c) (args L j pend) b hv
  have hf := offer_link v t
  have hs := sound_link g (cacheNoun c) (args L j pend) b a t
  have he := soft_link hn
  have hP := hinted_link (L := L) h1
  have hQ := hinted_link (L := L) h2
  unfold returns at hl hf hs he hP hQ
  simp only [door,pay,args] at hl hs
  simp only [softResult,Worker.Entry.reads,Worker.Entry.need]
  unfold softBody sureFrame pickFrame frame door pay args
  cases hfit : offerFits v t <;> rw [hfit] at hf <;>
    simp [decision,nock_exec,Nomm.toNoun,unitNoun,Bell.toNoun,lay_at,lay_gate,hl,offer_at,offer_gate,hf,sound_at,sound_gate,flag]
  cases hsound : cellSound a t <;> rw [hsound] at hs <;>
    simp [nock_exec,hs,soft_at,soft_gate,flag]
  cases need <;> simp [nock_exec,he,hinted_at,hinted_gate,flag]
  cases hp <;> simp [nock_exec,hP,hinted_at,hinted_gate,flag]
  cases hq <;> simp [nock_exec,hQ,flag]

/-- A read made by the soft-call check is either immaterial or agrees with
the summary determined by this callee's code. -/
theorem soft_cached {v : Lay} {sur : NeedOrd} {need hp hq : Bool} (hv : layOf p offer = some v)
    (hcache : z.reads v = true → Treap.get c.rest.sure who = some sur)
    (hn : needSoft z.need sur who.less = some need)
    (h1 : hinted (codeTabOf L.code).pure p = some hp) (h2 : hinted (codeTabOf L.code).pure q = some hq)
    (hk : who.less ≠ .void) :
    nock (C (calleeSureX c who).toNoun (sureFrame mode p q goal region offer b g c rin pu who key a
      z nd vs L j pend)) softBody = some (flag (softResult v z a need hp hq)) := by
  cases z with
  | whole => exact soft_whole _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | split t =>
    cases hr : (Worker.Entry.split t).reads v with
    | true =>
      rw [show calleeSureX c who = sur by simp [calleeSureX,hcache hr]]
      exact soft_split _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv hn h1 h2
    | false =>
      obtain ⟨u,hu⟩ := needSoft_some t (calleeSureX c who) _ hk
      have h := soft_split mode p q goal region offer b g c rin pu who key a nd vs L j pend hv hu h1 h2
      simpa only [softResult,hr,Bool.false_and] using h

end
end Formalization.Link.Workers.Run
