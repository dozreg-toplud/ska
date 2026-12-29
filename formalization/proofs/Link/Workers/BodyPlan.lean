import proofs.Link.Workers.BodyFinish
import proofs.Link.Workers.Input
import proofs.Link.Compile.InlinedX
import proofs.Link.Workers.Compiled

namespace Formalization.Link.Workers.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Worker Coerce
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

open SkaModel.Frame
def planBody : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1032127))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1526) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 0) (A 1020)) (C (C (A 0) (A 2042)) (C (A 0) (A 32510)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 32510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 11195) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 2)) (C (A 10) (C (C (A 32703) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 8372159))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))) (C (A 0) (A 254))))))))))))))) (C (C (A 0) (A 5)) (C (A 0) (A 62))))))))

theorem plan_eq : planFol = planBody := by
  unfold planFol plainBody planArm battery planBody
  kernel_rfl

theorem ctx_eq : Input.ctx = compileSccContext := by kernel_rfl
theorem inline_eq : inlFol = Gen.Inlined.formula7 := by
  unfold inlFol fastBody inlArm compileSccContext
  kernel_rfl

attribute [local irreducible] compileSccContext battery gate layer2

variable (ls b : Noun) (g : GenSf TM) (c : CacheX) (who : Bell)

theorem plan_hit {t : NeedOrd} (h : Treap.get c.rest.plans who = some t) :
    returns planFol who.toNoun (door g (cacheNoun c) ls b) (C t.toNoun (state g (cacheNoun c))) := by
  have hg := nock_of_minkR (getByB_link libP NeedOrd.toNoun c.rest.plans who (A 0) [])
  rw [h] at hg
  unfold returns door state pay
  rw [plan_eq]
  simp [planBody,nock_exec,cacheNoun,genSfNoun,genNoun,softFrame,layer_at,by.arm_at,by_arm,
    by.get.arm_at,get_arm,hg,unitNoun]

def planned (d : CacheX) (w : Bell) (t : NeedOrd) : CacheX :=
  {d with rest := {d.rest with plans := Treap.put d.rest.plans w t}}

theorem plan_miss {n : Nomm} {d : CacheX} {t : NeedOrd}
    (h : Treap.get c.rest.plans who = Option.none)
    (hi : returns inlFol (C who.toNoun (C ls (C (A 0) (cacheNoun c)))) compileSccContext
      (C n.toNoun (cacheNoun d))) (ht : inputPlan n = some t) :
    returns planFol who.toNoun (door g (cacheNoun c) ls b)
      (C t.toNoun (state g (cacheNoun (planned d who t)))) := by
  have hg := nock_of_minkR (getByB_link libP NeedOrd.toNoun c.rest.plans who (A 0) [])
  have hp := nock_of_minkR (putByB_link libP NeedOrd.toNoun d.rest.plans who t (A 0) [])
  have ha := Input.planN_at
  have hb := Input.planN_gate
  have hn := Input.plan_link ht
  rw [ctx_eq] at ha hb hn
  rw [h] at hg
  unfold returns at *
  unfold door state pay
  rw [plan_eq]
  simp only [cacheNoun] at hi
  simp [planBody,nock_exec,cacheNoun,genSfNoun,genNoun,softFrame,layer_at,by.arm_at,by_arm,
    by.get.arm_at,get_arm,hg,unitNoun,inl_at,inl_gate,hi,ha,hb,hn,by.put.arm_at,put_arm,hp,planned]

open SkaModel.Bake SkaModel.Total

def args (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :=
  C (codeNoun L.code) (C (jetsNoun j pend) (callsNoun L))

theorem inline_fits : fits Gen.Inlined.store Gen.Inlined.inlined_context compileSccContext := by
  unfold compileSccContext
  prove_fits

theorem lower_at : slot? 131071 compileSccContext = some layer1 := by kernel_rfl

variable (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun)

theorem inline_link {k : Nat} {n : Nomm} {d : CacheX} (h : inlinedX L k who c = some (n,d)) :
    returns inlFol (C who.toNoun (C (args L j pend) (C (A 0) (cacheNoun c)))) compileSccContext
      (C n.toNoun (cacheNoun d)) := by
  rw [inline_eq]
  exact nock_of_minkR (Gen.Inlined.inlinedX_link libP inline_fits L j.cole lower_at layer_at
    (jetsN := jetsNoun j pend) (by simp only [jetsNoun,slotLit]) k who c (n,d) h (A 0) [])

def remember (d : CacheX) (w : Bell) (t : NeedOrd) :=
  if (Treap.get d.rest.plans w).isSome then d else planned d w t

theorem plan_after_inline {n : Nomm} {t : NeedOrd}
    (hi : Treap.get c.rest.inl who = some n) (ht : inputPlan n = some t)
    (hv : ∀ t', Treap.get c.rest.plans who = some t' → t' = t) :
    returns planFol who.toNoun (door g (cacheNoun c) (args L j pend) b)
      (C t.toNoun (state g (cacheNoun (remember c who t)))) := by
  cases he : Treap.get c.rest.plans who with
  | none =>
    simp only [remember,he,Option.isSome_none,Bool.false_eq_true,ite_false]
    apply plan_miss _ _ _ _ _ he _ ht
    apply inline_link _ _ _ _ _ (k := 1)
    simp [inlinedX,inlinedN,inlinedStep,hi]
  | some v =>
    obtain rfl := hv v he
    simpa [remember,he] using plan_hit (args L j pend) b g c who he

end
end Formalization.Link.Workers.Body
