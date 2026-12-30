import proofs.generated.ArmParts.EntryAxes
import proofs.generated.ArmParts.EntryCut
import proofs.Link.Entries.BodyFinish
import proofs.Link.Entries.Input
import proofs.Link.Compile.InlinedX
import proofs.Link.Entries.Compiled

namespace Formalization.Link.Entries.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Nary Coerce
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

open SkaModel.Frame

theorem shape_eq : shapeFol = shapeBody := by
  unfold shapeFol plainBody shapeArm battery shapeBody
  kernel_rfl

theorem ctx_eq : Input.ctx = compileSccContext := by kernel_rfl
theorem inline_eq : inlFol = Gen.Inlined.formula7 := by
  unfold inlFol fastBody inlArm compileSccContext
  kernel_rfl

attribute [local irreducible] compileSccContext battery gate layer2

variable (ls b : Noun) (g : GenSf TM) (c : CacheX) (who : Bell)

theorem shape_hit {t : NeedOrd} (h : Treap.get c.rest.shapes who = some t) :
    returns shapeFol who.toNoun (door g (cacheNoun c) ls b) (C t.toNoun (state g (cacheNoun c))) := by
  have hg := nock_of_minkR (getByB_link libP NeedOrd.toNoun c.rest.shapes who (A 0) [])
  rw [h] at hg
  unfold returns door state pay
  rw [shape_eq]
  simp [shapeBody,nock_exec,cacheNoun,genSfNoun,genNoun,softFrame,layer_at,by.arm_at,by_arm,
    by.get.arm_at,get_arm,hg,unitNoun]

def cacheShape (d : CacheX) (w : Bell) (t : NeedOrd) : CacheX :=
  {d with rest := {d.rest with shapes := Treap.put d.rest.shapes w t}}

theorem shape_miss {n : Nomm} {d : CacheX} {t : NeedOrd}
    (h : Treap.get c.rest.shapes who = Option.none)
    (hi : returns inlFol (C who.toNoun (C ls (C (A 0) (cacheNoun c)))) compileSccContext
      (C n.toNoun (cacheNoun d))) (ht : inputShape who n = some t) :
    returns shapeFol who.toNoun (door g (cacheNoun c) ls b)
      (C t.toNoun (state g (cacheNoun (cacheShape d who t)))) := by
  have hg := nock_of_minkR (getByB_link libP NeedOrd.toNoun c.rest.shapes who (A 0) [])
  have hp := nock_of_minkR (putByB_link libP NeedOrd.toNoun d.rest.shapes who t (A 0) [])
  have ha := Input.shapeN_at
  have hb := Input.shapeN_gate
  have hn := Input.shape_link ht
  rw [ctx_eq] at ha hb hn
  rw [h] at hg
  unfold returns at *
  unfold door state pay
  rw [shape_eq]
  simp only [cacheNoun] at hi
  simp [shapeBody,nock_exec,cacheNoun,genSfNoun,genNoun,softFrame,layer_at,by.arm_at,by_arm,
    by.get.arm_at,get_arm,hg,unitNoun,inl_at,inl_gate,hi,ha,hb,hn,by.put.arm_at,put_arm,hp,cacheShape]

open SkaModel.Bake SkaModel.Total

def args (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :=
  C (codeNoun L.code) (C (jetsNoun j pend) (callsNoun L))

theorem inline_fits : fits Gen.Inlined.store Gen.Inlined.inlined_context compileSccContext := by
  unfold compileSccContext
  prove_fits

theorem lower_at : slot? EntryAxis.kToLayer1 compileSccContext = some layer1 := by kernel_rfl

variable (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun)

theorem inline_link {k : Nat} {n : Nomm} {d : CacheX} (h : inlinedX L k who c = some (n,d)) :
    returns inlFol (C who.toNoun (C (args L j pend) (C (A 0) (cacheNoun c)))) compileSccContext
      (C n.toNoun (cacheNoun d)) := by
  rw [inline_eq]
  exact nock_of_minkR (Gen.Inlined.inlinedX_link libP inline_fits L j.cole lower_at layer_at
    (jetsN := jetsNoun j pend) (by simp only [jetsNoun,slotLit]) k who c (n,d) h (A 0) [])

def remember (d : CacheX) (w : Bell) (t : NeedOrd) :=
  if (Treap.get d.rest.shapes w).isSome then d else cacheShape d w t

theorem shape_after_inline {n : Nomm} {t : NeedOrd}
    (hi : Treap.get c.rest.inl who = some n) (ht : inputShape who n = some t)
    (hv : ∀ t', Treap.get c.rest.shapes who = some t' → t' = t) :
    returns shapeFol who.toNoun (door g (cacheNoun c) (args L j pend) b)
      (C t.toNoun (state g (cacheNoun (remember c who t)))) := by
  cases he : Treap.get c.rest.shapes who with
  | none =>
    simp only [remember,he,Option.isSome_none,Bool.false_eq_true,ite_false]
    apply shape_miss _ _ _ _ _ he _ ht
    apply inline_link _ _ _ _ _ (k := 1)
    simp [inlinedX,inlinedN,inlinedStep,hi]
  | some v =>
    obtain rfl := hv v he
    simpa [remember,he] using shape_hit (args L j pend) b g c who he

end
end Formalization.Link.Entries.Body
