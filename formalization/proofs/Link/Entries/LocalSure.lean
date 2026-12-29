import proofs.generated.ArmParts.EntryCut
import proofs.Link.RunShape.RunShapeDrv
import proofs.generated.Link.LocalSure.SecondFact

namespace Formalization.Link.Entries.Body
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Raw.RawStGenCheck
open SkaModel.Nary Coerce SkaModel.Frame SkaModel.Bake SkaModel.Total
open Formalization.Link.Shape
noncomputable section
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

def localSureArm := (slot? armtab.«s6/comp/$/local-sure».bax battery).getD (A 0)
def localSureFol := plainBody localSureArm

theorem localSure_eq : localSureFol = localBody := by
  unfold localSureFol plainBody localSureArm battery localBody
  kernel_rfl

theorem rs_at (d : Noun) : slot? armtab.«s6/comp/$/run-shape».cax (C battery d) = some rsArm := by
  have h : slot? armtab.«s6/comp/$/run-shape».bax battery = some rsArm := by unfold battery rsArm; kernel_rfl
  exact h

theorem rs_gate (d : Noun) : nock d rsArm = some (C rsFol (C (fastBunt rsArm) d)) := by
  apply fastArm_nock
  unfold FastArm fastBunt fastBody rsArm battery
  kernel_rfl

def sureArm := (slot? armtab.«s6/sure-of».cax compileSccContext).getD (A 0)
def sureFol := plainBody sureArm

theorem sure_at : slot? armtab.«s6/sure-of».cax compileSccContext = some sureArm := by
  unfold sureArm compileSccContext; kernel_rfl
theorem sure_gate : nock compileSccContext sureArm =
    some (C sureFol (C (plainBunt sureArm) compileSccContext)) := by
  apply plainArm_nock
  unfold PlainArm plainBunt plainBody sureArm compileSccContext
  kernel_rfl

theorem sure_link (v : SureO LS) {t : NeedOrd} {k : Cape}
    (h : sureOfS v.ned v.lok k = some t) :
    returns sureFol (C (sureONoun v) k.toNoun) compileSccContext t.toNoun := by
  have he : sureFol = Gen.LocalSure.formula9 := by
    unfold sureFol plainBody sureArm compileSccContext
    kernel_rfl
  have hf : fits Gen.LocalSure.store Gen.LocalSure.sure_of_context compileSccContext := by
    unfold compileSccContext
    prove_fits
  rw [he]
  exact nock_of_minkR (Gen.LocalSure.«s6/sure-of».link libP hf v k layer_at lower_at _ h (A 0) [])

attribute [local irreducible] compileSccContext battery gate layer2

variable (ls b : Noun) (g : GenSf TM) (c : CacheX)

theorem localSure_hit (who : Bell) {t : NeedOrd} (h : Treap.get c.rest.sure who = some t) :
    returns localSureFol who.toNoun (door g (cacheNoun c) ls b) (C t.toNoun (state g (cacheNoun c))) := by
  have hg := nock_of_minkR (getByB_link libP NeedOrd.toNoun c.rest.sure who (A 0) [])
  rw [h] at hg
  unfold returns door state pay
  rw [localSure_eq]
  simp [localBody,nock_exec,cacheNoun,genSfNoun,genNoun,softFrame,layer_at,by.arm_at,by_arm,
    by.get.arm_at,get_arm,hg,unitNoun]

def cacheSure (d : CacheX) (who : Bell) (t : NeedOrd) : CacheX :=
  {d with rest := {d.rest with sure := Treap.put d.rest.sure who t}}

theorem localSure_miss (who : Bell) {n : Nomm} {d : CacheX} {t : NeedOrd} {k : Cape} {data : Noun}
    (hk : who.less = Sock.mk k data) (h : Treap.get c.rest.sure who = Option.none)
    (hi : returns inlFol (C who.toNoun (C ls (C (A 0) (cacheNoun c)))) compileSccContext
      (C n.toNoun (cacheNoun d))) {l : Laze LS} {s : RSt LS}
    (hs : returns rsFol (C n.toNoun (goalSNoun .done))
      (doorS battery (pay ls who.toNoun) dropGen HoonMap.empty HoonMap.empty rsSt0 d)
      (C (lazeNoun l) (genShNoun dropGen HoonMap.empty HoonMap.empty (cacheNoun d) s)))
    (ht : sureOfS l.sure.ned l.sure.lok k = some t) :
    returns localSureFol who.toNoun (door g (cacheNoun c) ls b)
      (C t.toNoun (state g (cacheNoun (cacheSure d who t)))) := by
  have hg := nock_of_minkR (getByB_link libP NeedOrd.toNoun c.rest.sure who (A 0) [])
  have hp := nock_of_minkR (putByB_link libP NeedOrd.toNoun d.rest.sure who t (A 0) [])
  have hu := sure_link l.sure ht
  have hm := make ls who.toNoun
  rw [h] at hg
  unfold returns at *
  unfold door state pay
  rw [localSure_eq]
  have hw : who.toNoun = C (C k.toNoun data) who.fol := by simp [Bell.toNoun,hk,Sock.toNoun]
  obtain ⟨u,e⟩ := l
  simp only [hw,doorS,pay,cacheNoun,genShNoun,genNoun,dropGen,gen0,softFrame,rsSt0,
    HoonMap.toNoun_empty,HoonSet.toNoun_empty,modeNoun,ite_true,goalSNoun,lazeNoun_mk] at hm hi hs hu hg hp
  simp [hw,localBody,nock_exec,cacheNoun,genSfNoun,genNoun,softFrame,layer_at,by.arm_at,by_arm,
    by.get.arm_at,get_arm,hg,unitNoun,inl_at,inl_gate,hi,compiler_at,compiler_gate,hm,
    rs_at,rs_gate,hs,sure_at,sure_gate,hu,by.put.arm_at,put_arm,hp,cacheSure]

variable {L : LongB FinMap} {j : JX FinMap Total.Regs} {x : Bell} {v : NeedOrd}

/-- The summary used by the partial-match test depends only on the inlined code
and the flags and bodies of callees, including those consulted by +sound-far. -/
def LocalSure (L : LongB FinMap) (j : JX FinMap Total.Regs) (x : Bell) (v : NeedOrd) : Prop :=
  ∃ n k data l s, Cold.model L j x = some n ∧ x.less = Sock.mk k data ∧
    (∀ y, y ∈ callB n → ∃ m, realOf L.code y = some m) ∧
    runShape (S := LS) (dropEnv (codeTabOf L.code)) n .done rsSt0 = some (l,s) ∧
    sureOfS l.sure.ned l.sure.lok k = some v

def SureCache (L : LongB FinMap) (j : JX FinMap Total.Regs) (c : CacheX) : Prop :=
  ∀ x v, Treap.get c.rest.sure x = some v → LocalSure L j x v

theorem LocalSure.unique {v' : NeedOrd} (h : LocalSure L j x v) (h' : LocalSure L j x v') : v = v' := by
  obtain ⟨n,k,a,l,s,hn,hk,_,hl,hv⟩ := h
  obtain ⟨n',k',a',l',s',hn',hk',_,hl',hv'⟩ := h'
  obtain rfl := Option.some.inj (hn.symm.trans hn')
  obtain ⟨rfl,rfl⟩ := Sock.mk.inj (hk.symm.trans hk')
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (hl.symm.trans hl'))
  exact Option.some.inj (hv.symm.trans hv')

theorem localSure_total (hB : InvB libP L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hc : Cold.Facts L j c) (hv : SureCache L j c) (hx : ∃ m, realOf L.code x = some m) :
    ∃ d v, LocalSure L j x v ∧ Cold.Facts L j d ∧ SureCache L j d ∧
      d.mono = c.mono ∧ d.nary = c.nary ∧ d.rest.live = c.rest.live ∧ d.rest.shapes = c.rest.shapes ∧
      Treap.get d.rest.sure x = some v ∧
      ∀ pend caller g, returns localSureFol x.toNoun (door g (cacheNoun c) (args L j pend) caller)
        (C v.toNoun (state g (cacheNoun d))) := by
  cases he : Treap.get c.rest.sure x with
  | some u => exact ⟨c,u,hv x u he,hc,hv,rfl,rfl,rfl,rfl,he,fun _ _ _ => localSure_hit _ _ _ _ _ he⟩
  | none =>
    obtain ⟨n,hm,ha,hcl⟩ := Cold.model_total hB hcov hin hx j
    obtain ⟨d,hd,hf,-⟩ := Cold.run_spec hB hin (Nat.le_refl _) hc.valid hm
    obtain ⟨m,hx⟩ := hx
    have hless := scan_less hB x m hx
    cases hk : x.less with
    | void => contradiction
    | mk k data =>
      obtain ⟨l,s,u,hl,hu⟩ := summary hB ha hcl k
      have h : LocalSure L j x u := ⟨n,k,data,l,s,hm,hk,hcl,hl,hu⟩
      refine ⟨cacheSure d x u,u,h,⟨hf.components,hf.formulas,(hc.after hf).shapes⟩,?_,
        hf.mono,hf.nary,hf.live,hf.shapes,?_,fun p caller g =>
        localSure_miss _ _ _ _ _ hk he (Cold.link L j p hin hd) (run_drop L j p _ n _ _ d hl) hu⟩
      · intro y v hy
        simp only [cacheSure,Treap.get_put,hf.sure] at hy
        split at hy
        · subst y
          cases hy
          exact h
        · exact hv y v hy
      · simp [cacheSure,Treap.get_put]

end
end Formalization.Link.Entries.Body
