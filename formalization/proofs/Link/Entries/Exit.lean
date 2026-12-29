import proofs.Link.Entries.Rename
import proofs.Link.Entries.CutShape

namespace Formalization.Link.Entries.Trim
open Nock Pill Hoon SkaModel Compiler Gate
open SkaModel.Comp SkaModel.Ana SkaModel.Glue SkaModel.Nary SkaModel.Opt
open SkaModel.Raw.RawStGenCheck Rename
attribute [local irreducible] optimizeContext layer2 layer1
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
noncomputable section

def ren (c : Cut) : Ren := number c.keys 0 HoonMap.empty
def used (c : Cut) : SetN := keySetC (ren c)
def renamed (c : Cut) (bl : TM Blob) : Straight TM :=
  ⟨c.need,c.keys.length,mapVals (renBlob c.rename) bl⟩

variable {seen : List Nat} {c : Cut} {n : NeedOrd}

theorem used_mask (hc : cutInput (observed seen) n 0 = some c) :
    mask (used c) = demand c.next seen := by
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [mask,used,mem_keySetC,decide_eq_true_eq,demand,Bool.and_eq_true]
  constructor
  · intro hi
    have hm : i ∈ c.keys := by
      apply Classical.byContradiction
      intro h
      rw [ren,number_skip h,HoonMap.get_empty] at hi
      contradiction
    exact ((cut_keys _ hc).2.2 i).mp hm |>.2
  · rintro ⟨hi,hs⟩
    rw [ren,Cut.lookup hc hi (of_decide_eq_true hs)]
    rfl

def finalCtx (s : Straight TM) (l : Live) (bl : TM Blob) (v : SetN) (c : Cut) :=
  C (cutResult c.need c.next c.keys.length (ren c))
    (walkFrame s.toNoun (liveN l) (A 1) (A 0) (FinMap.setNoun v) (blN bl))

theorem fix_link (s : Straight TM) (l : Live) (bl : TM Blob) (v : SetN)
    (hc : cutInput (observed seen) n 0 = some c) {i : Nat} (hi : i ∈ seen) :
    nock (C fixBody (C (A i) (finalCtx s l bl v c))) fixBody = some (A (c.rename i)) := by
  have ht := nock_of_minkR (lth_link libP i c.next (A 0) [])
  by_cases h : i < c.next
  · have hg := nock_of_minkR (gotBy_link libP A (ren c) i (c.rename i) (A 0) [] (Cut.lookup hc h hi))
    simp [nock_exec,fixBody,finalCtx,cutResult,walkFrame,context,optimizeContext_layer1,
      optimizeContext_layer2,lth.arm_at,ht,flag,h,«by».arm_at,«by».got.arm_at,hg]
  · simp [nock_exec,fixBody,finalCtx,cutResult,walkFrame,context,optimizeContext_layer1,
      lth.arm_at,ht,flag,h,Cut.rename]

theorem walk_plain {l : Masks} {src m out : TM Blob} {ks t : List Nat}
    (nl : NoLti src) (hn : NoLti m) (hw : walk l src ks m seen = some (out,t)) : NoLti out := by
  induction ks generalizing m seen with
  | nil =>
    simp [walk] at hw
    exact hw.1 ▸ hn
  | cons k ks ih =>
    simp only [walk,bind,Option.bind_eq_some_iff] at hw
    obtain ⟨x,hx,f,hf,ht⟩ := hw
    apply ih _ ht
    intro i y hy
    rw [HoonMap.get_put] at hy
    split at hy
    · cases hy
      exact finish_no_lti (nl k x hx) hf
    · exact hn i y hy

theorem cut_at : slot? armtab.«s5/cut-input».cax optimizeContext = some cutArm := by
  unfold cutArm optimizeContext
  kernel_rfl

theorem cut_gate : nock optimizeContext cutArm = some (C cutFol (C (plainBunt cutArm) optimizeContext)) :=
  plainArm_nock cut_plain _

theorem nary_exit (s : Straight TM) (l : Live) (bl : TM Blob) (v : SetN)
    (nl : NoLti bl) (hb : Supported bl seen) (hv : mask v = observed seen)
    (hc : cutInput (observed seen) s.need 0 = some c) (hw : c.next = s.nargs) :
    walkRun s l (A 1) [] v bl =
      some (C (FinMap.setNoun (used c)) (renamed c bl).toNoun) := by
  have hc' : cutInput (mask v) s.need 0 = some c := by rw [hv]; exact hc
  have hcut := cut_run v hc'
  have hk := nock_of_minkR (keyBy_link libP A (ren c) (A 0) [])
  have hr := blocks (rb := fixBody) (rc := finalCtx s l bl v c) (f := c.rename)
    (A 0) bl nl (fun k b he i hi => fix_link s l bl v hc (hb k b he hi))
  unfold walkRun
  conv => lhs; arg 2; unfold walkBody
  simp only [ren,finalCtx,mapCtx,walkFrame,blN,context,Straight.toNoun,cutResult,cutSample,
    Treap.setNoun] at hcut hk hr ⊢
  rw [hw] at hr
  simp [nock_exec,listNoun,cut_at,cut_gate,hcut,hw,optimizeContext_layer2,
    «by».arm_at,«by».key.arm_at,hk,«by».run.arm_at,rctx_at,map_at,map_gate,map_slam,hr,
    renamed,used,ren] <;> rfl

theorem renamed_plain (c : Cut) {bl : TM Blob} (h : NoLti bl) : NoLti (renamed c bl).blocks := by
  intro k x hx
  change HoonMap.get (mapVals _ bl) k = some x at hx
  rw [mapVals_get] at hx
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp hx
  have he := h k b hb
  change ∀ i r z o, renFin _ b.fin ≠ .lti i r z o
  cases hf : b.fin <;> simp [renFin]
  exact False.elim (he _ _ _ _ hf)

/-- The `+trim-inputs` gate for nary code. Its used set is exactly the
projection of the final scan onto argument indices. The logical layout
holds onto cell requirements even when the returned need collapses. -/
theorem nary_run {raw s : Straight TM} {ks : List Nat} (opt : Optimized raw s ks)
    (l : Live) (tree : Tree s.need) (width : countArgs s.need = some s.nargs)
    {out : TM Blob} {t : List Nat}
    (hw : walk (masks l) s.blocks ks.reverse HoonMap.empty [] = some (out,t)) :
    ∃ c, cutInput (observed t) s.need 0 = some c ∧ c.next = s.nargs ∧
      mask (used c) = demand s.nargs t ∧ NoLti (renamed c out).blocks ∧
      returns trimFol (sample s l (A 1)) optimizeContext
        (C (FinMap.setNoun (used c)) (renamed c out).toNoun) ∧
      ∀ sub args, SkaModel.split (guardInput (observed t) s.need 0) sub = some args →
        SkaModel.split (renamed c out).need sub = some args ∧ (renamed c out).nargs = args.length := by
  obtain ⟨c,w,hc,_,hcw,he⟩ := tree.cut (observed t) 0
  rw [Nat.zero_add,Option.some.inj (hcw.symm.trans width)] at he
  obtain ⟨v,hv,hg⟩ := scan opt l (A 1) hw
  have hn := walk_plain opt.plain (by intro _ _ h; rw [HoonMap.get_empty] at h; cases h) hw
  have hb := (supported_walk (by intro _ _ h; rw [HoonMap.get_empty] at h; cases h) hw).2
  exact ⟨c,hc,he,(used_mask hc).trans (by rw [he]),renamed_plain c hn,
    hg.trans (nary_exit s l out v hn hb hv hc he),fun _ _ hs => guard_cut _ tree hc hs⟩

end
end Formalization.Link.Entries.Trim
