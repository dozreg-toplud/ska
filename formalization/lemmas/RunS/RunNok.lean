import lemmas.RunS.RunPair

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The block of the indirect call (Hoon line 3973)

Track RN1, round of 2026-12-16, Stage 4 part 1 (SPEC-CASES section 5.3, (NOK)).

```
=^  [out=@uwoo pro=@uvre]  gen  (kerf nex)
=^  r-sub  gen  re
=^  r-fol  gen  re
=^  o  gen  (emit ~ ~[[%nok r-sub r-fol pro]] %hop ~ out)
```

The block `o` holds one op and a hop.  Run with the product of `p` in `r-sub` and the product of `q` in `r-fol`
it asks the oracle for the indirect call (`nok`), and

* on a product `v` it goes on at `out` with `v` in `pro`, the store of the oracle as it was;
* on a block or a crash it ends, a crash with the frames of the callee over the trace of the entry.

Contents: `runSoft_viaB`, `RunS_viaB`, `RunS_viaB_at` (the law of a new block that ends in a jump to an old block,
whatever its ops, given what the block does: `RunS_via_at` for a block with a body), `blockStep_nok`, `nok_block`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. A new block that ends in a jump to an old block -/

/-- **A block that ends in a jump into a block, in `runSoft`**: `runSoft_via` for a block with ops, given the
step of the block (`hstep`: from the store `m'` it leaves the store `m2`, the same state of the oracle and the
same trace, and jumps to `t`). -/
theorem runSoft_viaB {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (C : Nat → Prop)
    (hbl : ∀ o, C o → HoonMap.get bl' o = HoonMap.get bl o)
    (hrq : ∀ o, C o → ∀ m, fills m (rq'.filter (·.o == o)) = fills m (rq.filter (·.o == o)))
    (hX : ∀ o, C o → Hook.Same X' X o)
    (hcl : ∀ o b, C o → HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, C t)
    (hXc : X.Closed C)
    (o t : Nat) (bo b : Blob) (ho : HoonMap.get bl' o = some bo) (hXo : X'.Inert o)
    (hb : HoonMap.get bl t = some b) (hb' : HoonMap.get bl' t = some b) (hpar : b.par = [])
    (hXt : Hook.Same X' X t)
    (hsucc : ∀ x ∈ finTargets b.fin, C x)
    (hsuccX : ∀ st m tr st' m' tr' j', X.jump t st m tr = some (some (.inr (st', m', tr', j'))) → C j'.there)
    (st : σ) (m m' : Regs) (trace : Trace) (m2 : Regs)
    (hstep : blockStep O scry bo (rq'.filter (·.o == o)) st m' trace ⟨[], o⟩ =
      some (.inr (st, m2, trace, ⟨[], t⟩)))
    (hT : fills m2 (rq'.filter (·.o == t)) = fills m (rq.filter (·.o == t))) :
    runSoft O bl' X' rq' scry st m' trace ⟨[], o⟩ = runSoft O bl X rq scry st m trace ⟨[], t⟩ := by
  rw [runSoft_eq, runSoft_eq (bl := bl)]
  dsimp only
  simp only [ho, hb, Option.bind_some]
  rw [stepX_inert (j := ⟨[], o⟩) hXo, hstep]
  simp only [Option.bind_some, runCont]
  rw [runSoft_eq, hb']
  simp only [Option.bind_some]
  rw [stepX_same (j := ⟨[], t⟩) hXt, stepX_enter_congr hpar hT]
  cases hx : stepX O scry X b (rq.filter (·.o == t)) st m trace ⟨[], t⟩ with
  | none => rfl
  | some x =>
    cases x with
    | inl r => rfl
    | inr y =>
      obtain ⟨st', regs', tr', j'⟩ := y
      simp only [Option.bind_some, runCont]
      refine runSoft_frame C hbl hrq hX hcl hXc st' regs' tr' j' ?_
      cases stepX_target hx with
      | inl ht => exact hsucc _ ht
      | inr hj => obtain ⟨st0, m0, tr0, hj⟩ := hj; exact hsuccX _ _ _ _ _ _ _ hj

/-- **`RunS` across a block that ends in a jump to an old block** (`RunS_via` for a block with ops). -/
theorem RunS_viaB {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (bo b : Blob) (ho : HoonMap.get (unpM s'.g) o = some bo)
    (hso : HoonMap.get s'.soft o = none)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w.frames) (rq ++ w.frames) x)
    (m2 : Regs)
    (hstep : blockStep w.O gul bo ((rq' ++ w.frames).filter (·.o == o)) w.st w.store w.trace ⟨[], o⟩ =
      some (.inr (w.st, m2, w.trace, ⟨[], t⟩)))
    (hT : fills m2 ((rq' ++ w.frames).filter (·.o == t)) = fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    RunS (gul := gul) w s' ⟨[], o⟩ rq' = RunS (gul := gul) w s ⟨[], t⟩ rq := by
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have ht := unpM_targets hok rank hrank hb
  rw [RunS_eq, RunS_eq]
  congr 1
  exact runSoft_viaB (fun x => x < s.g.bo ∧ rank x < rank t)
    (fun x hx => hfr x hx.1)
    (fun x hx m => hrq x hx.1 (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) m)
    (fun x hx => (hX x hx.1).same _ _)
    (fun x b' hx hb' y hy => by
      have := (unpM_targets hok rank hrank hb').2 y hy
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    (fun x hx st m tr st' m' tr' j' h => by
      have := softX_target hok rank hrankS h
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    o t bo b ho (softX_inert hso) hb (by rw [hfr t ht.1]; exact hb) hpar ((hX t ht.1).same _ _)
    (fun y hy => ht.2 y hy)
    (fun st m tr st' m' tr' j' h => softX_target hok rank hrankS h)
    w.st w.store w.store w.trace m2 hstep hT

/-- **A new block that ends in a jump to an old block**, the requests `S` honoured at it on the one side, and
on the other the requests `S2` at the target, which leave the store that the block leaves; the other requests
`E` and those of the other frames at old blocks. -/
theorem RunS_viaB_at {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (hsoft : s'.soft = s.soft) (hsofp : s'.sofp = s.sofp) (hcond : s'.g.cond = s.g.cond)
    (bo : Blob) (ho : HoonMap.get (unpM s'.g) s.g.bo = some bo)
    (t : Nat) (b : Blob) (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w : World σ) (S S2 E : List Req) (hE : ∀ q ∈ E, q.o < s.g.bo) (hF : ∀ q ∈ w.frames, q.o < s.g.bo)
    (m2 : Regs)
    (hstep : blockStep w.O gul bo (S.map (atO s.g.bo)) w.st w.store w.trace ⟨[], s.g.bo⟩ =
      some (.inr (w.st, m2, w.trace, ⟨[], t⟩)))
    (hm2 : fills w.store S2 = some m2) :
    RunS (gul := gul) w s' ⟨[], s.g.bo⟩ (S.map (atO s.g.bo) ++ E) = RunS (gul := gul) w s ⟨[], t⟩ (S2.map (atO t) ++ E) := by
  have ht : t < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
  have zE : E.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hE q hq))
  have zF : w.frames.filter (·.o == s.g.bo) = [] := filter_o_nil (fun q hq => Nat.ne_of_lt (hF q hq))
  have l1 : labs s (S.map (atO s.g.bo)) = [] :=
    labs_nil_of (fun q hq => by obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq; exact hok.sofp_none (Nat.le_refl _))
  have l2 : labs s (S2.map (atO t)) = [] :=
    labs_nil_of (fun q hq => by
      obtain ⟨q0, _, rfl⟩ := List.mem_map.1 hq
      exact hok.not_label (o := t) (by rw [hb]; rfl))
  refine RunS_viaB (s' := s') hok hfr s.g.bo t bo b ho (by rw [hsoft]; exact hok.soft_none (Nat.le_refl _)) hb hpar
    w _ _
    (fun x _ => HSame.of_labs hsoft hsofp hcond (by show labs s _ = labs s _; simp only [labs_append, l1, l2]) x)
    m2 ?_ ?_ ?_
  · simpa only [List.filter_append, filter_atO_self, zE, zF, List.append_nil] using hstep
  · simp only [List.filter_append, filter_atO_self, filter_atO_ne (Nat.ne_of_gt ht), List.nil_append]
    simp only [fills_append, fills_atO, hm2, Option.bind_some]
  · intro x hx hxt m
    simp only [List.filter_append, filter_atO_ne (Nat.ne_of_gt hx), filter_atO_ne (Ne.symm hxt)]

/-! ## 2. The block of the indirect call -/

/-- The step of the block `[~ [%nok u f d]~ %hop t]` when its requests can be honoured and the registers `u` and
`f` hold nouns. -/
theorem blockStep_nok (O : Oracle σ) (scry : Noun) (u f d o t : Nat) (rqs : List Req) (st st' : σ)
    (regs m1 : Regs) (trace : Trace) (vu vf : Noun) (ton : Tone)
    (h : fills regs rqs = some m1) (hu : read u m1 = some vu) (hf : read f m1 = some vf)
    (hO : O.nok st vu vf scry = some (ton, st')) :
    blockStep O scry ⟨[], [Pole.nok u f d], Termin.hop ⟨[], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      match ton with
      | Tone.zero p => some (.inr (st', store d p m1, trace, ⟨[], t⟩))
      | Tone.one b => some (.inl (Tone.one b, st'))
      | Tone.two tr => some (.inl (Tone.two (tr ++ trace), st')) := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  cases ton <;> simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, hu, hf, hO, finStep]

set_option maxHeartbeats 1600000 in
/-- **(NOK): the block of the indirect call.**  In the state after the block is emitted (two new registers
`r-sub`, `r-fol` and the block at `bo-gen`), the run from the block with the product `vq` of `q` in `r-fol`, the
product `vp` of `p` in `r-sub` and the riders, when the oracle answers the indirect call of `vq` on `vp` with
`ton` and leaves its state as it was: on a product `v`, the run of the state before from `out` with `v` in `pro`
and the riders; otherwise the block or the crash, the frames of the callee over the trace of the entry. -/
theorem nok_block {s1 : GenSf TM} (hok : StOK s1) (out pro : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hso : HoonMap.get s1.soft out = none)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    (w : World σ) (vp vq : Noun) (fq fP f : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA : RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, A 0, whole) :: rs))
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (ton : Tone) (hO : w.O.nok w.st vp vq gul = some (ton, w.st)) :
    RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩)
        (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure (lazyReg (s1.g.re + 1)), vq, fq) :: (ofSure (lazyReg s1.g.re), vp, fP) :: rs)) =
      match ton with
      | Tone.zero v => RunS (gul := gul) w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, f) :: rs))
      | Tone.one b => some (Tone.one b)
      | Tone.two tr => some (Tone.two (tr ++ w.trace)) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have n1 : HoonMap.get s1.sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get s1.sofp out = none := hok.not_label (by rw [hbt]; rfl)
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  -- the block
  have hu1 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu2 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hu3 : unproxy s1.g.cond pro = pro := unproxy_fix hpc
  have hblk : HoonMap.get (unpM (emitS (reS (reS s1))
        ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩).g) s1.g.bo =
      some ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop ⟨[], out⟩⟩ := by
    rw [get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (renBlob (unproxy s1.g.cond)
      ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩) else _) = _
    rw [if_pos rfl]
    simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, hu1, hu2, hu3]
  have hfr : ∀ x, x < s1.g.bo → HoonMap.get (unpM (emitS (reS (reS s1))
        ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩).g) x = HoonMap.get (unpM s1.g) x :=
    fun x hx => by
      rw [get_unpM_emitS]
      show (if x = s1.g.bo then _ else HoonMap.get (unpM s1.g) x) = _
      rw [if_neg (Nat.ne_of_lt hx)]
  -- the requests at the block: the two products, then the sure parts of the riders
  have eS : ∀ x, ((⟨0, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
        ⟨0, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS 0 rs).map (atO x) =
      ⟨x, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
        ⟨x, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS x rs := by
    intro x; rw [List.map_cons, List.map_cons, ridersS_atO]; rfl
  have hsome := fills_ridersS_isSome s1.g.bo rs
    (HoonMap.put (HoonMap.put w.store (s1.g.re + 1) (some vq)) s1.g.re (some vp)) hH
  cases hm1 : fills (HoonMap.put (HoonMap.put w.store (s1.g.re + 1) (some vq)) s1.g.re (some vp))
      (ridersS s1.g.bo rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : ∀ x, fills w.store (⟨x, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
      ⟨x, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS x rs) = some m1 := by
    intro x
    rw [fills_cons, fillReq_this, Option.bind_some, fills_cons, fillReq_this, Option.bind_some,
      ← ridersS_atO x s1.g.bo, fills_atO]
    exact hm1
  have noR : ∀ q ∈ ridersS s1.g.bo rs, ∀ x, s1.g.re ≤ x → x ∉ flattenNeed q.sur.ned := by
    intro q hq x hx hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hN.sure_lt rd hrd _ hin
    omega
  have hrd1 : read s1.g.re m1 = some vp := by
    have : HoonMap.get m1 s1.g.re = some (some vp) := by
      rw [fills_get _ _ _ hm1 s1.g.re (fun q hq => noR q hq _ (Nat.le_refl _)), HoonMap.get_put, if_pos rfl]
    simp [read, this]
  have hrd2 : read (s1.g.re + 1) m1 = some vq := by
    have : HoonMap.get m1 (s1.g.re + 1) = some (some vq) := by
      rw [fills_get _ _ _ hm1 (s1.g.re + 1) (fun q hq => noR q hq _ (Nat.le_succ _)), HoonMap.get_put,
        if_neg (Nat.succ_ne_self _), HoonMap.get_put, if_pos rfl]
    simp [read, this]
  have hst := blockStep_nok w.O gul s1.g.re (s1.g.re + 1) pro s1.g.bo out
    (⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
      ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs)
    w.st w.st w.store m1 w.trace vp vq ton (hS1 _) hrd1 hrd2 hO
  -- the sure parts first, then the entries
  have stepA : RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩)
        (jmp0 s1.g.bo)
        (riders s1.g.bo ((ofSure (lazyReg (s1.g.re + 1)), vq, fq) :: (ofSure (lazyReg s1.g.re), vp, fP) :: rs)) =
      RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩)
        ⟨[], s1.g.bo⟩
        ((⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
          ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ (L := [⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩,
        ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩] ++ riders s1.g.bo rs)
      (L' := [⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩,
        ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩] ++ (ridersS s1.g.bo rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s1 ([_, _] ++ riders s1.g.bo rs) = labs s1 ([_, _] ++ (ridersS s1.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [stepA]
  cases ton with
  | zero v =>
    have stepB := RunS_viaB_at (gul := gul) hok hfr rfl rfl rfl _ hblk out bt hbt hpt w
      ((⟨0, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
        ⟨0, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS 0 rs)
      (((⟨0, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
        ⟨0, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS 0 rs) ++
        [⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩])
      (ridersE rs) hEl hFl (store pro v m1) (by rw [eS]; exact hst)
      (by rw [fills_append, hS1, Option.bind_some, fills_cons, fillReq_this]; rfl)
    rw [eS, List.map_append, eS] at stepB
    rw [stepB]
    -- the product in front of the riders
    have hap : Apart (ridersS out rs) [⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩] := by
      intro q hq e he x hx hx'
      rw [List.mem_singleton.1 he] at hx'
      have hxp : x = pro := by simpa [flattenNeed] using hx'
      simp only [ridersS, List.mem_map] at hq
      obtain ⟨rd, hrd, rfl⟩ := hq
      exact (List.pairwise_cons.1 hRA).1 rd hrd pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])
        (mem_lazyRegs.2 (Or.inl (by rw [← hxp]; exact hx)))
    have stepC : RunS (gul := gul) w s1 ⟨[], out⟩
          ((⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
            ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS out rs ++
            [atO out ⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩]) ++ ridersE rs) =
        RunS (gul := gul) w s1 ⟨[], out⟩
          (⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
            ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ ::
            ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩ :: riders out rs) := by
      refine RunS_reqEq w _
        (L := [⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩,
          ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩] ++
          ((ridersS out rs ++ [⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩]) ++ ridersE rs))
        (L' := [⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩,
          ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩] ++
          ([⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩] ++ riders out rs))
        ((ReqEq.refl _).append (((ReqEq.swap hap).append (ReqEq.refl (ridersE rs))).trans
          (by
            show ReqEq ([⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩] ++ (ridersS out rs ++ ridersE rs))
              ([⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩] ++ riders out rs)
            exact (ReqEq.refl _).append (riders_split _ rs hRA').symm))) ?_
      have z : labs s1 [⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩] = [] :=
        labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact n2)
      rw [labs_append, labs_append, labs_append, labs_append, labs_append, labs_riders n2, labs_ridersS n2, z]
      rfl
    have e1 : ((⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
          ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS out rs ++
          List.map (atO out) [⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩]) ++ ridersE rs =
        (⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
          ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS out rs ++
          [atO out ⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩]) ++ ridersE rs := rfl
    rw [e1, stepC]
    -- the two new registers are read by nothing after the block
    have hregs : ∀ e ∈ (⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩ :: riders out rs) ++ w.frames,
        ∀ x ∈ flattenNeed e.sur.ned, x < s1.g.re := by
      intro e he x hx
      rcases List.mem_append.1 he with h1 | h1
      · rcases List.mem_cons.1 h1 with h2 | h2
        · rw [h2] at hx
          have hxp : x = pro := by simpa [flattenNeed] using hx
          omega
        · obtain ⟨rd, hrd, hall⟩ := riders_regs h2
          exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 x (hall x hx)
      · exact ((hW.frames e h1).2 x hx).1
    have d1 : RunS (gul := gul) w s1 (jmp0 out) (⟨out, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
          ⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ ::
          ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩ :: riders out rs) =
        RunS (gul := gul) w s1 (jmp0 out) (⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ ::
          ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩ :: riders out rs) :=
      RunS_drop_fresh (gul := gul) (s := reS s1) (StOK_re hok) out ⟨bt, hbt, hpt⟩ hso w _ rfl _ (s1.g.re + 1) (Nat.le_refl _)
        vq (fun m => fillReq_this m _ _ _ _) (fun e he x hx => by
          rw [List.cons_append] at he
          rcases List.mem_cons.1 he with h2 | h2
          · rw [h2] at hx
            have hxp : x = s1.g.re := by simpa [flattenNeed] using hx
            show x < s1.g.re + 1
            omega
          · exact Nat.lt_succ_of_lt (hregs e h2 x hx))
    have d2 : RunS (gul := gul) w s1 (jmp0 out) (⟨out, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ ::
          ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩ :: riders out rs) =
        RunS (gul := gul) w s1 (jmp0 out) (⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, f⟩ :: riders out rs) :=
      RunS_drop_fresh (gul := gul) hok out ⟨bt, hbt, hpt⟩ hso w _ rfl _ s1.g.re (Nat.le_refl _)
        vp (fun m => fillReq_this m _ _ _ _) hregs
    exact d1.trans d2
  | one b =>
    rw [RunS_block w s1.g.bo _ _ hblk (hok.soft_none (Nat.le_refl _))]
    have hf : (((⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
          ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs) ++ ridersE rs ++
          w.frames).filter (·.o == s1.g.bo) =
        ⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
          ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs := by
      rw [← eS, List.filter_append, List.filter_append, filter_atO_self,
        filter_o_nil (fun q hq => Nat.ne_of_lt (hEl q hq)), filter_o_nil (fun q hq => Nat.ne_of_lt (hFl q hq)),
        List.append_nil, List.append_nil]
    rw [hf, hst]
    rfl
  | two tr =>
    rw [RunS_block w s1.g.bo _ _ hblk (hok.soft_none (Nat.le_refl _))]
    have hf : (((⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ : Req) ::
          ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs) ++ ridersE rs ++
          w.frames).filter (·.o == s1.g.bo) =
        ⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vq, fq⟩ ::
          ⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs := by
      rw [← eS, List.filter_append, List.filter_append, filter_atO_self,
        filter_o_nil (fun q hq => Nat.ne_of_lt (hEl q hq)), filter_o_nil (fun q hq => Nat.ne_of_lt (hFl q hq)),
        List.append_nil, List.append_nil]
    rw [hf, hst]
    rfl

end Formalization.SkaModel.RunSpec
