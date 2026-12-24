import lemmas.RunS.RunOpsNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at `[%12 p q]` (Hoon lines 4345 to 4357), at every scry gate

Track RN1, 2026-12-17 (Fable), SPEC-CASES section 8 (8.4, finding F-J; 8.5 item 1); at a variable gate since
2026-12-23 (run forty-one).

```
=^  nex  gen  simple-next
=^  [out=@uwoo pro=@uvre]  gen  (kerf nex)
=^  r-path     gen  re
=^  r-ref      gen  re
=^  o-spy      gen  (emit ~ [%spy r-ref r-path pro]~ %hop ~ out)
=^  nex-path  gen  $(nomm q.nomm, goal [%next (lazy-from-reg r-path) ~ o-spy])
=^  nex-path  gen  (past nex-path p.nomm region)
=^  nex-ref   gen  $(nomm p.nomm, goal [%next (lazy-from-reg r-ref) then.nex-path])
(copy nex-ref laz.nex-path)
```

(RUN) compares `RunS` with `nommA libT gul ans`, both at the same scry gate `gul`.  The two sides do the same
at `%12` after the two parts, with the product `ref` of `p` and the product `path` of `q`:

* with the gate 0 (no scry gate) the op `%spy` crashes with the trace of the entry (`localPole`), and so does
  `+mink` on `[%12 p q]` (`nommStepA`);
* under a gate both call the gate on the cell `[ref path]`.  `Lib.slam gul [ref path]` only NAMES that call: it
  is the direct call `(scry ref path)` of `+mink` (hoon.hoon 6147) and of the op `%spy` of `+eval-pole`, in
  Nock, with no arm of hoon.hoon between.  Its product is decoded on both sides by the one function
  `scryDecode`: `~` is a block, the tone 1 with the path; `[~ ~]` is a crash, the tone 2 with the frame
  `[%hunk ref path]` on the trace; `[~ ~ v]` is the value `v`, which `+mink` hands back as its product and
  which the op stores into the register `pro` before the jump to `out`.  A slam that does not come back, or a
  product that is none of the three, is `none` on both sides.

The test `gul = A 0` in the proofs below is that gate test of `%12` itself, the one that `+mink` and the op
make; it is not a restriction of the law to a gate.

The composition is that of the indirect call (`RunTwo.lean`): `+simple-next` (`flat_of_simple`), `+kerf`
(`kerf_lawS`, `kerf_mid`, `kerf_thenS`), the block (`spy_hop_run`), and `pairB_core` of `RunPairB.lean`.

Contents: `blockStep_spy`, `spy_run`, `blockStep_spy_gate`, `spy_out_eq`, `spy_hop_run`, `annot_twelve`,
`Fits.twelve`, `FitsS.twelve`, `hasParts_twelve`, `twelve_core`, `twelve_after_kerf`, `twelve_nextS`,
`twelve_nextH`, `law_twelve`, `law_twelve_H`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. The block of the scry -/

/-- The step of the block `[~ [%spy e p d]~ %hop t]` with the scry gate 0: a crash with the trace of the entry,
whatever the requests at the block are. -/
theorem blockStep_spy (O : Oracle σ) (e p d o t : Nat) (rqs : List Req) (st : σ) (regs : Regs) (trace : Trace) :
    blockStep O (A 0) ⟨[], [Pole.spy e p d], Termin.hop ⟨[], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      some (.inl (Tone.two trace, st)) := by
  simp only [blockStep, evalPass, evalPassLoop]
  cases hf : rqs.foldlM fillReq regs <;> simp [hf, runOps, execPole, localPole]

/-- **The block of `[%12 p q]` with no scry gate**: the run from it crashes with the trace of the entry. -/
theorem spy_run {s1 : GenSf TM} (hok : StOK s1) (out pro : Nat) (w : World σ) (rq : List Req) :
    RunS w (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩)
      ⟨[], s1.g.bo⟩ rq = some (Tone.two w.trace) := by
  have hb : HoonMap.get (unpM (emitS (reS (reS s1))
        ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩).g) s1.g.bo =
      some ⟨[], [Pole.spy (unproxy s1.g.cond (s1.g.re + 1)) (unproxy s1.g.cond s1.g.re)
        (unproxy s1.g.cond pro)], Termin.hop ⟨[], out⟩⟩ := by
    rw [get_unpM_emitS]
    exact if_pos rfl
  rw [RunS_block w _ _ _ hb (hok.soft_none (Nat.le_refl _)), blockStep_spy]
  rfl

/-- The body `[%spy e p d]` under a scry gate, with the reference in `e` and the path in `p`: the gate is
slammed with the cell of the two (`+mink` at `%12`, called directly); a block is the tone 1 with the path, a
crash of the scry is the tone 2 with the frame `%hunk` on the trace, and a value goes to `d`.  A gate that does
not come back, or whose product is no unit of a unit, is `none` on both sides. -/
theorem blockStep_spy_gate (O : Oracle σ) (scry : Noun) (hg : scry ≠ A 0) (e p d o : Nat) (fin : Termin)
    (rqs : List Req) (st : σ) (regs regs2 : Regs) (trace : Trace) (ref pax : Noun)
    (h : fills regs rqs = some regs2)
    (he : HoonMap.get regs2 e = some (some ref)) (hp : HoonMap.get regs2 p = some (some pax)) :
    blockStep O scry ⟨[], [Pole.spy e p d], fin⟩ rqs st regs trace ⟨[], o⟩ =
      (libT.slam scry (C ref pax)).bind fun res => (scryDecode res).bind fun dr =>
        match dr with
        | ScryRes.block => some (.inl (Tone.one pax, st))
        | ScryRes.hunk => some (.inl (Tone.two ((Tag.hunk, C ref pax) :: trace), st))
        | ScryRes.val v => finStep O scry fin st (HoonMap.put regs2 d (some v)) trace := by
  have h' : rqs.foldlM fillReq regs = some regs2 := h
  cases hs : libT.slam scry (C ref pax) with
  | none => simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, read, store, he, hp, hg, hs]
  | some res =>
    cases hd : scryDecode res with
    | none =>
      simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, read, store, he, hp, hg, hs, hd]
    | some dr =>
      cases dr <;>
        simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, localPole, read, store, he, hp, hg, hs, hd]

/-- What `+mink` does at `[%12 p q]` after the two parts, against what the block of the scry does: the same
outcome, the value handed to what comes next. -/
theorem spy_out_eq (gul : Noun) (trace : Trace) (vp vq : Noun) (K : Noun → Option Tone) :
    (if gul = A 0 then some (Tone.two trace) else
      (libT.slam gul (C vp vq)).bind fun res => (scryDecode res).bind fun dr =>
        match dr with
        | ScryRes.block => some (Tone.one vq)
        | ScryRes.hunk => some (Tone.two ((Tag.hunk, C vp vq) :: trace))
        | ScryRes.val v => K v) =
    (match (if gul = A 0 then some (Tone.two trace) else
        (libT.slam gul (C vp vq)).bind fun res => (scryDecode res).bind fun d =>
          match d with
          | ScryRes.block => some (Tone.one vq)
          | ScryRes.hunk => some (Tone.two ((Tag.hunk, C vp vq) :: trace))
          | ScryRes.val v => some (Tone.zero v)) with
      | some (Tone.zero u) => K u
      | r => r) := by
  by_cases hg : gul = A 0
  · simp only [if_pos hg]
  · simp only [if_neg hg]
    cases libT.slam gul (C vp vq) with
    | none => rfl
    | some res =>
      show ((scryDecode res).bind _) = match ((scryDecode res).bind _) with
        | some (Tone.zero u) => K u
        | r => r
      cases scryDecode res with
      | none => rfl
      | some dr => cases dr <;> rfl

set_option maxHeartbeats 1600000 in
/-- **The block `[~ [%spy r-ref r-path pro]~ %hop t]`**, `r-path` and `r-ref` new and `pro` a register that no
rider names, under riders that have their parts: with no scry gate it crashes with the trace of the entry; under
a gate it is the slam of the gate on the cell of the reference and the path, a block with the path, a crash with
the frame `%hunk`, or the run from `t` with the value in `pro`. -/
theorem spy_hop_run {s1 : GenSf TM} (hok : StOK s1) (pro t : Nat) (bt : Blob)
    (hbt : HoonMap.get (unpM s1.g) t = some bt) (hpt : bt.par = []) (hst : HoonMap.get s1.soft t = none)
    (hpc : HoonMap.get s1.g.cond pro = none)
    (w : World σ) (vq vp : Noun) (fq fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1))) (hRA : RidersApart rs)
    (hap : ∀ r ∈ rs, pro ∉ flattenNeed r.1.sure.ned)
    (hD : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) :
    RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 t)⟩)
        ⟨[], s1.g.bo⟩ (riders s1.g.bo ((ofSure (lazyReg s1.g.re), vq, fq) ::
          (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) =
      if gul = A 0 then some (Tone.two w.trace) else
        (libT.slam gul (C vp vq)).bind fun res => (scryDecode res).bind fun dr =>
          match dr with
          | ScryRes.block => some (Tone.one vq)
          | ScryRes.hunk => some (Tone.two ((Tag.hunk, C vp vq) :: w.trace))
          | ScryRes.val v =>
            RunS (gul := gul) w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ :: riders t rs) := by
  by_cases hg : gul = A 0
  · rw [if_pos hg]
    subst hg
    exact spy_run hok t pro w _
  rw [if_neg hg]
  have hok2 : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  have ht : t < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hu2 : unproxy s1.g.cond pro = pro := unproxy_fix hpc
  have hb : HoonMap.get (unpM (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro],
      Termin.hop (jmp0 t)⟩).g) s1.g.bo =
      some ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 t)⟩ := by
    rw [get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (⟨[], [Pole.spy (unproxy s1.g.cond (s1.g.re + 1))
      (unproxy s1.g.cond s1.g.re) (unproxy s1.g.cond pro)], Termin.hop (jmp0 t)⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1, hu2]
  have hfr : ∀ x, x < s1.g.bo → HoonMap.get (unpM (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro],
      Termin.hop (jmp0 t)⟩).g) x = HoonMap.get (unpM (reS (reS s1)).g) x := by
    intro x hx
    rw [get_unpM_emitS]
    show (if x = s1.g.bo then _ else _) = _
    exact if_neg (Nat.ne_of_lt hx)
  have hsoB : HoonMap.get (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro],
      Termin.hop (jmp0 t)⟩).soft s1.g.bo = none := hok.soft_none (Nat.le_refl _)
  have rQe : ∀ y, y ∈ lazyRegs (ofSure (lazyReg s1.g.re : Sure LS)) → y = s1.g.re :=
    fun y hy => mem_regs_thisS hy
  have rPe : ∀ y, y ∈ lazyRegs (ofSure (lazyReg (s1.g.re + 1) : Sure LS)) → y = s1.g.re + 1 :=
    fun y hy => mem_regs_thisS hy
  have hmem : ∀ l ∈ ((ofSure (lazyReg s1.g.re), vq, fq) ::
      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs : List Rider).map (·.1),
      l = ofSure (lazyReg s1.g.re) ∨ l = ofSure (lazyReg (s1.g.re + 1)) ∨ l ∈ rs.map (·.1) := by
    intro l hl
    simp only [List.map_cons, List.mem_cons] at hl
    exact hl
  have hNC : NeedsOK (reS (reS s1)) (((ofSure (lazyReg s1.g.re), vq, fq) ::
      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
    rcases hmem l hl with rfl | rfl | hl
    · exact ⟨fun y hy => by rw [rQe y hy]; show s1.g.re < s1.g.re + 1 + 1; omega,
        fun e he => by cases he⟩
    · exact ⟨fun y hy => by rw [rPe y hy]; show s1.g.re + 1 < s1.g.re + 1 + 1; omega,
        fun e he => by cases he⟩
    · exact ⟨fun y hy => by have := (hN l hl).1 y hy; show y < s1.g.re + 1 + 1; omega,
        (hN l hl).2⟩
  have hRA' : RidersApart ((ofSure (lazyReg s1.g.re), vq, fq) ::
      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) := by
    refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_,
      List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA⟩⟩
    · have e1 := rQe x hx
      rcases List.mem_cons.1 hb with rfl | hb
      · have := rPe x hx'; omega
      · have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
    · have e1 := rPe x hx
      have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
  have hEl : ∀ q ∈ ridersE ((ofSure (lazyReg s1.g.re), vq, fq) ::
      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs), q.o < s1.g.bo := hNC.ridersE_lt hok2
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hno : ∀ x, s1.g.re ≤ x → ∀ q ∈ ridersS s1.g.bo rs, x ∉ flattenNeed q.sur.ned := by
    intro x hx q hq hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hN.sure_lt rd hrd _ hin
    omega
  -- the store after the requests at the block
  have hfs : (fills (HoonMap.put (HoonMap.put w.store s1.g.re (some vq)) (s1.g.re + 1) (some vp))
      (ridersS s1.g.bo rs)).isSome = true := fills_ridersS_isSome s1.g.bo rs _ hD
  cases hf1 : fills (HoonMap.put (HoonMap.put w.store s1.g.re (some vq)) (s1.g.re + 1) (some vp))
      (ridersS s1.g.bo rs) with
  | none => rw [hf1] at hfs; cases hfs
  | some m2 =>
  have hf : fills w.store (ridersS s1.g.bo ((ofSure (lazyReg s1.g.re), vq, fq) ::
      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) = some m2 := by
    show fills w.store ((⟨s1.g.bo, ⟨Need.this s1.g.re, HoonSet.empty⟩, vq, fq⟩ : Req) ::
      ⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vp, fP⟩ :: ridersS s1.g.bo rs) = some m2
    rw [fills_cons, fillReq_this]
    show fills (HoonMap.put w.store s1.g.re (some vq))
      ((⟨s1.g.bo, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, vp, fP⟩ : Req) :: ridersS s1.g.bo rs) = some m2
    rw [fills_cons, fillReq_this]
    exact hf1
  have g1 : HoonMap.get m2 s1.g.re = some (some vq) := by
    rw [fills_get _ _ _ hf1 s1.g.re (hno _ (Nat.le_refl _)), HoonMap.get_put, if_neg (by omega),
      HoonMap.get_put, if_pos rfl]
  have g2 : HoonMap.get m2 (s1.g.re + 1) = some (some vp) := by
    rw [fills_get _ _ _ hf1 (s1.g.re + 1) (hno _ (Nat.le_succ _)), HoonMap.get_put, if_pos rfl]
  have hfil : ((riders s1.g.bo ((ofSure (lazyReg s1.g.re), vq, fq) ::
      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) ++ w.frames).filter (·.o == s1.g.bo) =
      ridersS s1.g.bo ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) := by
    rw [List.filter_append, riders_at_self _ _ (fun y hy => Nat.ne_of_lt (hEl y hy)),
      filter_o_nil (fun y hy => Nat.ne_of_lt (hFl y hy)), List.append_nil]
  have hstepE := blockStep_spy_gate w.O gul hg (s1.g.re + 1) s1.g.re pro s1.g.bo (Termin.hop (jmp0 t))
    (ridersS s1.g.bo ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs))
    w.st w.store m2 w.trace vp vq hf g2 g1
  cases hs : libT.slam gul (C vp vq) with
  | none =>
    rw [RunS_block w _ _ _ hb hsoB, hfil, hstepE, hs]
    rfl
  | some res =>
    show _ = (scryDecode res).bind _
    cases hd : scryDecode res with
    | none =>
      rw [RunS_block w _ _ _ hb hsoB, hfil, hstepE, hs]
      show (((scryDecode res).bind _).bind _).map _ = _
      rw [hd]
      rfl
    | some dr =>
      cases dr with
      | block =>
        rw [RunS_block w _ _ _ hb hsoB, hfil, hstepE, hs]
        show (((scryDecode res).bind _).bind _).map _ = _
        rw [hd]
        rfl
      | hunk =>
        rw [RunS_block w _ _ _ hb hsoB, hfil, hstepE, hs]
        show (((scryDecode res).bind _).bind _).map _ = _
        rw [hd]
        rfl
      | val v =>
        show _ = RunS (gul := gul) w s1 (jmp0 t) (⟨t, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ :: riders t rs)
        have n1 : HoonMap.get (reS (reS s1)).sofp s1.g.bo = none := hok.sofp_none (Nat.le_refl _)
        have hstep : blockStep w.O gul ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 t)⟩
            ((ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) ::
              (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)).map (atO s1.g.bo)) w.st w.store w.trace
              ⟨[], s1.g.bo⟩ = some (.inr (w.st, HoonMap.put m2 pro (some v), w.trace, ⟨[], t⟩)) := by
          rw [ridersS_atO, hstepE, hs]
          show (scryDecode res).bind _ = _
          rw [hd]
          rfl
        have hm2 : fills w.store (ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) ::
            (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) ++
              [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ : Req)]) =
            some (HoonMap.put m2 pro (some v)) := by
          rw [fills_append, fills_ridersS 0 s1.g.bo, hf]
          show fills m2 [_] = _
          rw [fills_cons, fillReq_this]; rfl
        have eA : RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro],
              Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩ (riders s1.g.bo ((ofSure (lazyReg s1.g.re), vq, fq) ::
                (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) =
            RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro],
              Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩ ((ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) ::
                (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)).map (atO s1.g.bo) ++
                  ridersE ((ofSure (lazyReg s1.g.re), vq, fq) ::
                    (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) := by
          rw [ridersS_atO]
          refine RunS_reqEq w _ (riders_split _ _ hRA') ?_
          rw [labs_sofp (s' := emitS (reS (reS s1)) _) (s := reS (reS s1)) rfl,
            labs_sofp (s' := emitS (reS (reS s1)) _) (s := reS (reS s1)) rfl, labs_append,
            labs_ridersS n1, labs_riders n1, List.nil_append]
        have eB : RunS (gul := gul) w (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro],
              Termin.hop (jmp0 t)⟩) ⟨[], s1.g.bo⟩ ((ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) ::
                (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)).map (atO s1.g.bo) ++
                  ridersE ((ofSure (lazyReg s1.g.re), vq, fq) ::
                    (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) =
            RunS (gul := gul) w (reS (reS s1)) ⟨[], t⟩ ((ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) ::
                (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) ++
                  [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ : Req)]).map (atO t) ++
                    ridersE ((ofSure (lazyReg s1.g.re), vq, fq) ::
                      (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) :=
          RunS_viaB_at (gul := gul) hok2 hfr rfl rfl rfl _ hb t bt hbt hpt w
          (ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs))
          (ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) ++
            [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ : Req)])
          (ridersE ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs))
          hEl hFl (HoonMap.put m2 pro (some v)) hstep hm2
        rw [eA, eB, RunS_reS (StOK_re hok) w ⟨[], t⟩ ht, RunS_reS hok w ⟨[], t⟩ ht]
        have eE : ridersE ((ofSure (lazyReg s1.g.re), vq, fq) ::
            (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) = ridersE rs := rfl
        rw [eE]
        refine RunS_agreeQ_riders hok t ⟨bt, hbt, hpt⟩ hst w _
          ⟨t, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ rs hW hN hRA (fun x hx => ?_) rfl ?_
        · obtain ⟨x0, _, rfl⟩ := List.mem_map.1 hx; rfl
        · obtain ⟨ma, hma, e1⟩ := fills_head_riders hN s1.g.bo (HoonMap.put w.store s1.g.re (some vq)) m2
            (s1.g.re + 1) (Nat.le_succ _) _ hf1
          obtain ⟨m0, hm0, e2⟩ := fills_head_riders hN s1.g.bo w.store ma s1.g.re (Nat.le_refl _) _ hma
          have eL : fills w.store (⟨t, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ :: ridersS t rs) =
              some (HoonMap.put m0 pro (some v)) := by
            rw [fills_cons, fillReq_this]
            show fills (HoonMap.put w.store pro (some v)) (ridersS t rs) = _
            rw [fills_put pro _ (ridersS t rs) w.store (fun q hq hin => by
              simp only [ridersS, List.mem_map] at hq
              obtain ⟨rd, hrd, rfl⟩ := hq
              exact hap rd hrd hin), fills_ridersS t s1.g.bo, hm0]
            rfl
          have eR : fills w.store ((ridersS 0 ((ofSure (lazyReg s1.g.re), vq, fq) ::
              (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs) ++
                [(⟨0, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩ : Req)]).map (atO t)) =
              some (HoonMap.put m2 pro (some v)) := by
            rw [fills_atO]; exact hm2
          rw [eL, eR, e1, e2]
          intro k hk
          simp only [HoonMap.get_put]
          by_cases hkp : k = pro
          · rw [if_pos hkp, if_pos hkp]
          · rw [if_neg hkp, if_neg hkp, if_neg (by omega), if_neg (by omega)]

/-! ## 2. The annotation, and the riders -/

theorem annot_twelve {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n12 p q →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) := by
  induction h with
  | n12 hb hc => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

theorem Fits.twelve {code : Bell → Option Nomm} {p q : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n12 p q) subj) :
    Fits (gul := gul) code p subj ∧ Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAp⟩, _, hAq⟩ := annot_twelve hA rfl
  have hF' : FolAt (gul := gul) code p subj ∧ FolAt (gul := gul) code q subj := by
    simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

theorem FitsS.twelve {code : Bell → Option Nomm} {sup : Option Nomm} {p q : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.n12 p q) subj) :
    FitsS (gul := gul) code sup p subj ∧ FitsS (gul := gul) code sup q subj :=
  ⟨⟨h.1.twelve.1, h.2⟩, ⟨h.1.twelve.2, h.2⟩⟩

/-- `+hinted` is true of `[%12 p q]` (Hoon line 8056), so a need that rides on one is about a noun that has
every part that its sure part names. -/
theorem hasParts_twelve (cod : Bell → Option Bool) (p q : Nomm) (l : Lazy LS) (v : Noun)
    (h : ridesOn cod (Nomm.n12 p q) l v = true) : hasParts l.sure v = true := by
  have hh : hinted cod (Nomm.n12 p q) = some true := rfl
  simp only [ridesOn, hh, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact h
  · cases h

/-! ## 3. The case after `+kerf` -/

set_option maxHeartbeats 3200000 in
/-- **`[%12 p q]` toward the one register that `+kerf` hands back**, from the state `s1` after `+kerf` with the
block `out` and the register `pro`: the two registers and the block of the scry, `q` (the path) toward its
register, `+past`, `p` (the reference) toward its register, `+copy`.  From the laws of `p` and `q`. -/
theorem twelve_core (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (out pro : Nat)
    (hG : GoalN s1 (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩) =
        some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN s1 sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region nex ∧
      RunEqNA ans gul env code sup (Nomm.n12 p q) (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) s1 sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s1.g) out = some bt := hbt
  have hout : out < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hpro : pro < s1.g.re := hG.regs pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit (hNew := newOK_hop (t := jmp0 out) List.nodup_nil rfl (by simp [jmp0])
      (jmpOK_nil rfl (par_nil_of_unp hG.th_blk))) _ ?_ ?_ ?_ ?_
      (hp := fun d hd => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd; rw [hd]
        exact hG.ncond pro (by rw [lazyRegs_ofSure]; simp [flattenNeed]))
      (hcl := by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact hG.cel.thC.same rfl)
      (hfr := (hG.defFresh.same (s' := reS (reS s1)) rfl).sub (fun x hx => by
        have e : x = pro := by simpa [Opt.blockDefs, Opt.aliasDst] using hx
        rw [e, lazyRegs_ofSure]; simp [flattenNeed]))
    · intro t ht
      simp [finTargets, jmp0] at ht
      rw [ht]; exact hout
    · intro x hx
      simp [Opt.blockDefs, Opt.aliasDst] at hx
      rw [hx]; show pro < s1.g.re + 1 + 1; omega
    · intro x hx
      simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
      show x < s1.g.re + 1 + 1
      omega
    · intro t ht
      simp [finTargets, jmp0] at ht
      rw [ht]; exact hG.th_soft
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 =
      emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩ := ⟨_, rfl⟩
  rw [← hs3] at h4 X0
  have hre3 : s3.g.re = s1.g.re + 1 + 1 := by rw [hs3]; rfl
  have hso3 : s3.soft = s1.soft := by rw [hs3]; rfl
  have hco3 : s3.g.cond = s1.g.cond := by rw [hs3]; rfl
  have rQ : ∀ r, r ∈ flattenNeed (lazyReg s1.g.re : Sure LS).ned → r = s1.g.re := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  have hG3 : GoalN s3 (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo) := by
    refine ⟨rfl, ⟨renBlob (unproxy s1.g.cond)
        ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩,
      (by rw [hs3, get_unpM_emitS]; exact if_pos rfl), rfl⟩, ?_, fun x hx => (by cases hx), fun r hr => ?_, ?_,
      fun r hr => ?_, fun r hr => ?_, OwnG.ofSure _ ((Own.of_ge hok (Nat.le_refl _)).same hso3),
      CelG.ofSure _ (by rw [hs3]; exact CelLab.emitS_new (reS (reS s1)) (by ops_celO))⟩
    rotate_right 1
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hs3]
      exact NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_refl _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]; omega)
    · show HoonMap.get s3.soft s1.g.bo = none
      rw [hso3]; exact hok.soft_none (Nat.le_refl _)
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hre3]; omega
    · rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hco3]; exact cond_none_of_ge hok (Nat.le_refl _)
  obtain ⟨hpb, PP, gb, RUN, PN0, JT⟩ := pairB_core (gul := gul) env code hpre hE rp rq p q hp hq region (fun o h => unpM_lt hok h) X0
    (hpre.same hso3 hp1) (s1.g.re + 1) s1.g.re s1.g.bo (Nat.le_refl _) (Nat.le_succ _) (by rw [hre3]; omega)
    (by omega) (by rw [hco3]; exact cond_none_of_ge hok (Nat.le_succ _))
    (by
      rw [hs3]
      exact NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_succ _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]; omega)) hG3 h4 h5 h6 h7
    (fun _ => (Own.of_ge hok (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  refine ⟨hpb, PP _ _ (by
    rw [hs3]
    exact Jmps.emitOf (sa := s1) (s := reS (reS s1)) rfl rfl (Nat.le_refl _) _ (fun t ht => by
      simp [finTargets, jmp0] at ht; exact Or.inr ht))
    (by
      rw [hs3]
      exact Defs.emitOf (sa := s1) (s := reS (reS s1)) hok rfl rfl rfl _ (fun d hd => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        rw [hd]
        exact Or.inr ⟨hG.ncond pro (by rw [lazyRegs_ofSure]; simp [flattenNeed]),
          by rw [lazyRegs_ofSure]; simp [flattenNeed]⟩))
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (by
      rw [hs3]
      exact EJ.emitOf (sa := s1) (s := reS (reS s1)) (StOK_re (StOK_re hok)) rfl rfl _ (fun t ht => by
        simp [finTargets, jmp0] at ht; exact Or.inr ht))
    (fun _ => by
      rw [hs3]
      exact (NoJmp.of_ge hok (Nat.le_refl _)).emitOf (s := reS (reS s1)) rfl rfl _ (fun hm => by
        have e : s1.g.bo = out := List.mem_singleton.1 hm
        omega))
    (fun hs => BornP.same hs hso3 _)
    (by
      rw [hs3]
      exact FamX.ofEmit (sa := s1) (s := reS (reS s1)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
        (by show s1.g.re ≤ s1.g.re + 1 + 1; omega) _
        (fun x hx => by
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases hx with rfl | rfl | rfl
          all_goals first
            | exact Or.inl (Nat.le_succ _)
            | exact Or.inl (Nat.le_refl _)
            | exact Or.inr ⟨hG.ncond _ (by rw [lazyRegs_ofSure]; simp [flattenNeed]),
                Or.inl (by simp [flattenNeed, ofSure])⟩)
        (fun x hx => Or.inl (by rw [rQ x hx]; exact Nat.le_refl _))
        (fun x hx => Or.inl (by
          have e : x = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hx
          omega)))
    (by
      rw [hs3]
      exact Names.ofEmit (sa := s1) (s := reS (reS s1)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
        (Nat.le_refl _) _
        (fun x hx => by
          simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
          rcases hx with rfl | rfl | rfl
          all_goals first
            | exact Or.inl (Nat.le_succ _)
            | exact Or.inl (Nat.le_refl _)
            | exact Or.inr ⟨hG.ncond _ (by rw [lazyRegs_ofSure]; simp [flattenNeed]),
                by simp [flattenNeed, ofSure]⟩))
    -- the form of the block `[~ [%spy ..]~ %hop out]` (`VwG.emitDef`): it reads the two new registers and
    -- defines `pro`
    (fun _ _ _ => by
      rw [hs3]
      exact Total.VwG.emitDef (s1 := s1) (s0 := reS (reS s1)) (sr := [s1.g.re, s1.g.re + 1]) rfl rfl rfl rfl rfl
        (StOK_re (StOK_re hok)) hout
        (renPole_id _ _ (fun x hx => by
          simp [Opt.poleRegs] at hx
          rcases hx with h | h | h
          · rw [h]; exact unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
          · rw [h]; exact unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
          · rw [h]; exact unproxy_fix (hG.ncond pro (by rw [lazyRegs_ofSure]; simp [flattenNeed]))))
        rfl
        (fun x hx => by
          have h1 : s1.g.re ≠ pro := by omega
          have h2 : s1.g.re + 1 ≠ pro := by omega
          simp [Opt.aliasReads, Opt.aliasDst, Opt.poleRegs, List.erase_cons, h1, h2] at hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false]
          omega)), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.twelve
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n12 p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun r =>
        tbind (nommA libT gul ans n w.trace subj q) fun path =>
          if gul = A 0 then some (Tone.two w.trace) else
            (libT.slam gul (C r path)).bind fun res => (scryDecode res).bind fun d =>
              match d with
              | ScryRes.block => some (Tone.one path)
              | ScryRes.hunk => some (Tone.two ((Tag.hunk, C r path) :: w.trace))
              | ScryRes.val v => some (Tone.zero v) := rfl
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr =>
    hasParts_twelve env.cod p q r.1 r.2.1 (hR r hr)
  have hW1 : WOld w s1 (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  have hap : ∀ r ∈ rs, pro ∉ flattenNeed r.1.sure.ned := fun r hr hin =>
    (List.pairwise_cons.1 hRA).1 r hr pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])
      (mem_lazyRegs.2 (Or.inl hin))
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fq, fP, hE1⟩ := RUN w subj rs n f hW1 hN hRA' hO.pred hFp hFq
    (fun r hr => ridesOn_parts env.cod p r.1 r.2.1 (hH r hr))
    (fun r hr => ridesOn_parts env.cod q r.1 r.2.1 (hH r hr)) hSp
    (fun vp hvp => by rw [hvp] at hS; exact tbind_isSome _ _ hS)
  refine ⟨whole, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n12 p q) with
      | some (Tone.zero u) =>
        KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u whole rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := tbind_isSome _ _ hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE1
        cases tq with
        | one x => exact hE1
        | two x => exact hE1
        | zero vq =>
          -- the block of the scry does what `+mink` does at `%12` after the two parts
          have hbm := spy_hop_run (gul := gul) hok pro out bt hbt hpt hG.th_soft
            (hG.ncond pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])) w vq vp fq fP rs hW1 hN hRA' hap hH
          rw [← hs3] at hbm
          refine hE1.trans ?_
          exact congrArg RunSpec.blur (hbm.trans (spy_out_eq gul w.trace vp vq (fun v =>
            KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) v whole rs)))


/-- **`+kerf`, then `[%12 p q]` toward the one register.** -/
theorem twelve_after_kerf (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {s0 s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s0) (hp0 : pre s0)
    {out pro : Nat} (KF : KerfPostS (gul := gul) s0 s1 laz th out pro)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩) =
        some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN s0 sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n12 p q) laz th s0 sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨hG1, _⟩ := kerf_mid (gul := gul) (region := region) hok KF
  obtain ⟨hpb, P, R, g⟩ := twelve_core env code hpre hE rp rq p q hp hq region KF.ok
    (hpre s0 s1 (RecK.of_reqOld hok.softTop KF.soft_keys KF.req_old) hp0) out pro hG1 h4 h5 h6 h7
  obtain ⟨P', R'⟩ := kerf_thenS (gul := gul) KF P R
  exact ⟨hpb, P', R', g⟩

/-! ## 4. The two models, and the law -/

/-- **(RUN) at `[%12 p q]` toward a goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open. -/
theorem twelve_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  rw [runLCS2] at h
  obtain ⟨nx, s0, hsn, h⟩ := bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := bind_some h
  have KF := kerf_lawS (gul := gul) hk hok hG (hst.keys laz (List.mem_singleton.2 rfl)) (fun q hq => hE.sh _ _ (hg q hq))
    (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))
  obtain ⟨rPath, s2, h1, h⟩ := bind_some h
  cases (re_eq s1).symm.trans h1
  obtain ⟨rRef, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS s1)).symm.trans h2
  obtain ⟨o, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS (reS s1)) _ KF.ok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact twelve_after_kerf env code PreOK.envIf hE _ _ p q hp hq region hok hps KF h4 h5 h6
    ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7)

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem twelve_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  have h : liftS (runLCHR env snd true sup (Nomm.n12 p q) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨nx, s0, hsn, h⟩ := liftS_bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := liftS_bind_some h
  have hns : NoSoftEnt sa laz := NoSoftEnt.of_none hok hps laz
  have KF := (kerf_law (gul := gul) hk hok hG hns).toS hns hok hG hps (kerf_names hk hok hG hns)
  obtain ⟨rPath, s2, h1, h⟩ := liftS_bind_some h
  cases (re_eq s1).symm.trans h1
  obtain ⟨rRef, s2', h2, h⟩ := liftS_bind_some h
  cases (re_eq (reS s1)).symm.trans h2
  obtain ⟨o, s3, h3, h⟩ := liftS_bind_some h
  cases (emit_eq (reS (reS s1)) _ KF.ok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  exact twelve_after_kerf env code PreOK.none hE (runH env snd sup p) (runH env snd sup q) p q hp hq
    region hok hps KF h4 h5 h6 h7

/-- **The law of `[%12 p q]`, `mono` `|`**, whatever soft calls are open, in every class of needs given entry
by entry: from the laws of `p` and `q`.  At every scry gate: under a gate, the product of the
direct call of the gate on `[ref path]` (`Lib.slam`, a name for that call and no arm) is what the run from the
goal gets in the register `pro` when it is a value `[~ ~ v]`. -/
theorem law_twelve (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
  have hn := twelve_nextS env snd code sup p q hE hp.next hq.next
  have hrun : ∀ (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) r,
      runLCS2 env snd sup (Nomm.n12 p q) goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
        runLCS2 env snd sup (Nomm.n12 p q) (CGoalL.next nz.laz nz.th) region s1 = some r := by
    intro goal region sa r h
    rw [runLCS2] at h
    obtain ⟨nz, s1, hg, h'⟩ := bind_some h
    refine ⟨nz, s1, hg, ?_⟩
    rw [runLCS2]
    exact h'
  exact ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf hrun hn, hn⟩

/-- **The law of `[%12 p q]`, `mono` `&`**, from a state with no soft call open. -/
theorem law_twelve_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
  have hn := twelve_nextH env snd code sup p q hE hp.next hq.next
  have hrun : ∀ (goal : CGoalL LS) (region : List Nat) (sa : GenSf TM) r,
      runH env snd sup (Nomm.n12 p q) goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧
        runH env snd sup (Nomm.n12 p q) (CGoalL.next nz.laz nz.th) region s1 = some r := by
    intro goal region sa r h
    have h' : liftS (runLCHR env snd true sup (Nomm.n12 p q) goal region) sa = some r := h
    simp only [runLCHR, runLCHG, runLCX] at h'
    obtain ⟨nz, s1, hg, h'⟩ := liftS_bind_some h'
    refine ⟨nz, s1, hg, ?_⟩
    show liftS (runLCHR env snd true sup (Nomm.n12 p q) (CGoalL.next nz.laz nz.th) region) s1 = some r
    simp only [runLCHR, runLCHG, runLCX]
    exact h'
  exact ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none hrun hn, hn⟩

#print axioms spy_hop_run
#print axioms law_twelve
#print axioms law_twelve_H

end Formalization.SkaModel.RunSpec
