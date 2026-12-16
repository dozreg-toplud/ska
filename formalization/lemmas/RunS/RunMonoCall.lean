import lemmas.RunS.RunMono

/-! # The direct call at `mono` `&`: the blocks of the call, from `+mono-try-call` to the block of `+kerf`

Track RN1, round of 2026-12-16, Stage 4 part 5 (SPEC-CASES section 5.9; Hoon lines 4059 to 4087 and 7329 to
7364).  Written by Opus 5.5 on the draft `RunMono.lean` of Fable 5.2.

```
=^  merged   gen  re
=^  sub-pes  gen  re
=^  merge    gen  (emit ~[merged] [%mov merged pro]~ %hop ~ out)
=^  pro-opt  gen  re
=^  pro-pes  gen  re
=^  opt      gen  (emit ~ ~[(call-op ~ pro-opt)] %hop ~[`pro-opt] merge)
=^  pes      gen  (emit ~ ~[(call-op `sub-pes pro-pes)] %hop ~[`pro-pes] merge)
=^  o        gen  (mono-try-call sub-ned opt [sub-pes pes])
```

The run from the block `o` with the noun `x` in `sub-pes` (`mono_loop` of `RunMono.lean`) goes to `opt` when `x`
has every part of the callee's need and to `pes` otherwise.  Each calls and hops WITH the product as an argument
to `merge`, a block with one parameter, which moves it to `pro` and hops to `out`, the block of `+kerf`.  What
the blocks leave in registers made after `+kerf` is read by nothing from `out` on: the run from `out` with the
store that the blocks leave is the run with the requests of `pro`, of the part of the callee's need that the
blocks filled (`trim`), and of the riders (`RunS_agreeW`, two stores that agree below `re-gen`).

Contents: section 1, the run with two stores that agree below `re-gen`; section 2, the steps of the blocks
`opt`, `pes` and `merge`; section 3, the law of the blocks (`mono_block`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Two stores that agree below `re-gen` -/

/-- `RunS_prepX` for two worlds that differ in the store only. -/
theorem RunS_prepW {s s' : GenSf TM} (hok : StOK s)
    {P : Regs → Prop} (hP : Stable s.g.re P) (K : Nat → List Pole)
    (hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩)
    (o : Nat) (hb : ∃ b, HoonMap.get (unpM s.g) o = some b ∧ b.par = []) (hso : HoonMap.get s.soft o = none)
    (w : World σ) (a' : Regs) (L L' : List Req)
    (hX : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none)
    (hR : ∀ x e, HoonMap.get s.soft x = some e → K x = [] ∧ ∀ J : Jmp → Prop, (e.kin ≠ 1 → J (jmp0 e.out)) →
      Hook.Resp s.g.re P J (softX w.O (A 0) s (L ++ w.frames)) (softX w.O (A 0) s' (L' ++ w.frames)) x)
    (hE : ∀ x, x ≠ o → (HoonMap.get (unpM s.g) x).isSome = true → ∀ (st : σ) (tr : Trace) (a a2 : Regs),
      Agree s.g.re a a2 → P a2 →
      EntryRel w.O (A 0) s.g.re P (K x) st tr (fills a ((L ++ w.frames).filter (·.o == x))) a2
        ((L' ++ w.frames).filter (·.o == x)))
    (hE2 : EntryRel w.O (A 0) s.g.re P (K o) w.st w.trace (fills w.store ((L ++ w.frames).filter (·.o == o)))
      a' ((L' ++ w.frames).filter (·.o == o))) :
    RunS { w with store := a' } s' (jmp0 o) L' = RunS w s (jmp0 o) L := by
  obtain ⟨bt, hbt, hpar⟩ := hb
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  rw [RunS_eq, RunS_eq]
  congr 1
  symm
  refine runSoft_tail_prepB hP (fun x => x < s.g.bo ∧ rank x < rank o) K o bt hbt hpar
    (by rw [hunp o, hbt]; rfl) (unpM_regs hok hbt)
    ⟨softX_inert hso, softX_inert (hX o hso)⟩
    (fun j hj => htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj))
    (fun x _ => hunp x) ?_ ?_ ?_ w.st w.store a' w.trace hE2
  · intro x b hx hb
    refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
    have := (unpM_targets hok rank hrank hb).2 j.there (by
      rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
  · intro x hx hbx st tr a a2 hA hp
    exact hE x (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) hbx st tr a a2 hA hp
  · intro x hx
    cases he : HoonMap.get s.soft x with
    | none => exact Or.inl ⟨softX_inert he, softX_inert (hX x he)⟩
    | some e =>
      obtain ⟨hK, hRe⟩ := hR x e he
      exact Or.inr ⟨hK, hRe _ (fun hk => ⟨⟨hok.soft.out x e he hk, Nat.lt_trans (hrankS x e he hk) hx.2⟩, rfl⟩)⟩

set_option maxHeartbeats 800000 in
/-- **The run from an old block with a store that agrees below `re-gen` with the store that some requests at it
give** (`RunS_agreeQ` of `RunMono.lean` for two stores): the run reads no register at or above `re-gen`. -/
theorem RunS_agreeW {s : GenSf TM} (hok : StOK s) (t : Nat)
    (hb : ∃ b, HoonMap.get (unpM s.g) t = some b ∧ b.par = []) (hso : HoonMap.get s.soft t = none)
    (w : World σ) (a' : Regs) (Q Q' L : List Req) (hQ : ∀ q ∈ Q, q.o = t) (hQ' : ∀ q ∈ Q', q.o = t)
    (hq : FRel s.g.re (fills w.store Q) (fills a' Q'))
    (hreg : ∀ e ∈ L ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re) :
    RunS { w with store := a' } s (jmp0 t) (Q' ++ L) = RunS w s (jmp0 t) (Q ++ L) := by
  obtain ⟨bt, hbt, hpt⟩ := hb
  have hnl : HoonMap.get s.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have hql : ∀ q ∈ Q, HoonMap.get s.sofp q.o = none := fun q h => by rw [hQ q h]; exact hnl
  have hql' : ∀ q ∈ Q', HoonMap.get s.sofp q.o = none := fun q h => by rw [hQ' q h]; exact hnl
  have fQ : ∀ x, x ≠ t → Q.filter (·.o == x) = [] := fun x hx =>
    filter_o_nil (fun q h => by rw [hQ q h]; exact fun e => hx e.symm)
  have fQ' : ∀ x, x ≠ t → Q'.filter (·.o == x) = [] := fun x hx =>
    filter_o_nil (fun q h => by rw [hQ' q h]; exact fun e => hx e.symm)
  have gQ : Q.filter (·.o == t) = Q := List.filter_eq_self.2 (fun q h => by simp [hQ q h])
  have gQ' : Q'.filter (·.o == t) = Q' := List.filter_eq_self.2 (fun q h => by simp [hQ' q h])
  refine RunS_prepW (s := s) (s' := s) (P := fun _ => True) hok (Stable.true _) (fun _ => []) (fun x => ?_) t
    ⟨bt, hbt, hpt⟩ hso w a' (Q ++ L) (Q' ++ L) (fun x h => h) (fun x e he => ⟨rfl, fun J hJ => ?_⟩) ?_ ?_
  · cases HoonMap.get (unpM s.g) x <;> rfl
  · refine softX_resp_cut (Stable.true _) w.O (A 0) he he rfl rfl rfl rfl rfl rfl ?_
      (fun r hr => (hok.soft.regs x e he).1 r hr) (fun hk => (hok.soft.regs x e he).2 hk) ?_ J hJ
    · intro a a2 hA _
      rw [takenAt_eq, takenAt_eq]
      have e1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a2) =
          e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
        refine mapM_congr_mem (fun y hy => ?_)
        have hy' := hok.soft.req x e he y (List.mem_reverse.1 hy)
        unfold takeRec
        rw [read_agree hA (unproxy_lt hok hy'.1)]
      rw [e1, List.append_assoc, List.append_assoc, pend_append_none Q hql, pend_append_none Q' hql']
      exact TakenR.refl _ _ _ _
    · intro a ts hts
      refine takenAt_regs (fun y hy r hr => (hok.soft.req x e he y hy).2 r hr) (fun ts' hts' t' ht' r' hr' => ?_) hts
      rw [List.append_assoc, pend_append_none Q hql] at hts'
      obtain ⟨q', hq', hn⟩ := pend_regs hts' t' ht'
      rw [hn] at hr'
      exact hreg q' (mem_labs hq') r' hr'
  · intro x hxt hx st tr a a2 hA _
    refine entryRel_nil w.O (A 0) st tr _ a2 _ ?_
    simp only [List.append_assoc, List.filter_append, fQ x hxt, fQ' x hxt, List.nil_append]
    exact FRel.fills _ hA
  · refine entryRel_nil w.O (A 0) w.st w.trace _ a' _ ?_
    simp only [List.append_assoc, List.filter_append, gQ, gQ']
    rw [fills_append w.store Q, fills_append a' Q']
    cases e1 : fills w.store Q <;> cases e2 : fills a' Q' <;> rw [e1, e2] at hq
    · trivial
    · exact hq.elim
    · exact hq.elim
    · exact FRel.fills _ hq

/-! ## 2. The steps of the blocks `opt`, `pes` and `merge` -/

/-- The step of the block `[~ [op]~ %hop ~[`d] t]` for a call op: the oracle's answer, and on a product the hop
with the register of the product as the argument. -/
theorem blockStep_callArg (O : Oracle σ) (scry : Noun) (pl : Pole) (a : Bell) (v : List Nat) (d o t : Nat)
    (rqs : List Req) (st st' : σ) (regs m1 : Regs) (trace : Trace) (vs : List Noun) (ton : Tone)
    {md : Bool} (hpl : CallOp pl a v d md)
    (h : fills regs rqs = some m1) (hv : v.mapM (fun r => read r m1) = some vs)
    (hO : O.call st a md vs trace scry = some (ton, st')) :
    blockStep O scry ⟨[], [pl], Termin.hop ⟨[some d], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      match ton with
      | Tone.zero p => some (.inr (st', store d p m1, trace, ⟨[some d], t⟩))
      | Tone.one b => some (.inl (Tone.one b, st'))
      | Tone.two tr => some (.inl (Tone.two tr, st')) := by
  have h' : rqs.foldlM fillReq regs = some m1 := h
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> cases ton <;>
      simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, hv, hO, afterCall, finStep]
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    obtain ⟨x, hx, rfl⟩ : ∃ x, read s m1 = some x ∧ vs = [x] := by
      cases hx : read s m1 with
      | none => simp [List.mapM_cons, hx] at hv
      | some x =>
        simp [List.mapM_cons, List.mapM_nil, hx] at hv
        exact ⟨x, rfl, hv.symm⟩
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> cases ton <;>
      simp [blockStep, evalPass, evalPassLoop, h', runOps, execPole, hx, hO, afterCall, finStep]

/-- The step of the block `[~[mg] [%mov mg pro]~ %hop ~ t]` entered with the argument `d`, with no request at
it: the noun of `d` in `mg` and in `pro`. -/
theorem blockStep_merge (O : Oracle σ) (scry : Noun) (mg pro d t o : Nat) (st : σ) (m : Regs) (trace : Trace)
    (v : Noun) (hd : read d m = some v) (hne : d ≠ mg) :
    blockStep O scry ⟨[mg], [Pole.mov mg pro], Termin.hop ⟨[], t⟩⟩ [] st m trace ⟨[some d], o⟩ =
      some (.inr (st, HoonMap.put (HoonMap.put m mg (some v)) pro (some v), trace, ⟨[], t⟩)) := by
  have hg : HoonMap.get m d = some (some v) := by
    unfold read at hd
    cases e : HoonMap.get m d with
    | none => rw [e] at hd; cases hd
    | some u =>
      rw [e] at hd
      cases u with
      | none => cases hd
      | some v' => cases hd; rfl
  have hg2 : HoonMap.get (HoonMap.put m mg (some v)) mg = some (some v) := by
    rw [HoonMap.get_put, if_pos rfl]
  simp [blockStep, evalPass, evalPassLoop, move, hg, hne, runOps, execPole, localPole, finStep, hg2]

/-! ## 3. The blocks of the call after `+kerf` -/

/-- **The blocks of the call at `mono` `&` after `+kerf`** (Hoon lines 4071 to 4088): the registers `merged` and
`sub-pes`, the block `merge`, the registers `pro-opt` and `pro-pes`, the block `opt` with the call op `plO pro-opt`,
the block `pes` with the call op `plP sub-pes pro-pes`, then `+mono-try-call`.  Gives `sub-pes` and the block that
`+mono-try-call` hands back. -/
def monoMidG (plO : Nat → Pole) (plP : Nat → Nat → Pole) (subNed : Need) (out pro : Nat) : CM TM (Nat × Nat) := do
  let merged ← re
  let subPes ← re
  let merge ← emit ⟨[merged], [Pole.mov merged pro], Termin.hop (jmp0 out)⟩
  let proOpt ← re
  let proPes ← re
  let opt ← emit ⟨[], [plO proOpt], Termin.hop ⟨[some proOpt], merge⟩⟩
  let pes ← emit ⟨[], [plP subPes proPes], Termin.hop ⟨[some proPes], merge⟩⟩
  let o ← monoTryCall subNed opt subPes pes
  pure (subPes, o)

/-- The registers of a call op: the product register and the argument registers. -/
theorem callOp_regs {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md) :
    Opt.aliasDst pl = some d ∧ ∀ x ∈ Opt.poleRegs pl, x = d ∨ x ∈ v := by
  cases md with
  | false =>
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      refine ⟨rfl, fun x hx => ?_⟩ <;> simpa [Opt.poleRegs] using hx
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;>
      refine ⟨rfl, fun x hx => ?_⟩ <;> simp [Opt.poleRegs] at hx ⊢ <;> omega

/-- A call op whose registers are no proxies is its own renaming. -/
theorem callOp_ren {pl : Pole} {a : Bell} {v : List Nat} {d : Nat} {md : Bool} (hpl : CallOp pl a v d md)
    (u : Nat → Nat) (hd : u d = d) (hv : ∀ x ∈ v, u x = x) : renPole u pl = pl := by
  have hm : v.map u = v := by
    conv => rhs; rw [← List.map_id v]
    exact List.map_congr_left hv
  cases md with
  | false => rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp only [renPole, hm, hd]
  | true =>
    obtain ⟨s, rfl, hpl⟩ := hpl
    have hs : u s = s := hv s List.mem_cons_self
    rcases hpl with rfl | ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp only [renPole, hs, hd]

/-- The state after the blocks `merge`, `opt` and `pes` were emitted and the four registers made. -/
def monoS2 (plO : Nat → Pole) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) : GenSf TM :=
  emitS (emitS (reS (reS (emitS (reS (reS s1)) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩)))
    ⟨[], [plO (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩)
    ⟨[], [plP (s1.g.re + 1) (s1.g.re + 3)], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩

theorem monoS2_re (plO : Nat → Pole) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) :
    (monoS2 plO plP s1 out pro).g.re = s1.g.re + 4 := rfl

theorem monoS2_bo (plO : Nat → Pole) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) :
    (monoS2 plO plP s1 out pro).g.bo = s1.g.bo + 3 := rfl

theorem monoS2_cond (plO : Nat → Pole) (plP : Nat → Nat → Pole) (s1 : GenSf TM) (out pro : Nat) :
    (monoS2 plO plP s1 out pro).g.cond = s1.g.cond := rfl

set_option maxHeartbeats 1600000 in
/-- **The state of the blocks of the call**: `monoMidG` from `s1` is the three blocks, then `+mono-try-call` from
`monoS2`.  Nothing old is changed, and in the open code of `monoS2` the three blocks are as emitted. -/
theorem monoMid_cases {s1 s3 : GenSf TM} (hok : StOK s1) {out pro : Nat} (hout : out < s1.g.bo)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    {bl : Bell} {plO : Nat → Pole} {plP : Nat → Nat → Pole} {subNed : Need} {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed out pro) s1 = some ((subPes, o), s3)) :
    subPes = s1.g.re + 1 ∧ MonoExt s1 (monoS2 plO plP s1 out pro) ∧
      liftS (monoTryLoop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1)) (monoS2 plO plP s1 out pro) =
        some (o, s3) ∧
      HoonMap.get (unpM (monoS2 plO plP s1 out pro).g) s1.g.bo =
        some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ ∧
      HoonMap.get (unpM (monoS2 plO plP s1 out pro).g) (s1.g.bo + 1) =
        some ⟨[], [plO (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ ∧
      HoonMap.get (unpM (monoS2 plO plP s1 out pro).g) (s1.g.bo + 2) =
        some ⟨[], [plP (s1.g.re + 1) (s1.g.re + 3)], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩ := by
  unfold monoMidG at h
  obtain ⟨mg, sA, hA, h⟩ := liftS_bind_some h
  cases (re_eq s1).symm.trans hA
  obtain ⟨sp, sB, hB, h⟩ := liftS_bind_some h
  cases (re_eq (reS s1)).symm.trans hB
  obtain ⟨me, sC, hC, h⟩ := liftS_bind_some h
  have okB : StOK (reS (reS s1)) := StOK_re (StOK_re hok)
  cases (emit_eq (reS (reS s1)) _ okB.nodrop).symm.trans hC
  have XM := MonoExt.emit okB ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩
    (by intro t ht; simp [finTargets, jmp0] at ht; show t < s1.g.bo; omega)
    (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; show x < s1.g.re + 2; omega)
    (by intro x hx; simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx; show x < s1.g.re + 2; omega)
  obtain ⟨po, sD, hD, h⟩ := liftS_bind_some h
  cases (re_eq _).symm.trans hD
  obtain ⟨pp, sE, hE, h⟩ := liftS_bind_some h
  cases (re_eq _).symm.trans hE
  obtain ⟨op, sF, hF, h⟩ := liftS_bind_some h
  have okE := StOK_re (StOK_re XM.ok)
  cases (emit_eq _ _ okE.nodrop).symm.trans hF
  have rO := callOp_regs (hplO (s1.g.re + 2))
  have rP := callOp_regs (hplP (s1.g.re + 1) (s1.g.re + 3))
  have XO := MonoExt.emit okE ⟨[], [plO (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩
    (by intro t ht; simp [finTargets] at ht; show t < s1.g.bo + 1; omega)
    (by
      intro x hx
      simp [Opt.blockDefs, rO.1] at hx
      show x < s1.g.re + 4; omega)
    (by
      intro x hx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Opt.finRegs, Opt.jmpRegs,
        List.mem_append] at hx
      show x < s1.g.re + 4
      rcases hx with hx | hx
      · rcases rO.2 x hx with h1 | h1
        · omega
        · have := hsr x h1; omega
      · simp at hx; omega)
  obtain ⟨pe, sG, hG, h⟩ := liftS_bind_some h
  cases (emit_eq _ _ XO.ok.nodrop).symm.trans hG
  have XP := MonoExt.emit XO.ok ⟨[], [plP (s1.g.re + 1) (s1.g.re + 3)], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩
    (by intro t ht; simp [finTargets] at ht; show t < s1.g.bo + 2; omega)
    (by
      intro x hx
      simp [Opt.blockDefs, rP.1] at hx
      show x < s1.g.re + 4; omega)
    (by
      intro x hx
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Opt.finRegs, Opt.jmpRegs,
        List.mem_append] at hx
      show x < s1.g.re + 4
      rcases hx with hx | hx
      · rcases rP.2 x hx with h1 | h1
        · omega
        · simp at h1; omega
      · simp at hx; omega)
  obtain ⟨o', sH, hH, h⟩ := liftS_bind_some h
  have h' : some ((s1.g.re + 1, o'), sH) = some ((subPes, o), s3) := h
  cases h'
  have c1 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have c2 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (by omega))
  have c3 : unproxy s1.g.cond (s1.g.re + 2) = s1.g.re + 2 := unproxy_fix (cond_none_of_ge hok (by omega))
  have c4 : unproxy s1.g.cond (s1.g.re + 3) = s1.g.re + 3 := unproxy_fix (cond_none_of_ge hok (by omega))
  have cp : unproxy s1.g.cond pro = pro := unproxy_fix hpc
  refine ⟨rfl, (MonoExt.re hok).trans ((MonoExt.re (StOK_re hok)).trans (XM.trans ((MonoExt.re XM.ok).trans
    ((MonoExt.re (StOK_re XM.ok)).trans (XO.trans XP))))), hH, ?_, ?_, ?_⟩ <;> unfold monoS2
  · rw [get_unpM_emit_old _ _ (by show s1.g.bo < s1.g.bo + 2; omega),
      get_unpM_emit_old _ _ (by show s1.g.bo < s1.g.bo + 1; omega)]
    refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s1.g.cond) ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop (jmp0 out)⟩ = _
    simp only [renBlob, renPole, renFin, renJmp, jmp0, List.map, c1, cp]
  · rw [get_unpM_emit_old _ _ (by show s1.g.bo + 1 < s1.g.bo + 2; omega)]
    refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s1.g.cond) ⟨[], [plO (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ = _
    simp only [renBlob, renFin, renJmp, List.map, Option.map, c3,
      callOp_ren (hplO (s1.g.re + 2)) _ c3 (fun x hx => unproxy_fix (hsc x hx))]
  · refine get_unpM_emit_self _ _ ?_
    show renBlob (unproxy s1.g.cond) ⟨[], [plP (s1.g.re + 1) (s1.g.re + 3)],
      Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩ = _
    simp only [renBlob, renFin, renJmp, List.map, Option.map, c4,
      callOp_ren (hplP (s1.g.re + 1) (s1.g.re + 3)) _ c4 (fun x hx => by simp at hx; rw [hx]; exact c2)]

/-! ## 4. The law of the blocks of the call -/

/-- The requests of riders at a block honoured on a store do not depend on the block. -/
theorem fills_ridersS_at (o t : Nat) (rs : List Rider) (m : Regs) :
    fills m (ridersS o rs) = fills m (ridersS t rs) := by
  rw [← ridersS_atO o t rs, fills_atO]

set_option maxHeartbeats 6400000 in
/-- **(MONO), the blocks of a direct call at `mono` `&`** (SPEC-CASES section 5.9).  In the state after the
blocks (`monoMidG` from `s1`, the state after `+kerf`), the run from the block that `+mono-try-call` hands back,
with the noun `x` requested in `sub-pes` and the riders, when every rider's noun has its parts: if `x` has every
part of the callee's need, the block `opt` calls with them (the oracle answers `tonO`), and otherwise the block
`pes` calls with `x` whole (`tonP`).  On a product `v`, the run of `s1` from `out` with `v` in `pro`, the part of
the need that the blocks of `+mono-try-call` filled (`trim`), and the riders; otherwise the block or the crash
that the oracle answers. -/
theorem mono_block {s1 s3 : GenSf TM} (hok : StOK s1) (out pro : Nat)
    (hout : ∃ b, HoonMap.get (unpM s1.g) out = some b ∧ b.par = []) (hsout : HoonMap.get s1.soft out = none)
    (hpro : pro < s1.g.re) (hpc : HoonMap.get s1.g.cond pro = none)
    (bl : Bell) (plO : Nat → Pole) (plP : Nat → Nat → Pole) (subNed : Need) {mdO : Bool}
    (hplO : ∀ d, CallOp (plO d) bl (flattenNeed subNed) d mdO) (hplP : ∀ s d, CallOp (plP s d) bl [s] d true)
    (hnl : ordNoLax (needToOrd subNed) = true) (hnd : (flattenNeed subNed).Nodup)
    (hsr : ∀ r ∈ flattenNeed subNed, r < s1.g.re) (hsc : ∀ r ∈ flattenNeed subNed, HoonMap.get s1.g.cond r = none)
    {subPes o : Nat} (h : liftS (monoMidG plO plP subNed out pro) s1 = some ((subPes, o), s3))
    (w : World σ) (x : Noun) (fP : Form) (rs : List Rider)
    (hW : WOld w s1 (rs.map (·.1))) (hN : NeedsOK s1 (rs.map (·.1)))
    (hRA : RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, A 0, whole) ::
      (ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs))
    (hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true)
    (tonO tonP : Tone)
    (hO : fits subNed x = true → ∀ vals, split (needToOrd subNed) x = some vals →
      w.O.call w.st bl mdO vals w.trace (A 0) = some (tonO, w.st))
    (hP : fits subNed x = false → w.O.call w.st bl true [x] w.trace (A 0) = some (tonP, w.st)) :
    RunS w s3 (jmp0 o) (riders o ((ofSure (lazyReg subPes), x, fP) :: rs)) =
      match (if fits subNed x = true then tonO else tonP) with
      | Tone.zero v => RunS w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
          (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs))
      | Tone.one b => some (Tone.one b)
      | Tone.two tr => some (Tone.two tr) := by
  obtain ⟨bt, hbt, hpt⟩ := hout
  have hout : out < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨rfl, X2, hlt, hbM, hbO, hbP⟩ := monoMid_cases hok hout hpro hpc hplO hplP hsr hsc h
  have e2re : (monoS2 plO plP s1 out pro).g.re = s1.g.re + 4 := rfl
  have e2bo : (monoS2 plO plP s1 out pro).g.bo = s1.g.bo + 3 := rfl
  obtain ⟨XL, DL, PL⟩ := mono_loop (s1.g.bo + 2) subNed (s1.g.re + 1) (s1.g.bo + 1) _ s3 o hlt X2.ok
    (by rw [e2re]; omega) (fun k hk => by rw [e2re]; have := hsr k hk; omega)
    (by rw [monoS2_cond]; exact cond_none_of_ge hok (by omega))
    (fun k hk => by rw [monoS2_cond]; exact hsc k hk) (by rw [e2bo]; omega) (by rw [e2bo]; omega)
  have X3 : MonoExt s1 s3 := X2.trans XL
  have hok3 : StOK s3 := X3.ok
  have hso3 : ∀ y, s1.g.bo ≤ y → HoonMap.get s3.soft y = none := fun y hy => by
    rw [X3.soft]; exact hok.soft_none hy
  have hfr3 : ∀ y, y < s1.g.bo + 3 → HoonMap.get (unpM s3.g) y = HoonMap.get (unpM (monoS2 plO plP s1 out pro).g) y :=
    fun y hy => XL.frame y (by rw [e2bo]; exact hy)
  have hoge : s1.g.bo + 1 ≤ o := by
    rcases DL with ⟨e, _⟩ | ⟨h1, _, _⟩
    · omega
    · rw [e2bo] at h1; omega
  have hbo : ∃ b, HoonMap.get (unpM s3.g) o = some b ∧ b.par = [] := by
    rcases DL with ⟨e, _⟩ | ⟨_, _, hb⟩
    · rw [e, hfr3 _ (by omega), hbO]; exact ⟨_, rfl, rfl⟩
    · exact hb
  have hRA2 : RidersApart ((ofSure ⟨subNed, HoonSet.empty⟩, A 0, whole) :: rs) := (List.pairwise_cons.1 hRA).2
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA2).2
  have hEl : ∀ q ∈ ridersE rs, q.o < s1.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < s1.g.bo := fun q hq => (hW.frames q hq).1
  have hrl : ∀ r ∈ rs, ∀ y ∈ flattenNeed r.1.sure.ned, y < s1.g.re := hN.sure_lt
  -- the requests at the block of `+mono-try-call`: `sub-pes`, then the sure parts of the riders
  let S : List Req := ⟨0, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩ :: ridersS 0 rs
  let E : List Req := ridersE rs
  have eS : S.map (atO o) = ⟨o, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩ :: ridersS o rs := by
    show (_ :: ridersS 0 rs).map (atO o) = _
    rw [List.map_cons, ridersS_atO]; rfl
  have n1 : HoonMap.get s3.sofp o = none := by rw [X3.sofp]; exact hok.sofp_none (by omega)
  have stepA : RunS w s3 (jmp0 o) (riders o ((ofSure (lazyReg (s1.g.re + 1)), x, fP) :: rs)) =
      RunS w s3 ⟨[], o⟩ (S.map (atO o) ++ E) := by
    rw [eS]
    refine RunS_reqEq w _ (L := [⟨o, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩] ++ riders o rs)
      (L' := [⟨o, ⟨Need.this (s1.g.re + 1), HoonSet.empty⟩, x, fP⟩] ++ (ridersS o rs ++ ridersE rs))
      ((ReqEq.refl _).append (riders_split _ rs hRA')) ?_
    show labs s3 ([_] ++ riders o rs) = labs s3 ([_] ++ (ridersS o rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  rw [show (lazyReg (s1.g.re + 1) : Sure LS) = lazyReg (s1.g.re + 1) from rfl, stepA, RunS_eq]
  let RQ : List Req := (S.map (atO o) ++ E) ++ w.frames
  have hfo : RQ.filter (·.o == o) = S.map (atO o) := by
    show ((S.map (atO o) ++ E) ++ w.frames).filter (·.o == o) = _
    rw [List.filter_append, List.filter_append, filter_atO_self,
      filter_o_nil (fun q hq => by have := hEl q hq; omega), filter_o_nil (fun q hq => by have := hFl q hq; omega),
      List.append_nil, List.append_nil]
  have hfy : ∀ y, s1.g.bo ≤ y → y ≠ o → RQ.filter (·.o == y) = [] := by
    intro y hy hyo
    show ((S.map (atO o) ++ E) ++ w.frames).filter (·.o == y) = _
    rw [List.filter_append, List.filter_append, filter_atO_ne (Ne.symm hyo),
      filter_o_nil (fun q hq => by have := hEl q hq; omega), filter_o_nil (fun q hq => by have := hFl q hq; omega)]
    rfl
  -- the store after the requests at the block of `+mono-try-call`
  have hsome := fills_ridersS_isSome 0 rs (HoonMap.put w.store (s1.g.re + 1) (some x)) hH
  cases hm1 : fills (HoonMap.put w.store (s1.g.re + 1) (some x)) (ridersS 0 rs) with
  | none => rw [hm1] at hsome; cases hsome
  | some m1 =>
  have hS1 : fills w.store (S.map (atO o)) = some m1 := by
    rw [fills_atO]
    show fills w.store (_ :: ridersS 0 rs) = _
    rw [fills_cons, fillReq_this, Option.bind_some]
    exact hm1
  have noR : ∀ q ∈ ridersS 0 rs, ∀ y, s1.g.re ≤ y → y ∉ flattenNeed q.sur.ned := by
    intro q hq y hy hin
    simp only [ridersS, List.mem_map] at hq
    obtain ⟨rd, hrd, rfl⟩ := hq
    have := hrl rd hrd y hin
    omega
  have hrx : read (s1.g.re + 1) m1 = some x := by
    rw [read_congr (fills_get _ _ _ hm1 (s1.g.re + 1) (fun q hq => noR q hq _ (by omega)))]
    exact read_put _ _ _
  -- `+mono-try-call`: to `opt` or `pes`, with the need filled as far as the blocks went
  obtain ⟨m0', m', mF, J1, hf0, hmF, AF⟩ : ∃ m0' m' mF,
      runSoft w.O (unpM s3.g) (softX w.O (A 0) s3 RQ) RQ (A 0) w.st w.store w.trace ⟨[], o⟩ =
        runSoft w.O (unpM s3.g) (softX w.O (A 0) s3 RQ) RQ (A 0) w.st m0' w.trace
          ⟨[], if fits subNed x = true then s1.g.bo + 1 else s1.g.bo + 2⟩ ∧
      fills m0' (RQ.filter (·.o == if fits subNed x = true then s1.g.bo + 1 else s1.g.bo + 2)) = some m' ∧
      fillNeed whole (trim subNed x) x m1 = some mF ∧ Agree (s1.g.re + 4) mF m' := by
    rcases DL with ⟨e, hn⟩ | ⟨h1, h2, _⟩
    · subst hn
      refine ⟨w.store, m1, m1, ?_, ?_, by simp [trim, fillNeed], Agree.refl _ _⟩
      · simp only [fits, if_true]; rw [e]
      · simp only [fits, if_true]; rw [← e, hfo]; exact hS1
    · rw [e2bo] at h1
      obtain ⟨m', mF, J, hmF, AF⟩ := PL w.O (A 0) (unpM s3.g) (softX w.O (A 0) s3 RQ) RQ
        (fun y hy1 hy2 => ⟨rfl, softX_inert (hso3 y (by rw [e2bo] at hy1; omega)),
          fun hyo => hfy y (by rw [e2bo] at hy1; omega) hyo⟩)
        w.st w.store m1 w.trace x (fun e => by omega) (fun _ => by rw [hfo]; exact hS1) hrx
      refine ⟨m', m', mF, J, ?_, hmF, AF⟩
      rw [hfy _ (by split <;> omega) (by split <;> omega)]
      rfl
  rw [J1]
  -- the store that the goal side asks for at `out`: the riders, the part of the need, the product
  have hsome2 := fills_ridersS_isSome out rs w.store hH
  cases hmR : fills w.store (ridersS out rs) with
  | none => rw [hmR] at hsome2; cases hsome2
  | some mR =>
  have AR : Agree s1.g.re mR m1 := by
    have := fills_agree (N := s1.g.re) (ridersS 0 rs) w.store (HoonMap.put w.store (s1.g.re + 1) (some x))
      (Agree.put_right (Agree.refl _ _) _ _ (by omega))
    rw [fills_ridersS_at 0 out rs w.store, hmR, hm1] at this
    exact this
  have hmT := fillNeed_agree (N := s1.g.re) whole (trim subNed x) x mR m1 AR
  rw [hmF] at hmT
  cases hmT' : fillNeed whole (trim subNed x) x mR with
  | none => rw [hmT'] at hmT; exact hmT.elim
  | some mT =>
  rw [hmT'] at hmT
  have AT : Agree s1.g.re mT m' := hmT.trans (AF.le (by omega))
  have hrq : ∀ e ∈ ridersE rs ++ w.frames, ∀ y ∈ flattenNeed e.sur.ned, y < s1.g.re := by
    intro e he y hy
    rcases List.mem_append.1 he with he | he
    · obtain ⟨rd, hrd, hall⟩ := ridersE_regs he
      exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 y (hall y hy)
    · exact ((hW.frames e he).2 y hy).1
  have hpa := (List.pairwise_cons.1 hRA).1
  have hsa := (List.pairwise_cons.1 hRA2).1
  have hRAR : ∀ v0 : Noun, RidersApart ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v0, whole) ::
      (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs) := by
    intro v0
    refine List.pairwise_cons.2 ⟨fun y hy z hz hz' => ?_, List.pairwise_cons.2 ⟨fun y hy z hz hz' => ?_, hRA'⟩⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · have hz2 : z ∈ lazyRegs (ofSure (⟨trim subNed x, HoonSet.empty⟩ : Sure LS)) := hz'
        rw [lazyRegs_ofSure] at hz2
        exact hpa _ List.mem_cons_self z hz (by rw [lazyRegs_ofSure]; exact trim_regs _ _ z hz2)
      · exact hpa y (List.mem_cons_of_mem _ hy) z hz hz'
    · have hz2 : z ∈ lazyRegs (ofSure (⟨trim subNed x, HoonSet.empty⟩ : Sure LS)) := hz
      rw [lazyRegs_ofSure] at hz2
      exact hsa y hy z (by rw [lazyRegs_ofSure]; exact trim_regs _ _ z hz2) hz'
  -- the run from a block of the call: its step, the hop to `merge`, the hop to `out`
  have core : ∀ (T pr : Nat) (pl : Pole) (md : Bool) (vs : List Noun) (ton : Tone),
      HoonMap.get (unpM s3.g) T = some ⟨[], [pl], Termin.hop ⟨[some pr], s1.g.bo⟩⟩ →
      s1.g.bo + 1 ≤ T → s1.g.re + 2 ≤ pr → pr < s1.g.re + 4 →
      (∃ v, CallOp pl bl v pr md ∧ v.mapM (fun r => read r m') = some vs) →
      w.O.call w.st bl md vs w.trace (A 0) = some (ton, w.st) →
      fills m0' (RQ.filter (·.o == T)) = some m' →
      (runSoft w.O (unpM s3.g) (softX w.O (A 0) s3 RQ) RQ (A 0) w.st m0' w.trace ⟨[], T⟩).map (·.1) =
        match ton with
        | Tone.zero v => RunS w s1 (jmp0 out) (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, whole) ::
            (ofSure ⟨trim subNed x, HoonSet.empty⟩, x, whole) :: rs))
        | Tone.one b => some (Tone.one b)
        | Tone.two tr => some (Tone.two tr) := by
    intro T pr pl md vs ton hbT hT1 hpr1 hpr2 ⟨v0, hpl, hv⟩ hcall hfT
    rw [runSoft_stepI hbT (softX_inert (hso3 T (by omega))), blockStep_fills _ _ _ rfl _ _ _ _ _ _ hfT,
      blockStep_callArg w.O (A 0) pl bl v0 pr T s1.g.bo [] w.st w.st m' m' w.trace vs ton hpl rfl hv hcall]
    cases ton with
    | one b => rfl
    | two tr => rfl
    | zero v =>
    simp only [Option.bind_some, runCont]
    have hbM3 : HoonMap.get (unpM s3.g) s1.g.bo =
        some ⟨[s1.g.re], [Pole.mov s1.g.re pro], Termin.hop ⟨[], out⟩⟩ := by
      rw [hfr3 _ (by omega)]; exact hbM
    have hrd : read pr (store pr v m') = some v := read_put _ _ _
    rw [runSoft_stepI (j := ⟨[some pr], s1.g.bo⟩) hbM3 (softX_inert (hso3 _ (Nat.le_refl _))),
      hfy s1.g.bo (Nat.le_refl _) (by omega),
      blockStep_merge w.O (A 0) s1.g.re pro pr out s1.g.bo w.st (store pr v m') w.trace v hrd (by omega)]
    simp only [Option.bind_some, runCont]
    -- the store at `out`
    let mo : Regs := HoonMap.put (HoonMap.put (store pr v m') s1.g.re (some v)) pro (some v)
    have J3 : (runSoft w.O (unpM s3.g) (softX w.O (A 0) s3 RQ) RQ (A 0) w.st mo w.trace ⟨[], out⟩).map (·.1) =
        RunS { w with store := mo } s1 ⟨[], out⟩ (([] : List Req).map (atO out) ++ E) :=
      RunS_enter_at (s' := s3) hok X3.frame X3.soft X3.sofp X3.cond o (by omega) out bt hbt hpt
        { w with store := mo } S [] E hEl hFl mo rfl
    refine J3.trans ?_
    let Q : List Req := ridersS out rs ++
      [⟨out, ⟨trim subNed x, HoonSet.empty⟩, x, whole⟩, ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩]
    have hQ : fills w.store Q = some (HoonMap.put mT pro (some v)) := by
      show fills w.store (ridersS out rs ++ _) = _
      rw [fills_append, hmR, Option.bind_some, fills_cons, fillReq_nolook, hmT', Option.bind_some, fills_cons,
        fillReq_this]
      rfl
    have J4 := RunS_agreeW hok out ⟨bt, hbt, hpt⟩ hsout w mo Q [] E
      (fun q hq => by
        rcases List.mem_append.1 hq with hq | hq
        · simp only [ridersS, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; rfl
        · simp at hq; rcases hq with rfl | rfl <;> rfl)
      (fun q hq => by cases hq) (by
        rw [hQ]
        show Agree s1.g.re (HoonMap.put mT pro (some v)) mo
        exact (((AT.put_right pr _ (by omega)).put_right s1.g.re _ (Nat.le_refl _)).put pro (some v))) hrq
    refine J4.trans ?_
    have n2 : HoonMap.get s1.sofp out = none := hok.not_label (by rw [hbt]; rfl)
    refine RunS_reqEq w _ ?_ ?_
    · have hap1 : Apart (ridersS out rs) [⟨out, ⟨trim subNed x, HoonSet.empty⟩, x, whole⟩,
          ⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩] := by
        intro q hq e he z hz hz'
        simp only [ridersS, List.mem_map] at hq
        obtain ⟨rd, hrd, rfl⟩ := hq
        simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl
        · exact (List.pairwise_cons.1 (List.pairwise_cons.1 (hRAR v)).2).1 rd hrd z (by rw [lazyRegs_ofSure]; exact hz')
            (mem_lazyRegs.2 (Or.inl hz))
        · exact (List.pairwise_cons.1 (hRAR v)).1 rd (List.mem_cons_of_mem _ hrd) z (by rw [lazyRegs_ofSure]; exact hz')
            (mem_lazyRegs.2 (Or.inl hz))
      have hap2 : Apart [(⟨out, ⟨trim subNed x, HoonSet.empty⟩, x, whole⟩ : Req)]
          [⟨out, ⟨Need.this pro, HoonSet.empty⟩, v, whole⟩] := by
        intro q hq e he z hz hz'
        rw [List.mem_singleton.1 hq] at hz
        rw [List.mem_singleton.1 he] at hz'
        exact (List.pairwise_cons.1 (hRAR v)).1 _ List.mem_cons_self z (by rw [lazyRegs_ofSure]; exact hz')
          (by rw [lazyRegs_ofSure]; exact hz)
      refine (((ReqEq.swap hap1).trans ((ReqEq.swap hap2).append (ReqEq.refl _))).append (ReqEq.refl E)).trans ?_
      refine ReqEq.trans ?_ (riders_split out _ (hRAR v)).symm
      show ReqEq _ (_ :: _ :: ridersS out rs ++ (entries v (ofSure _) whole ++ (entries x (ofSure _) whole ++ E)))
      rw [entries_ofSure, entries_ofSure]
      exact ReqEq.refl _
    · rw [labs_riders n2, labs_append, labs_nil_of (fun q hq => ?_), List.nil_append]
      · rfl
      · rcases List.mem_append.1 hq with hq | hq
        · simp only [ridersS, List.mem_map] at hq; obtain ⟨_, _, rfl⟩ := hq; exact n2
        · simp at hq; rcases hq with rfl | rfl <;> exact n2
  have hbO3 : HoonMap.get (unpM s3.g) (s1.g.bo + 1) =
      some ⟨[], [plO (s1.g.re + 2)], Termin.hop ⟨[some (s1.g.re + 2)], s1.g.bo⟩⟩ := by
    rw [hfr3 _ (by omega)]; exact hbO
  have hbP3 : HoonMap.get (unpM s3.g) (s1.g.bo + 2) =
      some ⟨[], [plP (s1.g.re + 1) (s1.g.re + 3)], Termin.hop ⟨[some (s1.g.re + 3)], s1.g.bo⟩⟩ := by
    rw [hfr3 _ (by omega)]; exact hbP
  cases hfx : fits subNed x with
  | true =>
    rw [hfx] at hf0
    simp only [↓reduceIte] at hf0 ⊢
    rw [trim_fits subNed x hfx] at hmF
    obtain ⟨vals, hsp, hrv⟩ := fill_split whole subNed x m1 mF hnl hnd hmF
    have hrv' : (flattenNeed subNed).mapM (fun r => read r m') = some vals := by
      rw [mapM_read_agree AF (flattenNeed subNed) (fun y hy => by have := hsr y hy; omega)]; exact hrv
    exact core (s1.g.bo + 1) (s1.g.re + 2) (plO (s1.g.re + 2)) mdO vals tonO hbO3 (Nat.le_refl _)
      (Nat.le_refl _) (by omega) ⟨_, hplO _, hrv'⟩ (hO hfx vals hsp) hf0
  | false =>
    rw [hfx] at hf0
    simp only [Bool.false_eq_true, ↓reduceIte] at hf0 ⊢
    have hrx' : read (s1.g.re + 1) m' = some x := by
      rw [read_agree AF (by omega), read_congr (fillNeed_get whole _ _ _ _ hmF (s1.g.re + 1)
        (fun hk => by have := hsr _ (trim_regs _ _ _ hk); omega))]
      exact hrx
    exact core (s1.g.bo + 2) (s1.g.re + 3) (plP (s1.g.re + 1) (s1.g.re + 3)) true [x] tonP hbP3 (by omega)
      (by omega) (by omega) ⟨_, hplP _ _, by simp [List.mapM_cons, hrx']⟩ (hP hfx) hf0

end Formalization.SkaModel.RunSpec
