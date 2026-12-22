import lemmas.RunS.RunPairB

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (RUN) at `[%12 p q]` (Hoon lines 4345 to 4357), in the world of (RUN): no scry gate

Track RN1, 2026-12-17 (Fable), SPEC-CASES section 8 (8.4, finding F-J; 8.5 item 1).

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

(RUN) compares `RunS` with `nommF libT (A 0)`: the scry gate of both sides is the constant 0, and `libT` slams
nothing.  With the gate 0 the op `%spy` crashes with the trace of the entry (`localPole`), and so does `+mink` on
`[%12 p q]` after `p` and `q` (`nommStep`).  So the law of the case says: the code runs `p`, then `q`, with the
crashes, blocks and traces of `+mink`, and then crashes with the trace of the entry.  It says NOTHING of a scry
that is answered: no theorem of the track can state that (SPEC-CASES 8.4).

The composition is that of the indirect call (`RunTwo.lean`): `+simple-next` (`flat_of_simple`), `+kerf`
(`kerf_lawS`, `kerf_mid`, `kerf_thenS`), the block, and `pairB_core` of `RunPairB.lean`.

Contents: `blockStep_spy`, `spy_run`, `annot_twelve`, `Fits.twelve`, `FitsS.twelve`, `hasParts_twelve`,
`twelve_core`, `twelve_after_kerf`, `twelve_nextS`, `twelve_nextH`, `law_twelve`, `law_twelve_H`.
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

/-! ## 1. The block of the scry, with no scry gate -/

/-- The step of the block `[~ [%spy e p d]~ %hop t]` with the scry gate 0: a crash with the trace of the entry,
whatever the requests at the block are. -/
theorem blockStep_spy (O : Oracle σ) (e p d o t : Nat) (rqs : List Req) (st : σ) (regs : Regs) (trace : Trace) :
    blockStep O (A 0) ⟨[], [Pole.spy e p d], Termin.hop ⟨[], t⟩⟩ rqs st regs trace ⟨[], o⟩ =
      some (.inl (Tone.two trace, st)) := by
  simp only [blockStep, evalPass, evalPassLoop]
  cases hf : rqs.foldlM fillReq regs <;> simp [hf, runOps, execPole, localPole]

/-- **The block of `[%12 p q]` in the world of (RUN)**: the run from it crashes with the trace of the entry. -/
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

/-! ## 2. The annotation, and the riders -/

theorem annot_twelve {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n12 p q →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) := by
  induction h with
  | n12 hb hc => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩⟩
  | memo _ _ ih => exact ih
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | _ => intro e; cases e

theorem Fits.twelve {code : Bell → Option Nomm} {p q : Nomm} {subj : Noun}
    (h : Fits code (Nomm.n12 p q) subj) : Fits code p subj ∧ Fits code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAp⟩, _, hAq⟩ := annot_twelve hA rfl
  have hF' : FolAt code p subj ∧ FolAt code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

theorem FitsS.twelve {code : Bell → Option Nomm} {sup : Option Nomm} {p q : Nomm} {subj : Noun}
    (h : FitsS code sup (Nomm.n12 p q) subj) : FitsS code sup p subj ∧ FitsS code sup q subj :=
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
    (hp : RunLawNGA ans (A 0) (Ents E) pre rp env code sup p) (hq : RunLawNGA ans (A 0) (Ents E) pre rq env code sup q)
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
      RunEqNA ans (A 0) env code sup (Nomm.n12 p q) (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) s1 sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s1.g) out = some bt := hbt
  have hout : out < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hpro : pro < s1.g.re := hG.regs pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit _ ?_ ?_ ?_ ?_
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
      fun r hr => ?_, fun r hr => ?_, OwnG.ofSure _ ((Own.of_ge hok (Nat.le_refl _)).same hso3)⟩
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
  obtain ⟨hpb, PP, gb, RUN, PN0, JT⟩ := pairB_core (gul := A 0) env code hpre hE rp rq p q hp hq region (fun o h => unpM_lt hok h) X0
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
                by simp [flattenNeed, ofSure]⟩)), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.twelve
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT (A 0) ans (n + 1) w.trace subj (Nomm.n12 p q) =
      tbind (nommA libT (A 0) ans n w.trace subj p) fun _ =>
        tbind (nommA libT (A 0) ans n w.trace subj q) fun _ => some (Tone.two w.trace) := rfl
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr =>
    hasParts_twelve env.cod p q r.1 r.2.1 (hR r hr)
  have hW1 : WOld w s1 (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩⟩
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fq, fP, hE1⟩ := RUN w subj rs n f hW1 hN hRA' hO.pred hFp hFq
    (fun r hr => ridesOn_parts env.cod p r.1 r.2.1 (hH r hr))
    (fun r hr => ridesOn_parts env.cod q r.1 r.2.1 (hH r hr)) hSp
    (fun vp hvp => by rw [hvp] at hS; exact tbind_isSome _ _ hS)
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT (A 0) ans (n + 1) w.trace subj (Nomm.n12 p q) with
      | some (Tone.zero u) => KS w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT (A 0) ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT (A 0) ans n w.trace subj q).isSome = true := tbind_isSome _ _ hS
      cases hqv : nommA libT (A 0) ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE1
        cases tq with
        | one x => exact hE1
        | two x => exact hE1
        | zero vq =>
          -- no scry gate: the block of the scry crashes, as `+mink` does
          have hbm : RunS w s3 (jmp0 s1.g.bo) (riders s1.g.bo
              ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs)) =
              some (Tone.two w.trace) := by
            rw [hs3]; exact spy_run hok out pro w _
          refine hE1.trans ?_
          show RunSpec.blur (RunS w s3 (jmp0 s1.g.bo) (riders s1.g.bo
              ((ofSure (lazyReg s1.g.re), vq, fq) :: (ofSure (lazyReg (s1.g.re + 1)), vp, fP) :: rs))) = _
          rw [hbm]
          rfl

/-- **`+kerf`, then `[%12 p q]` toward the one register.** -/
theorem twelve_after_kerf (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans (A 0) (Ents E) pre rp env code sup p) (hq : RunLawNGA ans (A 0) (Ents E) pre rq env code sup q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {s0 s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s0) (hp0 : pre s0)
    {out pro : Nat} (KF : KerfPostS s0 s1 laz th out pro)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.spy (s1.g.re + 1) s1.g.re pro], Termin.hop (jmp0 out)⟩) =
        some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN s0 sb laz th region nex ∧ RunEqNA ans (A 0) env code sup (Nomm.n12 p q) laz th s0 sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨hG1, _⟩ := kerf_mid (gul := A 0) (region := region) hok KF
  obtain ⟨hpb, P, R, g⟩ := twelve_core env code hpre hE rp rq p q hp hq region KF.ok
    (hpre s0 s1 (RecK.of_reqOld hok.softTop KF.soft_keys KF.req_old) hp0) out pro hG1 h4 h5 h6 h7
  obtain ⟨P', R'⟩ := kerf_thenS (gul := A 0) KF P R
  exact ⟨hpb, P', R', g⟩

/-! ## 4. The two models, and the law -/

/-- **(RUN) at `[%12 p q]` toward a goal with a need, `mono` `|`** (`runLCS2`), whatever soft calls are open. -/
theorem twelve_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans (A 0) (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans (A 0) (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    RunLawNGA ans (A 0) (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  rw [runLCS2] at h
  obtain ⟨nx, s0, hsn, h⟩ := bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := bind_some h
  have KF := kerf_lawS (gul := A 0) hk hok hG (hst.keys laz (List.mem_singleton.2 rfl)) (fun q hq => hE.sh _ _ (hg q hq))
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
    (hp : RunLawNGA ans (A 0) (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans (A 0) (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    RunLawNGA ans (A 0) (Ents E) SoftNone (runH env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  have h : liftS (runLCHR env snd true sup (Nomm.n12 p q) (CGoalL.next laz th) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨nx, s0, hsn, h⟩ := liftS_bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := liftS_bind_some h
  have hns : NoSoftEnt sa laz := NoSoftEnt.of_none hok hps laz
  have KF := (kerf_law (gul := A 0) hk hok hG hns).toS hns hok hG hps (kerf_names hk hok hG hns)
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
by entry: from the laws of `p` and `q`.  In the world of (RUN), which has no scry gate. -/
theorem law_twelve (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans (A 0) (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans (A 0) (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans (A 0) (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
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
    (hp : LawA ans (A 0) (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans (A 0) (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans (A 0) (Ents E) SoftNone (runH env snd sup (Nomm.n12 p q)) env code sup (Nomm.n12 p q) := by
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

end Formalization.SkaModel.RunSpec
