import lemmas.RunS.RunHintCore

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at a static hint with an effect, `[%11 tag q]` with `tag` in `$hint-static` (Hoon lines 4275 to 4281)

Track RN1, round of 2026-12-16 (Fable), SPEC-CASES sections 6.4 to 6.7.

`pastIf_step` is (PAST-IF) as a step from the goal.  `bracket_core` is the law of the run that the forms of
`[%11 p q]` with ops share (`+past-if`, the block `epil`, the hinted formula, `+lazy-bound`, the block `prol`),
for any two ops that define no register, in a world where the op of `prol` turns the trace `t` into `T t` and
the op of `epil` turns `T t` back into `t`.  `stat_core` is the case of the static hint: `%hsp` and `%hse`
change nothing that (RUN) sees, and `+hinted` is true of the hint, so every rider has its parts.

Contents: `pastIf_step`, `bracket_core`, `hasParts_hinted`, `hintStatS`, `hintStatR`, `stat_core`, `stat_nextS`,
`stat_nextH`, `runLCS2_hintStat`, `runH_hintStat`, `law_hintStat`, `law_hintStat_H`.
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

/-! ## 1. (PAST-IF) -/

/-- **(PAST-IF)** (SPEC-CASES 6.4; `+past-if`, Hoon line 5197) **as a step from the goal.**  What it hands
back is what a call hands back; every product of `q` has the parts of its sure part (the sure part is sound for
`q`, by (SOUND) of `EnvOK`, or it is empty); and the run from it is the run from the goal. -/
theorem pastIf_step (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    {s s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {n1 : NextL LS} (q : Nomm) (region : List Nat) (hok : StOK s)
    (hG : GoalN s laz th) (hst : StatPre s (CGoalL.next laz th) region) (g : Ents E s laz)
    (h : liftS (pastIfL snd ⟨laz, th⟩ q region) s = some (n1, s1)) :
    PostN s s1 laz th region n1 ∧ Ents E s1 n1.laz ∧ s1.soft = s.soft ∧ s1.g.re = s.g.re ∧
    s1.g.cond = s.g.cond ∧
    (∀ x m t v, Fits (gul := gul) code q x → nommF libT gul code m t x q = some (Tone.zero v) →
      hasParts n1.laz.sure v = true) ∧
    (∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider),
      WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      RunNexS (gul := gul) w s1 n1 v f (riders n1.th.there rs) = RunNexS (gul := gul) w s ⟨laz, th⟩ v f (riders th.there rs)) := by
  rcases pastIfL_cases snd ⟨laz, th⟩ q region s s1 n1 hok.nodrop h with ⟨rfl, rfl, hsm, hsnd⟩ | ⟨he, rfl, rfl⟩
  · refine ⟨PostN.same region hok hG hst rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl, g, rfl, rfl, rfl,
      ?_, fun _ _ _ _ _ _ _ => rfl⟩
    intro x m t v hx hv
    have hs := hen.sound q _ hsnd x m t v hx hv
    unfold hasParts
    show (if (HoonSet.toList laz.sure.lok).all (fun a => (slot? a v).isSome) then
      fillNeed whole laz.sure.ned v HoonMap.empty else none).isSome = true
    rw [if_pos (by
      rw [List.all_eq_true]; intro a ha
      rw [(HoonSet.small_iff _).1 hsm a ha, slot?_one]; rfl)]
    rw [fillNeed_isSome, fits_ord]; exact hs
  · obtain ⟨P, g'⟩ := past_step env code hE region hok hG hst g he
    obtain ⟨bk, hbk, hpar⟩ := hG.th_blk
    refine ⟨P, g', rfl, rfl, rfl, fun _ _ _ v _ _ => hasParts_bunt v, fun w v f rs hW hN hRA => ?_⟩
    exact RunNexS_past (gul := gul) hok ⟨laz, th⟩ region hG.th_args hbk hpar w v f rs (fun q hq => (hG.ent q hq).lt hok)
      (hN.ridersE_lt hok) (fun q hq => (hW.frames q hq).1) (List.pairwise_cons.1 hRA).2
      (fun r hr x hx hx' => (List.pairwise_cons.1 hRA).1 r hr x hx' (mem_lazyRegs.2 (Or.inl hx)))

/-! ## 2. The bracket -/

set_option maxHeartbeats 3200000 in
/-- **The bracket of a hint** (Hoon lines 4276 to 4281, 4291 to 4297, 4323 to 4328): `+past-if`, the block
`epil` of the op `opE`, the hinted formula `q` toward the need of the goal and `epil`, `+lazy-bound`, the block
`prol` of the op `opP`.  From the law of `q`, for ops that define no register and read only registers of the
state before that are no proxies:

* what the run hands back is what a call toward the goal hands back, as a HALF (the flag `False`: the ops may
  read registers of no need, which are live at their blocks), its sure part is empty, and it is in the class of
  needs of the goal; the view clauses are the third conjunct, in the rider form, the registers `X` of the two
  ops riding;
* in a world where `opP` turns the trace `t` into `T t` (on a store that `RD` holds of) and `opE` turns `T t`
  into `t`, the code from `prol` with riders that have all their parts does what the plain interpreter does
  with `q` in the trace `T t`, and with a product, what the goal does in the trace `t`. -/
theorem bracket_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code) {sup : Option Nomm}
    (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (q : Nomm)
    (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q) (opE opP : Pole)
    (hdE : Opt.aliasDst opE = none) (hdP : Opt.aliasDst opP = none)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s2 s3 s4 sb : GenSf TM} {n1 nf nb : NextL LS}
    {epil prol : Nat}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (huE : ∀ x ∈ Opt.poleRegs opE, x < sa.g.re ∧ HoonMap.get sa.g.cond x = none)
    (huP : ∀ x ∈ Opt.poleRegs opP, x < sa.g.re ∧ HoonMap.get sa.g.cond x = none)
    (hrE : ∀ c : TM (Nat × List Nat), (∀ x ∈ Opt.poleRegs opE, HoonMap.get c x = none) →
      renPole (unproxy c) opE = opE)
    (hrP : ∀ c : TM (Nat × List Nat), (∀ x ∈ Opt.poleRegs opP, HoonMap.get c x = none) →
      renPole (unproxy c) opP = opP)
    (h1 : liftS (pastIfL snd ⟨laz, th⟩ q region) sa = some (n1, s1))
    (h2 : liftS (emit ⟨[], [opE], Termin.hop n1.th⟩) s1 = some (epil, s2))
    (h2q : rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3))
    (h3 : liftS (lazyBound nf region) s3 = some (nb, s4))
    (h5 : liftS (emit ⟨[], [opP], Termin.hop nb.th⟩) s4 = some (prol, sb))
    (hnE : FamG sa laz → ∀ x ∈ Opt.poleRegs opE, NoFam sa x)
    (hnP : FamG sa laz → ∀ x ∈ Opt.poleRegs opP, NoFam sa x) :
    pre sb ∧
    PostNX (fun x => x ∈ Opt.poleRegs opE ∨ x ∈ Opt.poleRegs opP) sa sb laz th region ⟨nb.laz, jmp0 prol⟩
      False ∧
    (Total.VwTodo → ∀ X : List Nat, (∀ x ∈ Opt.poleRegs opE, x ∈ X) → (∀ x ∈ Opt.poleRegs opP, x ∈ X) →
      (∀ x ∈ X, x < sa.g.re ∧ x ∉ lazyRegs laz) →
      Total.VwG sa sb laz.ents th.there (flattenNeed laz.sure.ned ++ X) nb.laz.ents prol
        (flattenNeed nb.laz.sure.ned ++ X)) ∧
    Ents E sb nb.laz ∧ nb.laz.sure = Sure.bunt ∧
    (∀ {σ : Type} (w : World σ) (T : Trace → Trace) (RD : Regs → Prop) (subj : Noun) (rs : List Rider) (n : Nat)
        (f : Form),
      (∀ m : Regs, execPole libT w.O gul w.st opE m (T w.trace) = some (Tone.zero (A 0), m, w.trace, w.st)) →
      (∀ m : Regs, RD m →
        execPole libT w.O gul w.st opP m w.trace = some (Tone.zero (A 0), m, T w.trace, w.st)) →
      WOld w sa (laz :: rs.map (·.1)) → traceG (T w.trace) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) → OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup q subj →
      (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
      (∀ m1 o, fills w.store (ridersS o rs) = some m1 → RD m1) →
      (nommA libT gul ans n (T w.trace) subj q).isSome = true →
      ∃ f', RunSpec.blur (RunS (gul := gul) w sb (jmp0 prol) (riders prol ((nb.laz, subj, f) :: rs))) =
        RunSpec.blur (match nommA libT gul ans n (T w.trace) subj q with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
          | r => r)) := by
  obtain ⟨F1, F2, F3s, F3r, F3c, F4, F5⟩ := pastIf_step (gul := gul) env snd code hE hen q region hok hG hS hg h1
  have G1 := F1.goalN
  have St1 : StatPre s1 (CGoalL.next n1.laz n1.th) region := StatPre.of_next F1.norm F1.keys F1.lax F1.normB
  obtain ⟨bk1, hbk1, hpar1⟩ := G1.th_blk
  have ht1 : n1.th.there < s1.g.bo := unpM_lt F1.ok (by rw [hbk1]; rfl)
  have hta1 : n1.th = jmp0 n1.th.there := by
    have ha := G1.th_args
    cases hn : n1.th with
    | mk ta tt =>
      rw [hn] at ha
      have : ta = [] := ha
      subst this; rfl
  cases (emit_eq s1 _ F1.ok.nodrop).symm.trans h2
  have ok2 : StOK (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) :=
    StOK_emitOp F1.ok G1.th_args ht1 G1.th_soft opE hdE (fun x hx => by rw [F3r]; exact (huE x hx).1)
  have P12 := emit_post region opE F1.ok G1 St1 ok2 hdE
  have PA2 := F1.toPostN1.then P12 False (fun h => h.elim)
  have FA2 : FamP sa (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) laz n1.laz := fun hF => by
    obtain ⟨g1, f1⟩ := F1.fam hF
    obtain ⟨g2, f2⟩ := emit_fam opE F1.ok G1 (fun x hx => by
      rw [unproxy_noProxy (by rw [F3c]; exact (huE x hx).2)]
      exact f1.noFam (hnE hF x hx) (huE x hx).1) g1
    exact ⟨g2, f1.trans f2 F1.re_le⟩
  -- (NAMES): the block of `opE` names the registers of `opE`, which are excused
  have NA2 : Names sa (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
      (fun x => x ∈ lazyRegs laz ∨ (x ∈ Opt.poleRegs opE ∨ x ∈ Opt.poleRegs opP))
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
    Names.emitAfter ((F1.names).wide (fun _ _ h => Or.inl h) (fun _ _ h => h)) F1.ok F1.bo_le _ (fun x hx => by
      have hx' : x ∈ Opt.poleRegs opE := by
        simp [Opt.finRegs, Opt.jmpRegs, G1.th_args] at hx; exact hx
      rw [unproxy_noProxy (by rw [F3c]; exact (huE x hx').2)]
      exact Or.inr (Or.inr (Or.inl hx')))
  have G2 := P12.goalN
  have St2 : StatPre (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) (CGoalL.next n1.laz (jmp0 s1.g.bo)) region :=
    StatPre.of_next P12.norm P12.keys P12.lax P12.normB
  have pre2 : pre (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) := hpre.same (s := s1) rfl (hpre.same F3s hpa)
  have g2 : Ents E (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) n1.laz :=
    fun x hx => hE.mono s1 _ x (F2 x hx) rfl (fun _ _ => rfl)
  obtain ⟨hp3, P23, R23, g3⟩ := hq n1.laz (jmp0 s1.g.bo) region _ s3 nf h2q pre2 ok2 G2 g2 St2
  have PA3 := PA2.then P23.toPostN1 False (fun h => h.elim)
  have FA3 : FamP sa s3 laz nf.laz := (FA2).then (P23.fam) PA2.re_le
  have NA3 : Names sa s3
      (fun x => x ∈ lazyRegs laz ∨ (x ∈ Opt.poleRegs opE ∨ x ∈ Opt.poleRegs opP))
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
    Names.thenP (NA2) PA2.toPostN0 (P23.names)
  have G3 := P23.goalN
  have St3 : StatPre s3 (CGoalL.next nf.laz nf.th) region := StatPre.of_next P23.norm P23.keys P23.lax P23.normB
  obtain ⟨P34, g4, hbunt, hnb, hs43, F6⟩ := lazyBound_step (gul := gul) env code hE region P23.ok G3 St3 g3 h3
  have PA4 := PA3.then P34.toPostN1 False (fun h => h.elim)
  have FA4 : FamP sa s4 laz nb.laz := (FA3).then (P34.fam) PA3.re_le
  have NA4 : Names sa s4
      (fun x => x ∈ lazyRegs laz ∨ (x ∈ Opt.poleRegs opE ∨ x ∈ Opt.poleRegs opP))
      (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
    Names.thenP (NA3) PA3.toPostN0 (P34.names)
  have G4 := P34.goalN
  have St4 : StatPre s4 (CGoalL.next nb.laz nb.th) region := StatPre.of_next P34.norm P34.keys P34.lax P34.normB
  obtain ⟨bk4, hbk4, hpar4⟩ := G4.th_blk
  have ht4 : nb.th.there < s4.g.bo := unpM_lt P34.ok (by rw [hbk4]; rfl)
  cases (emit_eq s4 _ P34.ok.nodrop).symm.trans h5
  have ok5 : StOK (emitS s4 ⟨[], [opP], Termin.hop nb.th⟩) :=
    StOK_emitOp P34.ok G4.th_args ht4 G4.th_soft opP hdP
      (fun x hx => Nat.lt_of_lt_of_le (huP x hx).1 PA4.re_le)
  have P45 := emit_post region opP P34.ok G4 St4 ok5 hdP
  refine ⟨hpre.same (s := s3) hs43 hp3,
    { toPostN1 := PA4.then P45 False (fun h => h.elim)
      fam := fun hF => by
        obtain ⟨g4', f4⟩ := FA4 hF
        obtain ⟨g5, f5⟩ := emit_fam opP P34.ok G4 (fun x hx => by
          rw [unproxy_noProxy (by rw [PA4.cond_old x (huP x hx).1]; exact (huP x hx).2)]
          exact f4.noFam (hnP hF x hx) (huP x hx).1) g4'
        exact ⟨g5, f4.trans f5 PA4.re_le⟩
      names := Names.emitAfter (NA4) P34.ok PA4.bo_le _ (fun x hx => by
        have hx' : x ∈ Opt.poleRegs opP := by
          simp [Opt.finRegs, Opt.jmpRegs, G4.th_args] at hx; exact hx
        rw [unproxy_noProxy (by rw [PA4.cond_old x (huP x hx').1]; exact (huP x hx').2)]
        exact Or.inr (Or.inr (Or.inr hx'))) },
    ?_, fun x hx => hE.mono s4 _ x (g4 x hx) rfl (fun _ _ => rfl), hbunt, ?_⟩
  · -- the view clauses of the bracket, the registers `X` of the two ops in flight (`RunVwHint.lean`): `+past-if`,
    -- the block of `opE`, `q`, `+lazy-bound`, the block of `opP`.  The scaffold feeds the fields of the three calls.
    intro hT X hXE hXP hX
    have hX1 : ∀ r ∈ X, r < s1.g.re ∧ r ∉ lazyRegs n1.laz := fun r hr => by
      refine ⟨by rw [F3r]; exact (hX r hr).1, fun hm => ?_⟩
      rcases (F1.regs r hm).1 with h | h
      · have := (hX r hr).1
        omega
      · exact (hX r hr).2 h
    have hX3 : ∀ r ∈ X, r < s3.g.re ∧ r ∉ lazyRegs nf.laz := fun r hr => by
      refine ⟨Nat.lt_of_lt_of_le (hX r hr).1 PA3.re_le, fun hm => ?_⟩
      rcases (PA3.regs r hm).1 with h | h
      · have := (hX r hr).1
        omega
      · exact (hX r hr).2 h
    have T1 := (F1.vw trivial hT hok hG).ride X hX
    have T2 : Total.VwG s1 (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) n1.laz.ents n1.th.there
        (flattenNeed n1.laz.sure.ned ++ X) n1.laz.ents s1.g.bo (flattenNeed n1.laz.sure.ned ++ X) :=
      Total.VwG.emitOp (s1 := s1) (s0 := s1) rfl rfl rfl rfl rfl F1.ok G1.th_args ht1
        (fun e he => (G1.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt F1.ok)
        (fun r hr => by
          rw [hrE s1.g.cond (fun x hx => by rw [F3c]; exact (huE x hx).2)] at hr
          exact hXE r hr)
    have T3 := (P23.vw trivial hT ok2 G2).ride X hX1
    have T4 := (P34.vw trivial hT P23.ok G3).ride X hX3
    have T5 : Total.VwG s4 (emitS s4 ⟨[], [opP], Termin.hop nb.th⟩) nb.laz.ents nb.th.there
        (flattenNeed nb.laz.sure.ned ++ X) nb.laz.ents s4.g.bo (flattenNeed nb.laz.sure.ned ++ X) :=
      Total.VwG.emitOp (s1 := s4) (s0 := s4) rfl rfl rfl rfl rfl P34.ok G4.th_args ht4
        (fun e he => (G4.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt P34.ok)
        (fun r hr => by
          rw [hrP s4.g.cond (fun x hx => by rw [PA4.cond_old x (huP x hx).1]; exact (huP x hx).2)] at hr
          exact hXP r hr)
    exact F1.toPostN0.vwgThen hG T1 (T2.thenEmit (P23.toPostN0.vwgThen G2 T3 (P34.toPostN0.vwgThen G3 T4 T5)))
  intro σ w T RD subj rs n f hopE hopP hW hGT hN hRA hLA hO hF hH hRD hSome
  have W1 := WOld.post F1 hW
  have N1 := NeedsOK.post F1 hN
  have W2 := WOld.post0 PA2.toPostN0 hW
  have N2 := NeedsOK.post0 PA2.toPostN0 hN
  have A2 := RidersApart.post0 PA2.toPostN0 hN hRA (A 0) whole
  have L2 := LabApart.post0 PA2.toPostN0 hok hG hW hN hLA
  have W3 := WOld.post0 PA3.toPostN0 hW
  have N3 := NeedsOK.post0 PA3.toPostN0 hN
  have A3 := RidersApart.post0 PA3.toPostN0 hN hRA (A 0) whole
  have W4 := WOld.post0 PA4.toPostN0 hW
  have N4 := NeedsOK.post0 PA4.toPostN0 hN
  -- (PROL)
  have hc4 : ∀ x ∈ Opt.poleRegs opP, HoonMap.get s4.g.cond x = none := fun x hx => by
    rw [PA4.cond_old x (huP x hx).1]; exact (huP x hx).2
  have N4' : NeedsOK s4 (((nb.laz, subj, f) :: rs).map (·.1)) := fun l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨G4.regs, fun e he => (G4.ent e he).lt P34.ok⟩
    · exact N4 l hl
  have stepP := hint_block (gul := gul) P34.ok nb.th.there ⟨bk4, hbk4, hpar4⟩ opP (hrP _ hc4) w ((nb.laz, subj, f) :: rs)
    (T w.trace) W4 N4' (RidersApart.post0 PA4.toPostN0 hN hRA subj f)
    (fun r hr => by
      rcases List.mem_cons.1 hr with rfl | hr
      · show hasParts nb.laz.sure subj = true
        rw [hbunt]; exact hasParts_bunt subj
      · exact hH r hr)
    (fun m1 hm1 => hopP m1 (hRD m1 s4.g.bo (by
      rw [show ridersS s4.g.bo ((nb.laz, subj, f) :: rs) =
          ⟨s4.g.bo, nb.laz.sure, subj, f⟩ :: ridersS s4.g.bo rs from rfl, fills_cons, hbunt,
        show (Sure.bunt : Sure LS) = ⟨Need.none, HoonSet.empty⟩ from rfl, fillReq_nolook] at hm1
      exact hm1)))
  have htb : nb.th = jmp0 nb.th.there := by rw [hnb]; rfl
  have hbo : nb.th.there = s3.g.bo := by rw [hnb]; rfl
  rw [htb, stepP, hbo]
  -- (LAZY-BOUND)
  have W3' : WOld (w.tr (T w.trace)) s3 (nf.laz :: rs.map (·.1)) := ⟨W3.store, W3.frames, by wold_good⟩
  rw [F6 (w.tr (T w.trace)) subj f rs W3' N3 A3]
  -- the law of `q`, in the world inside the hint
  have W2' : WOld (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) (n1.laz :: rs.map (·.1)) :=
    ⟨W2.store, W2.frames, by wold_good⟩
  obtain ⟨f', hq'⟩ := R23 (w.tr (T w.trace)) subj rs n f W2' N2 A2 L2 hO hF
    (fun r hr => ridesOn_parts env.cod q _ _ (hH r hr)) hSome
  refine ⟨f', ?_⟩
  have hqE : RunSpec.blur (RunNexS (gul := gul) (w.tr (T w.trace)) s3 nf subj f (riders nf.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans n (T w.trace) subj q with
        | some (Tone.zero v) => KS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
            (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs
        | r => r) := hq'
  rw [hqE]
  cases hv : nommA libT gul ans n (T w.trace) subj q with
  | none => rfl
  | some tn =>
    cases tn with
    | one x => rfl
    | two x => rfl
    | zero v =>
      -- (EPIL), and (PAST-IF)
      show RunSpec.blur (KS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
        (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs) = RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) v f' rs)
      congr 1
      have hc1 : ∀ x ∈ Opt.poleRegs opE, HoonMap.get s1.g.cond x = none := fun x hx => by
        rw [F3c]; exact (huE x hx).2
      have N1' : NeedsOK s1 (((n1.laz, v, f') :: rs).map (·.1)) := fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨G1.regs, fun e he => (G1.ent e he).lt F1.ok⟩
        · exact N1 l hl
      have W1' : WOld (w.tr (T w.trace)) s1 (n1.laz :: rs.map (·.1)) := ⟨W1.store, W1.frames, by wold_good⟩
      have stepE := hint_block (gul := gul) F1.ok n1.th.there ⟨bk1, hbk1, hpar1⟩ opE (hrE _ hc1) (w.tr (T w.trace))
        ((n1.laz, v, f') :: rs) w.trace W1' N1' (RidersApart.post F1 hN hRA v f')
        (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact F4 subj _ (T w.trace) v hF.1 (nommA_prod hO hv).choose_spec
          · exact hH r hr)
        (fun m1 _ => hopE m1)
      rw [World.tr_self] at stepE
      have e1 : KS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
            (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs =
          RunS (gul := gul) (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop (jmp0 n1.th.there)⟩) (jmp0 s1.g.bo)
            (riders s1.g.bo ((n1.laz, v, f') :: rs)) := by
        rw [riders_cons, ← hta1]; rfl
      rw [e1, stepE, riders_cons]
      have e2 : RunS (gul := gul) w s1 (jmp0 n1.th.there) (about v n1.th.there n1.laz f' ++ riders n1.th.there rs) =
          RunNexS (gul := gul) w s1 n1 v f' (riders n1.th.there rs) := by
        rw [← hta1]; rfl
      rw [e2, F5 w v f' rs hW hN hRA]
      rfl

/-! ## 3. The static hint with an effect -/

/-- A need that rides on a hinted nomm has all its parts. -/
theorem hasParts_hinted (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) (v : Noun)
    (hh : hinted cod nm = some true) (h : ridesOn cod nm l v = true) : hasParts l.sure v = true := by
  simp only [ridesOn, hh, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact h
  · cases h

/-- The model of `$` at `[%11 tag q]` with `tag` in `$hint-static` (Hoon lines 4275 to 4281), over the run `rq`
of the hinted formula, `mono` `|`. -/
def hintStatS (snd : Nomm → NeedOrd → Bool) (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (q : Nomm)
    (body : Noun) : CGoalL LS → List Nat → CMS TM (NextL LS) := fun goal region => do
  let nex ← liftS (simpleNextL goal)
  let nex ← liftS (pastIfL snd nex q region)
  let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
  let nexFol ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol ← liftS (lazyBound nexFol region)
  let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
  pure ⟨nexFol.laz, jmp0 prol⟩

/-- The same at `mono` `&`, in `CM`. -/
def hintStatR (snd : Nomm → NeedOrd → Bool) (rq : CGoalL LS → List Nat → CM TM (NextL LS)) (tag : Nat) (q : Nomm)
    (body : Noun) : CGoalL LS → List Nat → CM TM (NextL LS) := fun goal region => do
  let nex ← simpleNextL goal
  let nex ← pastIfL snd nex q region
  let epil ← emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩
  let nexFol ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol ← lazyBound nexFol region
  let prol ← emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩
  pure ⟨nexFol.laz, jmp0 prol⟩

set_option maxHeartbeats 1600000 in
/-- **(HINT-STAT)** (SPEC-CASES 6.7): the static hint with an effect toward a goal with a need, from the steps
of its run: the bracket with the ops `%hse` and `%hsp`, which change nothing that (RUN) sees. -/
theorem stat_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code) {sup : Option Nomm}
    (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (q : Nomm) (body : Noun)
    (hst : hintStatic tag = true) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s2 s3 s4 sb : GenSf TM} {n1 nf nb : NextL LS}
    {epil prol : Nat}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (h1 : liftS (pastIfL snd ⟨laz, th⟩ q region) sa = some (n1, s1))
    (h2 : liftS (emit ⟨[], [Pole.hse tag body], Termin.hop n1.th⟩) s1 = some (epil, s2))
    (h2q : rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3))
    (h3 : liftS (lazyBound nf region) s3 = some (nb, s4))
    (h5 : liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nb.th⟩) s4 = some (prol, sb)) :
    pre sb ∧ PostN sa sb laz th region ⟨nb.laz, jmp0 prol⟩ ∧
      RunEqNA ans gul env code sup (Nomm.n11s tag q body) laz th sa sb ⟨nb.laz, jmp0 prol⟩ ∧ Ents E sb nb.laz := by
  obtain ⟨hpb, P, VB, gE, _, EQ⟩ := bracket_core (gul := gul) env snd code hpre hE hen rq q hq (Pole.hse tag body)
    (Pole.hsp tag body) rfl rfl hpa hok hG hg hS (fun x hx => by cases hx) (fun x hx => by cases hx)
    (fun _ _ => rfl) (fun _ _ => rfl) h1 h2 h2q h3 h5 (fun _ x hx => by cases hx) (fun _ x hx => by cases hx)
  -- the ops of a static hint read no register: the bracket's view with no rider is the view of a whole call
  have PH := P.toPostN (fun x _ h => by rcases h with h | h <;> cases h)
  refine ⟨hpb, { PH with
    vw := fun _ hT _ _ => Total.VwG.toN (by
      have h := VB hT [] (fun x hx => by cases hx) (fun x hx => by cases hx) (fun x hx => by cases hx)
      rw [List.append_nil, List.append_nil] at h
      exact h) }, ?_, gE⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hSome
  cases fuel with
  | zero => simp [nommF, nommA] at hSome
  | succ n =>
    have hn : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11s tag q body) =
        nommA libT gul ans n w.trace subj q := by simp only [nommA, nommStepA, tbind_ret]
    have hh : hinted env.cod (Nomm.n11s tag q body) = some true := by rw [hinted, hst]; rfl
    obtain ⟨f', h⟩ := EQ w (fun t => t) (fun _ => True) subj rs n f (fun _ => rfl) (fun _ _ => rfl) hW hW.good hN hRA hLA
      hO.pred ⟨hF.1.hintS, hF.2⟩ (fun r hr => hasParts_hinted env.cod _ r.1 r.2.1 hh (hR r hr))
      (fun _ _ _ => trivial) (by rw [← hn]; exact hSome)
    refine ⟨f', ?_⟩
    show RunSpec.blur (RunNexS (gul := gul) w sb ⟨nb.laz, jmp0 prol⟩ subj f (riders prol rs)) =
      RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11s tag q body) with
        | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
        | r => r)
    rw [hn]
    rw [riders_cons] at h
    exact h

/-- **(RUN) at the static hint with an effect toward a goal with a need, `mono` `|`.** -/
theorem stat_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (q : Nomm) (body : Noun) (sup : Option Nomm)
    (hst : hintStatic tag = true) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (hintStatS snd rq tag q body) env code sup (Nomm.n11s tag q body) := by
  intro laz th region sa sb nex h hps hok hG hg hS
  unfold hintStatS at h
  obtain ⟨nx, s0, hsn, h⟩ := bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨n1, s1, h1, h⟩ := bind_some h
  obtain ⟨epil, s2, h2, h⟩ := bind_some h
  obtain ⟨nf, s3, h2q, h⟩ := bind_some h
  obtain ⟨nb, s4, h3, h⟩ := bind_some h
  obtain ⟨prol, s5, h5, h⟩ := bind_some h
  have h' : some ((⟨nb.laz, jmp0 prol⟩ : NextL LS), s5) = some (nex, sb) := h
  cases h'
  exact stat_core (gul := gul) env snd code PreOK.envIf hE hen rq tag q body hst hq hps hok hG hg hS h1 h2 h2q h3 h5

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem stat_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    (rq : CGoalL LS → List Nat → CM TM (NextL LS)) (tag : Nat) (q : Nomm) (body : Noun) (sup : Option Nomm)
    (hst : hintStatic tag = true) (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (hintStatR snd rq tag q body g r)) env code sup
      (Nomm.n11s tag q body) := by
  intro laz th region sa sb nex h hps hok hG hg hS
  have h : liftS (hintStatR snd rq tag q body (CGoalL.next laz th) region) sa = some (nex, sb) := h
  unfold hintStatR at h
  obtain ⟨nx, s0, hsn, h⟩ := liftS_bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨n1, s1, h1, h⟩ := liftS_bind_some h
  obtain ⟨epil, s2, h2, h⟩ := liftS_bind_some h
  obtain ⟨nf, s3, h2q, h⟩ := liftS_bind_some h
  obtain ⟨nb, s4, h3, h⟩ := liftS_bind_some h
  obtain ⟨prol, s5, h5, h⟩ := liftS_bind_some h
  have h' : some ((⟨nb.laz, jmp0 prol⟩ : NextL LS), s5) = some (nex, sb) := h
  cases h'
  exact stat_core (gul := gul) env snd code PreOK.none hE hen (fun g r => liftS (rq g r)) tag q body hst hq hps hok hG hg hS
    h1 h2 h2q h3 h5

/-- The model of `$` at a static hint with an effect, `mono` `|`. -/
theorem runLCS2_hintStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat) (q : Nomm)
    (body : Noun) (h : hintStatic tag = true) :
    (runLCS2 env snd sup (Nomm.n11s tag q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintStatS snd (runLCS2 env snd sup q) tag q body := by
  funext goal region
  rw [runLCS2, h]
  rfl

/-- The same at `mono` `&`. -/
theorem runH_hintStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat) (q : Nomm)
    (body : Noun) (h : hintStatic tag = true) :
    runH env snd sup (Nomm.n11s tag q body) = fun goal region =>
      liftS (hintStatR snd (runLCHR env snd true sup q) tag q body goal region) := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, h]
  rfl

/-- **The law of `[%11 tag q]` with `tag` in `$hint-static`, `mono` `|`** (form 4 of SPEC-CASES 6.0), whatever
soft calls are open, in every class of needs given entry by entry: from the law of `q`.  Of `env` it takes
(SOUND) only (`EnvOK`), for the sure part that `+past-if` leaves at the epilogue. -/
theorem law_hintStat (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (tag : Nat) (q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hst : hintStatic tag = true)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11s tag q body)) env code sup (Nomm.n11s tag q body) := by
  rw [runLCS2_hintStat env snd sup tag q body hst]
  have hn := stat_nextS (gul := gul) env snd code hE hen _ tag q body sup hst hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold hintStatS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem law_hintStat_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (tag : Nat) (q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hst : hintStatic tag = true)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n11s tag q body)) env code sup (Nomm.n11s tag q body) := by
  rw [runH_hintStat env snd sup tag q body hst]
  have hn := stat_nextH (gul := gul) env snd code hE hen (runLCHR env snd true sup q) tag q body sup hst hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none (fun goal region sa r h => ?_) hn, hn⟩
  have h : liftS (hintStatR snd (runLCHR env snd true sup q) tag q body goal region) sa = some r := h
  unfold hintStatR at h
  obtain ⟨nz, s1, hsn, h⟩ := liftS_bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show liftS (simpleNextL (CGoalL.next nz.laz nz.th) >>= _) s1 = some r
  rw [liftS_bind, cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

end Formalization.SkaModel.RunSpec
