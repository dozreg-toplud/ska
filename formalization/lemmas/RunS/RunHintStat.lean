import lemmas.RunS.RunHintCore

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

variable {σ : Type}

/-! ## 1. (PAST-IF) -/

/-- **(PAST-IF)** (SPEC-CASES 6.4; `+past-if`, Hoon line 5197) **as a step from the goal.**  What it hands
back is what a call hands back; every product of `q` has the parts of its sure part (the sure part is sound for
`q`, by (SOUND) of `EnvOK`, or it is empty); and the run from it is the run from the goal. -/
theorem pastIf_step (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK env snd code)
    {s s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {n1 : NextL LS} (q : Nomm) (region : List Nat) (hok : StOK s)
    (hG : GoalN s laz th) (hst : StatPre s (CGoalL.next laz th) region) (g : Ents E s laz)
    (h : liftS (pastIfL snd ⟨laz, th⟩ q region) s = some (n1, s1)) :
    PostN s s1 laz th region n1 ∧ Ents E s1 n1.laz ∧ s1.soft = s.soft ∧ s1.g.re = s.g.re ∧
    s1.g.cond = s.g.cond ∧
    (∀ x m t v, Fits code q x → nommF libT (A 0) code m t x q = some (Tone.zero v) →
      hasParts n1.laz.sure v = true) ∧
    (∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider),
      WOld w s (laz :: rs.map (·.1)) → NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      RunNexS w s1 n1 v f (riders n1.th.there rs) = RunNexS w s ⟨laz, th⟩ v f (riders th.there rs)) := by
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
    exact RunNexS_past hok ⟨laz, th⟩ region hG.th_args hbk hpar w v f rs (fun q hq => (hG.ent q hq).lt hok)
      (hN.ridersE_lt hok) (fun q hq => (hW.frames q hq).1) (List.pairwise_cons.1 hRA).2
      (fun r hr x hx hx' => (List.pairwise_cons.1 hRA).1 r hr x hx' (mem_lazyRegs.2 (Or.inl hx)))

/-! ## 2. The bracket -/

set_option maxHeartbeats 3200000 in
/-- **The bracket of a hint** (Hoon lines 4276 to 4281, 4291 to 4297, 4323 to 4328): `+past-if`, the block
`epil` of the op `opE`, the hinted formula `q` toward the need of the goal and `epil`, `+lazy-bound`, the block
`prol` of the op `opP`.  From the law of `q`, for ops that define no register and read only registers of the
state before that are no proxies:

* what the run hands back is what a call toward the goal hands back, its sure part is empty, and it is in the
  class of needs of the goal;
* in a world where `opP` turns the trace `t` into `T t` (on a store that `RD` holds of) and `opE` turns `T t`
  into `t`, the code from `prol` with riders that have all their parts does what the plain interpreter does
  with `q` in the trace `T t`, and with a product, what the goal does in the trace `t`. -/
theorem bracket_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK env snd code) {sup : Option Nomm}
    (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (q : Nomm)
    (hq : RunLawNG (Ents E) pre rq env code sup q) (opE opP : Pole)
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
    (h5 : liftS (emit ⟨[], [opP], Termin.hop nb.th⟩) s4 = some (prol, sb)) :
    pre sb ∧ PostN sa sb laz th region ⟨nb.laz, jmp0 prol⟩ ∧ Ents E sb nb.laz ∧ nb.laz.sure = Sure.bunt ∧
    (∀ {σ : Type} (w : World σ) (T : Trace → Trace) (RD : Regs → Prop) (subj : Noun) (rs : List Rider) (n : Nat)
        (f : Form),
      (∀ m : Regs, execPole libT w.O (A 0) w.st opE m (T w.trace) = some (Tone.zero (A 0), m, w.trace, w.st)) →
      (∀ m : Regs, RD m →
        execPole libT w.O (A 0) w.st opP m w.trace = some (Tone.zero (A 0), m, T w.trace, w.st)) →
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) → OracleOK w.O code env.need → FitsS code sup q subj →
      (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
      (∀ m1 o, fills w.store (ridersS o rs) = some m1 → RD m1) →
      (nommF libT (A 0) code n (T w.trace) subj q).isSome = true →
      ∃ f', RunSpec.blur (RunS w sb (jmp0 prol) (riders prol ((nb.laz, subj, f) :: rs))) =
        RunSpec.blur (match nommF libT (A 0) code n (T w.trace) subj q with
          | some (Tone.zero v) => KS w sa (CGoalL.next laz th) v f' rs
          | r => r)) := by
  obtain ⟨F1, F2, F3s, F3r, F3c, F4, F5⟩ := pastIf_step env snd code hE hen q region hok hG hS hg h1
  have G1 := F1.goalN
  have St1 : StatPre s1 (CGoalL.next n1.laz n1.th) region := StatPre.of_next F1.norm F1.keys F1.lax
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
  have P12 := emit_post region opE F1.ok G1 St1 ok2
  have PA2 := F1.then P12
  have G2 := P12.goalN
  have St2 : StatPre (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) (CGoalL.next n1.laz (jmp0 s1.g.bo)) region :=
    StatPre.of_next P12.norm P12.keys P12.lax
  have pre2 : pre (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) := hpre.same (s := s1) rfl (hpre.same F3s hpa)
  have g2 : Ents E (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) n1.laz :=
    fun x hx => hE.mono s1 _ x (F2 x hx) rfl (fun _ _ => rfl)
  obtain ⟨hp3, P23, R23, g3⟩ := hq n1.laz (jmp0 s1.g.bo) region _ s3 nf h2q pre2 ok2 G2 g2 St2
  have PA3 := PA2.then P23
  have G3 := P23.goalN
  have St3 : StatPre s3 (CGoalL.next nf.laz nf.th) region := StatPre.of_next P23.norm P23.keys P23.lax
  obtain ⟨P34, g4, hbunt, hnb, hs43, F6⟩ := lazyBound_step env code hE region P23.ok G3 St3 g3 h3
  have PA4 := PA3.then P34
  have G4 := P34.goalN
  have St4 : StatPre s4 (CGoalL.next nb.laz nb.th) region := StatPre.of_next P34.norm P34.keys P34.lax
  obtain ⟨bk4, hbk4, hpar4⟩ := G4.th_blk
  have ht4 : nb.th.there < s4.g.bo := unpM_lt P34.ok (by rw [hbk4]; rfl)
  cases (emit_eq s4 _ P34.ok.nodrop).symm.trans h5
  have ok5 : StOK (emitS s4 ⟨[], [opP], Termin.hop nb.th⟩) :=
    StOK_emitOp P34.ok G4.th_args ht4 G4.th_soft opP hdP
      (fun x hx => Nat.lt_of_lt_of_le (huP x hx).1 PA4.re_le)
  have P45 := emit_post region opP P34.ok G4 St4 ok5
  refine ⟨hpre.same (s := s3) hs43 hp3, PA4.then P45,
    fun x hx => hE.mono s4 _ x (g4 x hx) rfl (fun _ _ => rfl), hbunt, ?_⟩
  intro σ w T RD subj rs n f hopE hopP hW hN hRA hLA hO hF hH hRD hSome
  have W1 := WOld.post F1 hW
  have N1 := NeedsOK.post F1 hN
  have W2 := WOld.post PA2 hW
  have N2 := NeedsOK.post PA2 hN
  have A2 := RidersApart.post PA2 hN hRA (A 0) whole
  have L2 := LabApart.post PA2 hok hG hW hN hLA
  have W3 := WOld.post PA3 hW
  have N3 := NeedsOK.post PA3 hN
  have A3 := RidersApart.post PA3 hN hRA (A 0) whole
  have W4 := WOld.post PA4 hW
  have N4 := NeedsOK.post PA4 hN
  -- (PROL)
  have hc4 : ∀ x ∈ Opt.poleRegs opP, HoonMap.get s4.g.cond x = none := fun x hx => by
    rw [PA4.cond_old x (huP x hx).1]; exact (huP x hx).2
  have N4' : NeedsOK s4 (((nb.laz, subj, f) :: rs).map (·.1)) := fun l hl => by
    rcases List.mem_cons.1 hl with rfl | hl
    · exact ⟨G4.regs, fun e he => (G4.ent e he).lt P34.ok⟩
    · exact N4 l hl
  have stepP := hint_block P34.ok nb.th.there ⟨bk4, hbk4, hpar4⟩ opP (hrP _ hc4) w ((nb.laz, subj, f) :: rs)
    (T w.trace) W4 N4' (RidersApart.post PA4 hN hRA subj f)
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
  have W3' : WOld (w.tr (T w.trace)) s3 (nf.laz :: rs.map (·.1)) := ⟨W3.store, W3.frames⟩
  rw [F6 (w.tr (T w.trace)) subj f rs W3' N3 A3]
  -- the law of `q`, in the world inside the hint
  have W2' : WOld (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩) (n1.laz :: rs.map (·.1)) :=
    ⟨W2.store, W2.frames⟩
  obtain ⟨f', hq'⟩ := R23 (w.tr (T w.trace)) subj rs n f W2' N2 A2 L2 hO hF
    (fun r hr => ridesOn_parts env.cod q _ _ (hH r hr)) hSome
  refine ⟨f', ?_⟩
  have hqE : RunSpec.blur (RunNexS (w.tr (T w.trace)) s3 nf subj f (riders nf.th.there rs)) =
      RunSpec.blur (match nommF libT (A 0) code n (T w.trace) subj q with
        | some (Tone.zero v) => KS (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
            (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs
        | r => r) := hq'
  rw [hqE]
  cases hv : nommF libT (A 0) code n (T w.trace) subj q with
  | none => rfl
  | some tn =>
    cases tn with
    | one x => rfl
    | two x => rfl
    | zero v =>
      -- (EPIL), and (PAST-IF)
      show RunSpec.blur (KS (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
        (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs) = RunSpec.blur (KS w sa (CGoalL.next laz th) v f' rs)
      congr 1
      have hc1 : ∀ x ∈ Opt.poleRegs opE, HoonMap.get s1.g.cond x = none := fun x hx => by
        rw [F3c]; exact (huE x hx).2
      have N1' : NeedsOK s1 (((n1.laz, v, f') :: rs).map (·.1)) := fun l hl => by
        rcases List.mem_cons.1 hl with rfl | hl
        · exact ⟨G1.regs, fun e he => (G1.ent e he).lt F1.ok⟩
        · exact N1 l hl
      have W1' : WOld (w.tr (T w.trace)) s1 (n1.laz :: rs.map (·.1)) := ⟨W1.store, W1.frames⟩
      have stepE := hint_block F1.ok n1.th.there ⟨bk1, hbk1, hpar1⟩ opE (hrE _ hc1) (w.tr (T w.trace))
        ((n1.laz, v, f') :: rs) w.trace W1' N1' (RidersApart.post F1 hN hRA v f')
        (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact F4 subj n (T w.trace) v hF.1 hv
          · exact hH r hr)
        (fun m1 _ => hopE m1)
      rw [World.tr_self] at stepE
      have e1 : KS (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop n1.th⟩)
            (CGoalL.next n1.laz (jmp0 s1.g.bo)) v f' rs =
          RunS (w.tr (T w.trace)) (emitS s1 ⟨[], [opE], Termin.hop (jmp0 n1.th.there)⟩) (jmp0 s1.g.bo)
            (riders s1.g.bo ((n1.laz, v, f') :: rs)) := by
        rw [riders_cons, ← hta1]; rfl
      rw [e1, stepE, riders_cons]
      have e2 : RunS w s1 (jmp0 n1.th.there) (about v n1.th.there n1.laz f' ++ riders n1.th.there rs) =
          RunNexS w s1 n1 v f' (riders n1.th.there rs) := by
        rw [← hta1]; rfl
      rw [e2, F5 w v f' rs hW hN hRA]
      rfl

end Formalization.SkaModel.RunSpec
