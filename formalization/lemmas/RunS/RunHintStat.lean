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

* what the run hands back is what a call toward the goal hands back, its sure part is empty, and it is in the
  class of needs of the goal;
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
    PostNX (fun x => x ∈ Opt.poleRegs opE ∨ x ∈ Opt.poleRegs opP) sa sb laz th region ⟨nb.laz, jmp0 prol⟩ ∧
    Ents E sb nb.laz ∧ nb.laz.sure = Sure.bunt ∧
    (∀ {σ : Type} (w : World σ) (T : Trace → Trace) (RD : Regs → Prop) (subj : Noun) (rs : List Rider) (n : Nat)
        (f : Form),
      (∀ m : Regs, execPole libT w.O gul w.st opE m (T w.trace) = some (Tone.zero (A 0), m, w.trace, w.st)) →
      (∀ m : Regs, RD m →
        execPole libT w.O gul w.st opP m w.trace = some (Tone.zero (A 0), m, T w.trace, w.st)) →
      WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart sa laz (ridersE rs ++ w.frames) → OracleAtA w.O ans gul code env n 0 → FitsS (gul := gul) code sup q subj →
      (∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) →
      (∀ m1 o, fills w.store (ridersS o rs) = some m1 → RD m1) →
      (nommA libT gul ans n (T w.trace) subj q).isSome = true →
      ∃ f', RunSpec.blur (RunS (gul := gul) w sb (jmp0 prol) (riders prol ((nb.laz, subj, f) :: rs))) =
        RunSpec.blur (match nommA libT gul ans n (T w.trace) subj q with
          | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
          | r => r)) := sorry -- STUB (BWD port, script commit): the hand proof is in the next commits (hand2.py)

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
      RunEqNA ans gul env code sup (Nomm.n11s tag q body) laz th sa sb ⟨nb.laz, jmp0 prol⟩ ∧ Ents E sb nb.laz := sorry -- STUB (BWD port, script commit): the hand proof is in the next commits (hand2.py)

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
