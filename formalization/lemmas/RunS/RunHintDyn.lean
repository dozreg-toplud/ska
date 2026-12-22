import lemmas.RunS.RunHintStat
import lemmas.RunS.RunPairGoal

/-! # `[%11 [tag h] q]` with a tag that keeps a frame

Track RN1, round of 2026-12-16 (Fable).  Form 5 of SPEC-CASES 6.0, Hoon lines 4290 to 4302: a dynamic hint
whose tag is in `$hint-dynamic`.

```
=^  nex  gen  (past-if nex q.nomm)
=^  toke  gen  re
=^  epil  gen  (emit ~ [%hde p.p.nomm toke nomm]~ %hop then.nex)
=^  nex-fol1  gen  $(nomm q.nomm, goal [%next laz.nex ~ epil])
=^  nex-fol2  gen  (lazy-bound nex-fol1)
=^  prol  gen  (emit ~ [%hdp p.p.nomm toke nomm]~ %hop then.nex-fol2)
=^  nex-toke  gen  $(nomm q.p.nomm, goal [%next (lazy-from-reg toke) ~ prol])
(copy nex-toke laz.nex-fol2)
```

The proof has three parts, each proved before.  `bracket_core` (`RunHintStat.lean`) is the bracket of the hinted
formula between the ops `%hdp` and `%hde`, with the product of the hint formula in the register `toke` as one more
rider.  `pair_tailGoal` (`RunPairGoal.lean`) is the run of the hint formula toward `toke` with the need of the bracket
riding, and `+copy`.  `RunS_drop_rider` (`RunCallN.lean`) drops the rider of `toke` at the target of the goal:
`toke` is new, so nothing after the hint reads it.

`+re` is called after `+past-if`; `+past-if` does not read `re-gen` (`pastIfL_re`), so the proof takes the
register first.

Contents: `pastIfL_re`, `hintDynS`, `hintDynR`, `dyn_core`, `dyn_nextS`, `dyn_nextH`, `runLCS2_hintDyn`,
`runH_hintDyn`, `law_hintDyn`, `law_hintDyn_H`.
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

/-- `+past-if` does not read `re-gen` and does not change it. -/
theorem pastIfL_re (snd : Nomm → NeedOrd → Bool) (nex : NextL LS) (nom : Nomm) (region : List Nat)
    (s s' : GenSf TM) (nex' : NextL LS) (hd : s.g.drop = false)
    (h : liftS (pastIfL snd nex nom region) s = some (nex', s')) :
    liftS (pastIfL snd nex nom region) (reS s) = some (nex', reS s') ∧ s'.g.re = s.g.re := by
  by_cases hc : HoonSet.small nex.laz.sure.lok = true ∧ snd nom (needToOrd nex.laz.sure.ned) = true
  · unfold pastIfL at h ⊢
    rw [if_pos hc] at h ⊢
    have h' : some (nex, s) = some (nex', s') := h
    cases h'
    exact ⟨rfl, rfl⟩
  · rcases pastIfL_cases snd nex nom region s s' nex' hd h with ⟨_, _, h1, h2⟩ | ⟨he, rfl, rfl⟩
    · exact (hc ⟨h1, h2⟩).elim
    · refine ⟨?_, rfl⟩
      unfold pastIfL
      rw [if_neg hc]
      have hd' : (reS s).g.drop = false := hd
      simp [liftS, emit, oo, emir, setTag, hd', bind, StateT.bind, pure, StateT.pure, liftO, entNe, he]
      refine ⟨?_, ?_⟩
      · rfl
      · simp [pastS, tagS, emitS, reS, hd]

/-- The model of `$` at `[%11 [tag h] q]` with `tag` in `$hint-dynamic` (Hoon lines 4290 to 4302), over the
runs `rh` of the hint formula and `rq` of the hinted formula, `mono` `|`. -/
def hintDynS (snd : Nomm → NeedOrd → Bool) (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat)
    (q : Nomm) (body : Noun) : CGoalL LS → List Nat → CMS TM (NextL LS) := fun goal region => do
  let nex ← liftS (simpleNextL goal)
  let nex ← liftS (pastIfL snd nex q region)
  let toke ← liftS (re)
  let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← liftS (lazyBound nexFol1 region)
  let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
  let nexToke ← rh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
  copyLS nexToke nexFol2.laz

/-- The same at `mono` `&`, in `CM`. -/
def hintDynR (snd : Nomm → NeedOrd → Bool) (rh rq : CGoalL LS → List Nat → CM TM (NextL LS)) (tag : Nat)
    (q : Nomm) (body : Noun) : CGoalL LS → List Nat → CM TM (NextL LS) := fun goal region => do
  let nex ← simpleNextL goal
  let nex ← pastIfL snd nex q region
  let toke ← re
  let epil ← emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← lazyBound nexFol1 region
  let prol ← emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩
  let nexToke ← rh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
  copyL nexToke nexFol2.laz

set_option maxHeartbeats 3200000 in
/-- **(HINT-DYN)** (SPEC-CASES 6.8): the dynamic hint that keeps a frame, toward a goal with a need, from the
steps of its run.  The product `c` of the hint formula is in the register `toke`; the prologue pushes
`[tag c]` when the tag is one that the trace keeps, the epilogue pops it; the hinted formula runs under that
trace, as in Nock. -/
theorem dyn_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code) {sup : Option Nomm}
    (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun)
    (hdy : hintDynamic tag = true)
    (hh : RunLawNGA ans gul (Ents E) pre rh env code sup h) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s2 s3 s4 s5 s6 sb : GenSf TM}
    {n1 nf nb nt nex : NextL LS} {epil prol : Nat}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (h1 : liftS (pastIfL snd ⟨laz, th⟩ q region) sa = some (n1, s1))
    (h2 : liftS (emit ⟨[], [Pole.hde tag s1.g.re body], Termin.hop n1.th⟩) (reS s1) = some (epil, s2))
    (h2q : rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3))
    (h3 : liftS (lazyBound nf region) s3 = some (nb, s4))
    (h5 : liftS (emit ⟨[], [Pole.hdp tag s1.g.re body], Termin.hop nb.th⟩) s4 = some (prol, s5))
    (h6 : rh (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 prol)) region s5 = some (nt, s6))
    (h7 : liftS (copyL nt nb.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code sup (Nomm.n11d tag h q body) laz th sa sb nex ∧ Ents E sb nex.laz := sorry -- STUB (BWD port, script commit): the hand proof is in the next commits (hand2.py)

/-- **(RUN) at the dynamic hint that keeps a frame toward a goal with a need, `mono` `|`.** -/
theorem dyn_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun) (sup : Option Nomm)
    (hdy : hintDynamic tag = true) (hh : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rh env code sup h)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code sup q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (hintDynS snd rh rq tag q body) env code sup (Nomm.n11d tag h q body) := by
  intro laz th region sa sb nex hr hps hok hG hg hS
  unfold hintDynS at hr
  obtain ⟨nx, s0, hsn, hr⟩ := bind_some hr
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨n1, s1, h1, hr⟩ := bind_some hr
  obtain ⟨toke, s1', hre, hr⟩ := bind_some hr
  cases (re_eq s1).symm.trans hre
  obtain ⟨epil, s2, h2, hr⟩ := bind_some hr
  obtain ⟨nf, s3, h2q, hr⟩ := bind_some hr
  obtain ⟨nb, s4, h3, hr⟩ := bind_some hr
  obtain ⟨prol, s5, h5, hr⟩ := bind_some hr
  obtain ⟨nt, s6, h6, h7⟩ := bind_some hr
  exact dyn_core (gul := gul) env snd code PreOK.envIf hE hen rh rq tag h q body hdy hh hq hps hok hG hg hS h1 h2 h2q h3 h5 h6
    ((twin_copyLS (D := fun _ => False) nt nb.laz).toLift h7)

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem dyn_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    (rh rq : CGoalL LS → List Nat → CM TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun) (sup : Option Nomm)
    (hdy : hintDynamic tag = true)
    (hh : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rh g r)) env code sup h)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code sup q) :
    RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (hintDynR snd rh rq tag q body g r)) env code sup
      (Nomm.n11d tag h q body) := by
  intro laz th region sa sb nex hr hps hok hG hg hS
  have hr : liftS (hintDynR snd rh rq tag q body (CGoalL.next laz th) region) sa = some (nex, sb) := hr
  unfold hintDynR at hr
  obtain ⟨nx, s0, hsn, hr⟩ := liftS_bind_some hr
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨n1, s1, h1, hr⟩ := liftS_bind_some hr
  obtain ⟨toke, s1', hre, hr⟩ := liftS_bind_some hr
  cases (re_eq s1).symm.trans hre
  obtain ⟨epil, s2, h2, hr⟩ := liftS_bind_some hr
  obtain ⟨nf, s3, h2q, hr⟩ := liftS_bind_some hr
  obtain ⟨nb, s4, h3, hr⟩ := liftS_bind_some hr
  obtain ⟨prol, s5, h5, hr⟩ := liftS_bind_some hr
  obtain ⟨nt, s6, h6, h7⟩ := liftS_bind_some hr
  exact dyn_core (gul := gul) env snd code PreOK.none hE hen (fun g r => liftS (rh g r)) (fun g r => liftS (rq g r)) tag h q
    body hdy hh hq hps hok hG hg hS h1 h2 h2q h3 h5 h6 h7

/-- The model of `$` at a dynamic hint that keeps a frame, `mono` `|`. -/
theorem runLCS2_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = true) :
    (runLCS2 env snd sup (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintDynS snd (runLCS2 env snd sup hh) (runLCS2 env snd sup q) tag q body := by
  funext goal region
  rw [runLCS2, h]
  rfl

/-- The same at `mono` `&`. -/
theorem runH_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = true) :
    runH env snd sup (Nomm.n11d tag hh q body) = fun goal region =>
      liftS (hintDynR snd (runLCHR env snd true sup hh) (runLCHR env snd true sup q) tag q body goal region) := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, h]
  rfl

/-- **The law of `[%11 [tag h] q]` with `tag` in `$hint-dynamic`, `mono` `|`** (form 5 of SPEC-CASES 6.0),
whatever soft calls are open, in every class of needs given entry by entry: from the laws of `h` and `q`.  Of
`env` it takes (SOUND) only (`EnvOK`), for the sure part that `+past-if` leaves at the epilogue. -/
theorem law_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hdy : hintDynamic tag = true)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup hh) env code sup hh)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11d tag hh q body)) env code sup
      (Nomm.n11d tag hh q body) := by
  rw [runLCS2_hintDyn env snd sup tag hh q body hdy]
  have hn := dyn_nextS (gul := gul) env snd code hE hen _ _ tag hh q body sup hdy hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold hintDynS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem law_hintDyn_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (sup : Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hdy : hintDynamic tag = true)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup hh) env code sup hh)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n11d tag hh q body)) env code sup (Nomm.n11d tag hh q body) := by
  rw [runH_hintDyn env snd sup tag hh q body hdy]
  have hn := dyn_nextH (gul := gul) env snd code hE hen (runLCHR env snd true sup hh) (runLCHR env snd true sup q) tag hh q
    body sup hdy hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none (fun goal region sa r h => ?_) hn, hn⟩
  have h : liftS (hintDynR snd (runLCHR env snd true sup hh) (runLCHR env snd true sup q) tag q body goal region)
      sa = some r := h
  unfold hintDynR at h
  obtain ⟨nz, s1, hsn, h⟩ := liftS_bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show liftS (simpleNextL (CGoalL.next nz.laz nz.th) >>= _) s1 = some r
  rw [liftS_bind, cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

end Formalization.SkaModel.RunSpec
