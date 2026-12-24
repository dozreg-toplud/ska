import lemmas.Bwd.BwdHyb
import lemmas.RunS.RunSeven

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD), part eleven: the per-nomm law (RUN-BWD) and its step at `[%7 p q]` (track BWD, run one, 2026-12-22)

The twin of RN1's (RUN) at one call of `$` (`RunEq`, `RunEqN`, `RunS/RunLaw.lean`, `RunS/RunNext.lean`): the same
premises, with an exact oracle (`OracleX`) in the place of the oracle by fuel, the hypothesis "the code, run from
the jump handed back under the requests of the need about the subject and the riders, RETURNS" in the place of
"the reference returns", and the conclusion "the reference returns on the nomm".

* `RunBwd`, `RunBwdN`: (RUN-BWD) at one call toward a goal without a need and toward a goal with the need `laz`.
* `RunBwdLawG`, `RunBwdLawNG`, `BLaw`: the same for every call of a compile function, as `RunLawG`, `RunLawNG`,
  `Law`.
* `blaw_noCall`: a nomm with no call has the law, whatever compiles it (`nommF_noCall`).
* `seven_bwd_flat`, `seven_bwd_next`, `seven_blaw`, `blaw_seven`: **the step at `[%7 p q]`**, from RN1's forward
  laws of `p` and `q` (the posts and the equation of `p`) and the backward laws of `p` and `q`.  The run from the
  entry of `p`'s code returns, so `p` returns in the reference; when it is a product `v`, the forward equation of
  `p` turns the run into the run from the entry of `q`'s code on `v`, so `q` returns on `v`.  The side conditions
  of the state between (`hW1`, `hN1`, `hA1`, `hL1`) are COPIED from `seven_flat` and `seven_next`
  (`RunS/RunSeven.lean`): they sit inside those proofs, no lemma states them.

This is the shape of every step of the walk; `[%7 p q]` is the one constructor done. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-- **(RUN-BWD) at one call of `$` toward a goal without a need**, from `sa` to `sb` with `nex`. -/
def RunBwd (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (sa sb : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    OracleX (gul := gul) w.O code env.need → FitsS (gul := gul) code sup nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel w.trace subj nm).isSome = true

/-- **(RUN-BWD) at one call of `$` toward a goal with the need `laz`**, from `sa` to `sb` with `nex`. -/
def RunBwdN (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (laz : Lazy LS)
    (sa sb : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (f : Form),
    WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    LabApart sa laz (ridersE rs ++ w.frames) →
    OracleX (gul := gul) w.O code env.need → FitsS (gul := gul) code sup nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)).isSome = true →
    ∃ fuel, (nommF libT gul code fuel w.trace subj nm).isSome = true

/-- (RUN-BWD) for the nomm `nm` compiled by `run`, toward every goal without a need (the premises of `RunLawG`). -/
def RunBwdLawG (pre : GenSf TM → Prop) (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv)
    (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → Flat goal →
    pre sa → StOK sa → GoalOK sa goal → StatPre sa goal region → RunBwd (gul := gul) env code sup nm goal sa sb nex

/-- (RUN-BWD) for the nomm `nm` compiled by `run`, toward every goal with a need in the class `G` (the premises
of `RunLawNG`). -/
def RunBwdLawNG (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (sup : Option Nomm) (nm : Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run (CGoalL.next laz th) region sa = some (nex, sb) →
    pre sa → StOK sa → GoalN sa laz th → G sa laz → StatPre sa (CGoalL.next laz th) region →
    RunBwdN (gul := gul) env code sup nm laz sa sb nex

/-- **The backward law of a nomm**: toward the goals without a need and toward the goals with one. -/
structure BLaw (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (sup : Option Nomm) (nm : Nomm) (gul : Noun := A 0) : Prop where
  flat : RunBwdLawG (gul := gul) pre run env code sup nm
  next : RunBwdLawNG (gul := gul) G pre run env code sup nm

/-- **A nomm with no call has the backward law**, whatever compiles it: it returns in the reference. -/
theorem blaw_noCall {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm}
    {sup : Option Nomm} {nm : Nomm} (h : noCall nm = true) : BLaw (gul := gul) G pre run env code sup nm :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ w subj _ _ _ _ _ _ _ _ _ _ => by
      obtain ⟨m, r, hr⟩ := nommF_noCall code h w.trace subj
      exact ⟨m, by rw [hr]; rfl⟩,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ w subj _ _ _ _ _ _ _ _ _ _ => by
      obtain ⟨m, r, hr⟩ := nommF_noCall code h w.trace subj
      exact ⟨m, by rw [hr]; rfl⟩⟩

/-- The reference of `[%7 p q]` returns when `p` returns something that is no product, or a product on which `q`
returns. -/
theorem seven_returns (code : Bell → Option Nomm) (p q : Nomm) (t : Trace) (subj : Noun) {n : Nat} {tp : Tone}
    (hp : nommF libT gul code n t subj p = some tp)
    (hq : ∀ v, tp = Tone.zero v → ∃ k, (nommF libT gul code k t v q).isSome = true) :
    ∃ fuel, (nommF libT gul code fuel t subj (Nomm.n7 p q)).isSome = true := by
  have e7 : ∀ m, nommF libT gul code (m + 1) t subj (Nomm.n7 p q) =
      tbind (nommF libT gul code m t subj p) fun v => nommF libT gul code m t v q := fun _ => rfl
  cases tp with
  | zero v =>
    obtain ⟨k, hk⟩ := hq v rfl
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hk
    refine ⟨max n k + 1, ?_⟩
    rw [e7, nommF_le libT gul code (Nat.le_max_left n k) t subj p _ hp]
    show (nommF libT gul code (max n k) t v q).isSome = true
    rw [nommF_le libT gul code (Nat.le_max_right n k) t v q _ hr]; rfl
  | one x => exact ⟨n + 1, by rw [e7, hp]; rfl⟩
  | two x => exact ⟨n + 1, by rw [e7, hp]; rfl⟩

/-- **(RUN-BWD) at `[%7 p q]` toward a goal without a need.** -/
theorem seven_bwd_flat {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hc : CodeOK libT code) (hp : RunLawNG (gul := gul) G pre rp env code sup p) (hq : RunLawG (gul := gul) G pre rq env code (some p) q)
    (bp : RunBwdLawNG (gul := gul) G pre rp env code sup p) (bq : RunBwdLawG (gul := gul) pre rq env code (some p) q) :
    RunBwdLawG (gul := gul) pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code sup
      (Nomm.n7 p q) := by
  intro goal region sa sb nex hr hflat hpre hok hG hst
  obtain ⟨nq, s1, hrq, hrp⟩ := bind_some hr
  obtain ⟨hpre1, Pq, Eq, g1⟩ := hq goal region sa s1 nq hrq hflat hpre hok hG hst
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok (Pq.goalN hok hG) g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  have Bq : RunBwd (gul := gul) env code (some p) q goal sa s1 nq := bq goal region sa s1 nq hrq hflat hpre hok hG hst
  have Bp : RunBwdN (gul := gul) env code sup p nq.laz s1 sb nex := bp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok (Pq.goalN hok hG) g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  intro σ w subj rs f hW hN hRA hD hO hF hR hrun
  obtain ⟨hFp, hFq⟩ := hF.seven hc
  have hh := hinted_seven env.cod p q
  -- the world, the riders and the need that `q` handed back, in the state between
  have hW1 : WOld w s1 (nq.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have := (Pq.regs r hx).1; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nq.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
      have := (Pq.regs x hx).1; omega, hRA⟩
  have hL1 : LabApart s1 nq.laz (ridersE rs ++ w.frames) := fun e he _ x hx hxe => by
    have h1 := (Pq.ent e he).1
    rcases List.mem_append.1 hx with hx | hx
    · have := hN.ridersE_lt hok x hx; omega
    · have := (hW.frames x hx).1; omega
  have hRp : ∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true :=
    fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr)
  have hRq : ∀ r ∈ rs, ridesOn env.cod q r.1 r.2.1 = true :=
    fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr)
  obtain ⟨n, hpn⟩ := Bp w subj rs f hW1 hN1 hA1 hL1 hO hFp hRp hrun
  obtain ⟨f1, hpE0⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 (hO.fwd n) hFp hRp hpn
  have hpE : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT gul code n w.trace subj p with
        | some (Tone.zero v) => RunNexS (gul := gul) w s1 nq v f1 (riders nq.th.there rs)
        | r => r) := hpE0
  obtain ⟨tp, hpv⟩ := Option.isSome_iff_exists.1 hpn
  refine seven_returns code p q w.trace subj hpv (fun v hv => ?_)
  subst hv
  rw [hpv] at hpE
  exact Bq w v rs f1 hW hN hRA hD hO (hFq n w.trace v hpv) hRq (by rw [← blur_isSome hpE]; exact hrun)

/-- **(RUN-BWD) at `[%7 p q]` toward a goal with a need in the class `G`.** -/
theorem seven_bwd_next {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hc : CodeOK libT code) (hp : RunLawNG (gul := gul) G pre rp env code sup p) (hq : RunLawNG (gul := gul) G pre rq env code (some p) q)
    (bp : RunBwdLawNG (gul := gul) G pre rp env code sup p) (bq : RunBwdLawNG (gul := gul) G pre rq env code (some p) q) :
    RunBwdLawNG (gul := gul) G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code sup
      (Nomm.n7 p q) := by
  intro laz th region sa sb nex hr hpre hok hG hg hst
  obtain ⟨nq, s1, hrq, hrp⟩ := bind_some hr
  obtain ⟨hpre1, Pq, Eq, g1⟩ := hq laz th region sa s1 nq hrq hpre hok hG hg hst
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok Pq.goalN g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  have Bq : RunBwdN (gul := gul) env code (some p) q laz sa s1 nq := bq laz th region sa s1 nq hrq hpre hok hG hg hst
  have Bp : RunBwdN (gul := gul) env code sup p nq.laz s1 sb nex := bp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok Pq.goalN g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  intro σ w subj rs f hW hN hRA hL hO hF hR hrun
  obtain ⟨hFp, hFq⟩ := hF.seven hc
  have hh := hinted_seven env.cod p q
  have hW1 : WOld w s1 (nq.laz :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx
        rcases (Pq.regs r hx).1 with h | h
        · omega
        · exact hne laz List.mem_cons_self h
      · exact hne l (List.mem_cons_of_mem _ hl), by wold_good⟩
  have hN1 : NeedsOK s1 (rs.map (·.1)) := fun l hl =>
    ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((nq.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      rcases (Pq.regs x hx).1 with h | h
      · have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
        omega
      · exact (List.pairwise_cons.1 hRA).1 b hb x h hx', (List.pairwise_cons.1 hRA).2⟩
  have hL1 : LabApart s1 nq.laz (ridersE rs ++ w.frames) := fun e he hs x hx hxe => by
    rcases (Pq.ent e he).1 with h1 | ⟨e0, he0, heq⟩
    · rcases List.mem_append.1 hx with hx | hx
      · have := hN.ridersE_lt hok x hx; omega
      · have := (hW.frames x hx).1; omega
    · -- an entry of the goal's need that is at a soft label after `q` was at one before: a block stays a block
      have hs0 : (HoonMap.get sa.sofp e0.o).isSome = true := by
        rcases hG.ent e0 he0 with ⟨hb, _⟩ | hl
        · cases hb' : HoonMap.get (unpM sa.g) e0.o with
          | none => rw [hb'] at hb; cases hb
          | some b =>
            obtain ⟨b1, hb1, _⟩ := Pq.keep e0.o b hb'
            have hno := Pq.ok.not_label (o := e0.o) (by rw [hb1]; rfl)
            rw [heq] at hno
            rw [hno] at hs
            cases hs
        · exact hl
      exact hL e0 he0 hs0 x hx (hxe.trans heq.symm)
  have hRp : ∀ r ∈ rs, ridesOn env.cod p r.1 r.2.1 = true :=
    fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr)
  have hRq : ∀ r ∈ rs, ridesOn env.cod q r.1 r.2.1 = true :=
    fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr)
  obtain ⟨n, hpn⟩ := Bp w subj rs f hW1 hN1 hA1 hL1 hO hFp hRp hrun
  obtain ⟨f1, hpE0⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 (hO.fwd n) hFp hRp hpn
  have hpE : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommF libT gul code n w.trace subj p with
        | some (Tone.zero v) => RunNexS (gul := gul) w s1 nq v f1 (riders nq.th.there rs)
        | r => r) := hpE0
  obtain ⟨tp, hpv⟩ := Option.isSome_iff_exists.1 hpn
  refine seven_returns code p q w.trace subj hpv (fun v hv => ?_)
  subst hv
  rw [hpv] at hpE
  exact Bq w v rs f1 hW hN hRA hL hO (hFq n w.trace v hpv) hRq (by rw [← blur_isSome hpE]; exact hrun)

/-- **The backward law of `[%7 p q]` from the laws of `p` and `q`**, forward and backward. -/
theorem seven_blaw {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hc : CodeOK libT code) (hp : Law (gul := gul) G pre rp env code sup p) (hq : Law (gul := gul) G pre rq env code (some p) q)
    (bp : BLaw (gul := gul) G pre rp env code sup p) (bq : BLaw (gul := gul) G pre rq env code (some p) q) :
    BLaw (gul := gul) G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code sup (Nomm.n7 p q) :=
  ⟨seven_bwd_flat hc hp.next hq.flat bp.next bq.flat, seven_bwd_next hc hp.next hq.next bp.next bq.next⟩

/-- **The backward law of `[%7 p q]`, `mono` `|`** (`runLCS2`), whatever soft calls are open. -/
theorem blaw_seven (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q : Nomm) {G : GenSf TM → Lazy LS → Prop} (hc : CodeOK libT code)
    (hp : Law (gul := gul) G AnySoft (runLCS2 env snd sup p) env code sup p)
    (hq : Law (gul := gul) G AnySoft (runLCS2 env snd (some p) q) env code (some p) q)
    (bp : BLaw (gul := gul) G AnySoft (runLCS2 env snd sup p) env code sup p)
    (bq : BLaw (gul := gul) G AnySoft (runLCS2 env snd (some p) q) env code (some p) q) :
    BLaw (gul := gul) G AnySoft (runLCS2 env snd sup (Nomm.n7 p q)) env code sup (Nomm.n7 p q) := by
  rw [runLCS2_seven]
  exact seven_blaw (gul := gul) hc hp hq bp bq

end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec in
#print axioms blaw_seven
open Formalization.SkaModel.RunSpec in
#print axioms blaw_noCall
