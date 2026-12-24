import lemmas.RunS.RunHintDyn

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%11 [tag h] q]` without a frame, with a hint formula that may crash

Track RN1, round of 2026-12-16 (Fable).  Form 3 of SPEC-CASES 6.0, Hoon lines 4284 to 4288: a dynamic hint
whose tag is not in `$hint-dynamic` and whose formula `h` is not accepted by `+safe-nomm`.

```
=^  nex-fol  gen  $(nomm q.nomm)
=^  nex-fol  gen  (past nex-fol q.p.nomm)
=^  nex-toke  gen  $(nomm q.p.nomm, goal [%next *need-lazy then.nex-fol])
(copy nex-toke laz.nex-fol)
```

The run does not start with `+simple-next`: `q` runs toward the goal as it is, `%done` and `%pick` too.  So the
case has the shape of `[%7 p q]` (`RunSeven.lean`): the law of `q` toward the goal, then one step from the
`next` that `q` handed back (`drop_tail`): `+past`, the run of `h` toward the empty need, `+copy`.  The step is
`pair_tailGoal` with an empty sure need; the rider of the empty need does nothing and is dropped.

Contents: `drop_tail`, `drop_eq`, `hintDropS`, `hintDropR`, `drop_coreN`, `drop_coreF`, the four laws of the
two modes, `runLCS2_hintDrop`, `runH_hintDrop`, `law_hintDrop`, `law_hintDrop_H`.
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

set_option maxHeartbeats 1600000 in
/-- **From a `next` `nq`: `+past` for `h`, the run of `h` toward the empty need and the target, `+copy`.**
What is handed back is what a call toward `nq` hands back; with a product of `h` the code goes on as from
`nq`, about the same noun: the product is dropped. -/
theorem drop_tail (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rh : CGoalL LS → List Nat → CMS TM (NextL LS)) (h : Nomm)
    (hh : RunLawNGA ans gul (Ents E) pre rh env code sup h) {region : List Nat}
    {s1 s5 s6 sb : GenSf TM} {nq nf nt nex : NextL LS}
    (hp1 : pre s1) (ok1 : StOK s1) (G1 : GoalN s1 nq.laz nq.th) (g1 : Ents E s1 nq.laz)
    (S1 : StatPre s1 (CGoalL.next nq.laz nq.th) region)
    (h5 : liftS (pastL env.cod nq h region) s1 = some (nf, s5))
    (h6 : rh (CGoalL.next (ofSure Sure.bunt) nf.th) region s5 = some (nt, s6))
    (h7 : liftS (copyL nt nf.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN s1 sb nq.laz nq.th region nex ∧ Ents E sb nex.laz ∧
    (∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
      WOld w s1 (nq.laz :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) →
      RidersApart ((nq.laz, A 0, whole) :: rs) →
      OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup h subj →
      (∀ x ∈ rs, ridesOn env.cod h x.1 x.2.1 = true) →
      (nommA libT gul ans fuel w.trace subj h).isSome = true →
      ∃ fc, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj h with
          | some (Tone.zero _) => RunNexS (gul := gul) w s1 nq subj fc (riders nq.th.there rs)
          | x => x)) := by
  have key : ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider),
      WOld w s1 (nq.laz :: rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) →
      RidersApart ((nq.laz, A 0, whole) :: rs) →
      RunNexS (gul := gul) w s5 nf v f (riders nf.th.there rs) = RunNexS (gul := gul) w s1 nq v f (riders nq.th.there rs) := by
    rcases pastL_cases env.cod nq h region s1 s5 nf ok1.nodrop h5 with ⟨e1, e2, _⟩ | ⟨_, _, e2, e1⟩
    · subst e1; subst e2
      intro σ w v f rs _ _ _; rfl
    · subst e1; subst e2
      intro σ w v f rs hW hN hRA
      obtain ⟨bk, hbk, hpar⟩ := G1.th_blk
      exact RunNexS_past (gul := gul) ok1 nq region G1.th_args hbk hpar w v f rs (fun q hq => (G1.ent q hq).lt ok1)
        (hN.ridersE_lt ok1) (fun q hq => (hW.frames q hq).1) (List.pairwise_cons.1 hRA).2
        (fun r hr x hx hx' => (List.pairwise_cons.1 hRA).1 r hr x hx' (mem_lazyRegs.2 (Or.inl hx)))
  have P0 : PostN s1 s1 nq.laz nq.th region ⟨nq.laz, nq.th⟩ :=
    PostN.same region ok1 G1 S1 rfl (Nat.le_refl _) (fun _ => rfl) rfl rfl rfl rfl
  obtain ⟨P5, _, g5, hride, hso, _⟩ := past_thenN (gul := gul) (env := env) (code := code) (sup := none)
    (nm := Nomm.n0 1) hE h ok1 P0 (RunEqNA.id (ans := default) env code s1 nq.laz nq.th) g1 h5
  have hp5 : pre s5 := hpre.same hso hp1
  obtain ⟨hpb, PP, gb, EQT⟩ := pair_tailGoal (gul := gul) env code hpre hE rh h hh region P5.toH
    -- the operand is a whole call (`+past`, or nothing) and the need of the pair asks nothing: its view as it is
    (fun hT => by
      have h := (P5.vw trivial hT ok1 G1).toG
      have e : flattenNeed nf.laz.sure.ned ++ flattenNeed (Sure.bunt : Sure LS).ned = flattenNeed nf.laz.sure.ned :=
        List.append_nil _
      rw [e]
      exact h) (surP := Sure.bunt)
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    (by simp [Sure.bunt, flattenNeed])
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    (fun r hr => by simp [Sure.bunt, flattenNeed] at hr)
    trivial rfl trivial g5 hride hp5 h6 h7 (fun _ => rfl)
    (fun _ r hr => by simp [Sure.bunt, flattenNeed] at hr)
  refine ⟨hpb, PP, gb, ?_⟩
  intro σ w subj rs fuel f hW hN hRA hO hF hR hSome
  obtain ⟨fc, fP, hT⟩ := EQT w subj rs fuel f hW hN hRA hO hF hR hSome
  refine ⟨fc, ?_⟩
  have hT' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans fuel w.trace subj h with
        | some (Tone.zero c) => RunNexS (gul := gul) w s5 nf subj fc (riders nf.th.there ((ofSure Sure.bunt, c, fP) :: rs))
        | x => x) := hT
  rw [hT']
  cases hcv : nommA libT gul ans fuel w.trace subj h with
  | none => rfl
  | some tc =>
    cases tc with
    | one x => rfl
    | two x => rfl
    | zero c =>
      show RunSpec.blur (RunNexS (gul := gul) w s5 nf subj fc (riders nf.th.there ((ofSure Sure.bunt, c, fP) :: rs))) =
        RunSpec.blur (RunNexS (gul := gul) w s1 nq subj fc (riders nq.th.there rs))
      congr 1
      refine Eq.trans ?_ (key w subj fc rs hW hN hRA)
      -- the rider of the empty need does nothing
      obtain ⟨bk, hbk, hpar⟩ := P5.goalN.th_blk
      have no : HoonMap.get s5.sofp nf.th.there = none := P5.ok.not_label (by rw [hbk]; rfl)
      have hB : ∀ m, fillReq m (⟨nf.th.there, Sure.bunt, c, fP⟩ : Req) = some m :=
        fun m => fillReq_empty m _ _ c fP sureEmpty_bunt
      have z : labs s5 [(⟨nf.th.there, Sure.bunt, c, fP⟩ : Req)] = [] :=
        labs_nil_of (fun q hq => by rw [List.mem_singleton.1 hq]; exact no)
      show RunS (gul := gul) w s5 nf.th (about subj nf.th.there nf.laz fc ++
          riders nf.th.there ((ofSure Sure.bunt, c, fP) :: rs)) =
        RunS (gul := gul) w s5 nf.th (about subj nf.th.there nf.laz fc ++ riders nf.th.there rs)
      rw [riders_cons]
      refine RunS_reqEq w _
        (L := about subj nf.th.there nf.laz fc ++
          ([⟨nf.th.there, Sure.bunt, c, fP⟩] ++ riders nf.th.there rs))
        ((ReqEq.refl _).append (ReqEq.drop_nop _ _ hB)) ?_
      simp only [labs_append, z, List.nil_append]
      rfl

/-- (RUN) of the hint from the equation of `drop_tail` and (RUN) of `q`, toward any goal. -/
theorem drop_eq (w : World σ) (code : Bell → Option Nomm) (n : Nat) (sa s1 sb : GenSf TM) (tag : Nat)
    (h q : Nomm) (body : Noun) (hd : hintDynamic tag = false)
    (goal : CGoalL LS) (nq nex : NextL LS) (subj : Noun) (f : Form) (rs : List Rider)
    (hS : (nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body)).isSome = true)
    (hp : (nommA libT gul ans n w.trace subj h).isSome = true →
      ∃ fc, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj h with
          | some (Tone.zero _) => RunNexS (gul := gul) w s1 nq subj fc (riders nq.th.there rs)
          | x => x) ∧
      ((nommA libT gul ans n w.trace subj q).isSome = true →
        ∃ f', (eqRUNSA ans gul w code n sa s1 q goal nq subj fc f' rs).blur.holds)) :
    ∃ f', (eqRUNSA ans gul w code (n + 1) sa sb (Nomm.n11d tag h q body) goal nex subj f f' rs).blur.holds := by
  have hn : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) =
      tbind (nommA libT gul ans n w.trace subj h) fun _ => nommA libT gul ans n w.trace subj q := by
    simp only [nommA, nommStepA, tbind_ret, stopTag_dynamic hd, Bool.false_eq_true, if_false]
  have hSh : (nommA libT gul ans n w.trace subj h).isSome = true := by
    cases hpv : nommA libT gul ans n w.trace subj h with
    | none => rw [hn, hpv] at hS; cases hS
    | some _ => rfl
  obtain ⟨fc, hpE, hqE0⟩ := hp hSh
  cases hpv : nommA libT gul ans n w.trace subj h with
  | none => rw [hpv] at hSh; cases hSh
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | zero c =>
      have e7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) =
          nommA libT gul ans n w.trace subj q := by rw [hn, hpv]; rfl
      rw [e7] at hS
      obtain ⟨f', hqE⟩ := hqE0 hS
      refine ⟨f', ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f' rs
          | r => r)
      rw [e7]
      exact hpE.trans hqE
    | one x =>
      have e7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) = some (Tone.one x) := by
        rw [hn, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f rs
          | r => r)
      rw [e7]
      exact hpE
    | two x =>
      have e7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) = some (Tone.two x) := by
        rw [hn, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f rs
          | r => r)
      rw [e7]
      exact hpE

/-- The model of `$` at `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `h` not safe (Hoon lines 4284
to 4288), over the runs `rh` of the hint formula and `rq` of the hinted formula, `mono` `|`. -/
def hintDropS (cod : Bell → Option Bool) (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (h : Nomm) :
    CGoalL LS → List Nat → CMS TM (NextL LS) := fun goal region => do
  let nexFol ← rq goal region
  let nexFol ← liftS (pastL cod nexFol h region)
  let nexToke ← rh (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
  copyLS nexToke nexFol.laz

/-- The same at `mono` `&`, in `CM`. -/
def hintDropR (cod : Bell → Option Bool) (rh rq : CGoalL LS → List Nat → CM TM (NextL LS)) (h : Nomm) :
    CGoalL LS → List Nat → CM TM (NextL LS) := fun goal region => do
  let nexFol ← rq goal region
  let nexFol ← pastL cod nexFol h region
  let nexToke ← rh (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
  copyL nexToke nexFol.laz

/-- **(HINT-DROP)** (SPEC-CASES 6.3) toward a goal with a need, from the steps of the run. -/
theorem drop_coreN (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun)
    (hd : hintDynamic tag = false)
    (hh : RunLawNGA ans gul (Ents E) pre rh env code sup h) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s5 s6 sb : GenSf TM} {nq nf nt nex : NextL LS}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (hrq : rq (CGoalL.next laz th) region sa = some (nq, s1))
    (h5 : liftS (pastL env.cod nq h region) s1 = some (nf, s5))
    (h6 : rh (CGoalL.next (ofSure Sure.bunt) nf.th) region s5 = some (nt, s6))
    (h7 : liftS (copyL nt nf.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code sup (Nomm.n11d tag h q body) laz th sa sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨hp1, Pq, Eq, g1⟩ := hq laz th region sa s1 nq hrq hpa hok hG hg hS
  obtain ⟨hpb, Pp, gb, ET⟩ := drop_tail (gul := gul) env code hpre hE rh h hh hp1 Pq.ok Pq.goalN g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB) h5 h6 h7
  refine ⟨hpb, Pq.then Pp, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hSome
  cases fuel with
  | zero => simp [nommF, nommA] at hSome
  | succ n =>
    have hW1 := WOld.post Pq hW
    have hN1 := NeedsOK.post Pq hN
    have hA1 := RidersApart.post Pq hN hRA (A 0) whole
    have hFh := hF.1.hintD
    have hh' := hinted_hintD env.cod tag h q body
    refine drop_eq w code n sa s1 sb tag h q body hd (CGoalL.next laz th) nq nex subj f rs hSome ?_
    intro hSh
    obtain ⟨fc, hE1⟩ := ET w subj rs n f hW1 hN1 hA1 hO.pred ⟨hFh.1, hF.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun e => (hh' e).1) (hR r hr)) hSh
    exact ⟨fc, hE1, fun hSq => Eq w subj rs n fc hW hN hRA hLA hO.pred ⟨hFh.2, hF.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun e => (hh' e).2) (hR r hr)) hSq⟩

/-- **(HINT-DROP) toward a goal without a need** (`%done`, `%pick`), from the steps of the run. -/
theorem drop_coreF (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun)
    (hd : hintDynamic tag = false)
    (hh : RunLawNGA ans gul (Ents E) pre rh env code sup h) (hq : RunLawGA ans gul (Ents E) pre rq env code sup q)
    {goal : CGoalL LS} {region : List Nat} {sa s1 s5 s6 sb : GenSf TM} {nq nf nt nex : NextL LS}
    (hflat : Flat goal) (hpa : pre sa) (hok : StOK sa) (hG : GoalOK sa goal) (hS : StatPre sa goal region)
    (hrq : rq goal region sa = some (nq, s1))
    (h5 : liftS (pastL env.cod nq h region) s1 = some (nf, s5))
    (h6 : rh (CGoalL.next (ofSure Sure.bunt) nf.th) region s5 = some (nt, s6))
    (h7 : liftS (copyL nt nf.laz) s6 = some (nex, sb)) :
    pre sb ∧ Post sa sb goal region nex ∧
      RunEqA ans gul env code sup (Nomm.n11d tag h q body) goal sa sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨hp1, Pq, Eq, g1⟩ := hq goal region sa s1 nq hrq hflat hpa hok hG hS
  obtain ⟨hpb, Pp, gb, ET⟩ := drop_tail (gul := gul) env code hpre hE rh h hh hp1 Pq.ok (Pq.goalN hok hG) g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB) h5 h6 h7
  refine ⟨hpb, Pq.then Pp, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hSome
  cases fuel with
  | zero => simp [nommF, nommA] at hSome
  | succ n =>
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
    have hFh := hF.1.hintD
    have hh' := hinted_hintD env.cod tag h q body
    refine drop_eq w code n sa s1 sb tag h q body hd goal nq nex subj f rs hSome ?_
    intro hSh
    obtain ⟨fc, hE1⟩ := ET w subj rs n f hW1 hN1 hA1 hO.pred ⟨hFh.1, hF.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun e => (hh' e).1) (hR r hr)) hSh
    exact ⟨fc, hE1, fun hSq => Eq w subj rs n fc hW hN hRA hD hO.pred ⟨hFh.2, hF.2⟩
      (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun e => (hh' e).2) (hR r hr)) hSq⟩

/-- The model of `$` at a hint without a frame whose formula is not safe, `mono` `|`. -/
theorem runLCS2_hintDrop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = false) (hs : safeNomm hh = false) :
    (runLCS2 env snd sup (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintDropS env.cod (runLCS2 env snd sup hh) (runLCS2 env snd sup q) hh := by
  funext goal region
  rw [runLCS2, h]
  simp only [Bool.not_false, if_true, hs, Bool.false_eq_true, if_false]
  rfl

/-- The same at `mono` `&`. -/
theorem runH_hintDrop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = false) (hs : safeNomm hh = false) :
    runH env snd sup (Nomm.n11d tag hh q body) = fun goal region =>
      liftS (hintDropR env.cod (runLCHR env snd true sup hh) (runLCHR env snd true sup q) hh goal region) := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, h]
  simp only [Bool.not_false, if_true, hs, Bool.false_eq_true, if_false]
  rfl

/-- **The law of `[%11 [tag h] q]` with `tag` not in `$hint-dynamic` and `h` not safe, `mono` `|`** (form 3
of SPEC-CASES 6.0), whatever soft calls are open, in every class of needs given entry by entry: from the laws
of `h` and `q`, with no premise about `env`. -/
theorem law_hintDrop (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hd : hintDynamic tag = false) (hs : safeNomm hh = false)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup hh) env code sup hh)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n11d tag hh q body)) env code sup
      (Nomm.n11d tag hh q body) := by
  rw [runLCS2_hintDrop env snd sup tag hh q body hd hs]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hS => ?_⟩
  · unfold hintDropS at hr
    obtain ⟨nq, s1, hrq, hr⟩ := bind_some hr
    obtain ⟨nf, s5, h5, hr⟩ := bind_some hr
    obtain ⟨nt, s6, h6, h7⟩ := bind_some hr
    exact drop_coreF (gul := gul) env code PreOK.envIf hE _ _ tag hh q body hd hp.next hq.flat hflat hps hok hG hst hrq h5 h6
      ((twin_copyLS (D := fun _ => False) nt nf.laz).toLift h7)
  · unfold hintDropS at hr
    obtain ⟨nq, s1, hrq, hr⟩ := bind_some hr
    obtain ⟨nf, s5, h5, hr⟩ := bind_some hr
    obtain ⟨nt, s6, h6, h7⟩ := bind_some hr
    exact drop_coreN (gul := gul) env code PreOK.envIf hE _ _ tag hh q body hd hp.next hq.next hps hok hG hg hS hrq h5 h6
      ((twin_copyLS (D := fun _ => False) nt nf.laz).toLift h7)

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem law_hintDrop_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hd : hintDynamic tag = false) (hs : safeNomm hh = false)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd sup hh) env code sup hh)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q) :
    LawA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n11d tag hh q body)) env code sup (Nomm.n11d tag hh q body) := by
  rw [runH_hintDrop env snd sup tag hh q body hd hs]
  refine ⟨fun goal region sa sb nex hr hflat hps hok hG hst => ?_,
    fun laz th region sa sb nex hr hps hok hG hg hS => ?_⟩
  · have hr : liftS (hintDropR env.cod (runLCHR env snd true sup hh) (runLCHR env snd true sup q) hh goal
        region) sa = some (nex, sb) := hr
    unfold hintDropR at hr
    obtain ⟨nq, s1, hrq, hr⟩ := liftS_bind_some hr
    obtain ⟨nf, s5, h5, hr⟩ := liftS_bind_some hr
    obtain ⟨nt, s6, h6, h7⟩ := liftS_bind_some hr
    exact drop_coreF (gul := gul) env code PreOK.none hE (fun g r => liftS (runLCHR env snd true sup hh g r))
      (fun g r => liftS (runLCHR env snd true sup q g r)) tag hh q body hd hp.next hq.flat hflat hps hok hG hst
      hrq h5 h6 h7
  · have hr : liftS (hintDropR env.cod (runLCHR env snd true sup hh) (runLCHR env snd true sup q) hh
        (CGoalL.next laz th) region) sa = some (nex, sb) := hr
    unfold hintDropR at hr
    obtain ⟨nq, s1, hrq, hr⟩ := liftS_bind_some hr
    obtain ⟨nf, s5, h5, hr⟩ := liftS_bind_some hr
    obtain ⟨nt, s6, h6, h7⟩ := liftS_bind_some hr
    exact drop_coreN (gul := gul) env code PreOK.none hE (fun g r => liftS (runLCHR env snd true sup hh g r))
      (fun g r => liftS (runLCHR env snd true sup q g r)) tag hh q body hd hp.next hq.next hps hok hG hg hS
      hrq h5 h6 h7

end Formalization.SkaModel.RunSpec
