import proofs.Sound.Run.RunHintStat
import proofs.Sound.Run.RunPairGoal

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%11 [tag h] q]` with a tag that keeps a frame

Hoon lines 4376 to 4388: a dynamic hint whose tag is in `$hint-dynamic`.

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
    rw [ite_eq_left hc] at h ⊢
    have h' : some (nex, s) = some (nex', s') := h
    cases h'
    exact ⟨rfl, rfl⟩
  · rcases pastIfL_cases snd nex nom region s s' nex' hd h with ⟨_, _, h1, h2⟩ | ⟨he, rfl, rfl⟩
    · exact (hc ⟨h1, h2⟩).elim
    · refine ⟨?_, rfl⟩
      unfold pastIfL
      rw [ite_eq_right hc]
      have hd' : (reS s).g.drop = false := hd
      simp [liftS, emit, oo, emir, setTag, hd', bind, StateT.bind, pure, StateT.pure, liftO, entNe, he]
      refine ⟨?_, ?_⟩
      · rfl
      · simp [pastS, tagS, emitS, reS, hd]

/-- The epilogue of a dynamic hint: `%hte` at a tag of the trace, `%hde` at a tag with a token. -/
abbrev dynEpi (tag toke : Nat) (body : Noun) : Pole :=
  match traceTag? tag with | some _ => Pole.hte | Option.none => Pole.hde tag toke body

/-- The prologue of a dynamic hint: `%htp` at a tag of the trace, `%hdp` at a tag with a token. -/
abbrev dynPro (tag toke : Nat) (body : Noun) : Pole :=
  match traceTag? tag with | some t => Pole.htp t toke body | Option.none => Pole.hdp tag toke body

theorem dynEpi_dst (tag toke : Nat) (body : Noun) : Opt.aliasDst (dynEpi tag toke body) = none := by
  unfold dynEpi; cases traceTag? tag <;> rfl

theorem dynPro_dst (tag toke : Nat) (body : Noun) : Opt.aliasDst (dynPro tag toke body) = none := by
  unfold dynPro; cases traceTag? tag <;> rfl

/-- The one register that the two ops of a dynamic hint name is the token. -/
theorem dynRegs (tag toke : Nat) (body : Noun) (x : Nat)
    (h : x ∈ Opt.poleRegs (dynEpi tag toke body) ∨ x ∈ Opt.poleRegs (dynPro tag toke body)) : x = toke := by
  unfold dynEpi dynPro at h
  revert h
  cases traceTag? tag <;> simp [Opt.poleRegs]

theorem dynEpi_ren (tag toke : Nat) (body : Noun) (u : Nat → Nat)
    (h : ∀ x ∈ Opt.poleRegs (dynEpi tag toke body), u x = x) : renPole u (dynEpi tag toke body) = dynEpi tag toke body := by
  unfold dynEpi at h ⊢
  revert h
  cases traceTag? tag with
  | none => intro h; simp [renPole, h toke (by simp [Opt.poleRegs])]
  | some t => intro _; rfl

theorem dynPro_ren (tag toke : Nat) (body : Noun) (u : Nat → Nat)
    (h : ∀ x ∈ Opt.poleRegs (dynPro tag toke body), u x = x) : renPole u (dynPro tag toke body) = dynPro tag toke body := by
  unfold dynPro at h ⊢
  revert h
  cases traceTag? tag <;> intro h <;> simp [renPole, h toke (by simp [Opt.poleRegs])]

/-- The model of `$` at `[%11 [tag h] q]` with `tag` in `$hint-dynamic` (Hoon lines 4376 to 4388), over the
runs `rh` of the hint formula and `rq` of the hinted formula, `mono` `|`. -/
def hintDynS (snd : Nomm → NeedOrd → Bool) (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat)
    (q : Nomm) (body : Noun) : CGoalL LS → List Nat → CMS TM (NextL LS) := fun goal region => do
  let nex ← liftS (simpleNextL goal)
  let nex ← liftS (pastIfL snd nex q region)
  let toke ← liftS (re)
  let epil ← liftS (emit ⟨[], [dynEpi tag toke body], Termin.hop nex.th⟩)
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← liftS (lazyBound nexFol1 region)
  let prol ← liftS (emit ⟨[], [dynPro tag toke body], Termin.hop nexFol2.th⟩)
  let nexToke ← rh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
  copyLS nexToke nexFol2.laz

/-- The same at `mono` `&`, in `CM`. -/
def hintDynR (snd : Nomm → NeedOrd → Bool) (rh rq : CGoalL LS → List Nat → CM TM (NextL LS)) (tag : Nat)
    (q : Nomm) (body : Noun) : CGoalL LS → List Nat → CM TM (NextL LS) := fun goal region => do
  let nex ← simpleNextL goal
  let nex ← pastIfL snd nex q region
  let toke ← re
  let epil ← emit ⟨[], [dynEpi tag toke body], Termin.hop nex.th⟩
  let nexFol1 ← rq (CGoalL.next nex.laz (jmp0 epil)) region
  let nexFol2 ← lazyBound nexFol1 region
  let prol ← emit ⟨[], [dynPro tag toke body], Termin.hop nexFol2.th⟩
  let nexToke ← rh (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
  copyL nexToke nexFol2.laz

set_option maxHeartbeats 3200000 in
/-- **(HINT-DYN)**: the dynamic hint that keeps a frame, toward a goal with a need, from the steps of its run.  The
product `c` of the hint formula is in the register `toke`; the prologue pushes `[tag c]` when the tag is one that the
trace keeps, the epilogue pops it; the hinted formula runs under that trace, as in Nock. -/
theorem dyn_core (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hen : EnvOK (gul := gul) env snd code)
    (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun)
    (hdy : hintDynamic tag = true)
    (hh : RunLawNGA ans gul (Ents E) pre rh env code h) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    {laz : Lazy LS} {th : Jmp} {region : List Nat} {sa s1 s2 s3 s4 s5 s6 sb : GenSf TM}
    {n1 nf nb nt nex : NextL LS} {epil prol : Nat}
    (hpa : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hg : Ents E sa laz)
    (hS : StatPre sa (CGoalL.next laz th) region)
    (h1 : liftS (pastIfL snd ⟨laz, th⟩ q region) sa = some (n1, s1))
    (h2 : liftS (emit ⟨[], [dynEpi tag s1.g.re body], Termin.hop n1.th⟩) (reS s1) = some (epil, s2))
    (h2q : rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3))
    (h3 : liftS (lazyBound nf region) s3 = some (nb, s4))
    (h5 : liftS (emit ⟨[], [dynPro tag s1.g.re body], Termin.hop nb.th⟩) s4 = some (prol, s5))
    (h6 : rh (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 prol)) region s5 = some (nt, s6))
    (h7 : liftS (copyL nt nb.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code (Nomm.n11d tag h q body) laz th sa sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨h1', hre1⟩ := pastIfL_re snd ⟨laz, th⟩ q region sa s1 n1 hok.nodrop h1
  rw [hre1] at h2 h5 h6
  have ok0 : StOK (reS sa) := StOK_re hok
  have P0 : PostN sa (reS sa) laz th region ⟨laz, th⟩ :=
    PostN.same region ok0 hG hS rfl (Nat.le_succ _) (fun _ => rfl) rfl rfl rfl rfl
  have G0 := P0.goalN
  have S0 : StatPre (reS sa) (CGoalL.next laz th) region := StatPre.of_next P0.norm P0.keys P0.lax P0.normB
  have g0 : Ents E (reS sa) laz := fun x hx => hE.mono sa _ x (hg x hx) rfl (fun _ _ => rfl)
  have hcT : HoonMap.get sa.g.cond sa.g.re = none := cond_none_of_ge hok (Nat.le_refl _)
  -- the new register `toke` is in no family
  have hnT : NoFam (reS sa) sa.g.re := fun o c hc hf => NoFam.of_ge hok (Nat.le_refl _) o c hc hf
  obtain ⟨hp5, PB, VB, gB, hbunt, EQB⟩ := bracket_core (gul := gul) env snd code hpre hE hen rq q hq (dynEpi tag sa.g.re body)
    (dynPro tag sa.g.re body) (dynEpi_dst _ _ _) (dynPro_dst _ _ _) (hpre.same (s := sa) (s' := reS sa) rfl hpa) ok0 G0 g0 S0
    (fun x hx => by
      rw [dynRegs tag sa.g.re body x (by first | exact Or.inl hx | exact Or.inr hx)]; exact ⟨Nat.lt_succ_self _, hcT⟩)
    (fun x hx => by
      rw [dynRegs tag sa.g.re body x (by first | exact Or.inl hx | exact Or.inr hx)]; exact ⟨Nat.lt_succ_self _, hcT⟩)
    (fun c hc => dynEpi_ren _ _ _ _ (fun x hx => unproxy_fix (hc x hx)))
    (fun c hc => dynPro_ren _ _ _ _ (fun x hx => unproxy_fix (hc x hx)))
    h1' h2 h2q h3 h5
    (fun _ x hx => by
      rw [dynRegs tag sa.g.re body x (by first | exact Or.inl hx | exact Or.inr hx)]; exact hnT)
    (fun _ x hx => by
      rw [dynRegs tag sa.g.re body x (by first | exact Or.inl hx | exact Or.inr hx)]; exact hnT)
  have PQ : PostNH sa s5 laz th region ⟨nb.laz, jmp0 prol⟩ := P0.thenX PB (fun x h => by
    have e : x = sa.g.re := by
      rcases h with h | h <;> first | exact dynRegs tag sa.g.re body x (Or.inl h) | exact dynRegs tag sa.g.re body x (Or.inr h)
    rw [e]; exact Nat.le_refl _) False (fun h => h.elim)
  -- the view clauses of the bracket from `sa`, in the form between two sides: the token joins the side at the
  -- step that makes it (`VwG.fresh`), then rides through the bracket; this is the rider-form argument of the
  -- pair's tail (`hQ` of `VwN.pairTail` with the need `ofSure (lazyReg toke)` riding)
  have VQ : Total.VwTodo → Total.VwG sa s5 laz.ents th.there (flattenNeed laz.sure.ned) nb.laz.ents prol
      (flattenNeed nb.laz.sure.ned ++ [sa.g.re]) := fun hT =>
    Total.VwG.freshThen (s := sa) (s' := reS sa) rfl rfl rfl rfl (Nat.le_refl _) (Nat.le_succ _)
      (fun ents y b j hb hj r hr hm => by
        have e := List.mem_singleton.1 hm
        subst e
        exact Nat.lt_irrefl _ (Total.viewE_args_lt hok hb hj hr))
      (fun r hr => by rw [List.mem_singleton.1 hr]; exact Nat.le_refl _)
      (VB hT [sa.g.re] (fun x hx => List.mem_singleton.2 (dynRegs tag sa.g.re body x (Or.inl hx)))
        (fun x hx => List.mem_singleton.2 (dynRegs tag sa.g.re body x (Or.inr hx)))
        (fun x hx => by
          rw [List.mem_singleton.1 hx]
          exact ⟨Nat.lt_succ_self _, fun hl => Nat.lt_irrefl _ (hG.regs _ hl)⟩))
      (fun F o c hc q hq _ hm => by
        have h1 := unproxy_lt hok (hok.soft.req o c hc q hq).1
        have h2 := List.mem_singleton.1 hm
        omega)
  have rT : ∀ r, r ∈ flattenNeed (lazyReg sa.g.re : Sure LS).ned → r = sa.g.re := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  have re5 : sa.g.re < s5.g.re := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) PB.re_le
  obtain ⟨hpb, PP, gb, EQT⟩ := pair_tailGoal (gul := gul) env code hpre hE rh h hh region PQ.toH VQ (surP := lazyReg sa.g.re)
    (fun r hr => by rw [rT r hr]; exact ⟨Nat.le_refl _, re5⟩)
    (by simp [lazyReg, flattenNeed])
    (fun r hr => by rw [rT r hr, PB.cond_old _ (Nat.lt_succ_self _)]; exact hcT)
    (fun r hr => by
      rw [rT r hr]
      exact PB.defs _ (Nat.lt_succ_self _) (fun hl => Nat.lt_irrefl _ (hG.regs _ hl))
        (NoDef.same (NoDef.of_ge hok (Nat.le_refl _)) rfl rfl rfl))
    (fun r hr hr' => by
      rw [rT r hr] at hr'
      rcases (PB.regs _ hr').1 with hx | hx
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hx)
      · exact Nat.lt_irrefl _ (hG.regs _ hx))
    trivial rfl trivial gB (rides_of_empty env.cod h _ (by rw [hbunt]; exact sureEmpty_bunt)) hp5 h6 h7 (fun _ => rfl)
    (fun hF r hr => by
      rw [rT r hr]
      obtain ⟨g0', _⟩ := P0.fam hF
      obtain ⟨_, fB⟩ := PB.fam g0'
      exact fB.noFam hnT (Nat.lt_succ_self _))
  refine ⟨hpb, PP, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hSome
  cases fuel with
  | zero => simp [nommF, nommA] at hSome
  | succ n =>
    have hn : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) =
        tbind (nommA libT gul ans n w.trace subj h) fun c =>
          nommA libT gul ans n (if stopTag tag then (tag, c) :: w.trace else w.trace) subj q := by
      simp only [nommA, nommStepA, tbind_ret]
    have hhd : hinted env.cod (Nomm.n11d tag h q body) = some true := by rw [hinted, hdy]; rfl
    have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr =>
      hasParts_hinted env.cod _ r.1 r.2.1 hhd (hR r hr)
    have hFh := hF.hintD
    rw [hn] at hSome
    have hSh : (nommA libT gul ans n w.trace subj h).isSome = true := by
      cases hx : nommA libT gul ans n w.trace subj h with
      | none => rw [hx] at hSome; cases hSome
      | some _ => rfl
    obtain ⟨fc, fP, hT⟩ := EQT w subj rs n f hW hN hRA hO.pred hFh.1
      (fun r hr => ridesOn_parts env.cod h r.1 r.2.1 (hH r hr)) hSh
    have hT' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj h with
          | some (Tone.zero c) => RunNexS (gul := gul) w s5 ⟨nb.laz, jmp0 prol⟩ subj fc
              (riders prol ((ofSure (lazyReg sa.g.re), c, fP) :: rs))
          | x => x) := hT
    cases hcv : nommA libT gul ans n w.trace subj h with
    | none => rw [hcv] at hSh; cases hSh
    | some tc =>
      rw [hcv] at hT' hSome
      cases tc with
      | one x =>
        refine ⟨f, ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
            | r => r)
        rw [hn, hcv]; exact hT'
      | two x =>
        refine ⟨f, ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f rs
            | r => r)
        rw [hn, hcv]; exact hT'
      | zero c =>
        have hSq : (nommA libT gul ans n (if stopTag tag then (tag, c) :: w.trace else w.trace) subj
            q).isSome = true := hSome
        have hWb : WOld w (reS sa)
            (laz :: (((ofSure (lazyReg sa.g.re), c, fP) :: rs : List Rider).map (·.1))) :=
          ⟨fun k x hk => Nat.lt_succ_of_lt (hW.store k x hk), fun e he => ⟨(hW.frames e he).1, fun r hr => by
            obtain ⟨a1, a2⟩ := (hW.frames e he).2 r hr
            refine ⟨Nat.lt_succ_of_lt a1, fun l hl => ?_⟩
            simp only [List.map_cons, List.mem_cons] at hl
            rcases hl with rfl | rfl | hl
            · exact a2 _ List.mem_cons_self
            · intro hx
              rw [lazyRegs_ofSure] at hx
              have := rT r hx; omega
            · exact a2 l (List.mem_cons_of_mem _ hl)⟩, by wold_good⟩
        have hNb : NeedsOK (reS sa) (((ofSure (lazyReg sa.g.re), c, fP) :: rs : List Rider).map (·.1)) :=
          fun l hl => by
            simp only [List.map_cons, List.mem_cons] at hl
            rcases hl with rfl | hl
            · refine ⟨fun r hr => ?_, fun e he => ?_⟩
              · rw [lazyRegs_ofSure] at hr; rw [rT r hr]; exact Nat.lt_succ_self _
              · cases he
            · exact ⟨fun r hr => Nat.lt_succ_of_lt ((hN l hl).1 r hr), (hN l hl).2⟩
        have hRAb : RidersApart ((laz, A 0, whole) :: (ofSure (lazyReg sa.g.re), c, fP) :: rs) := by
          obtain ⟨ha, hb⟩ := List.pairwise_cons.1 hRA
          refine List.pairwise_cons.2 ⟨fun b hb' x hx hx' => ?_,
            List.pairwise_cons.2 ⟨fun b hb' x hx hx' => ?_, hb⟩⟩
          · rcases List.mem_cons.1 hb' with rfl | hb'
            · have hx' : x ∈ lazyRegs (ofSure (lazyReg sa.g.re)) := hx'
              rw [lazyRegs_ofSure] at hx'
              have := rT x hx'; have := hG.regs x hx; omega
            · exact ha b hb' x hx hx'
          · have hx : x ∈ lazyRegs (ofSure (lazyReg sa.g.re)) := hx
            rw [lazyRegs_ofSure] at hx
            have := rT x hx
            have := (hN b.1 (List.mem_map.2 ⟨b, hb', rfl⟩)).1 x hx'; omega
        have hLAb : LabApart (reS sa) laz (ridersE ((ofSure (lazyReg sa.g.re), c, fP) :: rs) ++ w.frames) := by
          rw [ridersE_cons]
          exact hLA
        have hHb : ∀ r ∈ ((ofSure (lazyReg sa.g.re), c, fP) :: rs : List Rider),
            hasParts r.1.sure r.2.1 = true := fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact hasParts_lazyReg _ _
          · exact hH r hr
        have hRDb : ∀ m1 o, fills w.store (ridersS o ((ofSure (lazyReg sa.g.re), c, fP) :: rs)) = some m1 →
            read sa.g.re m1 = some c := fun m1 o hm => by
          rw [show ridersS o ((ofSure (lazyReg sa.g.re), c, fP) :: rs) =
              (⟨o, ⟨Need.this sa.g.re, HoonSet.empty⟩, c, fP⟩ : Req) :: ridersS o rs from rfl, fills_cons,
            fillReq_this] at hm
          have hm' : fills (HoonMap.put w.store sa.g.re (some c)) (ridersS o rs) = some m1 := hm
          have hgt := fills_get _ _ _ hm' sa.g.re (fun e he hx => by
            simp only [ridersS, List.mem_map] at he
            obtain ⟨r, hr, rfl⟩ := he
            have := (hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 sa.g.re (mem_lazyRegs.2 (Or.inl hx))
            exact Nat.lt_irrefl _ this)
          rw [read_congr hgt]; exact read_put _ _ _
        obtain ⟨f', hB⟩ := EQB w (fun t => if stopTag tag then (tag, c) :: t else t)
          (fun m => read sa.g.re m = some c) subj ((ofSure (lazyReg sa.g.re), c, fP) :: rs) n fc
          (fun m => by
            cases ht : traceTag? tag <;> simp [dynEpi, stopTag_eq, execPole, localPole, ht, popTrace])
          (fun m hm => by
            cases ht : traceTag? tag with
            | none => simp [dynPro, stopTag_eq, execPole, localPole, ht]
            | some t => simp [dynPro, stopTag_eq, execPole, localPole, ht, hm, toNat_of_traceTag? ht])
          hWb (by split <;> first | exact traceG_stop ‹_› hWb.good | exact hWb.good) hNb hRAb hLAb hO.pred
          hFh.2 hHb hRDb hSq
        have hT2 : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (RunS (gul := gul) w s5 (jmp0 prol) (about subj prol nb.laz fc ++
              riders prol ((ofSure (lazyReg sa.g.re), c, fP) :: rs))) := hT'
        rw [riders_cons] at hB
        have hB2 : RunSpec.blur (RunS (gul := gul) w s5 (jmp0 prol) (about subj prol nb.laz fc ++
              riders prol ((ofSure (lazyReg sa.g.re), c, fP) :: rs))) =
            RunSpec.blur (match nommA libT gul ans n (if stopTag tag then (tag, c) :: w.trace else w.trace)
                subj q with
              | some (Tone.zero v) => KS (gul := gul) w (reS sa) (CGoalL.next laz th) v f'
                  ((ofSure (lazyReg sa.g.re), c, fP) :: rs)
              | r => r) := hB
        have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) =
            nommA libT gul ans n (if stopTag tag then (tag, c) :: w.trace else w.trace) subj q := by
          rw [hn, hcv]; rfl
        refine ⟨f', ?_⟩
        show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n11d tag h q body) with
            | some (Tone.zero v) => KS (gul := gul) w sa (CGoalL.next laz th) v f' rs
            | r => r)
        rw [e2]
        refine hT2.trans (hB2.trans ?_)
        cases hqv : nommA libT gul ans n (if stopTag tag then (tag, c) :: w.trace else w.trace) subj q with
        | none => rfl
        | some tq =>
          cases tq with
          | one x => rfl
          | two x => rfl
          | zero v =>
            -- the register of the hint is new: nothing after the hint reads it
            show RunSpec.blur (KS (gul := gul) w (reS sa) (CGoalL.next laz th) v f'
              ((ofSure (lazyReg sa.g.re), c, fP) :: rs)) = RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) v f' rs)
            congr 1
            obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
            have hta : th = jmp0 th.there := by
              have ha := hG.th_args
              cases th with
              | mk a t => cases ha; rfl
            have no : HoonMap.get sa.sofp th.there = none := hok.not_label (by rw [hbt]; rfl)
            have z : labs sa (about c th.there (ofSure (lazyReg sa.g.re)) fP) = [] :=
              labs_nil_of (fun e he => by
                have he : e ∈ [(⟨th.there, lazyReg sa.g.re, c, fP⟩ : Req)] := he
                rw [List.mem_singleton.1 he]; exact no)
            have NG : NeedsOK sa (((laz, v, f') :: rs : List Rider).map (·.1)) := fun l hl => by
              simp only [List.map_cons, List.mem_cons] at hl
              rcases hl with rfl | hl
              · exact ⟨hG.regs, fun e he => (hG.ent e he).lt hok⟩
              · exact hN l hl
            have D := RunS_drop_rider (gul := gul) hok th.there ⟨bt, hbt, hpt⟩ hG.th_soft w (Need.this sa.g.re) c fP
              ((laz, v, f') :: rs) hW NG (fun r hr => by simp [flattenNeed] at hr; omega) rfl
            have SW := RunS_reqEq (gul := gul) (s := sa) w (jmp0 th.there)
              (riders_swap th.there laz v f' (ofSure (lazyReg sa.g.re)) c fP rs (fun x hx hx' => by
                rw [lazyRegs_ofSure] at hx'
                have := rT x hx'; have := hG.regs x hx; omega))
              (by simp only [riders_cons, labs_append, z, List.nil_append])
            have e1 : KS (gul := gul) w (reS sa) (CGoalL.next laz th) v f' ((ofSure (lazyReg sa.g.re), c, fP) :: rs) =
                RunS (gul := gul) w sa (jmp0 th.there)
                  (riders th.there ((laz, v, f') :: (ofSure (lazyReg sa.g.re), c, fP) :: rs)) := by
              rw [riders_cons, ← hta]; rfl
            have e3 : KS (gul := gul) w sa (CGoalL.next laz th) v f' rs =
                RunS (gul := gul) w sa (jmp0 th.there) (riders th.there ((laz, v, f') :: rs)) := by
              rw [riders_cons, ← hta]; rfl
            rw [e1, e3, SW]; exact D

/-- **(RUN) at the dynamic hint that keeps a frame toward a goal with a need, `mono` `|`.** -/
theorem dyn_nextS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    (rh rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun)
    (hdy : hintDynamic tag = true) (hh : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rh env code h)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) rq env code q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (hintDynS snd rh rq tag q body) env code (Nomm.n11d tag h q body) := by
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
    ((copyLS_noSofp (D := fun _ => False) nt nb.laz).toLift h7)

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem dyn_nextH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hen : EnvOK (gul := gul) env snd code)
    (rh rq : CGoalL LS → List Nat → CM TM (NextL LS)) (tag : Nat) (h q : Nomm) (body : Noun)
    (hdy : hintDynamic tag = true)
    (hh : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rh g r)) env code h)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code q) :
    RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (hintDynR snd rh rq tag q body g r)) env code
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
theorem runLCS2_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = true) :
    (runLCS2 env snd (Nomm.n11d tag hh q body) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      hintDynS snd (runLCS2 env snd hh) (runLCS2 env snd q) tag q body := by
  funext goal region
  rw [runLCS2, h]
  rfl

/-- The same at `mono` `&`. -/
theorem runH_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (tag : Nat)
    (hh q : Nomm) (body : Noun) (h : hintDynamic tag = true) :
    runH env snd (Nomm.n11d tag hh q body) = fun goal region =>
      liftS (hintDynR snd (runLCHR env snd true hh) (runLCHR env snd true q) tag q body goal region) := by
  funext goal region
  simp only [runH, runLCHR, runLCHG]
  rw [runLCX, h]
  rfl

/-- **The law of `[%11 [tag h] q]` with `tag` in `$hint-dynamic`, `mono` `|`**, whatever soft calls are open, in every
class of needs given entry by entry: from the laws of `h` and `q`.  Of `env` it takes (SOUND) only (`EnvOK`), for the
sure part that `+past-if` leaves at the epilogue. -/
theorem law_hintDyn (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hdy : hintDynamic tag = true)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd hh) env code hh)
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd q) env code q) :
    LawA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd (Nomm.n11d tag hh q body)) env code
      (Nomm.n11d tag hh q body) := by
  rw [runLCS2_hintDyn env snd tag hh q body hdy]
  have hn := dyn_nextS (gul := gul) env snd code hE hen _ _ tag hh q body hdy hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold hintDynS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextL (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

/-- **The same at `mono` `&`**, from a state with no soft call open. -/
theorem law_hintDyn_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hen : EnvOK (gul := gul) env snd code) (tag : Nat) (hh q : Nomm) (body : Noun)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) (hdy : hintDynamic tag = true)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd hh) env code hh)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd q) env code q) :
    LawA ans gul (Ents E) SoftNone (runH env snd (Nomm.n11d tag hh q body)) env code (Nomm.n11d tag hh q body) := by
  rw [runH_hintDyn env snd tag hh q body hdy]
  have hn := dyn_nextH (gul := gul) env snd code hE hen (runLCHR env snd true hh) (runLCHR env snd true q) tag hh q
    body hdy hp.next hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none (fun goal region sa r h => ?_) hn, hn⟩
  have h : liftS (hintDynR snd (runLCHR env snd true hh) (runLCHR env snd true q) tag q body goal region)
      sa = some r := h
  unfold hintDynR at h
  obtain ⟨nz, s1, hsn, h⟩ := liftS_bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show liftS (simpleNextL (CGoalL.next nz.laz nz.th) >>= _) s1 = some r
  rw [liftS_bind, cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

end Formalization.SkaModel.RunSpec
