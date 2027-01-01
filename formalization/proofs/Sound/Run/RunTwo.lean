import proofs.Sound.Run.RunDoneNext
import proofs.Sound.Run.RunNok

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at the indirect call `[%2 p q ~]` (Hoon lines 4634 to 4651)

```
?~  info.n
  =^  nex=next  gen  (simple-next goal)
  =^  [out=@uwoo pro=@uvre]  gen  (kerf nex)
  =^  r-sub  gen  re
  =^  r-fol  gen  re
  =^  o  gen  (emit ~ ~[[%nok r-sub r-fol pro]] %hop ~ out)
  =^  nex-fol  gen  $(n q.n, goal [%next this+r-fol ~ o])
  =.  nex-fol  (past nex-fol p.n)
  =^  nex-sub  gen  $(n p.n, goal [%next this+r-sub ~ then.nex-fol])
  (copy nex-sub what.nex-fol)
```

The law is composed of laws that are proved once each:

* `+simple-next` is the model of `[%0 1]` (`zeroRun 1`), so a case that begins with it has its law toward the
  goals without a need from its law toward the goals with a need (`flat_of_simpleM`, with `zero_flat` and the law of
  `+done-next`; `flat_of_simple` at `mono` `&`).  Every
  later case that begins with `+simple-next` takes the same step.
* `+kerf` in front of a case toward the one register (`kerf_lawS`, `kerf_mid`, `kerf_thenS`).
* The block of the indirect call ((NOK), `nok_block` of `RunNok.lean`), the oracle answering as `+mink`
  (the clause of the indirect call) and `minkF_trace`.
* `q` toward the register of the formula, `+past` (`past_thenN`), `p` toward the register of the subject with the
  need of `q` riding, `+copy` (`pair_tail` of `RunPair.lean`).

The case is never a tail call, and it asks nothing of `env` or of the mode: `two_core` is one proof
for `mono` `|` and `mono` `&`, which differ in `+kerf` (reading `sofp.gen` or not) and in the monad.

Contents: `annot_two`, `after_simple`, `flat_of_simpleM`, `flat_of_simple`, `done_of_next`, `law_of_simple`, `law_zero`, `nok_ext`, `two_core`, `two_after_kerf`, `two_nextS`, `two_nextH`,
`law_two_none`, `law_two_none_H`.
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

/-! ## 1. The annotation, and the riders of an indirect call -/

/-- `Fits` of an indirect call gives `Fits` of its two parts, on the same subjects. -/
theorem annot_two {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n2 p q none →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) := by
  induction h with
  | indirect hb hc => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩⟩
  | bare _ => intro e; cases e; exact ⟨⟨_, Annot.n0⟩, ⟨_, Annot.n1⟩⟩
  | bareLit _ _ => intro e; cases e; exact ⟨⟨_, Annot.n1⟩, ⟨_, Annot.n1⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of an indirect call gives `Fits` of its two parts on the same subject. -/
theorem Fits.two {code : Bell → Option Nomm} {p q : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n2 p q none) subj) : Fits (gul := gul) code p subj ∧ Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAp⟩, _, hAq⟩ := annot_two hA rfl
  have hF' : FolAt (gul := gul) code p subj ∧ FolAt (gul := gul) code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

/-- Every noun fits `[%0 ax]`: it holds no call. -/
theorem Fits.simple (code : Bell → Option Nomm) (ax : Nat) (v : Noun) : Fits (gul := gul) code (Nomm.n0 ax) v :=
  ⟨⟨fun _ => True, _, Annot.n0, trivial⟩, by simp only [FolAt]⟩

/-- `+hinted` is true of an indirect call, so a need that rides on one is about a noun that has every part that
its sure part names. -/
theorem hasParts_two (cod : Bell → Option Bool) (p q : Nomm) (l : Lazy LS) (v : Noun)
    (h : ridesOn cod (Nomm.n2 p q none) l v = true) : hasParts l.sure v = true := by
  have hh : hinted cod (Nomm.n2 p q none) = some true := rfl
  simp only [ridesOn, hh, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact h
  · cases h

theorem ridesOn_parts (cod : Bell → Option Bool) (nm : Nomm) (l : Lazy LS) (v : Noun)
    (h : hasParts l.sure v = true) : ridesOn cod nm l v = true := by
  unfold ridesOn
  rw [h]; rfl

theorem hasParts_lazyReg (r : Nat) (v : Noun) : hasParts (lazyReg r : Sure LS) v = true := by
  unfold hasParts
  rw [show (lazyReg r : Sure LS) = ⟨Need.this r, HoonSet.empty⟩ from rfl, fillReq_this]
  rfl

theorem liftS_bind_some {α β : Type} {x : CM TM α} {f : α → CM TM β} {s : GenSf TM} {r : β × GenSf TM}
    (h : liftS (x >>= f) s = some r) : ∃ a s', liftS x s = some (a, s') ∧ liftS (f a) s' = some r := by
  rw [liftS_bind] at h
  exact bind_some h

/-! ## 2. A case that begins with `+simple-next` -/

set_option maxHeartbeats 800000 in
/-- **A run behind `+simple-next`**: from the law of `[%0 1]` at the goal (what `+simple-next` does, with the block
that it emits and the need that it hands back) and the law of the run toward that need, the law of the run. -/
theorem after_simple {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    {mine : Rets} {goal : CGoalL LS} {region : List Nat} {sa s1 sb : GenSf TM} {nz nex : NextL LS}
    (hn : RunLawNGA ans gul G pre run env code nm)
    (hrn : run (CGoalL.next nz.laz nz.th) region s1 = some (nex, sb)) (hok : StOK sa) (hG : GoalOK sa goal)
    (h1 : pre s1 ∧ Post sa s1 goal region nz ∧ RunEqA ans gul env code (Nomm.n0 1) goal sa s1 nz mine ∧ G s1 nz.laz) :
    pre sb ∧ Post sa sb goal region nex ∧ RunEqA ans gul env code nm goal sa sb nex mine ∧ G sb nex.laz := by
  obtain ⟨hpre1, Pq, Eq, g1⟩ := h1
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hn nz.laz nz.th region s1 sb nex hrn hpre1 Pq.ok (Pq.goalN hok hG) g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  refine ⟨hpreb, Pq.then Pp, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  have hW1 : WOld w s1 (nz.laz :: rs.map (·.1)) :=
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
  have hA1 : RidersApart ((nz.laz, A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
      have := (Pq.regs x hx).1; omega, hRA⟩
  have hL1 : LabApart s1 nz.laz (ridersE rs ++ w.frames) := fun e he _ x hx hxe => by
    have h1 := (Pq.ent e he).1
    rcases List.mem_append.1 hx with hx | hx
    · have := hN.ridersE_lt hok x hx; omega
    · have := (hW.frames x hx).1; omega
  obtain ⟨f1, hpE0⟩ := Ep w subj rs fuel f hW1 hN1 hA1 hL1 hO hF hR hS
  have hpE : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
        | some (Tone.zero v) => RunNexS (gul := gul) w s1 nz v f1 (riders nz.th.there rs)
        | r => r) := hpE0
  cases hv : nommA libT gul ans fuel w.trace subj nm with
  | none => rw [hv] at hS; cases hS
  | some tp =>
    rw [hv] at hpE
    cases tp with
    | zero v =>
      have hz1 : nommA libT gul ans 1 w.trace v (Nomm.n0 1) = some (Tone.zero v) :=
        nommA_zero_some ans gul 0 w.trace v v 1 (slot?_one v)
      obtain ⟨f', hqE0⟩ := Eq w v rs 1 f1 hW hN hRA hD (hO.one hv) (Fits.simple code 1 v)
        (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
      have hqE : RunSpec.blur (RunNexS (gul := gul) w s1 nz v f1 (riders nz.th.there rs)) =
          RunSpec.blur (match nommA libT gul ans 1 w.trace v (Nomm.n0 1) with
            | some (Tone.zero u) => KS (gul := gul) w sa goal u f' rs (mine := mine)
            | r => r) := hqE0
      rw [hz1] at hqE
      refine ⟨f', ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f' rs (mine := mine)
          | r => r)
      rw [hv]
      exact hpE.trans hqE
    | one x =>
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f rs (mine := mine)
          | r => r)
      rw [hv]
      exact hpE
    | two x =>
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f rs (mine := mine)
          | r => r)
      rw [hv]
      exact hpE

/-- **The law of `+simple-next`** of a function that returns in the shape `mine`, toward the goals without a need, as
the case `[%0 1]`: `zero_flat`, and at `%done` with a pair `doneNext_law`. -/
theorem simpleM_flat {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) (env : CallEnv) (code : Bell → Option Nomm) (mine : Rets) :
    RunLawGA ans gul G pre (fun g _ => liftS (simpleNextM mine g)) env code (Nomm.n0 1) mine := by
  intro goal region sa s1 nz hsn hflat hps hok hG hst
  replace hsn : liftS (simpleNextM mine goal) sa = some (nz, s1) := hsn
  by_cases hm : goal = CGoalL.done → mine = Rets.one
  · rw [simpleNextM_eq hm] at hsn
    have hz : zeroRun 1 goal sa = some (nz, s1) := by
      unfold zeroRun
      rw [ite_eq_right (by decide), cms_bind_some _ hsn, ite_eq_left rfl]
      rfl
    exact flat_mine hm (zero_flat (gul := gul) hG0 hpre env code 1 goal region sa s1 nz hz hflat hps hok hG hst)
  · obtain ⟨rfl, hm'⟩ := Classical.not_imp.1 hm
    exact doneNext_law hG0 hpre env code mine hm' region sa s1 nz hsn hps hok hst

/-- **A case that begins with `+simple-next`** **has its law toward the goals without a need
from its law toward the goals with a need.**  `+simple-next` is the model of `[%0 1]`: toward `%done` and `%pick`
it emits the block that returns or branches on one new register and hands back the need of that register, and
the case goes on as toward that need.  At `%done` of a function that returns its product in parts (`mine` is a pair)
the block is that of `+done-next` (`doneNext_law`).  The premise `hrun` says that the run begins with `+simple-next`
and goes on as the run toward what it handed back. -/
theorem flat_of_simpleM {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} {mine : Rets}
    (hrun : ∀ goal region sa r, run goal region sa = some r →
      ∃ nz s1, liftS (simpleNextM mine goal) sa = some (nz, s1) ∧ run (CGoalL.next nz.laz nz.th) region s1 = some r)
    (hn : RunLawNGA ans gul G pre run env code nm) : RunLawGA ans gul G pre run env code nm mine := by
  intro goal region sa sb nex hr hflat hps hok hG hst
  obtain ⟨nz, s1, hsn, hrn⟩ := hrun goal region sa _ hr
  exact after_simple (gul := gul) hn hrn hok hG
    (simpleM_flat (gul := gul) hG0 hpre env code mine goal region sa s1 nz hsn hflat hps hok hG hst)

/-- `flat_of_simpleM` for a function that returns one noun, over `simpleNextL` (`mono` `&`). -/
theorem flat_of_simple {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm}
    (hrun : ∀ goal region sa r, run goal region sa = some r →
      ∃ nz s1, liftS (simpleNextL goal) sa = some (nz, s1) ∧ run (CGoalL.next nz.laz nz.th) region s1 = some r)
    (hn : RunLawNGA ans gul G pre run env code nm) : RunLawGA ans gul G pre run env code nm :=
  flat_of_simpleM (gul := gul) (mine := Rets.one) hG0 hpre hrun hn

/-- **A case that begins with `+done-next` at `%done`** of a function that returns its product in parts has its law
there from its law toward the goals with a need. -/
theorem done_of_next {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} {mine : Rets} (hm : mine ≠ Rets.one)
    (hrunD : ∀ region sa r, run CGoalL.done region sa = some r →
      ∃ nz s1, liftS (doneNext mine) sa = some (nz, s1) ∧ run (CGoalL.next nz.laz nz.th) region s1 = some r)
    (hn : RunLawNGA ans gul G pre run env code nm) : RunLawDoneA ans gul G pre run env code nm mine := by
  intro region sa sb nex hr hps hok hst
  obtain ⟨nz, s1, hsn, hrn⟩ := hrunD region sa _ hr
  refine after_simple (gul := gul) hn hrn hok trivial (doneNext_law hG0 hpre env code mine hm region sa s1 nz ?_ hps hok hst)
  cases mine with
  | one => exact absurd rfl hm
  | pair p q => exact hsn

/-- **The law of a case that begins with `+simple-next`**, from the law toward the goals with a need of a run
(`run0`) that goes on from what `+simple-next` handed back. -/
theorem law_of_simple {G : GenSf TM → Lazy LS → Prop} (hG0 : ∀ s sur, G s (ofSure sur)) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) {run run0 : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} {mine : Rets}
    (he : ∀ goal region, run goal region =
      (liftS (simpleNextM mine goal) >>= fun nex => run0 (CGoalL.next nex.laz nex.th) region))
    (h0 : RunLawNGA ans gul G pre run0 env code nm) : LawA ans gul G pre run env code nm (mine := mine) := by
  have e1 : ∀ laz th region s, run (CGoalL.next laz th) region s = run0 (CGoalL.next laz th) region s := by
    intro laz th region s
    rw [he, cms_bind_some _ (simpleNextM_next mine laz th s)]
  have hn : RunLawNGA ans gul G pre run env code nm := by
    intro laz th region sa sb nex h
    rw [e1] at h
    exact h0 laz th region sa sb nex h
  refine ⟨flat_of_simpleM hG0 hpre (fun goal region sa r h => ?_) hn, hn⟩
  rw [he] at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  exact ⟨nz, s1, hsn, by rw [e1]; exact h⟩

/-- `$` at `[%0 ax]` above axis 0, `mono` `|`: `+simple-next`, then the run toward the need. -/
theorem runLCS2_zero_bind (env : CallEnv) (snd : Nomm → NeedOrd → Bool) {ax : Nat} (h0 : ax ≠ 0) (goal : CGoalL LS)
    (region : List Nat) : (runLCS2 env snd (Nomm.n0 ax) goal region : CMS TM (NextL LS)) =
      (liftS (simpleNextM env.mine goal) >>= fun nex => zeroRun ax (CGoalL.next nex.laz nex.th)) := by
  cases goal <;> rw [runLCS2] <;> first
    | (intro _ _ h; cases h)
    | (rw [ite_eq_right h0]
       refine bind_congr (fun nex => ?_)
       unfold zeroRun
       rw [ite_eq_right h0]
       funext s
       rw [cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nex.laz nex.th)) s = some (nex, s) from rfl)]
       exact congrFun (ite_congr rfl (fun _ => rfl) (fun _ => bind_congr (fun laz => by cases fromL ax laz <;> rfl))) s)

/-- **The law of `[%0 ax]`, `mono` `|`**, whatever soft calls are open, in every class of needs given entry by
entry. -/
theorem law_zero (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (ax : Nat) {E : GenSf TM → Req → Prop} (hE : EntClass E) :
    LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd (Nomm.n0 ax)) env code (Nomm.n0 ax) (mine := env.mine) := by
  by_cases h0 : ax = 0
  · subst h0
    have hn : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd (Nomm.n0 0)) env code (Nomm.n0 0) := by
      intro laz th region sa sb nex h
      rw [runLCS2_zero env snd 0 _ region (fun e => by cases e)] at h
      exact zero_next (gul := gul) hE PreOK.envIf env code 0 laz th region sa sb nex h
    refine ⟨RunLawGA.ofOne (zero_flat (gul := gul) (fun s sur => Ents.ofSure E s sur) PreOK.envIf env code 0)
      (fun goal region hm => runLCS2_zero env snd 0 goal region hm) (fun hm region sa sb nex h hps hok hst => ?_), hn⟩
    -- `+bomb` does not read the shape
    have h' : zeroRun 0 CGoalL.done sa = some (nex, sb) := by
      unfold zeroRun
      rw [runLCS2] at h
      · exact h
      · intro _ _ e; cases e
    obtain ⟨a, b, c, d⟩ := zero_flat (gul := gul) (ans := ans) (fun s sur => Ents.ofSure E s sur) PreOK.envIf env code 0
      CGoalL.done region sa sb nex h' trivial hps hok trivial hst
    refine ⟨a, b, fun w subj rs fuel f hW hN hRA hD hO hF hR hS => ?_, d⟩
    obtain ⟨f', e⟩ := c w subj rs fuel f hW hN hRA hD hO hF hR hS
    refine ⟨f', ?_⟩
    cases fuel with
    | zero => simp [nommA] at hS
    | succ n =>
      unfold eqRUNSA at e ⊢
      rw [nommA_zero_none ans gul n w.trace subj 0 (slot?_zero subj)] at e ⊢
      exact e
  · exact law_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.envIf
      (run0 := fun goal _ => zeroRun ax goal) (runLCS2_zero_bind env snd h0) (zero_next (gul := gul) hE PreOK.envIf env code ax)

/-! ## 3. The state after the block of the call -/

/-- The state after the two registers and the block of the indirect call: well formed, and nothing old is
changed. -/
theorem nok_ext {s1 : GenSf TM} (hok : StOK s1) (out pro : Nat) (hout : out < s1.g.bo) (hpro : pro < s1.g.re)
    (region : List Nat) (houts : HoonMap.get s1.soft out = none)
    (houtb : ∀ b2, HoonMap.get s1.g.blocks out = some b2 → b2.par = [])
    (hpc : HoonMap.get s1.g.cond pro = none) (houtc : CelLab s1 out) (hpf : DefFresh s1 [pro]) :
    CallExt s1 (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩) region := by
  have ok3 : StOK (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩) := by
    refine StOK_emit (StOK_re (StOK_re hok)) _ ?_ ?_ ?_
      (by intro t ht; simp [finTargets, jmp0] at ht; rw [ht]; exact houts)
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
  exact
    { ok := ok3
      shape := fun hS => (BlkShape.same (s' := reS (reS s1)) hS rfl).emitHop (StOK_re (StOK_re hok)).toLab _ rfl
        hout houtb (houtc.same rfl) (hp := fun d hd => by
          have hd' : d = pro := by simpa [opDsts, Opt.aliasDst] using hd
          rw [hd']; exact hpc)
        (hfr := (hpf.same rfl).sub (fun r hr => by simpa [opDsts, Opt.aliasDst] using hr))
      celKeep := by cel_keep
      parKeep := by par_keep
      bo_le := Nat.le_succ _
      re_le := by show s1.g.re ≤ s1.g.re + 1 + 1; omega
      frame := fun o ho => by
        rw [get_unpM_emitS]
        show (if o = s1.g.bo then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt ho)]; rfl
      owns := Owns.sameF rfl (BFr.of_lt hok (fun o ho => by
        rw [get_unpM_emitS]
        show (if o = s1.g.bo then _ else _) = _
        rw [ite_eq_right (Nat.ne_of_lt ho)]; rfl))
      soft_old := fun _ _ => rfl
      sofp_old := fun _ _ => rfl
      cond_old := fun _ _ => rfl
      cond := fun _ _ h => Or.inl h
      tags := fun _ _ => rfl }

/-! ## 4. The case after `+kerf` -/

set_option maxHeartbeats 3200000 in
/-- **The indirect call toward the one register that `+kerf` hands back** (Hoon lines 4637 to 4644), from the
state `s1` after `+kerf` with the block `out` and the register `pro`: the two registers and the block of the
call, `q` toward the register of the formula, `+past`, `p` toward the register of the subject, `+copy`.  From
the laws of `p` and `q`, in one class of needs given entry by entry and under one premise on the soft calls. -/
theorem two_core (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code p) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (out pro : Nat)
    (hG : GoalN s1 (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩) =
        some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN s1 sb (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region nex ∧
      RunEqNA ans gul env code (Nomm.n2 p q none) (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) s1 sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨bt, hbt, hpt⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s1.g) out = some bt := hbt
  have hout : out < s1.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hpro : pro < s1.g.re := hG.regs pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])
  have hpc : HoonMap.get s1.g.cond pro = none := hG.ncond pro (by rw [lazyRegs_ofSure]; simp [flattenNeed])
  have X0 := nok_ext hok out pro hout hpro region hG.th_soft (par_nil_of_unp hG.th_blk) hpc hG.cel.thC
    (hG.defFresh.sub (fun r hr => by rw [List.mem_singleton.1 hr, lazyRegs_ofSure]; simp [flattenNeed]))
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 =
      emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩ := ⟨_, rfl⟩
  rw [← hs3] at h4 X0
  have X : CallExt s1 s3 region := X0
  have hre3 : s3.g.re = s1.g.re + 1 + 1 := by rw [hs3]; rfl
  have hbo3 : s3.g.bo = s1.g.bo + 1 := by rw [hs3]; rfl
  have hso3 : s3.soft = s1.soft := by rw [hs3]; rfl
  have hco3 : s3.g.cond = s1.g.cond := by rw [hs3]; rfl
  have rQ : ∀ r, r ∈ flattenNeed (lazyReg (s1.g.re + 1) : Sure LS).ned → r = s1.g.re + 1 := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  have rP : ∀ r, r ∈ flattenNeed (lazyReg s1.g.re : Sure LS).ned → r = s1.g.re := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  -- `q` toward the register of the formula
  have hG3 : GoalN s3 (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo) := by
    refine ⟨rfl, ⟨renBlob (unproxy s1.g.cond) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩,
      (by rw [hs3, get_unpM_emitS]; exact ite_eq_left rfl), rfl⟩, ?_, fun x hx => (by cases hx), fun r hr => ?_, ?_,
      fun r hr => ?_, fun r hr => ?_, OwnG.ofSure _ ((Own.of_ge hok (Nat.le_refl _)).same hso3),
      CelG.ofSure _ (by rw [hs3]; exact CelLab.emitS_new (reS (reS s1)) (by ops_celO))⟩
    rotate_right 1
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hs3]
      exact NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_succ _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]; omega)
    · show HoonMap.get s3.soft s1.g.bo = none
      rw [hso3]; exact hok.soft_none (Nat.le_refl _)
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hre3]; omega
    · rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hco3]; exact cond_none_of_ge hok (Nat.le_succ _)
  have hp3 : pre s3 := hpre.same hso3 hp1
  obtain ⟨hp4, PQ0, EQ0, gQ0⟩ := hq (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo) region s3 s4 nexFol0 h4 hp3
    X.ok hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl trivial)
  -- `+past`
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  -- `p` toward the register of the subject, and `+copy`
  obtain ⟨hpb, PP, gb, RUN, _, _⟩ := pair_tail (gul := gul) env code hpre hE rp p hp region (fun o h => unpM_lt hok h) X
    (surQ := lazyReg (s1.g.re + 1)) (surP := lazyReg s1.g.re)
    (fun r hr => by rw [rQ r hr]; omega)
    (fun r hr => by rw [rP r hr, hre3]; omega)
    (by simp [lazyReg, flattenNeed])
    (fun r hr => by rw [rP r hr, hco3]; exact cond_none_of_ge hok (Nat.le_refl _))
    (fun r hr => by
      rw [rP r hr, hs3]
      exact NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_refl _) rfl rfl rfl _ (by
        simp [Opt.blockDefs, Opt.aliasDst]; omega))
    (fun r hr hr' => by have a := rP r hr; have b := rQ r hr'; omega)
    trivial rfl trivial PQ hG3 gQ hride hp5 h6 h7 (fun h => absurd h (Nat.lt_irrefl _))
    (fun _ _ => (Own.of_ge hok (Nat.le_refl _)).same hso3)
    (fun _ => (Own.of_ge hok (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  refine ⟨hpb, PP _ _ (by
    rw [hs3]
    exact Jmps.emitOf (sa := s1) (s := reS (reS s1)) rfl rfl (Nat.le_refl _) _ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht)) (by
    rw [hs3]
    exact Defs.emitOf (sa := s1) (s := reS (reS s1)) hok rfl rfl rfl _ (fun d hd => by
      simp [Opt.blockDefs, Opt.aliasDst] at hd
      rw [hd]
      exact Or.inr ⟨hpc, by rw [lazyRegs_ofSure]; simp [flattenNeed]⟩)) (fun h => absurd h (Nat.lt_irrefl _)) (by
    rw [hs3]
    exact EJ.emitOf (sa := s1) (s := reS (reS s1)) (StOK_re (StOK_re hok)) rfl rfl _ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht)) (fun _ => by
    rw [hs3]
    exact (NoJmp.of_ge hok (Nat.le_refl _)).emitOf (s := reS (reS s1)) rfl rfl _ (fun hm => by
      have e : s1.g.bo = out := List.mem_singleton.1 hm
      omega)) (fun hs => BornP.same hs hso3 _) (by
    rw [hs3]
    exact FamX.ofEmit (sa := s1) (s := reS (reS s1)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
      (by show s1.g.re ≤ s1.g.re + 1 + 1; omega) _
      (fun x hx => by
        simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        rcases hx with h | h | h
        · omega
        · omega
        · rw [h]; exact Or.inr ⟨hpc, Or.inl (by simp [ofSure, flattenNeed])⟩)
      (fun x hx => by rw [rQ x hx]; omega) (fun x hx => by rw [rP x hx]; omega)) (by
    rw [hs3]
    exact Names.ofEmit (sa := s1) (s := reS (reS s1)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
      (Nat.le_refl _) _
      (fun x hx => by
        simp [Opt.poleRegs, Opt.finRegs, Opt.jmpRegs, jmp0] at hx
        rcases hx with h | h | h
        · omega
        · omega
        · rw [h]; exact Or.inr ⟨hpc, by simp [flattenNeed]⟩))
    -- the form of the block `[~ [%nok ..]~ %hop out]` (`VwG.emitDef`): it reads the two new registers and
    -- defines `pro`
    (fun _ _ _ => by
      rw [hs3]
      exact Total.VwG.emitDef (s1 := s1) (s0 := reS (reS s1)) (sr := [s1.g.re + 1, s1.g.re]) rfl rfl rfl rfl rfl
        (StOK_re (StOK_re hok)) hout
        (renPole_id _ _ (fun x hx => by
          simp [Opt.poleRegs] at hx
          rcases hx with h | h | h
          · rw [h]; exact unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
          · rw [h]; exact unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
          · rw [h]; exact unproxy_fix hpc))
        rfl
        (fun x hx => by
          have h1 : s1.g.re ≠ pro := by omega
          have h2 : s1.g.re + 1 ≠ pro := by omega
          simp [Opt.aliasReads, Opt.aliasDst, Opt.poleRegs, List.erase_cons, h1, h2] at hx
          simp only [List.mem_cons, List.mem_nil_iff, or_false]
          omega)), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.two
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun f' => ans.askN n w.trace s' f' := rfl
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hH : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true := fun r hr =>
    hasParts_two env.cod p q r.1 r.2.1 (hR r hr)
  have hW1 : WOld w s1 (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW1 hN hRA' hO.pred hFp
    (fun r hr => ridesOn_parts env.cod p r.1 r.2.1 (hH r hr)) hSp
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) = some (Tone.one x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) with
          | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | two x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) = some (Tone.two x) := by
        rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) with
          | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun f' =>
          ans.askN n w.trace vp f').isSome = true := hS
      have hSq := tbind_isSome _ _ hS2
      -- the world and the riders of the run of `q`: the riders, and the need of the register of the subject
      have hW3 : WOld w s3 (ofSure (lazyReg (s1.g.re + 1)) ::
          (((ofSure (lazyReg s1.g.re), vp, fP) :: rs : List Rider).map (·.1))) :=
        ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
          obtain ⟨ho, hrg⟩ := hW.frames e he
          refine ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ?_⟩
          obtain ⟨hlt, hne⟩ := hrg r hr
          refine ⟨Nat.lt_of_lt_of_le hlt X.re_le, fun l hl => ?_⟩
          simp only [List.map_cons, List.mem_cons] at hl
          rcases hl with rfl | rfl | hl
          · intro hx; rw [lazyRegs_ofSure] at hx; have := rQ r hx; omega
          · intro hx; rw [lazyRegs_ofSure] at hx; have := rP r hx; omega
          · exact hne l (List.mem_cons_of_mem _ hl), by wold_good⟩
      have hN3 : NeedsOK s3 (((ofSure (lazyReg s1.g.re), vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · refine ⟨fun r hr => ?_, fun e he => by cases he⟩
          rw [lazyRegs_ofSure] at hr
          rw [rP r hr, hre3]; omega
        · exact ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
            fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
      have hRA3 : RidersApart ((ofSure (lazyReg (s1.g.re + 1)), A 0, whole) ::
          (ofSure (lazyReg s1.g.re), vp, fP) :: rs) := by
        refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA'⟩⟩
        · have hx : x ∈ lazyRegs (ofSure (lazyReg (s1.g.re + 1))) := hx
          rw [lazyRegs_ofSure] at hx
          have e1 := rQ x hx
          rcases List.mem_cons.1 hb with rfl | hb
          · have hx' : x ∈ lazyRegs (ofSure (lazyReg s1.g.re)) := hx'
            rw [lazyRegs_ofSure] at hx'
            have := rP x hx'; omega
          · have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
        · have hx : x ∈ lazyRegs (ofSure (lazyReg s1.g.re)) := hx
          rw [lazyRegs_ofSure] at hx
          have e1 := rP x hx
          have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
      have hLA3 : LabApart s3 (ofSure (lazyReg (s1.g.re + 1)))
          (ridersE ((ofSure (lazyReg s1.g.re), vp, fP) :: rs) ++ w.frames) := fun e he => by cases he
      obtain ⟨fq, hE2⟩ := EQ w subj ((ofSure (lazyReg s1.g.re), vp, fP) :: rs) n fc hW3 hN3 hRA3 hLA3 hO.pred
        hFq (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ridesOn_parts env.cod q _ _ (hasParts_lazyReg _ _)
          · exact ridesOn_parts env.cod q r.1 r.2.1 (hH r hr)) hSq
      have hE2' : RunSpec.blur (RunNexS (gul := gul) w s5 nexFol subj fc
            (riders nexFol.th.there ((ofSure (lazyReg s1.g.re), vp, fP) :: rs))) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero vq) => KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) vq fq
                ((ofSure (lazyReg s1.g.re), vp, fP) :: rs)
            | r => r) := hE2
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE2' hS2
        cases tq with
        | one x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) = some (Tone.one x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) with
              | some (Tone.zero u) =>
                  KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | two x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) = some (Tone.two x) := by
            rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) with
              | some (Tone.zero u) =>
                  KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u f rs
              | r => r)
          rw [e2]
          exact hE1.trans hE2'
        | zero vq =>
          -- the oracle answers the indirect call as `+mink`
          have hS3 : (ans.askN n w.trace vp vq).isSome = true := hS2
          rw [hO.mkTr] at hS3
          cases hm : ans.askN n [] vp vq with
          | none => rw [hm] at hS3; cases hS3
          | some ton =>
            have hOn : w.O.nok w.st vp vq gul = some (ton, w.st) := hO.nok w.st vp vq ton n (Nat.lt_succ_self n) hm
            have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) =
                some (Tone.app w.trace ton) := by
              rw [hn2, hpv, hqv]
              show ans.askN n w.trace vp vq = _
              rw [hO.mkTr, hm]; rfl
            have NB := nok_block (gul := gul) hok out pro ⟨bt, hbt, hpt⟩ hG.th_soft hpro hpc w vp vq fq fP f rs hW1 hN hRA hH
              ton hOn
            rw [← hs3] at NB
            have hKS : KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) vq fq
                  ((ofSure (lazyReg s1.g.re), vp, fP) :: rs) =
                RunS (gul := gul) w s3 (jmp0 s1.g.bo) (riders s1.g.bo
                  ((ofSure (lazyReg (s1.g.re + 1)), vq, fq) :: (ofSure (lazyReg s1.g.re), vp, fP) :: rs)) := by
              rw [riders_cons _ (ofSure (lazyReg (s1.g.re + 1)))]; rfl
            have hE2'' : RunSpec.blur (RunNexS (gul := gul) w s5 nexFol subj fc
                  (riders nexFol.th.there ((ofSure (lazyReg s1.g.re), vp, fP) :: rs))) =
                RunSpec.blur (KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) vq fq
                  ((ofSure (lazyReg s1.g.re), vp, fP) :: rs)) := hE2'
            rw [hKS, NB] at hE2''
            refine ⟨f, ?_⟩
            show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q none) with
                | some (Tone.zero u) =>
                    KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) u f rs
                | r => r)
            rw [e2]
            refine (hE1.trans hE2'').trans ?_
            cases ton with
            | zero v =>
              show RunSpec.blur (RunS (gul := gul) w s1 (jmp0 out)
                  (riders out ((ofSure ⟨Need.this pro, HoonSet.empty⟩, v, f) :: rs))) =
                RunSpec.blur (KS (gul := gul) w s1 (CGoalL.next (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) v f rs)
              rw [riders_cons]; rfl
            | one b => rfl
            | two tr => rfl

/-- **`+kerf`, then the indirect call toward the one register.**  From what `+kerf` leaves (`KerfPostS`): the law
of the indirect call toward the goal's need, from the state before `+kerf`. -/
theorem two_after_kerf (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code p) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {s0 s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s0) (hp0 : pre s0)
    {out pro : Nat} (KF : KerfPostS (gul := gul) s0 s1 laz th out pro)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [Pole.nok s1.g.re (s1.g.re + 1) pro], Termin.hop (jmp0 out)⟩) =
        some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN s0 sb laz th region nex ∧ RunEqNA ans gul env code (Nomm.n2 p q none) laz th s0 sb nex ∧
      Ents E sb nex.laz := by
  obtain ⟨hG1, _⟩ := kerf_mid (gul := gul) (region := region) hok KF
  obtain ⟨hpb, P, R, g⟩ := two_core (gul := gul) env code hpre hE rp rq p q hp hq region KF.ok
    (hpre s0 s1 (RecK.of_reqOld hok.softTop KF.soft_keys KF.req_old) hp0) out pro hG1 h4 h5 h6 h7
  obtain ⟨P', R'⟩ := kerf_thenS (gul := gul) KF P R
  exact ⟨hpb, P', R', g⟩

/-! ## 5. The two models -/

/-- What `+kerf` leaves at a need with no entry at a soft label, in the terms of `+kerf` reading `sofp.gen`. -/
theorem KerfPost.toS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat} (K : KerfPost (gul := gul) s s' laz th o r)
    (hns : NoSoftEnt s laz) (hok : StOK s) (hG : GoalN s laz th)
    (hps : ∀ o, HoonMap.get s.soft o = none)
    (hN : Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)) :
    KerfPostS (gul := gul) s s' laz th o r where
  names := hN
  fam := FamP.ofNone hps (fun o => by rw [K.soft]; exact hps o) (fun e he => by cases he)
  ok := K.ok
  shape := K.shape
  celKeep := K.celKeep
  parKeep := K.parKeep
  cel_o := K.cel_o
  fw := K.fw
  fk := K.fk
  o_eq := K.o_eq
  r_eq := K.r_eq
  bo := K.bo
  re_lt := K.re_lt
  tags := K.tags
  frame := K.frame
  keep := K.keep
  blk := K.blk
  ncond := K.ncond
  cond := fun k e h => (K.cond k e h).imp id (fun ⟨hlt, q, hq, ht⟩ => ⟨hlt, q, hq, Or.inl ht⟩)
  cond_old := K.cond_old
  sofp := fun l => by
    rw [K.sofp]
    by_cases hm : l ∈ (entries (A 0) laz whole).map (·.o)
    · rw [ite_eq_left hm]
      obtain ⟨y, hy, hyo⟩ := List.mem_map.1 hm
      rw [← hyo]; exact hns.entries hy
    · rw [ite_eq_right hm]
  soft_keys := fun x h => by rw [K.soft]; exact h
  soft_some := fun x e h => by rw [K.soft, h]; rfl
  soft_old := fun x _ => by rw [K.soft]
  req_old := ReqOld.of_eq (fun x _ => by rw [K.soft])
  run := fun w v f rs hW hN hRA _ => K.run w v f rs hW hN hRA
  jumps := K.jumps
  edges := K.edges
  defs := K.defs
  nodef := K.nodef
  nojmp := K.nojmp
  ownA := OwnAll.sameF K.soft (fun x c hc => K.frame x (hok.key_lt hc) (fun q hq e => by
    have := (hG.ent q hq).soft_none hok
    rw [e, hc] at this; cases this)) K.sofp
  own_o := K.own_o

/-- **(RUN) at `[%2 p q ~]` toward a goal with a need, `mono` `|`** (the model `callLS`), whatever soft calls are
open, the entries of the need at blocks or at soft labels. -/
theorem two_nextS (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rp env code p) (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rq env code q) :
    RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) (callLS env rp rq p q none) env code (Nomm.n2 p q none) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  unfold callLS at h
  obtain ⟨nx, s0, hsn, h⟩ := bind_some h
  cases (simpleNextM_next _ laz th sa).symm.trans hsn
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := bind_some h
  have KF := kerf_lawS (gul := gul) hk hok hG (hst.keys laz (List.mem_singleton.2 rfl)) (fun q hq => hE.sh _ _ (hg q hq))
    (hst.norm laz (List.mem_singleton.2 rfl)) (hst.normB laz (List.mem_singleton.2 rfl))
  obtain ⟨rSub, s2, h1, h⟩ := bind_some h
  cases (re_eq s1).symm.trans h1
  obtain ⟨rFol, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS s1)).symm.trans h2
  obtain ⟨o, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS (reS s1)) _ KF.ok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact two_after_kerf (gul := gul) env code PreOK.envIf hE rp rq p q hp hq region hok hps KF h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

/-- **The same at `mono` `&`** (the model `callLR`, lifted), from a state with no soft call open: `+kerf` does
not read `sofp.gen`, and no entry of the goal's need is at a soft label. -/
theorem two_nextH (env : CallEnv) (code : Bell → Option Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rp g r)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code q) :
    RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (callLR env rp rq p q none g r Rets.one)) env code
      (Nomm.n2 p q none) := by
  intro laz th region sa sb nex h hps hok hG hg hst
  have h : liftS (callLR env rp rq p q none (CGoalL.next laz th) region Rets.one) sa = some (nex, sb) := h
  unfold callLR at h
  obtain ⟨nx, s0, hsn, h⟩ := liftS_bind_some h
  have hsn' : some ((⟨laz, th⟩ : NextL LS), sa) = some (nx, s0) := hsn
  cases hsn'
  obtain ⟨⟨out, pro⟩, s1, hk, h⟩ := liftS_bind_some h
  have hns : NoSoftEnt sa laz := NoSoftEnt.of_none hok hps laz
  have KF := (kerf_law (gul := gul) hk hok hG hns).toS hns hok hG hps (kerf_names hk hok hG hns)
  obtain ⟨rSub, s2, h1, h⟩ := liftS_bind_some h
  cases (re_eq s1).symm.trans h1
  obtain ⟨rFol, s2', h2, h⟩ := liftS_bind_some h
  cases (re_eq (reS s1)).symm.trans h2
  obtain ⟨o, s3, h3, h⟩ := liftS_bind_some h
  cases (emit_eq (reS (reS s1)) _ KF.ok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  exact two_after_kerf (gul := gul) env code PreOK.none hE (fun g r => liftS (rp g r)) (fun g r => liftS (rq g r)) p q hp hq
    region hok hps KF h4 h5 h6 h7

/-- **The law of the indirect call `[%2 p q ~]`, `mono` `|`**, whatever soft calls are open, in every class of
needs given entry by entry: from the laws of `p` and `q`.  No premise on `env` or on the class. -/
theorem law_two_none (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd p) env code p (mine := env.mine))
    (hq : LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd q) env code q (mine := env.mine)) :
    LawA ans gul (Ents E) (EnvIf Ev env.need env.mine) (runLCS2 env snd (Nomm.n2 p q none)) env code (Nomm.n2 p q none)
      (mine := env.mine) := by
  have e : (runLCS2 env snd (Nomm.n2 p q none) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      callLS env (runLCS2 env snd p) (runLCS2 env snd q) p q none := by
    funext goal region
    rw [runLCS2]
  rw [e]
  have hn := two_nextS (gul := gul) env code hE _ _ p q hp.next hq.next
  refine ⟨flat_of_simpleM (fun s sur => Ents.ofSure E s sur) PreOK.envIf (fun goal region sa r h => ?_) hn, hn⟩
  unfold callLS at h
  obtain ⟨nz, s1, hsn, h⟩ := bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show (liftS (simpleNextM env.mine (CGoalL.next nz.laz nz.th)) >>= _) s1 = some r
  rw [cms_bind_some _ (simpleNextM_next env.mine nz.laz nz.th s1)]
  exact h

/-- **The law of the indirect call `[%2 p q ~]`, `mono` `&`**, from a state with no soft call open, in every
class of needs given entry by entry. -/
theorem law_two_none_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : LawA ans gul (Ents E) SoftNone (runH env snd p) env code p)
    (hq : LawA ans gul (Ents E) SoftNone (runH env snd q) env code q) :
    LawA ans gul (Ents E) SoftNone (runH env snd (Nomm.n2 p q none)) env code (Nomm.n2 p q none) := by
  have e : runH env snd (Nomm.n2 p q none) = fun goal region =>
      liftS (callLR env (runLCHR env snd true p) (runLCHR env snd true q) p q none goal region Rets.one) := by
    funext goal region
    simp only [runH, runLCHR, runLCHG, runLCX, callLMR]
    rfl
  rw [e]
  have hn := two_nextH (gul := gul) env code hE (runLCHR env snd true p) (runLCHR env snd true q) p q hp.next
    hq.next
  refine ⟨flat_of_simple (fun s sur => Ents.ofSure E s sur) PreOK.none (fun goal region sa r h => ?_) hn, hn⟩
  have h : liftS (callLR env (runLCHR env snd true p) (runLCHR env snd true q) p q none goal region Rets.one)
      sa = some r := h
  unfold callLR at h
  obtain ⟨nz, s1, hsn, h⟩ := liftS_bind_some h
  refine ⟨nz, s1, hsn, ?_⟩
  show liftS (simpleNextL (CGoalL.next nz.laz nz.th) >>= _) s1 = some r
  rw [liftS_bind, cms_bind_some _ (show liftS (simpleNextL (CGoalL.next nz.laz nz.th)) s1 = some (nz, s1) from rfl)]
  exact h

end Formalization.SkaModel.RunSpec
