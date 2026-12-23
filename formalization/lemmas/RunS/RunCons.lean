import lemmas.RunS.RunDirect
import lemmas.RunS.RunCallN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# (RUN) for the cons `[p q]` toward `%pick` (Hoon lines 3904 to 3916)

Track RN1 (Fable), 2026-12-16, SPEC-CASES section 7.

Toward the goal `%pick` the compiler makes one block that crashes (`bom`), compiles `q` toward that block with a
need that asks nothing, calls `+past`, compiles `p` toward what that hands back with a need that asks nothing, and
calls `+copy`.  A cons returns a cell, and a cell is no loobean: the code runs `p`, then `q`, then crashes with the
trace of the entry, which is what `K` of the goal `%pick` is on a cell.

`cons_pick` is that path, from the laws of `p` and `q` toward a goal with a need, in every class of needs given
entry by entry and whatever soft calls are open: no `+split` is on this path, so the finding F-H of SPEC-CASES
section 7.5 does not touch it.  The paths toward `%done` and toward `[%next laz th]` call `+split` and are not
here.
-/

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

/-- An annotated cons is annotated in its two parts on the same subjects. -/
theorem annot_cons {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.cons p q →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) := by
  induction h with
  | cons hb hc => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- `Fits` of a cons gives `Fits` of its two parts on the same subject. -/
theorem Fits.cons {code : Bell → Option Nomm} {p q : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.cons p q) subj) : Fits (gul := gul) code p subj ∧ Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAp⟩, _, hAq⟩ := annot_cons hA rfl
  have hF' : FolAt (gul := gul) code p subj ∧ FolAt (gul := gul) code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

theorem FitsS.cons {code : Bell → Option Nomm} {sup : Option Nomm} {p q : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.cons p q) subj) : FitsS (gul := gul) code sup p subj ∧ FitsS (gul := gul) code sup q subj :=
  ⟨⟨h.1.cons.1, h.2⟩, ⟨h.1.cons.2, h.2⟩⟩

/-- A need that may ride on the run of a cons may ride on the runs of its two parts: `+hinted` of a cons is the
`|` of `+hinted` of the parts (`+hinted`, Hoon line 8065). -/
theorem ridesOn_cons (cod : Bell → Option Bool) (p q : Nomm) (l : Lazy LS) (v : Noun)
    (h : ridesOn cod (Nomm.cons p q) l v = true) : ridesOn cod p l v = true ∧ ridesOn cod q l v = true := by
  unfold ridesOn at h ⊢
  cases hh : hasParts l.sure v with
  | true => simp
  | false =>
    rw [hh] at h
    simp only [Bool.false_or, beq_iff_eq, hinted] at h
    cases hp : hinted cod p with
    | none => rw [hp] at h; simp [orB] at h
    | some b =>
      cases b with
      | true => rw [hp] at h; simp [orB] at h
      | false => rw [hp] at h; simp only [orB] at h; simp [h]

set_option maxHeartbeats 3200000 in
/-- **The cons toward `%pick`** (Hoon lines 3904 to 3916), from the state `s1`: the block that crashes, `q` toward
it with a need that asks nothing, `+past`, `p` toward what `+past` hands back with a need that asks nothing,
`+copy`.  From the laws of `p` and `q`, in one class of needs given entry by entry and under one premise on the
soft calls. -/
theorem cons_pick (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (z oo : Jmp)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) region
      (emitS s1 ⟨[], [], Termin.bom none⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ Post s1 sb (CGoalL.pick z oo) region nex ∧
      RunEqA ans gul env code sup (Nomm.cons p q) (CGoalL.pick z oo) s1 sb nex ∧ Ents E sb nex.laz := by
  have X0 : CallExt s1 (emitS s1 ⟨[], [], Termin.bom none⟩) region :=
    { ok := StOK_emit hok _ (by simp [finTargets]) (by simp [Opt.blockDefs]) (by simp [Opt.finRegs])
        (by simp [finTargets])
      shape := fun hS => hS.emitEnd hok.toLab _ _ rfl
      celKeep := CelKeep.emitS _ _
      parKeep := ParKeep.emitS _ _
      bo_le := Nat.le_succ _
      re_le := Nat.le_refl _
      frame := fun o ho => by rw [get_unpM_emitS, if_neg (Nat.ne_of_lt ho)]
      soft_old := fun _ _ => rfl
      sofp_old := fun _ _ => rfl
      cond_old := fun _ _ => rfl
      cond := fun _ _ h => Or.inl h
      tags := fun _ _ => rfl
      owns := Owns.sameF rfl (BFr.emit hok _) }
  have hb0 : HoonMap.get (unpM (emitS s1 ⟨[], [], Termin.bom none⟩).g) s1.g.bo =
      some ⟨[], [], Termin.bom none⟩ := by
    rw [get_unpM_emitS]; exact if_pos rfl
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 = emitS s1 ⟨[], [], Termin.bom none⟩ := ⟨_, rfl⟩
  rw [← hs3] at h4 X0 hb0
  have X : CallExt s1 s3 region := X0
  have hso3 : s3.soft = s1.soft := by rw [hs3]; rfl
  -- `q` toward the block that crashes
  have hG3 : GoalN s3 (ofSure Sure.bunt) (jmp0 s1.g.bo) :=
    ⟨rfl, ⟨_, hb0, rfl⟩, (by rw [hso3]; exact hok.soft_none (Nat.le_refl _)), fun x hx => (by cases hx),
      fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr), (by rw [lazyRegs_bunt]; exact List.nodup_nil),
      fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr), Once.bunt _,
      OwnG.ofSure _ ((Own.of_ge hok (Nat.le_refl _)).same hso3),
      CelG.ofSure _ (by rw [hs3]; exact CelLab.emitS_new s1 opsCel_nil)⟩
  have hp3 : pre s3 := hpre.same hso3 hp1
  obtain ⟨hp4, PQ0, EQ0, gQ0⟩ := hq (ofSure Sure.bunt) (jmp0 s1.g.bo) region s3 s4 nexFol0 h4 hp3
    X.ok hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl trivial)
  -- `+past`
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  -- `p` toward a need that asks nothing, and `+copy`
  obtain ⟨hpb, PP, gb, RUN, _, _, _, _, _, _, _, _, _, _, _, _, _, VT⟩ := pair_tail (gul := gul) env code hpre hE rp p hp region (fun o h => unpM_lt hok h) X
    (surQ := Sure.bunt) (surP := Sure.bunt)
    (fun r hr => by cases hr) (fun r hr => by cases hr) List.nodup_nil (fun r hr => by cases hr)
    (fun r hr => by cases hr) (fun r hr => by cases hr) trivial rfl trivial PQ hG3 gQ hride hp5 h6 h7 (fun _ => ⟨rfl, rfl⟩)
    (fun _ h => Bool.noConfusion (show true = false from h))
    (fun _ => (Own.of_ge hok (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  refine ⟨hpb, (PP Sure.bunt ⟨[], s1.g.bo⟩ (by
    rw [hs3]; exact Jmps.emit _ _ (fun t ht => by simp [finTargets] at ht))
    (by rw [hs3]; exact Defs.emit hok _ (by simp [Opt.blockDefs]))
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))
    (by rw [hs3]; exact EJ.emit hok _ (fun t ht => by simp [finTargets] at ht))
    (fun _ => by rw [hs3]; exact (NoJmp.of_ge hok (Nat.le_refl _)).emit _ (by simp [finTargets]))
    (fun hs => by rw [hs3]; exact BornP.same hs (by rfl) _)
    (by
      rw [hs3]
      exact FamX.ofEmit hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => by simp [Opt.finRegs] at hx) (fun x hx => by cases hx) (fun x hx => by cases hx))
    (by
      rw [hs3]
      exact Names.emitRe hok hok rfl (fun _ => rfl) rfl (Nat.le_refl _) _
        (fun x hx => by simp [Opt.finRegs] at hx))
    -- the goal `⟨[], s1.g.bo⟩` is no goal of `s1`: the view of this site is the flat one (`toFlat`)
    (fun _ hok' hG' => (GoalN.no_fake hok' hG' rfl).elim)).toFlat _
    -- the flat view: the block `[~ ~ %bom]` from the heads of the pick (`VwF.bom`), then the view of the tail
    (fun hT => by
      have V3 := VT hT
      rw [hs3] at V3
      exact Total.VwHG.toF ((Total.VwF.toHG (Total.VwF.bom (s1 := s1) (s0 := s1)
        (H := Total.flatHeads (CGoalL.pick z oo)) none rfl rfl rfl rfl rfl hok)).then V3 (Nat.le_succ _)
        (Nat.le_refl _) (fun q hq => by cases hq) (fun r hr => by
          have h := Total.mem_sideRegs_lazy.1 hr
          simp [lazyRegs_bunt] at h))),
    ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA _ hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.cons
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun a =>
        tbind (nommA libT gul ans n w.trace subj q) fun b => some (Tone.zero (C a b)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp
    (fun r hr => (ridesOn_cons env.cod p q r.1 r.2.1 (hR r hr)).1) hSp
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) with
      | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.pick z oo) u f rs
      | r => r)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.one x) := by
        rw [hn2, hpv]; rfl
      rw [e2]
      exact hE1
    | two x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.two x) := by
        rw [hn2, hpv]; rfl
      rw [e2]
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun b =>
          some (Tone.zero (C vp b))).isSome = true := hS
      have hSq := tbind_isSome _ _ hS2
      -- the world and the riders of the run of `q`: the riders, and the need of `p`, which asks nothing
      have hW3 : WOld w s3 (ofSure Sure.bunt ::
          (((ofSure Sure.bunt, vp, fP) :: rs : List Rider).map (·.1))) :=
        ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
          obtain ⟨ho, hrg⟩ := hW.frames e he
          refine ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ?_⟩
          obtain ⟨hlt, hne⟩ := hrg r hr
          refine ⟨Nat.lt_of_lt_of_le hlt X.re_le, fun l hl => ?_⟩
          simp only [List.map_cons, List.mem_cons] at hl
          rcases hl with rfl | rfl | hl
          · intro hx; rw [lazyRegs_bunt] at hx; cases hx
          · intro hx; rw [lazyRegs_bunt] at hx; cases hx
          · exact hne l hl, by wold_good⟩
      have hN3 : NeedsOK s3 (((ofSure Sure.bunt, vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · exact ⟨fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr), fun e he => by cases he⟩
        · exact ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
            fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
      have hRA3 : RidersApart ((ofSure Sure.bunt, A 0, whole) :: (ofSure Sure.bunt, vp, fP) :: rs) := by
        refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA⟩⟩
        · have hx : x ∈ lazyRegs (ofSure (Sure.bunt : Sure LS)) := hx
          rw [lazyRegs_bunt] at hx; cases hx
        · have hx : x ∈ lazyRegs (ofSure (Sure.bunt : Sure LS)) := hx
          rw [lazyRegs_bunt] at hx; cases hx
      have hLA3 : LabApart s3 (ofSure Sure.bunt)
          (ridersE ((ofSure Sure.bunt, vp, fP) :: rs) ++ w.frames) := fun e he => by cases he
      obtain ⟨fq, hE2⟩ := EQ w subj ((ofSure Sure.bunt, vp, fP) :: rs) n fc hW3 hN3 hRA3 hLA3 hO.pred
        hFq (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ridesOn_parts env.cod q _ _ (hasParts_bunt _)
          · exact (ridesOn_cons env.cod p q r.1 r.2.1 (hR r hr)).2) hSq
      have hE2' : RunSpec.blur (RunNexS (gul := gul) w s5 nexFol subj fc
            (riders nexFol.th.there ((ofSure Sure.bunt, vp, fP) :: rs))) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero vq) => KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) vq fq
                ((ofSure Sure.bunt, vp, fP) :: rs)
            | r => r) := hE2
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE2'
        cases tq with
        | one x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.one x) := by
            rw [hn2, hpv, hqv]; rfl
          rw [e2]
          exact hE1.trans hE2'
        | two x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) = some (Tone.two x) := by
            rw [hn2, hpv, hqv]; rfl
          rw [e2]
          exact hE1.trans hE2'
        | zero vq =>
          -- the cell is no loobean: the block that crashes, and `K` of `%pick`, both crash
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.cons p q) =
              some (Tone.zero (C vp vq)) := by
            rw [hn2, hpv, hqv]; rfl
          have hk : KS (gul := gul) w s1 (CGoalL.pick z oo) (C vp vq) f rs = some (Tone.two w.trace) := by
            simp [KS, crash]
          have hbm : KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) vq fq
              ((ofSure Sure.bunt, vp, fP) :: rs) = some (Tone.two w.trace) := by
            rw [hs3]
            exact bomb_run (gul := gul) hok none w _
          rw [e2]
          refine (hE1.trans hE2').trans ?_
          show RunSpec.blur (KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) (jmp0 s1.g.bo)) vq fq
              ((ofSure Sure.bunt, vp, fP) :: rs)) =
            RunSpec.blur (KS (gul := gul) w s1 (CGoalL.pick z oo) (C vp vq) f rs)
          rw [hbm, hk]

/-- **(RUN) for the cons `[p q]` toward `%pick`, `mono` `|`** (`runLCS2`), whatever soft calls are open, in every
class of needs given entry by entry: from the laws of `p` and `q` toward a goal with a need. -/
theorem cons_pickS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q)
    (z oo : Jmp) (region : List Nat) {sa sb : GenSf TM} {nex : NextL LS}
    (h : runLCS2 env snd sup (Nomm.cons p q) (CGoalL.pick z oo) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z oo) region nex ∧
      RunEqA ans gul env code sup (Nomm.cons p q) (CGoalL.pick z oo) sa sb nex ∧ Ents E sb nex.laz := by
  rw [runLCS2] at h
  rotate_left
  · intro e; cases e
  obtain ⟨g, s0, hg, h⟩ := bind_some h
  have hg' : some (CGoalL.pick z oo, sa) = some (g, s0) := hg
  cases hg'
  obtain ⟨o, s3, h3, h⟩ := bind_some (x := liftS (emit ⟨[], [], Termin.bom none⟩)) h
  cases (emit_eq sa _ hok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact cons_pick (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps z oo h4 h5 h6
    ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7)

/-- **(RUN) for the cons `[p q]` toward `%pick`, `mono` `&`** (`runH`), from a state with no soft call open, in
every class of needs given entry by entry. -/
theorem cons_pickH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q)
    (z oo : Jmp) (region : List Nat) {sa sb : GenSf TM} {nex : NextL LS}
    (h : runH env snd sup (Nomm.cons p q) (CGoalL.pick z oo) region sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) :
    SoftNone sb ∧ Post sa sb (CGoalL.pick z oo) region nex ∧
      RunEqA ans gul env code sup (Nomm.cons p q) (CGoalL.pick z oo) sa sb nex ∧ Ents E sb nex.laz := by
  have h : liftS (runLCHR env snd true sup (Nomm.cons p q) (CGoalL.pick z oo) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨g, s0, hg, h⟩ := liftS_bind_some h
  have hg' : some (CGoalL.pick z oo, sa) = some (g, s0) := hg
  cases hg'
  obtain ⟨o, s3, h3, h⟩ := liftS_bind_some (x := emit ⟨[], [], Termin.bom none⟩) h
  cases (emit_eq sa _ hok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  exact cons_pick (gul := gul) env code PreOK.none hE (runH env snd sup p) (runH env snd sup q) p q hp hq region hok hps z oo
    h4 h5 h6 h7

end Formalization.SkaModel.RunSpec
