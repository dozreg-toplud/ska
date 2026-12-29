import proofs.Sound.Run.Domain
import proofs.Sound.Run.RunTwo

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Two parts toward two registers of one block

The ending shared by `[%5 p q]` and `[%12 p q]` (and by the indirect call, which was proved first and has its
own text in `RunTwo.lean`): a block `ob` that reads the register `rP` of the product of `p` and the register
`rQ` of the product of `q`, then

```
=^  nex-q  gen  $(nomm q.nomm, goal [%next this+r-q ~ ob])
=^  nex-q  gen  (past nex-q p.nomm region)
=^  nex-p  gen  $(nomm p.nomm, goal [%next this+r-p then.nex-q])
(copy nex-p laz.nex-q)
```

`pairB_core` says, from the laws of `p` and `q`: the run of the code handed back is the run of `p`, then of `q`,
with the crashes and blocks of `nommF`, and then the run from the block `ob` with the two products in the two
registers and the riders at `ob`.  What the block does is the business of the case.

`s1` is the state before the blocks of the case and `s3` the state after them (`CallExt`); of `s1` the theorem
takes only that its blocks are below `bo-gen`, so `s1` may have its `re-gen` set back to before the two
registers (as in `pair_tail`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. A state with more registers and more blocks changes nothing old -/

/-- No step. -/
theorem CallExt.refl {s : GenSf TM} (hok : StOK s) (region : List Nat) : CallExt s s region where
  ok := hok
  bo_le := Nat.le_refl _
  re_le := Nat.le_refl _
  frame := fun _ _ => rfl
  owns := Owns.refl _
  shape := fun h => h
  celKeep := CelKeep.refl _
  parKeep := ParKeep.refl _
  soft_old := fun _ _ => rfl
  sofp_old := fun _ _ => rfl
  cond_old := fun _ _ => rfl
  cond := fun _ _ h => Or.inl h
  tags := fun _ _ => rfl

/-- One more register. -/
theorem CallExt.re {s1 s2 : GenSf TM} {region : List Nat} (X : CallExt s1 s2 region) :
    CallExt s1 (reS s2) region where
  ok := StOK_re X.ok
  shape := fun h => (X.shape h).same rfl
  celKeep := fun o ho h => (X.celKeep o ho h).same rfl
  parKeep := fun o ho h => (X.parKeep o ho h).same rfl
  bo_le := X.bo_le
  re_le := Nat.le_succ_of_le X.re_le
  frame := X.frame
  owns := X.owns.after rfl (BK.frameEq rfl (BFr.of_all (fun _ => rfl)) rfl)
  soft_old := X.soft_old
  sofp_old := X.sofp_old
  cond_old := X.cond_old
  cond := X.cond
  tags := X.tags

/-- The default evidence of `CallExt.emit` that the targets of the new block are guarded: no target, or targets whose
facts `CelLab` are hypotheses of the site. -/
macro "cel_tgt" : tactic => `(tactic|
  (intro t ht
   simp [finTargets, jmp0] at ht <;>
     first
     | (subst ht; assumption)
     | (rcases ht with rfl | rfl <;> assumption)))

/-- One more block, whose targets are blocks of the state that are no blocks of a bond and whose registers are
registers of the state.  They are also guarded (`hcl`, for the field `monoC` of `BlkShape`). -/
theorem CallExt.emit {s1 s2 : GenSf TM} {region : List Nat} (X : CallExt s1 s2 region) (b : Blob)
    (hb : ∀ t ∈ finTargets b.fin, t < s2.g.bo)
    (hd : ∀ x ∈ b.par ++ Opt.blockDefs b, x < s2.g.re)
    (hu : ∀ x ∈ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin, x < s2.g.re)
    (hnb : ∀ t ∈ finTargets b.fin, HoonMap.get s2.soft t = none) (hNew : NewOK s2 b := by blk_new)
    (hc : BodyCel s2 b.body := by ops_cel) (hp : NoPx s2.g.cond (Opt.blockDefs b) := by no_px)
    (ho : OpsCel b.body := by ops_celO) (hcl : ∀ t ∈ finTargets b.fin, CelLab s2 t := by cel_tgt)
    (hon : BlkOnceB b := by once_blk) (hfr : DefFresh s2 (Opt.blockDefs b) := by def_fresh) :
    CallExt s1 (emitS s2 b) region where
  ok := StOK_emit X.ok b hb hd hu hnb
  shape := fun h => (X.shape h).emitS X.ok.toLab (NewOK.emitS hNew hb _) hcl hc hp ho (hon := hon) (hfr := hfr)
  celKeep := X.celKeep.trans (CelKeep.emitS s2 b) X.bo_le
  parKeep := X.parKeep.trans (ParKeep.emitS s2 b) X.bo_le
  bo_le := Nat.le_succ_of_le X.bo_le
  re_le := X.re_le
  frame := fun o ho => by
    rw [get_unpM_emitS, ite_eq_right (Nat.ne_of_lt (Nat.lt_of_lt_of_le ho X.bo_le))]
    exact X.frame o ho
  owns := X.owns.after rfl (BK.frameEq rfl (BFr.emit X.ok b) rfl)
  soft_old := X.soft_old
  sofp_old := X.sofp_old
  cond_old := X.cond_old
  cond := X.cond
  tags := X.tags

/-! ## 2. The two parts -/

set_option maxHeartbeats 3200000 in
/-- **Two parts toward the two registers of a block**: `q` toward `rQ` at the block `ob`, `+past`, `p` toward
`rP`, `+copy`. -/
theorem pairB_core_core {Dom : Type} {project : Dom → Noun} (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : NextOn project ans gul (Ents E) pre rp env code p) (hq : NextOn project ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region) (hp3 : pre s3) (rP rQ ob : Nat)
    (hQ1 : s1.g.re ≤ rQ) (hP1 : s1.g.re ≤ rP) (hP3 : rP < s3.g.re) (hPQ : rP ≠ rQ)
    (hPc : HoonMap.get s3.g.cond rP = none) (hPo : NoDef s3 rP)
    (hG3 : GoalN s3 (ofSure (lazyReg rQ)) (jmp0 ob))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg rQ)) (jmp0 ob)) region s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg rP)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hOb : s1.g.bo ≤ ob → Own s3 ob) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    (Total.VwTodo → Total.VwG s3 sb [] ob [rQ, rP] nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned)) ∧
    pre sb ∧ (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      ((jmp0 ob).there < s1.g.bo → (jmp0 ob).there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ (jmp0 ob).there → NoJmp s3 (jmp0 ob).there) →
      (SoftTop s1 → BornP s1.g.bo s3 (jmp0 ob).there) →
      (FamX s1 s3 (ofSure surG) (ofSure (lazyReg rQ)) (lazyReg rP)) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] ob [rQ, rP]) →
      PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    (∀ {σ : Type} (w : World σ) (argD : Dom), let subj := project argD; ∀ (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → Fits (gul := gul) code p subj → Fits (gul := gul) code q subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (nommA libT gul ans n w.trace subj p).isSome = true →
      (∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
        (nommA libT gul ans n w.trace subj q).isSome = true) →
      ∃ fq fP, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero vp) =>
            (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero vq) => RunS (gul := gul) w s3 (jmp0 ob)
                  (riders ob ((ofSure (lazyReg rQ), vq, fq) :: (ofSure (lazyReg rP), vp, fP) :: rs))
              | x => x)
          | x => x)) ∧
    (∀ (surG : Sure LS) (thG : Jmp), Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] ob [rQ, rP]) →
      PostN0 s1 sb (ofSure surG) thG region nex) ∧
    (∀ T : Nat → Prop, Jmps s1 s3 T → ((jmp0 ob).there < s1.g.bo → T (jmp0 ob).there) → Jmps s1 sb T) ∧
    NoJmp sb nex.th.there ∧
    (∀ T : Nat → Prop, EJ s1.g.bo s1 s3 T → TgtOK s1.g.bo s3 T (jmp0 ob).there → EJ s1.g.bo s1 sb T) ∧
    (BornP s1.g.bo s3 (jmp0 ob).there → BornP s1.g.bo sb nex.th.there) ∧
    (∀ surG : Sure LS, FamX s1 s3 (ofSure surG) (ofSure (lazyReg rQ)) (lazyReg rP) →
      FamP s1 sb (ofSure surG) nex.laz) ∧
    (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      ((jmp0 ob).there < s1.g.bo → (jmp0 ob).there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ (jmp0 ob).there → NoJmp s3 (jmp0 ob).there) →
      (SoftTop s1 → BornP s1.g.bo s3 (jmp0 ob).there) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] ob [rQ, rP]) →
      PostN1 s1 sb (ofSure surG) thG region nex) ∧
    (∀ surG : Sure LS, Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False) →
      Names s1 sb (fun x => x ∈ lazyRegs (ofSure surG))
        (fun o => ∃ q ∈ entries (A 0) (ofSure surG) whole, q.o = o)) ∧
    (SoftTop s1 → ChainN s1.g.bo sb) ∧ (BlkShape s1 → BlkShape sb) ∧ CelKeep s1 sb ∧ ParKeep s1 sb ∧
    CelG sb nex.laz nex.th := by
  have rQe : ∀ r, r ∈ flattenNeed (lazyReg rQ : Sure LS).ned → r = rQ := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  have rPe : ∀ r, r ∈ flattenNeed (lazyReg rP : Sure LS).ned → r = rP := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  -- `q` toward its register
  obtain ⟨hp4, PQ0, EQ0, gQ0⟩ := hq (ofSure (lazyReg rQ)) (jmp0 ob) region s3 s4 nexFol0 h4 hp3
    X.ok hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl trivial)
  -- `+past`
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  -- `p` toward its register, and `+copy`
  obtain ⟨hpb, PP, gb, RUN, PN0, JT, NJ, ET, BT, FX, PN1, NX, CT, ST, KT, PT, GT, VT⟩ := pair_tail (gul := gul) env code hpre hE rp p hp region hlt1 X
    (surQ := lazyReg rQ) (surP := lazyReg rP)
    (fun r hr => by rw [rQe r hr]; exact hQ1)
    (fun r hr => by rw [rPe r hr]; exact ⟨hP1, hP3⟩)
    (by simp [lazyReg, flattenNeed])
    (fun r hr => by rw [rPe r hr]; exact hPc)
    (fun r hr => by rw [rPe r hr]; exact hPo)
    (fun r hr hr' => hPQ ((rPe r hr).symm.trans (rQe r hr')))
    trivial rfl trivial PQ hG3 gQ hride hp5 h6 h7 (fun _ => ⟨rfl, rfl⟩)
    (fun _ h => Bool.noConfusion (show true = false from h)) hOb hC3
  refine ⟨VT, hpb, PP, gb, ?_, PN0, JT, NJ, ET, BT, FX, PN1, NX, CT, ST, KT, PT, GT⟩
  -- (RUN)
  intro σ w argD subj rs n f hW hN hRA hO hFp hFq hRp hRq hSp hSq'
  obtain ⟨fc, fP, hE1⟩ := RUN w argD rs n f hW hN hRA hO hFp hRp hSp
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1
    cases tp with
    | one x => exact ⟨f, fP, hE1⟩
    | two x => exact ⟨f, fP, hE1⟩
    | zero vp =>
      have hSq := hSq' vp hpv
      -- the world and the riders of the run of `q`: the riders, and the need of the register of `p`
      have hW3 : WOld w s3 (ofSure (lazyReg rQ) ::
          (((ofSure (lazyReg rP), vp, fP) :: rs : List Rider).map (·.1))) :=
        ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
          obtain ⟨ho, hrg⟩ := hW.frames e he
          refine ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ?_⟩
          obtain ⟨hlt, hne⟩ := hrg r hr
          refine ⟨Nat.lt_of_lt_of_le hlt X.re_le, fun l hl => ?_⟩
          simp only [List.map_cons, List.mem_cons] at hl
          rcases hl with rfl | rfl | hl
          · intro hx; rw [lazyRegs_ofSure] at hx; have := rQe r hx; omega
          · intro hx; rw [lazyRegs_ofSure] at hx; have := rPe r hx; omega
          · exact hne l hl, by wold_good⟩
      have hN3 : NeedsOK s3 (((ofSure (lazyReg rP), vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · refine ⟨fun r hr => ?_, fun e he => by cases he⟩
          rw [lazyRegs_ofSure] at hr
          rw [rPe r hr]; exact hP3
        · exact ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
            fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
      have hRA3 : RidersApart ((ofSure (lazyReg rQ), A 0, whole) ::
          (ofSure (lazyReg rP), vp, fP) :: rs) := by
        refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA⟩⟩
        · have hx : x ∈ lazyRegs (ofSure (lazyReg rQ)) := hx
          rw [lazyRegs_ofSure] at hx
          have e1 := rQe x hx
          rcases List.mem_cons.1 hb with rfl | hb
          · have hx' : x ∈ lazyRegs (ofSure (lazyReg rP)) := hx'
            rw [lazyRegs_ofSure] at hx'
            have := rPe x hx'; omega
          · have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
        · have hx : x ∈ lazyRegs (ofSure (lazyReg rP)) := hx
          rw [lazyRegs_ofSure] at hx
          have e1 := rPe x hx
          have := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'; omega
      have hLA3 : LabApart s3 (ofSure (lazyReg rQ))
          (ridersE ((ofSure (lazyReg rP), vp, fP) :: rs) ++ w.frames) := fun e he => by cases he
      obtain ⟨fq, hE2⟩ := EQ w argD ((ofSure (lazyReg rP), vp, fP) :: rs) n fc hW3 hN3 hRA3 hLA3 hO
        hFq (fun r hr => by
          rcases List.mem_cons.1 hr with rfl | hr
          · exact ridesOn_parts env.cod q _ _ (hasParts_lazyReg _ _)
          · exact hRq r hr) hSq
      have hE2' : RunSpec.blur (RunNexS (gul := gul) w s5 nexFol subj fc
            (riders nexFol.th.there ((ofSure (lazyReg rP), vp, fP) :: rs))) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero vq) => KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg rQ)) (jmp0 ob)) vq fq
                ((ofSure (lazyReg rP), vp, fP) :: rs)
            | r => r) := hE2
      refine ⟨fq, fP, ?_⟩
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE2'
        cases tq with
        | one x => exact hE1.trans hE2'
        | two x => exact hE1.trans hE2'
        | zero vq =>
          refine (hE1.trans hE2').trans ?_
          show RunSpec.blur (KS (gul := gul) w s3 (CGoalL.next (ofSure (lazyReg rQ)) (jmp0 ob)) vq fq
              ((ofSure (lazyReg rP), vp, fP) :: rs)) =
            RunSpec.blur (RunS (gul := gul) w s3 (jmp0 ob)
              (riders ob ((ofSure (lazyReg rQ), vq, fq) :: (ofSure (lazyReg rP), vp, fP) :: rs)))
          rw [riders_cons _ (ofSure (lazyReg rQ))]; rfl

/-- `pairB_core_core` without the view of the tail (the statement that the callers read). -/
theorem pairB_core {Dom : Type} {project : Dom → Noun} (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : NextOn project ans gul (Ents E) pre rp env code p) (hq : NextOn project ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region) (hp3 : pre s3) (rP rQ ob : Nat)
    (hQ1 : s1.g.re ≤ rQ) (hP1 : s1.g.re ≤ rP) (hP3 : rP < s3.g.re) (hPQ : rP ≠ rQ)
    (hPc : HoonMap.get s3.g.cond rP = none) (hPo : NoDef s3 rP)
    (hG3 : GoalN s3 (ofSure (lazyReg rQ)) (jmp0 ob))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg rQ)) (jmp0 ob)) region s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg rP)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hOb : s1.g.bo ≤ ob → Own s3 ob) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    pre sb ∧ (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      ((jmp0 ob).there < s1.g.bo → (jmp0 ob).there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ (jmp0 ob).there → NoJmp s3 (jmp0 ob).there) →
      (SoftTop s1 → BornP s1.g.bo s3 (jmp0 ob).there) →
      (FamX s1 s3 (ofSure surG) (ofSure (lazyReg rQ)) (lazyReg rP)) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] ob [rQ, rP]) →
      PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    (∀ {σ : Type} (w : World σ) (argD : Dom), let subj := project argD; ∀ (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → Fits (gul := gul) code p subj → Fits (gul := gul) code q subj →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (nommA libT gul ans n w.trace subj p).isSome = true →
      (∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
        (nommA libT gul ans n w.trace subj q).isSome = true) →
      ∃ fq fP, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero vp) =>
            (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero vq) => RunS (gul := gul) w s3 (jmp0 ob)
                  (riders ob ((ofSure (lazyReg rQ), vq, fq) :: (ofSure (lazyReg rP), vp, fP) :: rs))
              | x => x)
          | x => x)) ∧
    (∀ (surG : Sure LS) (thG : Jmp), Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] ob [rQ, rP]) →
      PostN0 s1 sb (ofSure surG) thG region nex) ∧
    (∀ T : Nat → Prop, Jmps s1 s3 T → ((jmp0 ob).there < s1.g.bo → T (jmp0 ob).there) → Jmps s1 sb T) ∧
    NoJmp sb nex.th.there ∧
    (∀ T : Nat → Prop, EJ s1.g.bo s1 s3 T → TgtOK s1.g.bo s3 T (jmp0 ob).there → EJ s1.g.bo s1 sb T) ∧
    (BornP s1.g.bo s3 (jmp0 ob).there → BornP s1.g.bo sb nex.th.there) ∧
    (∀ surG : Sure LS, FamX s1 s3 (ofSure surG) (ofSure (lazyReg rQ)) (lazyReg rP) →
      FamP s1 sb (ofSure surG) nex.laz) ∧
    (∀ (surG : Sure LS) (thG : Jmp), Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) →
      ((jmp0 ob).there < s1.g.bo → (jmp0 ob).there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ (jmp0 ob).there → NoJmp s3 (jmp0 ob).there) →
      (SoftTop s1 → BornP s1.g.bo s3 (jmp0 ob).there) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] ob [rQ, rP]) →
      PostN1 s1 sb (ofSure surG) thG region nex) ∧
    (∀ surG : Sure LS, Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False) →
      Names s1 sb (fun x => x ∈ lazyRegs (ofSure surG))
        (fun o => ∃ q ∈ entries (A 0) (ofSure surG) whole, q.o = o)) ∧
    (SoftTop s1 → ChainN s1.g.bo sb) ∧ (BlkShape s1 → BlkShape sb) ∧ CelKeep s1 sb ∧ ParKeep s1 sb ∧
    CelG sb nex.laz nex.th :=
  (pairB_core_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp rq p q hp hq region (s1 := s1) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (sb := sb) hlt1 X hp3 rP rQ ob hQ1 hP1 hP3 hPQ hPc hPo hG3 (nexFol0 := nexFol0) (nexFol := nexFol) (nexSub := nexSub) (nex := nex) h4 h5 h6 h7 hOb hC3).2

/-- **The view of the ending from behind the blocks of the call**, with no goal in it (the last conjunct of the pair tail): from the side of the block of the call with the need of the call, to the need handed back.  A caller composes it with the form of ITS blocks: `VwG.then` toward a need, `VwHG.then` toward a goal without a need (`PostN0.toFlat`), the same from a state with `re-gen` set back. -/
theorem pairB_core_vw {Dom : Type} {project : Dom → Noun} (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : NextOn project ans gul (Ents E) pre rp env code p) (hq : NextOn project ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo)
    (X : CallExt s1 s3 region) (hp3 : pre s3) (rP rQ ob : Nat)
    (hQ1 : s1.g.re ≤ rQ) (hP1 : s1.g.re ≤ rP) (hP3 : rP < s3.g.re) (hPQ : rP ≠ rQ)
    (hPc : HoonMap.get s3.g.cond rP = none) (hPo : NoDef s3 rP)
    (hG3 : GoalN s3 (ofSure (lazyReg rQ)) (jmp0 ob))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg rQ)) (jmp0 ob)) region s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg rP)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hOb : s1.g.bo ≤ ob → Own s3 ob) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    Total.VwTodo → Total.VwG s3 sb [] ob [rQ, rP] nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) :=
  (pairB_core_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp rq p q hp hq region (s1 := s1) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (sb := sb) hlt1 X hp3 rP rQ ob hQ1 hP1 hP3 hPQ hPc hPo hG3 (nexFol0 := nexFol0) (nexFol := nexFol) (nexSub := nexSub) (nex := nex) h4 h5 h6 h7 hOb hC3).1

end Formalization.SkaModel.RunSpec
