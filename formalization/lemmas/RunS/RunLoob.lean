import lemmas.RunS.RunPairB
import lemmas.RunS.RunCallN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `[%3 p]` toward `%done` and `%pick`, `[%5 p q]` toward `%pick`, and when `+collapse-lazy-atom` hands back `~`

Track RN1, 2026-12-17 (Fable), SPEC-CASES section 8 (8.1, 8.5, 8.9).

```
=^  r-p  gen  re
=^  r-q  gen  re
=^  o=@uwoo  gen
  ?-  -.goal
    %pick  (emit ~ ~ %eqq r-p r-q [z o]:goal)
    ...
  ==
=^  nex-q  gen  $(nomm q.nomm, goal [%next (lazy-from-reg r-q) ~ o])
=^  nex-q  gen  (past nex-q p.nomm region)
=^  nex-p  gen  $(nomm p.nomm, goal [%next (lazy-from-reg r-p) then.nex-q])
(copy nex-p laz.nex-q)
```

What is here is LESS than the laws of `[%5 p q]` and `[%3 p]`: of `[%3 p]` the goals without a need (`%done`
and `%pick`, `three_flatS`, `three_flatH`), of `[%5 p q]` the goal `%pick` only.  The goal `%next` is not proved
for either, the goal `%done` is not proved for `[%5 p q]`, nothing of `[%4 p]` is, and the law toward `%next` as `PostN` states it is FALSE for `%3`, `%4` and `%5` (SPEC-CASES 8.9,
finding F-K: `+collapse-lazy-atom` adds ops to the goal's target block in place, Hoon lines 6021 and 6029).

Contents: `collapseS_isNone`, `collapse_isNone` (`?~ a !!` of `%3`, Hoon line 4127, is never taken), `RunS_reS`,
`via2_run` (a new block that only branches, reached with two new registers), `annot_five`, `Fits.five`,
`FitsS.five`, `ridesOn_five`, `five_pick`, `five_pickS`, `five_pickH`, `annot_three`, `Fits.three`,
`FitsS.three`, `three_pick`, `three_pickS`, `three_pickH`, `doneS`, `doneBlocks_some`, `doneS_ext`, `doneS_blk0`,
`doneS_blk1`, `doneS_run`, `Post.after_ext`, `done_of_pick`, `loob_three`, `three_done`, `three_flatS`,
`three_flatH`.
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

/-! ## 1. `+collapse-lazy-atom` hands back `~` exactly when the need is none-equivalent -/

/-- **`+collapse-lazy-atom` (Hoon line 6012), `mono` `|`**: when the call ends, it hands back `~` exactly when
the need is none-equivalent (Hoon line 6017).  So in `[%3 p]` toward `%next`, whose need is not none-equivalent
on that path (Hoon line 4124), `?~ a !!` (Hoon line 4127) is never taken. -/
theorem collapseS_isNone {nex : NextL LS} {s s' : GenSf TM} {a : Option (Nat × Nat)}
    (h : collapseLazyAtomLS nex s = some (a, s')) : a.isNone = noneEquivalentL nex.laz := by
  unfold collapseLazyAtomLS at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    cases hn : noneEquivalentL nex.laz with
    | true =>
      rw [hn] at h
      have h' : some ((Option.none : Option (Nat × Nat)), s) = some (a, s') := h
      cases h'; rfl
    | false =>
      rw [hn] at h
      obtain ⟨⟨nedSure, lop⟩, s1, h1, h⟩ := bind_some h
      obtain ⟨u, s2, h2, h⟩ := bind_some h
      obtain ⟨⟨r, there⟩, s3, h3, h⟩ := bind_some h
      obtain ⟨g, s4, h4, h⟩ := bind_some h
      by_cases hd : g.g.drop = true
      · rw [if_pos hd] at h
        have h' : some (some (r, there), s4) = some (a, s') := h
        cases h'; rfl
      · rw [if_neg hd] at h
        obtain ⟨u', s5, h5, h⟩ := bind_some h
        have h' : some (some (r, there), s5) = some (a, s') := h
        cases h'; rfl

/-- **The same at `mono` `&`** (`collapseLazyAtomL`, no soft label in the need). -/
theorem collapse_isNone {nex : NextL LS} {s s' : GenSf TM} {a : Option (Nat × Nat)}
    (h : liftS (collapseLazyAtomL nex) s = some (a, s')) : a.isNone = noneEquivalentL nex.laz := by
  unfold collapseLazyAtomL at h
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at h; cases h
  · rw [if_neg ha] at h
    cases hn : noneEquivalentL nex.laz with
    | true =>
      rw [hn] at h
      have h' : some ((Option.none : Option (Nat × Nat)), s) = some (a, s') := h
      cases h'; rfl
    | false =>
      rw [hn] at h
      obtain ⟨⟨nedSure, lop⟩, s1, h1, h⟩ := liftS_bind_some h
      obtain ⟨u, s2, h2, h⟩ := liftS_bind_some h
      obtain ⟨⟨r, there⟩, s3, h3, h⟩ := liftS_bind_some h
      obtain ⟨g, s4, h4, h⟩ := liftS_bind_some h
      by_cases hd : g.drop = true
      · rw [if_pos hd] at h
        have h' : some (some (r, there), s4) = some (a, s') := h
        cases h'; rfl
      · rw [if_neg hd] at h
        obtain ⟨u', s5, h5, h⟩ := liftS_bind_some h
        have h' : some (some (r, there), s5) = some (a, s') := h
        cases h'; rfl

/-! ## 2. A new block that only branches, reached with two new registers -/

/-- `re` leaves every run from an old block as it was. -/
theorem RunS_reS {s : GenSf TM} (hok : StOK s) (w : World σ) (t : Jmp) (ht : t.there < s.g.bo) (rq : List Req) :
    RunS (gul := gul) w (reS s) t rq = RunS (gul := gul) w s t rq :=
  RunS_frame (gul := gul) hok (fun _ _ => rfl) w w rfl rfl rfl rfl rq rq
    (fun x _ => HSame.of_labs rfl rfl rfl rfl x) (fun _ _ _ => rfl) t ht

/-- **A new block that only branches, when the two new registers that it reads send it to the target `t`**: the
run of the new state from the new block, under the requests of the two registers `re-gen + 1` and `re-gen` and
the riders, is the run of the old state from `t` under the riders. -/
theorem via2_run {sa sb : GenSf TM} (hok : StOK sa)
    (hfr : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o)
    (hsoft : sb.soft = sa.soft) (hsofp : sb.sofp = sa.sofp) (hcond : sb.g.cond = sa.g.cond)
    (fin : Termin) (ho : HoonMap.get (unpM sb.g) sa.g.bo = some ⟨[], [], fin⟩)
    (t : Nat) (bt : Blob) (hbt : HoonMap.get (unpM sa.g) t = some bt) (hpt : bt.par = [])
    (hst : HoonMap.get sa.soft t = none)
    (w : World σ) (v1 v2 : Noun) (f1 f2 : Form) (rs : List Rider)
    (hW : WOld w sa (rs.map (·.1))) (hN : NeedsOK sa (rs.map (·.1))) (hRA : RidersApart rs)
    (hjump : ∀ m2, HoonMap.get m2 (sa.g.re + 1) = some (some v1) → HoonMap.get m2 sa.g.re = some (some v2) →
      finStep w.O gul fin w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩))) :
    RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ (riders sa.g.bo
        ((ofSure (lazyReg (sa.g.re + 1)), v1, f1) :: (ofSure (lazyReg sa.g.re), v2, f2) :: rs)) =
      RunS (gul := gul) w sa ⟨[], t⟩ (riders t rs) := by
  have ht : t < sa.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have n1 : HoonMap.get sa.sofp sa.g.bo = none := hok.sofp_none (Nat.le_refl _)
  have n2 : HoonMap.get sa.sofp t = none := hok.not_label (by rw [hbt]; rfl)
  have hEl : ∀ q ∈ ridersE rs, q.o < sa.g.bo := hN.ridersE_lt hok
  have hFl : ∀ q ∈ w.frames, q.o < sa.g.bo := fun q hq => (hW.frames q hq).1
  have e0 : ∀ x, riders x ((ofSure (lazyReg (sa.g.re + 1)), v1, f1) :: (ofSure (lazyReg sa.g.re), v2, f2) :: rs) =
      [(⟨x, lazyReg (sa.g.re + 1), v1, f1⟩ : Req), ⟨x, lazyReg sa.g.re, v2, f2⟩] ++ riders x rs := by
    intro x; rw [riders_cons, riders_cons]; rfl
  have eS : ∀ x, ((⟨0, lazyReg (sa.g.re + 1), v1, f1⟩ : Req) :: ⟨0, lazyReg sa.g.re, v2, f2⟩ ::
        ridersS 0 rs).map (atO x) =
      ⟨x, lazyReg (sa.g.re + 1), v1, f1⟩ :: ⟨x, lazyReg sa.g.re, v2, f2⟩ :: ridersS x rs := by
    intro x; rw [List.map_cons, List.map_cons, ridersS_atO]; rfl
  have hreg : ∀ e ∈ riders t rs ++ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < sa.g.re := by
    intro e he x hx
    rcases List.mem_append.1 he with h1 | h1
    · obtain ⟨rd, hrd, hall⟩ := riders_regs h1
      exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 x (hall x hx)
    · exact ((hW.frames e h1).2 x hx).1
  have stepA : RunS (gul := gul) w sb ⟨[], sa.g.bo⟩
        ([(⟨sa.g.bo, lazyReg (sa.g.re + 1), v1, f1⟩ : Req), ⟨sa.g.bo, lazyReg sa.g.re, v2, f2⟩] ++
          riders sa.g.bo rs) =
      RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ ((⟨sa.g.bo, lazyReg (sa.g.re + 1), v1, f1⟩ :: ⟨sa.g.bo, lazyReg sa.g.re, v2, f2⟩ ::
        ridersS sa.g.bo rs) ++ ridersE rs) := by
    refine RunS_reqEq w _ ((ReqEq.refl [(⟨sa.g.bo, lazyReg (sa.g.re + 1), v1, f1⟩ : Req),
      ⟨sa.g.bo, lazyReg sa.g.re, v2, f2⟩]).append (riders_split _ rs hRA)) ?_
    rw [labs_sofp hsofp, labs_sofp hsofp]
    show labs sa ([_, _] ++ riders sa.g.bo rs) = labs sa ([_, _] ++ (ridersS sa.g.bo rs ++ ridersE rs))
    rw [labs_append, labs_append, labs_riders n1, labs_append, labs_ridersS n1, List.nil_append]
  have stepB : RunS (gul := gul) w sb ⟨[], sa.g.bo⟩ ((⟨sa.g.bo, lazyReg (sa.g.re + 1), v1, f1⟩ ::
        ⟨sa.g.bo, lazyReg sa.g.re, v2, f2⟩ :: ridersS sa.g.bo rs) ++ ridersE rs) =
      RunS (gul := gul) w sa ⟨[], t⟩ ((⟨t, lazyReg (sa.g.re + 1), v1, f1⟩ :: ⟨t, lazyReg sa.g.re, v2, f2⟩ :: ridersS t rs) ++
        ridersE rs) := by
    have := RunS_via_at (gul := gul) hok hfr hsoft hsofp hcond fin ho t bt hbt hpt w
      ((⟨0, lazyReg (sa.g.re + 1), v1, f1⟩ : Req) :: ⟨0, lazyReg sa.g.re, v2, f2⟩ :: ridersS 0 rs) (ridersE rs)
      hEl hFl (fun m2 hm => by
        have q1 : fillReq w.store ⟨sa.g.bo, lazyReg (sa.g.re + 1), v1, f1⟩ =
            some (HoonMap.put w.store (sa.g.re + 1) (some v1)) := fillReq_this _ _ _ _ _
        have q2 : fillReq (HoonMap.put w.store (sa.g.re + 1) (some v1)) ⟨sa.g.bo, lazyReg sa.g.re, v2, f2⟩ =
            some (HoonMap.put (HoonMap.put w.store (sa.g.re + 1) (some v1)) sa.g.re (some v2)) :=
          fillReq_this _ _ _ _ _
        rw [eS, fills_cons, q1] at hm
        have hm1 : fills (HoonMap.put w.store (sa.g.re + 1) (some v1))
            (⟨sa.g.bo, lazyReg sa.g.re, v2, f2⟩ :: ridersS sa.g.bo rs) = some m2 := hm
        rw [fills_cons, q2] at hm1
        have hm' : fills (HoonMap.put (HoonMap.put w.store (sa.g.re + 1) (some v1)) sa.g.re (some v2))
            (ridersS sa.g.bo rs) = some m2 := hm1
        have hno : ∀ r, sa.g.re ≤ r → ∀ q ∈ ridersS sa.g.bo rs, r ∉ flattenNeed q.sur.ned := by
          intro r hr q hq hin
          simp only [ridersS, List.mem_map] at hq
          obtain ⟨rd, hrd, rfl⟩ := hq
          exact absurd (hN.sure_lt rd hrd _ hin) (by omega)
        refine hjump m2 ?_ ?_
        · rw [fills_get _ _ _ hm' (sa.g.re + 1) (hno _ (Nat.le_succ _)), HoonMap.get_put,
            if_neg (by omega), HoonMap.get_put, if_pos rfl]
        · rw [fills_get _ _ _ hm' sa.g.re (hno _ (Nat.le_refl _)), HoonMap.get_put, if_pos rfl])
    rwa [eS, eS] at this
  have stepC : RunS (gul := gul) w sa ⟨[], t⟩ ((⟨t, lazyReg (sa.g.re + 1), v1, f1⟩ :: ⟨t, lazyReg sa.g.re, v2, f2⟩ ::
        ridersS t rs) ++ ridersE rs) =
      RunS (gul := gul) w sa ⟨[], t⟩ ([(⟨t, lazyReg (sa.g.re + 1), v1, f1⟩ : Req), ⟨t, lazyReg sa.g.re, v2, f2⟩] ++
        riders t rs) := by
    refine RunS_reqEq w _ ((ReqEq.refl [(⟨t, lazyReg (sa.g.re + 1), v1, f1⟩ : Req),
      ⟨t, lazyReg sa.g.re, v2, f2⟩]).append (riders_split _ rs hRA).symm) ?_
    show labs sa ([_, _] ++ (ridersS t rs ++ ridersE rs)) = labs sa ([_, _] ++ riders t rs)
    rw [labs_append, labs_append, labs_append, labs_riders n2, labs_ridersS n2, List.nil_append]
  rw [e0, stepA, stepB, stepC]
  -- the request of `re-gen + 1` is dropped in the state after one `re`, that of `re-gen` in the state itself
  have d1 : RunS (gul := gul) w (reS sa) (jmp0 t)
        (⟨t, lazyReg (sa.g.re + 1), v1, f1⟩ :: ⟨t, lazyReg sa.g.re, v2, f2⟩ :: riders t rs) =
      RunS (gul := gul) w (reS sa) (jmp0 t) (⟨t, lazyReg sa.g.re, v2, f2⟩ :: riders t rs) := by
    refine RunS_drop_fresh (StOK_re hok) t ⟨bt, hbt, hpt⟩ hst w ⟨t, lazyReg (sa.g.re + 1), v1, f1⟩ rfl _
      (sa.g.re + 1) (Nat.le_refl _) v1 (fun m => fillReq_this _ _ _ _ _) (fun e he x hx => ?_)
    show x < sa.g.re + 1
    rcases List.mem_append.1 he with h1 | h1
    · rcases List.mem_cons.1 h1 with rfl | h1
      · have : x = sa.g.re := by simpa [lazyReg, flattenNeed] using hx
        omega
      · exact Nat.lt_succ_of_lt (hreg e (List.mem_append_left _ h1) x hx)
    · exact Nat.lt_succ_of_lt (hreg e (List.mem_append_right _ h1) x hx)
  have d2 : RunS (gul := gul) w sa (jmp0 t) (⟨t, lazyReg sa.g.re, v2, f2⟩ :: riders t rs) = RunS (gul := gul) w sa (jmp0 t) (riders t rs) :=
    RunS_drop_fresh (gul := gul) hok t ⟨bt, hbt, hpt⟩ hst w ⟨t, lazyReg sa.g.re, v2, f2⟩ rfl _ sa.g.re (Nat.le_refl _) v2
      (fun m => fillReq_this _ _ _ _ _) hreg
  rw [RunS_reS hok w (jmp0 t) ht, RunS_reS hok w (jmp0 t) ht] at d1
  exact d1.trans d2

/-! ## 3. `[%5 p q]` toward `%pick` -/

theorem annot_five {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n5 p q →
      (∃ b, Annot libT code P b p) ∧ (∃ c, Annot libT code P c q) := by
  induction h with
  | n5 hb hc => intro e; cases e; exact ⟨⟨_, hb⟩, ⟨_, hc⟩⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

theorem Fits.five {code : Bell → Option Nomm} {p q : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n5 p q) subj) : Fits (gul := gul) code p subj ∧ Fits (gul := gul) code q subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨_, hAp⟩, _, hAq⟩ := annot_five hA rfl
  have hF' : FolAt (gul := gul) code p subj ∧ FolAt (gul := gul) code q subj := by simpa only [FolAt] using hF
  exact ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2⟩⟩

theorem FitsS.five {code : Bell → Option Nomm} {sup : Option Nomm} {p q : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.n5 p q) subj) : FitsS (gul := gul) code sup p subj ∧ FitsS (gul := gul) code sup q subj :=
  ⟨⟨h.1.five.1, h.2⟩, ⟨h.1.five.2, h.2⟩⟩

/-- A need that may ride on the run of `[%5 p q]` may ride on the runs of its two parts: `+hinted` of `[%5 p q]`
is the `|` of `+hinted` of the parts (Hoon line 8065). -/
theorem ridesOn_five (cod : Bell → Option Bool) (p q : Nomm) (l : Lazy LS) (v : Noun)
    (h : ridesOn cod (Nomm.n5 p q) l v = true) : ridesOn cod p l v = true ∧ ridesOn cod q l v = true := by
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
/-- **`[%5 p q]` toward `%pick`** (Hoon lines 4162 to 4198, the branch `%pick` of line 4171), from the state
`s1`: the block `[~ ~ %eqq r-p r-q z o]`, `q` toward `r-q` at it, `+past`, `p` toward `r-p`, `+copy`.  From the
laws of `p` and `q` toward `%next`. -/
theorem five_pick (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E) {sup : Option Nomm}
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p) (hq : RunLawNGA ans gul (Ents E) pre rq env code sup q)
    (region : List Nat) {s1 s4 s5 s6 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (z o : Jmp)
    (hG : GoalOK s1 (CGoalL.pick z o))
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : rq (CGoalL.next (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo)) region
      (emitS (reS (reS s1)) ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) z o⟩) = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ Post s1 sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n5 p q) (CGoalL.pick z o) s1 sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨za, zt⟩ := z
  obtain ⟨oa, ot⟩ := o
  obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo', hbo, hpo⟩, hsz, hso, hzc, hoc⟩ := hG
  have hza : za = [] := hza
  have hoa : oa = [] := hoa
  subst hza hoa
  have hbz : HoonMap.get (unpM s1.g) zt = some bz := hbz
  have hbo : HoonMap.get (unpM s1.g) ot = some bo' := hbo
  have hsz : HoonMap.get s1.soft zt = none := hsz
  have hso : HoonMap.get s1.soft ot = none := hso
  have hzt : zt < s1.g.bo := unpM_lt hok (by rw [hbz]; rfl)
  have hot : ot < s1.g.bo := unpM_lt hok (by rw [hbo]; rfl)
  have X0 : CallExt s1 (emitS (reS (reS s1))
      ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) ⟨[], zt⟩ ⟨[], ot⟩⟩) region := by
    refine ((CallExt.refl hok region).re.re).emit (hNew := newOK_two (z := ⟨[], zt⟩) (o := ⟨[], ot⟩) List.nodup_nil rfl rfl
      rfl (par_nil_of_unp ⟨bz, hbz, hpz⟩) (par_nil_of_unp ⟨bo', hbo, hpo⟩))
      (hcl := by
        intro t ht; simp [finTargets] at ht
        rcases ht with rfl | rfl
        · exact hzc.same rfl
        · exact hoc.same rfl) _ ?_ ?_ ?_ ?_
    · intro t ht
      simp [finTargets] at ht
      rcases ht with rfl | rfl <;> assumption
    · intro x hx
      simp [Opt.blockDefs] at hx
    · intro x hx
      simp [Opt.finRegs, Opt.jmpRegs] at hx
      show x < s1.g.re + 1 + 1
      omega
    · intro t ht
      simp [finTargets] at ht
      rcases ht with rfl | rfl <;> assumption
  obtain ⟨s3, hs3⟩ : ∃ s3 : GenSf TM, s3 =
      emitS (reS (reS s1)) ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) ⟨[], zt⟩ ⟨[], ot⟩⟩ := ⟨_, rfl⟩
  rw [← hs3] at h4 X0
  have hre3 : s3.g.re = s1.g.re + 1 + 1 := by rw [hs3]; rfl
  have hso3 : s3.soft = s1.soft := by rw [hs3]; rfl
  have hsp3 : s3.sofp = s1.sofp := by rw [hs3]; rfl
  have hco3 : s3.g.cond = s1.g.cond := by rw [hs3]; rfl
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hu1 : unproxy s1.g.cond (s1.g.re + 1) = s1.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  have hb : HoonMap.get (unpM s3.g) s1.g.bo =
      some ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) ⟨[], zt⟩ ⟨[], ot⟩⟩ := by
    rw [hs3, get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (⟨[], [], Termin.eqq (unproxy s1.g.cond s1.g.re)
      (unproxy s1.g.cond (s1.g.re + 1)) ⟨[], zt⟩ ⟨[], ot⟩⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0, hu1]
  have hfr : ∀ x, x < s1.g.bo → HoonMap.get (unpM s3.g) x = HoonMap.get (unpM s1.g) x := by
    intro x hx
    rw [hs3, get_unpM_emitS]
    show (if x = s1.g.bo then _ else _) = _
    rw [if_neg (Nat.ne_of_lt hx)]; rfl
  have rQ : ∀ r, r ∈ flattenNeed (lazyReg (s1.g.re + 1) : Sure LS).ned → r = s1.g.re + 1 := fun r hr => by
    simpa [lazyReg, flattenNeed] using hr
  have hG3 : GoalN s3 (ofSure (lazyReg (s1.g.re + 1))) (jmp0 s1.g.bo) := by
    refine ⟨rfl, ⟨_, hb, rfl⟩, ?_, fun x hx => (by cases hx), fun r hr => ?_, ?_, fun r hr => ?_,
      fun r hr => ?_, OwnG.ofSure _ ((Own.of_ge hok (Nat.le_refl _)).same hso3),
      CelG.ofSure _ (by rw [hs3]; exact CelLab.emitS_new (reS (reS s1)) opsCel_nil)⟩
    rotate_right 1
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hs3]
      exact NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_succ _) rfl rfl rfl _ (by
        simp [Opt.blockDefs])
    · show HoonMap.get s3.soft s1.g.bo = none
      rw [hso3]; exact hok.soft_none (Nat.le_refl _)
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hre3]; omega
    · rw [lazyRegs_ofSure]; simp [lazyReg, flattenNeed]
    · rw [lazyRegs_ofSure] at hr
      rw [rQ r hr, hco3]; exact cond_none_of_ge hok (Nat.le_succ _)
  obtain ⟨VT, hpb, PP, gb, RUN, PN0, JT, NJ, ET, BT, FX, _, NX, CT, ST, KT, PT, GT⟩ := pairB_core_core (gul := gul) env code hpre hE rp rq p q hp hq region (fun o h => unpM_lt hok h) X0
    (hpre.same hso3 hp1) s1.g.re (s1.g.re + 1) s1.g.bo (Nat.le_succ _) (Nat.le_refl _) (by rw [hre3]; omega)
    (by omega) (by rw [hco3]; exact cond_none_of_ge hok (Nat.le_refl _))
    (by
      rw [hs3]
      exact NoDef.emitOf (sa := s1) (s := reS (reS s1)) hok (Nat.le_refl _) rfl rfl rfl _ (by
        simp [Opt.blockDefs])) hG3 h4 h5 h6 h7
    (fun _ => (Own.of_ge hok (Nat.le_refl _)).same hso3) (fun hs => ChainN.ofSame hs hso3)
  refine ⟨hpb, (PN0 Sure.bunt ⟨[], s1.g.bo⟩ (by
    rw [hs3]
    exact Defs.emitOf (sa := s1) (s := reS (reS s1)) hok rfl rfl rfl _ (by simp [Opt.blockDefs])) (fun _ hok' hG' => (GoalN.no_fake hok' hG' rfl).elim)).toFlat _ (JT _ (by
    rw [hs3]
    exact Jmps.emitOf (sa := s1) (s := reS (reS s1)) rfl rfl (Nat.le_refl _) _ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht))
    (fun h => absurd (show s1.g.bo < s1.g.bo from h) (Nat.lt_irrefl _))) (fun _ => NJ)
    (fun _ => ET _ (by
      rw [hs3]
      exact EJ.emitOf (sa := s1) (s := reS (reS s1)) (StOK_re (StOK_re hok)) rfl rfl _ (fun t ht => by
        simp [finTargets] at ht; exact Or.inr ht))
      ⟨Or.inl (Nat.le_refl _), fun _ => by
        rw [hs3]
        exact (NoJmp.of_ge hok (Nat.le_refl _)).emitOf (s := reS (reS s1)) rfl rfl _ (fun hm => by
          simp [finTargets] at hm; omega)⟩)
    (fun hs => BT (by rw [hs3]; exact BornP.same hs (by rfl) _)) CT
    (fun hH => FX Sure.bunt (by
      rw [hs3]
      exact FamX.ofEmit (sa := s1) (s := reS (reS s1)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
        (by show s1.g.re ≤ s1.g.re + 1 + 1; omega) _
        (fun x hx => by
          have hx' : x = s1.g.re ∨ x = s1.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs] using hx
          rcases hx' with rfl | rfl
          · exact Or.inl (Nat.le_refl _)
          · exact Or.inl (Nat.le_succ _))
        (fun x hx => Or.inl (by
          have e : x = s1.g.re + 1 := by simpa [lazyReg, flattenNeed] using hx
          omega))
        (fun x hx => Or.inl (by
          have e : x = s1.g.re := by simpa [lazyReg, flattenNeed] using hx
          omega)))
      (FamG.ofSureFree hH (fun x hx => by cases hx)))
    ((NX Sure.bunt (by
      rw [hs3]
      exact Names.ofEmit (sa := s1) (s := reS (reS s1)) hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
        (Nat.le_refl _) _
        (fun x hx => by
          have hx' : x = s1.g.re ∨ x = s1.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs] using hx
          rcases hx' with rfl | rfl
          · exact Or.inl (Nat.le_refl _)
          · exact Or.inl (Nat.le_succ _)))).wide (fun x _ h => by rw [lazyRegs_bunt] at h; cases h)
      (fun _ _ ⟨q, hq, _⟩ => by cases hq)) ST KT PT GT
    -- the flat view: the block of the test from the heads of the pick (`VwF.finBlock`), then the view of the
    -- pair's ending from behind it
    (fun hT => by
      have V3 := VT hT
      rw [hs3] at V3
      have L : Total.VwHG s1 (emitS (reS (reS s1)) ⟨[], [], Termin.eqq s1.g.re (s1.g.re + 1) ⟨[], zt⟩ ⟨[], ot⟩⟩)
          (Total.flatHeads (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩ : CGoalL LS)) [] s1.g.bo [s1.g.re + 1, s1.g.re] :=
        Total.VwF.toHG (Total.VwF.finBlock (s1 := s1) (s0 := reS (reS s1))
          (surN := ⟨Need.pair (Need.this (s1.g.re + 1)) (Need.this s1.g.re), HoonSet.empty⟩)
          rfl rfl rfl rfl rfl (StOK_re (StOK_re hok))
          (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
          (by intro j hj; simp [Opt.getJmps] at hj; rcases hj with rfl | rfl <;> rfl)
          (by
            intro x hx
            have hx' : x = s1.g.re ∨ x = s1.g.re + 1 := by simpa [Opt.finRegs, Opt.jmpRegs] using hx
            rcases hx' with rfl | rfl
            · rw [show unproxy (reS (reS s1)).g.cond s1.g.re = s1.g.re from hu0]; simp [flattenNeed]
            · rw [show unproxy (reS (reS s1)).g.cond (s1.g.re + 1) = s1.g.re + 1 from hu1]; simp [flattenNeed])
          (by intro t ht; simp [finTargets] at ht; simp [Total.flatHeads]; exact ht))
      exact Total.VwHG.toF (L.then V3 (Nat.le_succ _) (by show s1.g.re ≤ s1.g.re + 1 + 1; omega)
        (fun q hq => by cases hq)
        (fun r hr => by
          have h := Total.mem_sideRegs_nil.1 hr
          simp at h
          omega))), ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA _ hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.five
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun x =>
        tbind (nommA libT gul ans n w.trace subj q) fun y => some (Tone.zero (eqCode x y)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fq, fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO.pred hFp hFq
    (fun r hr => (ridesOn_five env.cod p q r.1 r.2.1 (hR r hr)).1)
    (fun r hr => (ridesOn_five env.cod p q r.1 r.2.1 (hR r hr)).2) hSp
    (fun vp hvp => by rw [hvp] at hS; exact tbind_isSome _ _ hS)
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n5 p q) with
      | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := tbind_isSome _ _ hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some tq =>
        rw [hqv] at hE1
        cases tq with
        | one x => exact hE1
        | two x => exact hE1
        | zero vq =>
          refine hE1.trans ?_
          show RunSpec.blur (RunS (gul := gul) w s3 (jmp0 s1.g.bo) (riders s1.g.bo
              ((ofSure (lazyReg (s1.g.re + 1)), vq, fq) :: (ofSure (lazyReg s1.g.re), vp, fP) :: rs))) =
            RunSpec.blur (KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (eqCode vp vq) f rs)
          congr 1
          by_cases hv : vp = vq
          · have hk : KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (eqCode vp vq) f rs =
                RunS (gul := gul) w s1 ⟨[], zt⟩ (riders zt rs) := by
              simp [KS, eqCode, hv]
            rw [hk]
            exact via2_run (gul := gul) hok hfr hso3 hsp3 hco3 _ hb zt bz hbz hpz hsz w vq vp fq fP rs hW hN hRA
              (fun m2 h1 h2 => by simp [finStep, read, h1, h2, hv])
          · have hk : KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (eqCode vp vq) f rs =
                RunS (gul := gul) w s1 ⟨[], ot⟩ (riders ot rs) := by
              simp [KS, eqCode, hv]
            rw [hk]
            exact via2_run (gul := gul) hok hfr hso3 hsp3 hco3 _ hb ot bo' hbo hpo hso w vq vp fq fP rs hW hN hRA
              (fun m2 h1 h2 => by simp [finStep, read, h1, h2, hv])

/-- **`[%5 p q]` toward `%pick`, `mono` `|`** (`runLCS2`), whatever soft calls are open. -/
theorem five_pickS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup q) env code sup q)
    (z o : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n5 p q) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o)) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n5 p q) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  rw [runLCS2] at h
  obtain ⟨rP, s2, h1, h⟩ := bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨rQ, s2', h2, h⟩ := bind_some h
  cases (re_eq (reS sa)).symm.trans h2
  obtain ⟨ob, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact five_pick (gul := gul) env code PreOK.envIf hE _ _ p q hp hq region hok hps z o hG h4 h5 h6
    ((twin_copyLS (D := fun _ => False) nexSub nexFol.laz).toLift h7)

/-- **`[%5 p q]` toward `%pick`, `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem five_pickH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p q : Nomm) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup q) env code sup q)
    (z o : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n5 p q) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o)) :
    SoftNone sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n5 p q) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  have h : liftS (runLCHR env snd true sup (Nomm.n5 p q) (CGoalL.pick z o) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨rP, s2, h1, h⟩ := liftS_bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨rQ, s2', h2, h⟩ := liftS_bind_some h
  cases (re_eq (reS sa)).symm.trans h2
  obtain ⟨ob, s3, h3, h⟩ := liftS_bind_some h
  cases (emit_eq (reS (reS sa)) _ hok.nodrop).symm.trans h3
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  exact five_pick (gul := gul) env code PreOK.none hE (runH env snd sup p) (runH env snd sup q) p q hp hq region hok hps z o hG
    h4 h5 h6 h7

/-! ## 4. `[%3 p]` toward `%pick` -/

theorem annot_three {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p : Nomm}
    (h : Annot libT code P f nm) : nm = Nomm.n3 p → ∃ b, Annot libT code P b p := by
  induction h with
  | n3 hb => intro e; cases e; exact ⟨_, hb⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

theorem Fits.three {code : Bell → Option Nomm} {p : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n3 p) subj) : Fits (gul := gul) code p subj := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨_, hAp⟩ := annot_three hA rfl
  have hF' : FolAt (gul := gul) code p subj := by simpa only [FolAt] using hF
  exact ⟨⟨P, _, hAp, hP⟩, hF'⟩

theorem FitsS.three {code : Bell → Option Nomm} {sup : Option Nomm} {p : Nomm} {subj : Noun}
    (h : FitsS (gul := gul) code sup (Nomm.n3 p) subj) : FitsS (gul := gul) code sup p subj := ⟨h.1.three, h.2⟩

set_option maxHeartbeats 3200000 in
/-- **`[%3 p]` toward `%pick`** (Hoon lines 4108 to 4134, the branch `%pick` of line 4113), from the state `s1`:
the block `[~ ~ %clq r z o]` and `p` toward `r` at it.  From the law of `p` toward `%next`. -/
theorem three_pick (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) (z o : Jmp)
    (hG : GoalOK s1 (CGoalL.pick z o)) {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) region
      (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re z o⟩) = some (nex, sb)) :
    pre sb ∧ Post s1 sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n3 p) (CGoalL.pick z o) s1 sb nex ∧ Ents E sb nex.laz := by
  obtain ⟨za, zt⟩ := z
  obtain ⟨oa, ot⟩ := o
  have hG0 := hG
  obtain ⟨hza, hoa, ⟨bz, hbz, hpz⟩, ⟨bo', hbo, hpo⟩, hsz, hso, hzc, hoc⟩ := hG
  have hza : za = [] := hza
  have hoa : oa = [] := hoa
  subst hza hoa
  have hbz : HoonMap.get (unpM s1.g) zt = some bz := hbz
  have hbo : HoonMap.get (unpM s1.g) ot = some bo' := hbo
  have hsz : HoonMap.get s1.soft zt = none := hsz
  have hso : HoonMap.get s1.soft ot = none := hso
  have hzt : zt < s1.g.bo := unpM_lt hok (by rw [hbz]; rfl)
  have hot : ot < s1.g.bo := unpM_lt hok (by rw [hbo]; rfl)
  have hZ : ZSure 1 s1.g.re (lazyReg s1.g.re) := Or.inl ⟨rfl, rfl⟩
  have hu0 : unproxy s1.g.cond s1.g.re = s1.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  have hb : HoonMap.get (unpM (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩).g) s1.g.bo =
      some ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩ := by
    rw [get_unpM_emitS]
    show (if s1.g.bo = s1.g.bo then some (⟨[], [], Termin.clq (unproxy s1.g.cond s1.g.re)
      ⟨[], zt⟩ ⟨[], ot⟩⟩ : Blob) else _) = _
    rw [if_pos rfl, hu0]
  have hfr : ∀ x, x < s1.g.bo →
      HoonMap.get (unpM (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩).g) x =
        HoonMap.get (unpM s1.g) x := by
    intro x hx
    rw [get_unpM_emitS]
    show (if x = s1.g.bo then _ else _) = _
    rw [if_neg (Nat.ne_of_lt hx)]; rfl
  have Pq : Post s1 (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
      (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) region ⟨ofSure (lazyReg s1.g.re), jmp0 s1.g.bo⟩ :=
    zero_flat_post hok hZ _ region _
      (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
      (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs] at hx; omega)
      (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
      (by intro t ht; simp [finTargets] at ht; exact ht)
      (by intro x hx; simp [Opt.finRegs, Opt.jmpRegs] at hx; omega)
      (newOK_two (z := ⟨[], zt⟩) (o := ⟨[], ot⟩) List.nodup_nil rfl rfl rfl (par_nil_of_unp ⟨bz, hbz, hpz⟩)
        (par_nil_of_unp ⟨bo', hbo, hpo⟩))
      (by intro t ht; simp [finTargets] at ht; rcases ht with rfl | rfl <;> assumption)
      (by intro j hj; simp [Opt.getJmps] at hj; rcases hj with rfl | rfl <;> rfl)
  obtain ⟨hpb, Pp, Ep, gb⟩ := hp _ _ region _ sb nex h
    (hpre.same (s := s1) (s' := emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) rfl hp1) Pq.ok
    (Pq.goalN hok hG0) (Ents.ofSure E _ _) (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  refine ⟨hpb, Pq.then Pp, ?_, gb⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA _ hO hF hR hS
  have hFp := hF.three
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) =
      tbind (nommA libT gul ans n w.trace subj p) fun x => some (Tone.zero (wut x)) := rfl
  rw [hn2] at hS
  have hSp := tbind_isSome _ _ hS
  have hW1 : WOld w (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
      (ofSure (lazyReg s1.g.re) :: rs.map (·.1)) :=
    ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) Pq.re_le, fun e he => by
      obtain ⟨ho, hrg⟩ := hW.frames e he
      refine ⟨Nat.lt_of_lt_of_le ho Pq.bo_le, fun r hr => ?_⟩
      obtain ⟨hlt, hne⟩ := hrg r hr
      refine ⟨Nat.lt_of_lt_of_le hlt Pq.re_le, fun l hl => ?_⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · intro hx; have := (Pq.regs r hx).1; omega
      · exact hne l hl, by wold_good⟩
  have hN1 : NeedsOK (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) (rs.map (·.1)) :=
    fun l hl => ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) Pq.re_le,
      fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) Pq.bo_le⟩
  have hA1 : RidersApart ((ofSure (lazyReg s1.g.re), A 0, whole) :: rs) :=
    List.pairwise_cons.2 ⟨fun b hb x hx hx' => by
      have a := (hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx'
      have := (Pq.regs x hx).1; omega, hRA⟩
  have hL1 : LabApart (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
      (ofSure (lazyReg s1.g.re)) (ridersE rs ++ w.frames) := fun e he => by cases he
  obtain ⟨f1, hpE⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 hO.pred hFp
    (fun r hr => by have := hR r hr; simpa only [ridesOn, hinted] using this) hSp
  have hpE' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans n w.trace subj p with
        | some (Tone.zero v) => KS (gul := gul) w (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩)
            (CGoalL.next (ofSure (lazyReg s1.g.re)) (jmp0 s1.g.bo)) v f1 rs
        | r => r) := hpE
  refine ⟨f, ?_⟩
  show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
    RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n3 p) with
      | some (Tone.zero u) => KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) u f rs
      | r => r)
  rw [hn2]
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hpE'
    cases tp with
    | one x => exact hpE'
    | two x => exact hpE'
    | zero v =>
      refine hpE'.trans ?_
      show RunSpec.blur (RunS (gul := gul) w (emitS (reS s1) ⟨[], [], Termin.clq s1.g.re ⟨[], zt⟩ ⟨[], ot⟩⟩) ⟨[], s1.g.bo⟩
          (about v s1.g.bo (ofSure (lazyReg s1.g.re)) f1 ++ riders s1.g.bo rs)) =
        RunSpec.blur (KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (wut v) f rs)
      congr 1
      cases v with
      | atom a =>
        have hk : KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (wut (Noun.atom a)) f rs =
            RunS (gul := gul) w s1 ⟨[], ot⟩ (riders ot rs) := by simp [KS, wut]
        rw [hk]
        exact zero_via_run (gul := gul) hok hZ hfr rfl rfl rfl _ hb ot bo' hbo hpo hso w (Noun.atom a) (Noun.atom a)
          (slot?_one _) f1 rs hW hN hRA (fun m2 h1 => by simp [finStep, read, h1])
      | cell a b =>
        have hk : KS (gul := gul) w s1 (CGoalL.pick ⟨[], zt⟩ ⟨[], ot⟩) (wut (Noun.cell a b)) f rs =
            RunS (gul := gul) w s1 ⟨[], zt⟩ (riders zt rs) := by simp [KS, wut]
        rw [hk]
        exact zero_via_run (gul := gul) hok hZ hfr rfl rfl rfl _ hb zt bz hbz hpz hsz w (Noun.cell a b) (Noun.cell a b)
          (slot?_one _) f1 rs hW hN hRA (fun m2 h1 => by simp [finStep, read, h1])

/-- **`[%3 p]` toward `%pick`, `mono` `|`** (`runLCS2`), whatever soft calls are open. -/
theorem three_pickS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (z o : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : runLCS2 env snd sup (Nomm.n3 p) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need) sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o)) :
    (EnvIf Ev env.need) sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n3 p) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  rw [runLCS2] at h
  obtain ⟨r, s2, h1, h⟩ := bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨oc, s3, h3, h⟩ := bind_some h
  cases (emit_eq (reS sa) _ hok.nodrop).symm.trans h3
  exact three_pick (gul := gul) env code PreOK.envIf _ p hp region hok hps z o hG h

/-- **`[%3 p]` toward `%pick`, `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem three_pickH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p)
    (z o : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS)
    (h : runH env snd sup (Nomm.n3 p) (CGoalL.pick z o) region sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) (hG : GoalOK sa (CGoalL.pick z o)) :
    SoftNone sb ∧ Post sa sb (CGoalL.pick z o) region nex ∧
      RunEqA ans gul env code sup (Nomm.n3 p) (CGoalL.pick z o) sa sb nex ∧ Ents E sb nex.laz := by
  have h : liftS (runLCHR env snd true sup (Nomm.n3 p) (CGoalL.pick z o) region) sa = some (nex, sb) := h
  simp only [runLCHR, runLCHG, runLCX] at h
  obtain ⟨r, s2, h1, h⟩ := liftS_bind_some h
  cases (re_eq sa).symm.trans h1
  obtain ⟨oc, s3, h3, h⟩ := liftS_bind_some h
  cases (emit_eq (reS sa) _ hok.nodrop).symm.trans h3
  exact three_pick (gul := gul) env code PreOK.none (runH env snd sup p) p hp region hok hps z o hG h

/-! ## 5. The two blocks of `%done`, and `[%3 p]` toward `%done` -/

/-- The state after `doneBlocks` (the blocks `[~ [%imm 0 r0]~ %don r0]` and `[~ [%imm 1 r1]~ %don r1]` of Hoon
lines 4116 to 4119). -/
def doneS (s : GenSf TM) : GenSf TM :=
  emitS (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩)
    ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.don (s.g.re + 1)⟩

theorem doneBlocks_some {s s2 : GenSf TM} {x : Nat × Nat} (hok : StOK s)
    (h : liftS doneBlocks s = some (x, s2)) : x = (s.g.bo, s.g.bo + 1) ∧ s2 = doneS s := by
  unfold doneBlocks at h
  obtain ⟨r0, t1, h1, h⟩ := liftS_bind_some h
  cases (re_eq s).symm.trans h1
  obtain ⟨r1, t2, h2, h⟩ := liftS_bind_some h
  cases (re_eq (reS s)).symm.trans h2
  obtain ⟨o0, t3, h3, h⟩ := liftS_bind_some h
  cases (emit_eq (reS (reS s)) _ hok.nodrop).symm.trans h3
  obtain ⟨o1, t4, h4, h⟩ := liftS_bind_some h
  cases (emit_eq (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩) _ hok.nodrop).symm.trans h4
  have h' : some (((s.g.bo, s.g.bo + 1) : Nat × Nat), doneS s) = some (x, s2) := h
  cases h'; exact ⟨rfl, rfl⟩

/-- The two blocks of `%done` hold constants: they are guarded (run 46, 2026-12-23). -/
theorem doneS_cel0 (s : GenSf TM) : CelLab (doneS s) s.g.bo :=
  (CelLab.emitS_new (reS (reS s)) (b := ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩) (by ops_celO)).emitS_old
    (show s.g.bo < (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩).g.bo from
      Nat.lt_succ_self _) _

theorem doneS_cel1 (s : GenSf TM) : CelLab (doneS s) (s.g.bo + 1) :=
  CelLab.emitS_new (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩)
    (b := ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.don (s.g.re + 1)⟩) (by ops_celO)

theorem doneS_ext {s : GenSf TM} (hok : StOK s) (region : List Nat) : CallExt s (doneS s) region := by
  refine (((CallExt.refl hok region).re.re).emit _ ?_ ?_ ?_ ?_ (hp := by px_fresh hok)
    (hfr := by def_new hok)).emit _ ?_ ?_ ?_ ?_
    (hp := by px_fresh hok)
    (hfr := ((DefFresh.same (s' := reS (reS s)) (hok.defFresh (l := [s.g.re + 1]) (by simp)) rfl).emitS
      (by intro r hr; rw [List.mem_singleton.1 hr]; simp [Opt.blockDefs, Opt.aliasDst])).sub
      (fun r hr => by simpa [Opt.blockDefs, Opt.aliasDst] using hr))
  · intro t ht; simp [finTargets] at ht
  · intro x hx
    simp [Opt.blockDefs, Opt.aliasDst] at hx
    rw [hx]; show s.g.re < s.g.re + 1 + 1; omega
  · intro x hx
    simp [Opt.poleRegs, Opt.finRegs] at hx
    rw [hx]; show s.g.re < s.g.re + 1 + 1; omega
  · intro t ht; simp [finTargets] at ht
  · intro t ht; simp [finTargets] at ht
  · intro x hx
    simp [Opt.blockDefs, Opt.aliasDst] at hx
    rw [hx]; show s.g.re + 1 < s.g.re + 1 + 1; omega
  · intro x hx
    simp [Opt.poleRegs, Opt.finRegs] at hx
    rw [hx]; show s.g.re + 1 < s.g.re + 1 + 1; omega
  · intro t ht; simp [finTargets] at ht

/-- The two blocks of `%done` name new registers: a step of the families (thirty-eighth run). -/
theorem doneS_names {s : GenSf TM} (hok : StOK s) (R E : Nat → Prop) : Names s (doneS s) R E := by
  have ok1 : StOK (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩) :=
    (((CallExt.refl hok []).re.re).emit _ (by intro t ht; simp [finTargets] at ht)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; rw [hx]; show s.g.re < s.g.re + 1 + 1; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs] at hx; rw [hx]; show s.g.re < s.g.re + 1 + 1; omega)
      (by intro t ht; simp [finTargets] at ht) (hp := by px_fresh hok) (hfr := by def_new hok)).ok
  have n1 : Names s (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩) R E :=
    Names.emitRe hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl (Nat.le_refl _) _
      (fun x hx => Or.inl (by simp [Opt.poleRegs, Opt.finRegs] at hx; omega))
  have n2 : Names (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩) (doneS s)
      (fun x => x = s.g.re + 1) (fun _ => False) :=
    Names.emitRe ok1 ok1 rfl (fun _ => rfl) rfl (Nat.le_refl _) _ (fun x hx => Or.inr (by
      have e : x = s.g.re + 1 := by simpa [Opt.poleRegs, Opt.finRegs] using hx
      rw [e]; exact unproxy_ge hok (Nat.le_succ _)))
  exact n1.trans n2 (by show s.g.re ≤ s.g.re + 1 + 1; omega) (Nat.le_succ _)
    (fun x hx h => by have h' : x = s.g.re + 1 := h; omega) (fun _ _ h => h.elim)

theorem doneS_fam {s : GenSf TM} (hok : StOK s) (hH : FamHome s) : FamHome (doneS s) ∧ FamFr s (doneS s) := by
  have ok1 : StOK (emitS (reS (reS s)) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩) :=
    (((CallExt.refl hok []).re.re).emit _ (by intro t ht; simp [finTargets] at ht)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; rw [hx]; show s.g.re < s.g.re + 1 + 1; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs] at hx; rw [hx]; show s.g.re < s.g.re + 1 + 1; omega)
      (by intro t ht; simp [finTargets] at ht) (hp := by px_fresh hok) (hfr := by def_new hok)).ok
  obtain ⟨a1, f1, k1⟩ := hH.emitRe hok (StOK_re (StOK_re hok)) rfl (fun _ => rfl) rfl
    (by show s.g.re ≤ s.g.re + 1 + 1; omega) ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩
    (fun x hx => Or.inl (by simp [Opt.poleRegs, Opt.finRegs] at hx; omega))
  obtain ⟨a2, f2, _⟩ := a1.emitRe ok1 ok1 rfl (fun _ => rfl) rfl (Nat.le_refl _)
    ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.don (s.g.re + 1)⟩
    (fun x hx => Or.inr (by
      have e : x = s.g.re + 1 := by simpa [Opt.poleRegs, Opt.finRegs] using hx
      rw [e]; exact k1.noFam (NoFam.unp_ge hok (Nat.le_succ _))))
  exact ⟨a2, f1.trans f2 (by show s.g.re ≤ s.g.re + 1 + 1; omega)⟩

theorem doneS_blk0 {s : GenSf TM} (hok : StOK s) :
    HoonMap.get (unpM (doneS s).g) s.g.bo = some ⟨[], [Pole.imm (A 0) s.g.re], Termin.don s.g.re⟩ := by
  have hu0 : unproxy s.g.cond s.g.re = s.g.re := unproxy_fix (cond_none_of_ge hok (Nat.le_refl _))
  rw [doneS, get_unpM_emitS, if_neg (by show s.g.bo ≠ s.g.bo + 1; omega), get_unpM_emitS]
  show (if s.g.bo = s.g.bo then some (⟨[], [Pole.imm (A 0) (unproxy s.g.cond s.g.re)],
    Termin.don (unproxy s.g.cond s.g.re)⟩ : Blob) else _) = _
  rw [if_pos rfl, hu0]

theorem doneS_blk1 {s : GenSf TM} (hok : StOK s) :
    HoonMap.get (unpM (doneS s).g) (s.g.bo + 1) =
      some ⟨[], [Pole.imm (A 1) (s.g.re + 1)], Termin.don (s.g.re + 1)⟩ := by
  have hu1 : unproxy s.g.cond (s.g.re + 1) = s.g.re + 1 := unproxy_fix (cond_none_of_ge hok (Nat.le_succ _))
  rw [doneS, get_unpM_emitS, if_pos (by rfl)]
  show some (⟨[], [Pole.imm (A 1) (unproxy s.g.cond (s.g.re + 1))],
    Termin.don (unproxy s.g.cond (s.g.re + 1))⟩ : Blob) = _
  rw [hu1]

/-- **The two blocks of `%done` return 0 and 1**, under riders whose nouns have the parts that their sure parts
name. -/
theorem doneS_run {s : GenSf TM} (hok : StOK s) (w : World σ) (rs : List Rider)
    (hW : WOld w s (rs.map (·.1))) (hN : NeedsOK s (rs.map (·.1)))
    (hD : ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true) :
    RunS (gul := gul) w (doneS s) ⟨[], s.g.bo⟩ (riders s.g.bo rs) = some (Tone.zero (A 0)) ∧
      RunS (gul := gul) w (doneS s) ⟨[], s.g.bo + 1⟩ (riders (s.g.bo + 1) rs) = some (Tone.zero (A 1)) := by
  have e : ∀ t, s.g.bo ≤ t → ((riders t rs) ++ w.frames).filter (·.o == t) = ridersS t rs := by
    intro t ht
    rw [List.filter_append, riders_at_self _ rs (fun x hx => by have := hN.ridersE_lt hok x hx; omega),
      filter_o_nil (fun x hx => by have := (hW.frames x hx).1; omega), List.append_nil]
  constructor
  · rw [RunS_block w _ _ _ (doneS_blk0 hok) (hok.soft_none (Nat.le_refl _)), e _ (Nat.le_refl _)]
    have hfs := fills_ridersS_isSome s.g.bo rs w.store hD
    cases hf : fills w.store (ridersS s.g.bo rs) with
    | none => rw [hf] at hfs; cases hfs
    | some regs2 => rw [blockStep_imm_don _ _ _ _ _ _ _ _ regs2 _ hf]; rfl
  · rw [RunS_block w _ _ _ (doneS_blk1 hok) (hok.soft_none (Nat.le_succ _)), e _ (Nat.le_succ _)]
    have hfs := fills_ridersS_isSome (s.g.bo + 1) rs w.store hD
    cases hf : fills w.store (ridersS (s.g.bo + 1) rs) with
    | none => rw [hf] at hfs; cases hfs
    | some regs2 => rw [blockStep_imm_don _ _ _ _ _ _ _ _ regs2 _ hf]; rfl

/-- What a call toward `%pick` hands back from a state that only adds new blocks and registers to `sa`, the
targets of the `%pick` being among the new blocks, is what a call toward `%done` hands back from `sa`. -/
theorem Post.after_ext {sa s2 sb : GenSf TM} {goal' : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (X : CallExt sa s2 region) (P : Post s2 sb goal' region nex)
    (hT : ∀ t, PickT goal' t → sa.g.bo ≤ t ∧ t < s2.g.bo ∧ HoonMap.get s2.soft t = none)
    (hJ : Jmps sa s2 NoT) (hD : Defs sa s2 NoT)
    (hN : ∀ t, NoJmp sa t → NoJmp s2 t) (hO : ∀ t, PickT goal' t → Own s2 t) (hE : EJ sa.g.bo sa s2 NoT)
    (hB : SoftTop sa → ∀ t, BornP sa.g.bo s2 t) (hC : SoftTop sa → ChainN sa.g.bo s2)
    (hF : FamHome sa → FamHome s2 ∧ FamFr sa s2)
    (hNm : Names sa s2 (fun _ => False) (fun _ => False))
    (hG2 : GoalOK s2 goal') (hV : Total.VwH sa s2 [] (Total.flatHeads goal')) :
    Post sa sb CGoalL.done region nex where
  shape := fun hS => P.shape (X.shape hS)
  celKeep := X.celKeep.trans P.celKeep X.bo_le
  parKeep := X.parKeep.trans P.parKeep X.bo_le
  celG := P.celG
  names := hNm.trans (P.names) X.re_le X.bo_le (fun _ _ h => h) (fun _ _ h => h)
  fam := fun hH => by
    obtain ⟨h2, f2⟩ := hF hH
    obtain ⟨g, f⟩ := P.fam h2
    exact ⟨g, f2.trans f X.re_le⟩
  born := fun hs => P.bornAfter X.ok.lite X.bo_le (hB hs 0) (fun g _ _ => hB hs g)
  chain := fun hs => P.chainAfter X.ok X.bo_le (hC hs) (fun t ht _ _ => (hO t ht).lp)
  edges := fun hok => (hE.trans (P.edges X.ok.elt) X.bo_le (fun t h => Or.inr ⟨(hT t h).1,
    (hN t (NoJmp.of_elt hok (hT t h).1)).noEdge⟩)).wide (fun _ _ h => h.elim)
  defs := hD.trans P.defs X.re_le (fun _ _ h => h)
  once := P.once
  th_lax := fun h => absurd h (by
    rcases P.th_new with h' | h'
    · have := X.bo_le; omega
    · have := (hT _ h').1; omega)
  vw := fun hT' _ _ => hV.then (P.vw hT' X.ok hG2) X.bo_le X.re_le
  th_nojmp := fun h => P.th_nojmp (hN _ h)
  own := OwnP.trans X.owns P.own X.bo_le (fun _ h2 => hO _ (P.th_new.resolve_left (fun h3 => by omega)))
  jumps := (hJ.trans P.jumps X.bo_le (fun t ht h => absurd (hT t h).1 (by omega))).wide (fun _ _ h => h.elim)
  ok := P.ok
  bo_le := Nat.le_trans X.bo_le P.bo_le
  re_le := Nat.le_trans X.re_le P.re_le
  frame := fun o ho => by rw [P.frame o (Nat.lt_of_lt_of_le ho X.bo_le)]; exact X.frame o ho
  soft_old := fun o ho => by rw [P.soft_old o (Nat.lt_of_lt_of_le ho X.bo_le)]; exact X.soft_old o ho
  sofp_old := fun o ho => by rw [P.sofp_old o (Nat.lt_of_lt_of_le ho X.bo_le)]; exact X.sofp_old o ho
  cond_old := fun k hk => by rw [P.cond_old k (Nat.lt_of_lt_of_le hk X.re_le)]; exact X.cond_old k hk
  th_args := P.th_args
  th_new := by
    rcases P.th_new with h | h
    · exact Or.inl (Nat.le_trans X.bo_le h)
    · exact Or.inl (hT _ h).1
  th_blk := P.th_blk
  ent := fun q hq => ⟨Nat.le_trans X.bo_le (P.ent q hq).1, (P.ent q hq).2⟩
  regs := fun r hr => ⟨Nat.le_trans X.re_le (P.regs r hr).1, (P.regs r hr).2⟩
  nodup := P.nodup
  ncond := P.ncond
  cond := fun k e h => by
    rcases P.cond k e h with h | ⟨hk, h⟩
    · exact X.cond k e h
    · exact Or.inr ⟨Nat.le_trans X.re_le hk, h⟩
  tags := fun o ho => by rw [P.tags o (Nat.lt_of_lt_of_le ho X.bo_le)]; exact X.tags o ho
  ent_tag := P.ent_tag
  blk := fun o ho => P.blk o (Nat.lt_of_lt_of_le ho X.bo_le)
  lax := P.lax
  norm := P.norm
  normB := P.normB
  keys := P.keys
  lab_new := fun q hq p hp => Nat.le_trans X.bo_le (P.lab_new q hq p hp)
  th_soft := fun _ => by
    rcases P.th_new with h | h
    · exact P.th_soft h
    · rw [P.soft_old _ (hT _ h).2.1]; exact (hT _ h).2.2

set_option maxHeartbeats 1600000 in
/-- **A nomm whose product is a loobean, toward `%done`, from its code toward `%pick` at the two blocks of
`%done`** (Hoon lines 4116 to 4120 and 4173 to 4175): what the call hands back and (RUN). -/
theorem done_of_pick {env : CallEnv} {code : Bell → Option Nomm} {sup : Option Nomm} {nm : Nomm}
    {s1 sb : GenSf TM} {nex : NextL LS} {region : List Nat} (hok : StOK s1)
    (hG2 : GoalOK (doneS s1) (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))))
    (P : Post (doneS s1) sb (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) region nex)
    (Eq : RunEqA ans gul env code sup nm (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) (doneS s1) sb nex)
    (hloob : ∀ fuel tr subj v, nommF libT gul code fuel tr subj nm = some (Tone.zero v) → v = A 0 ∨ v = A 1) :
    Post s1 sb CGoalL.done region nex ∧ RunEqA ans gul env code sup nm CGoalL.done s1 sb nex := by
  have X := doneS_ext hok region
  have ok1 : StOK (emitS (reS (reS s1)) ⟨[], [Pole.imm (A 0) s1.g.re], Termin.don s1.g.re⟩) :=
    (((CallExt.refl hok []).re.re).emit _ (by intro t ht; simp [finTargets] at ht)
      (by intro x hx; simp [Opt.blockDefs, Opt.aliasDst] at hx; rw [hx]; show s1.g.re < s1.g.re + 1 + 1; omega)
      (by intro x hx; simp [Opt.poleRegs, Opt.finRegs] at hx; rw [hx]; show s1.g.re < s1.g.re + 1 + 1; omega)
      (by intro t ht; simp [finTargets] at ht) (hp := by px_fresh hok) (hfr := by def_new hok)).ok
  refine ⟨Post.after_ext X P (fun t ht => ?_) (fun t _ _ hj =>
    ((hj.same (s' := reS (reS s1)) rfl rfl).emit _ (by simp [finTargets])).emit _ (by simp [finTargets]))
    (fun x hx _ h => ((NoDef.same (s' := reS (reS s1)) h rfl rfl rfl).emit _ (fun d hd e => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        subst hd
        have e' : unproxy s1.g.cond s1.g.re = x := e
        rw [unproxy_ge hok (Nat.le_refl _)] at e'
        omega)).emit _ (fun d hd e => by
        simp [Opt.blockDefs, Opt.aliasDst] at hd
        subst hd
        have e' : unproxy s1.g.cond (s1.g.re + 1) = x := e
        rw [unproxy_ge hok (Nat.le_succ _)] at e'
        omega))
    (fun t hj => ((hj.same (s' := reS (reS s1)) rfl rfl).emit _ (by simp [finTargets])).emit _
      (by simp [finTargets]))
    (fun t ht => (Own.of_ge hok (show s1.g.bo ≤ t from (by
      rcases ht with rfl | rfl
      · exact Nat.le_refl _
      · exact Nat.le_succ _))).same rfl)
    (EJ.news hok.elt rfl (fun o ho => by
        simp only [doneS, emitS, reS, HoonMap.get_put]
        rw [if_neg (by omega), if_neg (by omega)]) (fun o b ho hb t ht => by
        simp only [doneS, emitS, reS, HoonMap.get_put] at hb
        split at hb
        · cases hb; simp [finTargets] at ht
        · split at hb
          · cases hb; simp [finTargets] at ht
          · have := (hok.lab o b hb).1; omega))
    (fun hs t => BornP.same hs (by rfl) t) (fun hs => ChainN.ofSame hs rfl) (fun hH => doneS_fam hok hH)
    (doneS_names hok _ _) hG2
    (Total.VwH.immDon2 (s1 := s1) (s0 := reS (reS s1)) (A 0) (A 1) s1.g.re (s1.g.re + 1) rfl rfl rfl rfl rfl
      (StOK_re (StOK_re hok)) ok1), ?_⟩
  · rcases ht with rfl | rfl
    · exact ⟨Nat.le_refl _, unpM_lt X.ok (by
        show (HoonMap.get (unpM (doneS s1).g) s1.g.bo).isSome = true
        rw [doneS_blk0 hok]; rfl), hok.soft_none (Nat.le_refl _)⟩
    · exact ⟨Nat.le_succ _, unpM_lt X.ok (by
        show (HoonMap.get (unpM (doneS s1).g) (s1.g.bo + 1)).isSome = true
        rw [doneS_blk1 hok]; rfl), hok.soft_none (Nat.le_succ _)⟩
  · intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
    have hW2 : WOld w (doneS s1) (rs.map (·.1)) :=
      ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
        obtain ⟨ho, hrg⟩ := hW.frames e he
        exact ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ⟨Nat.lt_of_lt_of_le (hrg r hr).1 X.re_le, (hrg r hr).2⟩⟩, by wold_good⟩
    have hN2 : NeedsOK (doneS s1) (rs.map (·.1)) := fun l hl =>
      ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
        fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
    obtain ⟨f', hE⟩ := Eq w subj rs fuel f hW2 hN2 hRA (fun h => by cases h) hO hF hR hS
    refine ⟨f', ?_⟩
    have hE' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
          | some (Tone.zero u) => KS (gul := gul) w (doneS s1) (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) u f' rs
          | r => r) := hE
    show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans fuel w.trace subj nm with
        | some (Tone.zero u) => KS (gul := gul) w s1 CGoalL.done u f' rs
        | r => r)
    obtain ⟨r0, r1⟩ := doneS_run (gul := gul) hok w rs hW hN (hD rfl)
    cases hnm : nommA libT gul ans fuel w.trace subj nm with
    | none => rw [hnm] at hE'; exact hE'
    | some t =>
      rw [hnm] at hE'
      cases t with
      | one x => exact hE'
      | two x => exact hE'
      | zero v =>
        refine hE'.trans ?_
        show RunSpec.blur (KS (gul := gul) w (doneS s1) (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) v f' rs) =
          RunSpec.blur (some (Tone.zero v))
        congr 1
        rcases hloob _ w.trace subj v (nommA_prod hO hnm).choose_spec with rfl | rfl
        · have hk : KS (gul := gul) w (doneS s1) (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) (A 0) f' rs =
              RunS (gul := gul) w (doneS s1) ⟨[], s1.g.bo⟩ (riders s1.g.bo rs) := by simp [KS, jmp0]
          rw [hk]; exact r0
        · have hk : KS (gul := gul) w (doneS s1) (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) (A 1) f' rs =
              RunS (gul := gul) w (doneS s1) ⟨[], s1.g.bo + 1⟩ (riders (s1.g.bo + 1) rs) := by simp [KS, jmp0, A]
          rw [hk]; exact r1

/-- The product of `[%3 p]` is a loobean. -/
theorem loob_three (code : Bell → Option Nomm) (p : Nomm) (fuel : Nat) (tr : Trace) (subj v : Noun)
    (h : nommF libT gul code fuel tr subj (Nomm.n3 p) = some (Tone.zero v)) : v = A 0 ∨ v = A 1 := by
  cases fuel with
  | zero => simp [nommF, nommA] at h
  | succ n =>
    have hn2 : nommF libT gul code (n + 1) tr subj (Nomm.n3 p) =
        tbind (nommF libT gul code n tr subj p) fun x => some (Tone.zero (wut x)) := rfl
    rw [hn2] at h
    cases hq : nommF libT gul code n tr subj p with
    | none => rw [hq] at h; cases h
    | some t =>
      rw [hq] at h
      cases t with
      | one x => cases h
      | two x => cases h
      | zero x =>
        have h' : some (Tone.zero (wut x)) = some (Tone.zero v) := h
        cases h'
        cases x with
        | atom a => exact Or.inr rfl
        | cell a b => exact Or.inl rfl

/-- **`[%3 p]` toward `%done`** (Hoon lines 4116 to 4120), from the state `s1`: the two blocks of `%done`, the
block `[~ ~ %clq r o0 o1]` and `p` toward `r` at it.  From the law of `p` toward `%next`. -/
theorem three_done (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} {sup : Option Nomm}
    (rp : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code sup p)
    (region : List Nat) {s1 sb : GenSf TM} (hok : StOK s1) (hp1 : pre s1) {nex : NextL LS}
    (h : rp (CGoalL.next (ofSure (lazyReg (doneS s1).g.re)) (jmp0 (doneS s1).g.bo)) region
      (emitS (reS (doneS s1)) ⟨[], [], Termin.clq (doneS s1).g.re (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))⟩) =
        some (nex, sb)) :
    pre sb ∧ Post s1 sb CGoalL.done region nex ∧
      RunEqA ans gul env code sup (Nomm.n3 p) CGoalL.done s1 sb nex ∧ Ents E sb nex.laz := by
  have X := doneS_ext hok region
  have hG2 : GoalOK (doneS s1) (CGoalL.pick (jmp0 s1.g.bo) (jmp0 (s1.g.bo + 1))) :=
    ⟨rfl, rfl, ⟨_, doneS_blk0 hok, rfl⟩, ⟨_, doneS_blk1 hok, rfl⟩, hok.soft_none (Nat.le_refl _),
      hok.soft_none (Nat.le_succ _), doneS_cel0 s1, doneS_cel1 s1⟩
  obtain ⟨hpb, P, Eq, gb⟩ := three_pick (gul := gul) env code hpre rp p hp region X.ok
    (hpre.same (s := s1) (s' := doneS s1) rfl hp1) _ _ hG2 h
  obtain ⟨P', Eq'⟩ := done_of_pick (gul := gul) hok hG2 P Eq (loob_three code p)
  exact ⟨hpb, P', Eq', gb⟩

/-- **(RUN) for `[%3 p]` toward every goal without a need, `mono` `|`** (`runLCS2`), whatever soft calls are
open: from the law of `p` toward `%next`.  The half `flat` of the law of `[%3 p]`; the half `next` is not
proved, and is false as `PostN` states it (SPEC-CASES 8.9, finding F-K). -/
theorem three_flatS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p) :
    RunLawGA ans gul (Ents E) (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o => exact three_pickS (gul := gul) env snd code sup p hp z o region sa sb nex h hps hok hG
  | done =>
    rw [runLCS2] at h
    obtain ⟨⟨o0, o1⟩, s2, hd, h⟩ := bind_some h
    obtain ⟨hx, rfl⟩ := doneBlocks_some hok hd
    cases hx
    obtain ⟨r, s3, h1, h⟩ := bind_some h
    cases (re_eq (doneS sa)).symm.trans h1
    obtain ⟨oc, s4, h3, h⟩ := bind_some h
    cases (emit_eq (reS (doneS sa)) _ hok.nodrop).symm.trans h3
    exact three_done (gul := gul) env code PreOK.envIf _ p hp region hok hps h

/-- **The same at `mono` `&`** (`runH`), from a state with no soft call open. -/
theorem three_flatH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (p : Nomm) {E : GenSf TM → Req → Prop}
    (hp : RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup p) env code sup p) :
    RunLawGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n3 p)) env code sup (Nomm.n3 p) := by
  intro goal region sa sb nex h hflat hps hok hG _
  cases goal with
  | next laz th => cases hflat
  | pick z o => exact three_pickH (gul := gul) env snd code sup p hp z o region sa sb nex h hps hok hG
  | done =>
    have h : liftS (runLCHR env snd true sup (Nomm.n3 p) CGoalL.done region) sa = some (nex, sb) := h
    simp only [runLCHR, runLCHG, runLCX] at h
    obtain ⟨⟨o0, o1⟩, s2, hd, h⟩ := liftS_bind_some h
    obtain ⟨hx, rfl⟩ := doneBlocks_some hok hd
    cases hx
    obtain ⟨r, s3, h1, h⟩ := liftS_bind_some h
    cases (re_eq (doneS sa)).symm.trans h1
    obtain ⟨oc, s4, h3, h⟩ := liftS_bind_some h
    cases (emit_eq (reS (doneS sa)) _ hok.nodrop).symm.trans h3
    exact three_done (gul := gul) env code PreOK.none (runH env snd sup p) p hp region hok hps h

end Formalization.SkaModel.RunSpec
