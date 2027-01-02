import proofs.Sound.Run.RunTwo
import proofs.Sound.Run.RetsAt
import proofs.Sound.Run.NommAWalk
import proofs.Sound.Analysis.Strict

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The direct call `[%2 p q ~ b key a]`: the ending shared by its paths, and the dropped call

Every path of a direct call ends in the same way (Hoon lines 4779 to 4794), from the state after the blocks of
the call with `nex-arg`, the need of the call and its block:

```
=^  nex-fol=next  gen
  ?:  (safe-fol-fol q.nomm)  [[%next *need-lazy then.nex-arg] gen]
  $(nomm q.nomm, goal [%next *need-lazy then.nex-arg])
=.  nex-fol  (past nex-fol p.nomm)
=^  nex-sub=next  gen  $(nomm p.nomm, goal [%next what.nex-arg then.nex-fol])
(copy nex-sub what.nex-fol)
```

`direct_tail` is that ending for a need of the call without entries (the dropped call, the call that is not soft,
`mono` `&`): the run from what `+copy` hands back is, when `p` returns `vp` and `q` returns, the run from the
block of the call with the need of the call about `vp`.  Where `q` is `+safe-fol-fol` no code runs it, and the
law takes that it returns ((FOL), a clause of `Fits`).  That stage of the case is the model of `[%0 1]`,
so `direct_tail` treats the two branches alike: `q` compiled by its law, or `[%0 1]` by `zero_next`.

The dropped call (Hoon lines 4655 to 4665): the callee is pure and the goal's need asks nothing, so the block of
the call is the goal's target and the need of the call is empty.  `drop_core` is its law, from (PURE)
(`PureOK`, the field `pure` of `EnvOK`: a pure callee returns on every subject that fits its bell), in both modes (`two_dropS`, `two_dropH`).

Contents: `KS_none`, `PostN.unsure`, `annot_direct`, `Fits.direct`, `annot_direct_strict`, `Fits.directStrict`,
`hinted_direct`, `direct_tail`, `PureOK`, `cellSound_parts`, `EnvOK`, `drop_core`, `two_dropS`, `two_dropH`.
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

/-! ## 1. A need that asks nothing -/

theorem sureEmpty_bunt : sureEmpty (Sure.bunt : Sure LS) = true := by
  unfold sureEmpty
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨rfl, (HoonSet.small_iff _).mpr (fun x hx => absurd hx (HoonSet.mem_empty x))⟩

theorem noneEq_bunt : noneEquivalentL (ofSure (Sure.bunt : Sure LS)) = true := by
  unfold noneEquivalentL
  rw [show (ofSure (Sure.bunt : Sure LS)).sure = Sure.bunt from rfl, sureEmpty_bunt]
  rfl

theorem hasParts_bunt (v : Noun) : hasParts (Sure.bunt : Sure LS) v = true := by
  unfold hasParts
  rw [sureEmpty_noop _ sureEmpty_bunt]
  rfl

/-- **The requests of a need that asks nothing do nothing** (`+none-equivalent`): the run from
the target with the need requested about any noun is the run from the target. -/
theorem KS_none {s : GenSf TM} (hok : StOK s) {laz : Lazy LS} {th : Jmp} (hnone : noneEquivalentL laz = true)
    (hargs : th.args = []) (hb : ∃ b, HoonMap.get (unpM s.g) th.there = some b ∧ b.par = [])
    (hso : HoonMap.get s.soft th.there = none) (w : World σ) (v : Noun) (f : Form) (rs : List Rider)
    (hF : ∀ q ∈ w.frames, ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re) (hN : NeedsOK s (rs.map (·.1))) :
    KS (gul := gul) w s (CGoalL.next laz th) v f rs = RunS (gul := gul) w s th (riders th.there rs) := by
  have hta : th = jmp0 th.there := by
    cases th with
    | mk ta tt =>
      have : ta = [] := hargs
      subst this; rfl
  have hD : ∀ x ∈ about v th.there laz f, sureEmpty x.sur = true := by
    intro x hx
    rw [about_eq] at hx
    unfold noneEquivalentL at hnone
    simp only [Bool.and_eq_true, List.all_eq_true] at hnone
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hnone.1
    · unfold entries at hx
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
      exact hnone.2 e he
  have J := RunS_dropE (gul := gul) hok th.there hb hso w [] (about v th.there laz f) (riders th.there rs) hD
    (fun x hx y hy => by
      rcases List.mem_append.1 hx with h1 | h1
      · obtain ⟨rd, hrd, hin⟩ := riders_regs (t := th.there) (rs := rs) (by simpa using h1)
        exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 y (hin y hy)
      · exact hF x h1 y hy)
  show RunS (gul := gul) w s th (about v th.there laz f ++ riders th.there rs) = RunS (gul := gul) w s th (riders th.there rs)
  rw [hta]
  exact J.symm

/-- What a call toward the sure part of a need hands back, it hands back toward the need: the frame facts
exclude less. -/
theorem PostN.unsure {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    (hn : noneEquivalentL laz = true) (P : PostN sa sb (ofSure laz.sure) th region nex) :
    PostN sa sb laz th region nex :=
  have noE : ∀ {x : Req}, x ∈ entries (A 0) (ofSure laz.sure) whole → False := fun hx => by cases hx
  { ok := P.ok
    shape := P.shape
    celKeep := P.celKeep
    parKeep := P.parKeep
    entReg := EntReg.ofSureG laz P.entReg (Nat.le_refl _) (Nat.le_refl _)
    celG := P.celG
    defs := P.defs.wide (fun x _ h => lazyRegs_sure h)
    once := P.once
    bo_le := P.bo_le
    re_le := P.re_le
    frame := fun o ho hl _ _ => P.frame o ho hl (fun x hx => (noE hx).elim) (fun ⟨x, hx, _⟩ => noE hx)
    th_lax := P.th_lax
    jumps := P.jumps
    th_nojmp := P.th_nojmp
    edges := P.edges
    born := P.born
    chain := P.chain
    names := (P.names).wide
      (fun x _ h => mem_lazyRegs.2 (Or.inl (by rw [lazyRegs_ofSure] at h; exact h)))
      (fun _ _ ⟨q, hq, _⟩ => (noE hq).elim)
    fam := (P.fam).ofSure
    own := P.own
    soft_keys := P.soft_keys
    soft_old := fun o ho _ => P.soft_old o ho (fun x hx => (noE hx).elim)
    req_old := ReqOld.of_eq (fun o ho => P.soft_old o ho (fun x hx => (noE hx).elim))
    sofp_old := fun l hl _ => P.sofp_old l hl (fun x hx => (noE hx).elim)
    cond_old := P.cond_old
    keep := P.keep
    vw := fun _ hT hok hG => Total.VwN.unsure (noneEq_noFill hn) (P.vw trivial hT hok hG.sureOnly)
    front := fun o b ho hb _ => P.front o b ho hb (fun x hx => (noE hx).elim)
    th_args := P.th_args
    th_new := P.th_new
    th_blk := P.th_blk
    ent := fun x hx => ⟨(P.ent x hx).1.imp id (fun ⟨e, he, _⟩ => (noE he).elim), (P.ent x hx).2⟩
    th_soft := P.th_soft
    regs := fun x hx => ⟨(P.regs x hx).1.imp id lazyRegs_sure, (P.regs x hx).2⟩
    nodup := P.nodup
    ncond := P.ncond
    cond := fun k e hk => (P.cond k e hk).imp id
      (fun hh => ⟨hh.1, hh.2.imp id (fun ⟨x, hx, _⟩ => (noE hx).elim)⟩)
    tags := P.tags
    ent_tag := fun x hx t ht => (P.ent_tag x hx t ht).imp id (fun ⟨y, hy, _⟩ => (noE hy).elim)
    blk := fun o ho hb => by
      obtain ⟨y, hy, _⟩ := P.blk o ho hb
      exact (noE hy).elim
    lax := P.lax
    norm := P.norm
    normB := P.normB
    keys := P.keys
    lab_new := fun x hx sp hsp => (P.lab_new x hx sp hsp).imp id (fun ⟨e, he, _⟩ => (noE he).elim) }

/-! ## 2. The annotation of a direct call -/

/-- The annotation of a direct call: its two parts are annotated on the same subjects, the bell has a nomm, and
every product of the subject part fits the bell. -/
theorem annot_direct {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm} {bl : Bell}
    {k : Option Noun} {ka : SiteK} (h : Annot libT code P f nm) : nm = Nomm.n2 p q (some (bl, k, ka)) →
      ∃ b c nb, Annot libT code P b p ∧ Annot libT code P c q ∧ code bl = some nb ∧
        ∀ x gul y, P x → Mink libT gul [] x b (Tone.zero y) → SkaModel.Fits bl.less y := by
  induction h with
  | direct hb hc hnb hfit _ _ => intro e; cases e; exact ⟨_, _, _, hb, hc, hnb, hfit⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- **`Fits` of a direct call**: `Fits` of its two parts on the same subject, (FOL) of its formula part, a nomm
of the bell in the table, and every product of the subject part under `nommF` fits the bell. -/
theorem Fits.direct {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {bl : Bell}
    {k : Option Noun} {ka : SiteK} {subj : Noun} (h : Fits (gul := gul) code (Nomm.n2 p q (some (bl, k, ka))) subj) :
    Fits (gul := gul) code p subj ∧ Fits (gul := gul) code q subj ∧
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) ∧
      ∃ nb, code bl = some nb ∧
        ∀ m t vp, nommF libT gul code m t subj p = some (Tone.zero vp) → SkaModel.Fits bl.less vp := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨b, c, nb, hAp, hAq, hnb, hfit⟩ := annot_direct hA rfl
  have hF' : FolAt (gul := gul) code p subj ∧ FolAt (gul := gul) code q subj ∧
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) := by
    simpa only [FolAt] using hF
  refine ⟨⟨⟨P, _, hAp, hP⟩, hF'.1⟩, ⟨⟨P, _, hAq, hP⟩, hF'.2.1⟩, hF'.2.2, nb, hnb, fun m t vp hv => ?_⟩
  obtain ⟨x, gul, hx, hm⟩ := img_nomm hc hAp hP hv
  exact hfit x gul vp hx hm

/-- The annotation of a direct call, the part about the sock `ka` of its info (what `+know` wrote there): every
product of the subject formula fits `ka` in the strict reading (`FitsStrict`: a cell of the cape, also `[| |]`,
is a cell of the noun).  It is the last premise of `Annot.direct`. -/
theorem annot_direct_strict {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm p q : Nomm} {bl : Bell}
    {k : Option Noun} {ka : SiteK} (h : Annot libT code P f nm) : nm = Nomm.n2 p q (some (bl, k, ka)) →
      ∃ b, Annot libT code P b p ∧ ∀ x gul y, P x → Mink libT gul [] x b (Tone.zero y) → FitsStrict ka y := by
  induction h with
  | direct hb _ _ _ _ hka => intro e; cases e; exact ⟨_, hb, fun x gul y hx hm => (hka x gul y hx hm).sock⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro e; cases e

/-- **`Fits` of a direct call, the part about the sock `ka` of its info**: every product of the subject part
under `nommF` fits `ka` in the strict reading.  This is what the soft test of the call (`+cell-sound` of `ka` and
the callee's need) rests on: `cellSound_parts` turns it into "the product has the parts of the need".
Example: for the info sock `[[| |] 0 0]` (a cell of unknown halves) it says that every product of `p` is a
cell. -/
theorem Fits.directStrict {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {bl : Bell}
    {k : Option Noun} {ka : SiteK} {subj : Noun} (h : Fits (gul := gul) code (Nomm.n2 p q (some (bl, k, ka))) subj) :
    ∀ m t vp, nommF libT gul code m t subj p = some (Tone.zero vp) → FitsStrict ka vp := by
  obtain ⟨⟨P, f, hA, hP⟩, _⟩ := h
  obtain ⟨b, hAp, hka⟩ := annot_direct_strict hA rfl
  intro m t vp hv
  obtain ⟨x, gul, hx, hm⟩ := img_nomm hc hAp hP hv
  exact hka x gul vp hx hm

/-- `+hinted` of a direct call is false only when it is false of both parts. -/
theorem hinted_direct (cod : Bell → Option Bool) (p q : Nomm) (b : Bell) (k : Option Noun) {ka : SiteK}
    (h : hinted cod (Nomm.n2 p q (some (b, k, ka))) = some false) :
    hinted cod p = some false ∧ hinted cod q = some false := by
  simp only [hinted] at h
  cases hb : (cod b).map (! ·) with
  | none => rw [hb] at h; simp [orB] at h
  | some bb =>
    cases bb with
    | true => rw [hb] at h; simp [orB] at h
    | false =>
      rw [hb] at h
      simp only [orB] at h
      cases hp : hinted cod p with
      | none => rw [hp] at h; simp at h
      | some bp =>
        cases bp with
        | true => rw [hp] at h; simp at h
        | false => rw [hp] at h; simp only at h; exact ⟨rfl, h⟩

/-! ## 3. The ending shared by the paths of a direct call -/

set_option maxHeartbeats 3200000 in
/-- **The ending of a direct call** (Hoon lines 4779 to 4794), for a need of the call without entries.  `s1` is
the state before the blocks of the call and `s3` the state after them (`CallExt`), `thA` the block of the call,
`surP` the need of the call, with registers made since `s1`.  From the laws of `p` and `q`: the frame facts from
`s1`, and (RUN) in this form: the run from what `+copy` hands back is, when `p` returns `vp` and `q` returns,
the run from `thA` with the need of the call about `vp` and the riders; and the outcome of `p` or of `q`
otherwise.  The need of the call must be able to ride on the run of `q` (`hrq`). -/
theorem direct_tail_core (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code p) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) (htc : CelLab s3 thA.there) {surP : Sure LS}
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re) (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax surP.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax surP.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    (Total.VwTodo → Total.VwG s3 sb [] thA.there (flattenNeed surP.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned)) ∧
    pre sb ∧ (∀ surG thG, Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) → (thA.there < s1.g.bo → thA.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thA.there → NoJmp s3 thA.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thA.there) →
      (FamX s1 s3 (ofSure surG) (ofSure Sure.bunt) surP) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] thA.there (flattenNeed surP.ned)) →
      PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → Fits (gul := gul) code p subj → Fits (gul := gul) code q subj →
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
        ridesOn env.cod q (ofSure surP) vp = true) →
      (tbind (nommA libT gul ans n w.trace subj p) fun _ =>
        nommA libT gul ans n w.trace subj q).isSome = true →
      ∃ fP, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero vp) => (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero _) => RunS (gul := gul) w s3 thA (riders thA.there ((ofSure surP, vp, fP) :: rs))
              | x => x)
          | x => x) := by
  have hG3 : GoalN s3 (ofSure Sure.bunt) thA :=
    ⟨hta, htb, hts, fun x hx => (by cases hx), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      (by rw [lazyRegs_bunt]; exact List.nodup_nil), fun r hr => (by rw [lazyRegs_bunt] at hr; cases hr),
      Once.bunt _, OwnG.ofSureNoLax _ _ rfl, CelG.ofSure _ htc⟩
  -- the stage of `q`: compiled by its law, or not run, which is the model of `[%0 1]`
  obtain ⟨qe, hp4, PQ0, EQ0, gQ0, QF⟩ : ∃ qe : Nomm, pre s4 ∧ PostN s3 s4 (ofSure Sure.bunt) thA region nexFol0 ∧
      RunEqNA ans gul env code qe (ofSure Sure.bunt) thA s3 s4 nexFol0 ∧ Ents E s4 nexFol0.laz ∧
      (∀ {σ : Type} (w : World σ) (subj : Noun) (rs' : List Rider) (fc : Form) (n : Nat) {s5' : GenSf TM}
          {nf : NextL LS}, RunEqNA ans gul env code qe (ofSure Sure.bunt) thA s3 s5' nf →
        WOld w s3 (ofSure Sure.bunt :: rs'.map (·.1)) → NeedsOK s3 (rs'.map (·.1)) →
        RidersApart ((ofSure Sure.bunt, A 0, whole) :: rs') → OracleAtA w.O ans gul code env n 0 → Fits (gul := gul) code q subj →
        (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) →
        (∀ x ∈ rs', ridesOn env.cod q x.1 x.2.1 = true) →
        (nommA libT gul ans n w.trace subj q).isSome = true →
        RunSpec.blur (RunNexS (gul := gul) w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero _) => RunS (gul := gul) w s3 thA (riders thA.there rs')
            | x => x)) := by
    by_cases hsf : safeFolFol q = true
    · rw [ite_eq_left hsf] at h4
      have hz : zeroRun 1 (CGoalL.next (ofSure Sure.bunt) thA) s3 = some (nexFol0, s4) := by
        unfold zeroRun
        rw [ite_eq_right (by decide), cms_bind_some _ (show liftS (simpleNextL (CGoalL.next (ofSure Sure.bunt) thA)) s3 =
          some (⟨ofSure Sure.bunt, thA⟩, s3) from rfl), ite_eq_left rfl]
        exact h4
      obtain ⟨a, b, c, d⟩ := zero_next (gul := gul) hE hpre env code 1 (ofSure Sure.bunt) thA region s3 s4 nexFol0 hz hp3 X.ok
        hG3 (Ents.ofSure E s3 _) (StatPre.of_sure trivial rfl trivial)
      refine ⟨Nomm.n0 1, a, b, c, d, ?_⟩
      intro σ w subj rs' fc n s5' nf R5 hW hN hRA hO hFq hfol hR hSq
      have hz1 : nommA libT gul ans 1 w.trace subj (Nomm.n0 1) = some (Tone.zero subj) :=
        nommA_zero_some ans gul 0 w.trace subj subj 1 (slot?_one subj)
      obtain ⟨f', hE0⟩ := R5 w subj rs' 1 fc hW hN hRA (fun e he => by cases he) (hO.oneS hSq) (Fits.simple code 1 subj)
        (fun r _ => by simp [ridesOn, hinted]) (by rw [hz1]; rfl)
      have hE' : RunSpec.blur (RunNexS (gul := gul) w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommA libT gul ans 1 w.trace subj (Nomm.n0 1) with
            | some (Tone.zero u) => KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) thA) u f' rs'
            | r => r) := hE0
      rw [hz1] at hE'
      have hK := KS_none (gul := gul) X.ok noneEq_bunt hta htb hts w subj f' rs'
        (fun e he r hr => ((hW.frames e he).2 r hr).1) hN
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some r =>
        obtain ⟨g, rfl⟩ := nommA_fol code ans hsf hqv (hfol hsf)
        show _ = RunSpec.blur (RunS (gul := gul) w s3 thA (riders thA.there rs'))
        rw [← hK]
        exact hE'
    · rw [ite_eq_right hsf] at h4
      obtain ⟨a, b, c, d⟩ := hq (ofSure Sure.bunt) thA region s3 s4 nexFol0 h4 hp3 X.ok hG3 (Ents.ofSure E s3 _)
        (StatPre.of_sure trivial rfl trivial)
      refine ⟨q, a, b, c, d, ?_⟩
      intro σ w subj rs' fc n s5' nf R5 hW hN hRA hO hFq hfol hR hSq
      obtain ⟨f', hE0⟩ := R5 w subj rs' n fc hW hN hRA (fun e he => by cases he) hO hFq hR hSq
      have hE' : RunSpec.blur (RunNexS (gul := gul) w s5' nf subj fc (riders nf.th.there rs')) =
          RunSpec.blur (match nommA libT gul ans n w.trace subj q with
            | some (Tone.zero u) => KS (gul := gul) w s3 (CGoalL.next (ofSure Sure.bunt) thA) u f' rs'
            | r => r) := hE0
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hSq; cases hSq
      | some r =>
        rw [hqv] at hE'
        cases r with
        | zero u =>
          show _ = RunSpec.blur (RunS (gul := gul) w s3 thA (riders thA.there rs'))
          rw [← KS_none X.ok noneEq_bunt hta htb hts w u f' rs' (fun e he r hr => ((hW.frames e he).2 r hr).1) hN]
          exact hE'
        | one x => exact hE'
        | two x => exact hE'
  -- `+past`, `p` toward the need of the call, `+copy`
  obtain ⟨PQ, EQ, gQ, hride, e54, _⟩ := past_thenN (gul := gul) hE p X.ok PQ0 EQ0 gQ0 h5
  have hp5 : pre s5 := hpre.same e54 hp4
  obtain ⟨hpb, PP, gb, RUN, _, _, _, _, _, _, _, _, _, _, _, _, _, VT⟩ := pair_tail (gul := gul) env code hpre hE rp p hp region hlt1 X (surQ := Sure.bunt) (surP := surP)
    (fun r hr => by cases hr) hPr hPn hPc hPo (fun r _ hr' => by cases hr') hPnorm hPlax hPnormB PQ hG3 gQ hride hp5 h6 h7
    (fun h => ⟨rfl, hAl h⟩) hAo hAo' hC3
  refine ⟨VT, hpb, PP, gb, ?_⟩
  intro σ w subj rs n f hW hN hRA hO hFp hFq hfol hRp hRq hrq hS
  have hSp := tbind_isSome _ _ hS
  obtain ⟨fc, fP, hE1⟩ := RUN w subj rs n f hW hN hRA hO hFp hRp hSp
  refine ⟨fP, ?_⟩
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hSp; cases hSp
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x => exact hE1
    | two x => exact hE1
    | zero vp =>
      have hSq : (nommA libT gul ans n w.trace subj q).isSome = true := hS
      have hlt : ∀ r ∈ flattenNeed surP.ned, ∀ y, y < s1.g.re → y ≠ r := fun r hr y hy he => by
        have := (hPr r hr).1; omega
      have hW3 : WOld w s3 (ofSure Sure.bunt :: (((ofSure surP, vp, fP) :: rs : List Rider).map (·.1))) :=
        ⟨fun k x hk => Nat.lt_of_lt_of_le (hW.store k x hk) X.re_le, fun e he => by
          obtain ⟨ho, hrg⟩ := hW.frames e he
          refine ⟨Nat.lt_of_lt_of_le ho X.bo_le, fun r hr => ?_⟩
          obtain ⟨hlt', hne⟩ := hrg r hr
          refine ⟨Nat.lt_of_lt_of_le hlt' X.re_le, fun l hl => ?_⟩
          simp only [List.map_cons, List.mem_cons] at hl
          rcases hl with rfl | rfl | hl
          · intro hx; rw [lazyRegs_bunt] at hx; cases hx
          · intro hx; rw [lazyRegs_ofSure] at hx; exact hlt r hx r hlt' rfl
          · exact hne l hl, by wold_good⟩
      have hN3 : NeedsOK s3 (((ofSure surP, vp, fP) :: rs : List Rider).map (·.1)) := fun l hl => by
        simp only [List.map_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · refine ⟨fun r hr => ?_, fun e he => by cases he⟩
          rw [lazyRegs_ofSure] at hr
          exact (hPr r hr).2
        · exact ⟨fun r hr => Nat.lt_of_lt_of_le ((hN l hl).1 r hr) X.re_le,
            fun e he => Nat.lt_of_lt_of_le ((hN l hl).2 e he) X.bo_le⟩
      have hRA3 : RidersApart ((ofSure Sure.bunt, A 0, whole) :: (ofSure surP, vp, fP) :: rs) := by
        refine List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, List.pairwise_cons.2 ⟨fun b hb x hx hx' => ?_, hRA⟩⟩
        · have hx : x ∈ lazyRegs (ofSure (Sure.bunt : Sure LS)) := hx
          rw [lazyRegs_bunt] at hx; cases hx
        · have hx : x ∈ lazyRegs (ofSure surP) := hx
          rw [lazyRegs_ofSure] at hx
          exact hlt x hx x ((hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 x hx') rfl
      have h2 := QF w subj ((ofSure surP, vp, fP) :: rs) fc n EQ hW3 hN3 hRA3 hO hFq hfol (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hrq vp hpv
        · exact hRq x hx) hSq
      exact hE1.trans h2

/-- `direct_tail_core` without the view of the tail (the statement that the callers read). -/
theorem direct_tail (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code p) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) (htc : CelLab s3 thA.there) {surP : Sure LS}
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re) (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax surP.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax surP.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    pre sb ∧ (∀ surG thG, Jmps s1 s3 (fun t => t = thG.there) →
      Defs s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) → (thA.there < s1.g.bo → thA.there = thG.there) →
      EJ s1.g.bo s1 s3 (fun t => t = thG.there) → (s1.g.bo ≤ thA.there → NoJmp s3 thA.there) →
      (SoftTop s1 → BornP s1.g.bo s3 thA.there) →
      (FamX s1 s3 (ofSure surG) (ofSure Sure.bunt) surP) →
      (Names s1 s3 (fun x => x ∈ lazyRegs (ofSure surG)) (fun _ => False)) →
      (Total.VwTodo → StOK s1 → GoalN s1 (ofSure surG) thG →
        Total.VwG s1 s3 [] thG.there (flattenNeed surG.ned) [] thA.there (flattenNeed surP.ned)) →
      PostN s1 sb (ofSure surG) thG region nex) ∧ Ents E sb nex.laz ∧
    ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (n : Nat) (f : Form),
      WOld w s1 (rs.map (·.1)) → NeedsOK s1 (rs.map (·.1)) → RidersApart rs →
      OracleAtA w.O ans gul code env n 0 → Fits (gul := gul) code p subj → Fits (gul := gul) code q subj →
      (safeFolFol q = true → ∀ m t r, nommF libT gul code m t subj q = some r → ∃ g, r = Tone.zero g) →
      (∀ x ∈ rs, ridesOn env.cod p x.1 x.2.1 = true) → (∀ x ∈ rs, ridesOn env.cod q x.1 x.2.1 = true) →
      (∀ vp, nommA libT gul ans n w.trace subj p = some (Tone.zero vp) →
        ridesOn env.cod q (ofSure surP) vp = true) →
      (tbind (nommA libT gul ans n w.trace subj p) fun _ =>
        nommA libT gul ans n w.trace subj q).isSome = true →
      ∃ fP, RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans n w.trace subj p with
          | some (Tone.zero vp) => (match nommA libT gul ans n w.trace subj q with
              | some (Tone.zero _) => RunS (gul := gul) w s3 thA (riders thA.there ((ofSure surP, vp, fP) :: rs))
              | x => x)
          | x => x) :=
  (direct_tail_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp rq p q hp hq region (s1 := s1) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (sb := sb) hlt1 X hp3 (thA := thA) hta htb hts htc (surP := surP) hPr hPn hPc hPo hPnorm hPlax hPnormB (nexFol0 := nexFol0) (nexFol := nexFol) (nexSub := nexSub) (nex := nex) h4 h5 h6 h7 hAl hAo hAo' hC3).2

/-- **The view of the ending from behind the blocks of the call**, with no goal in it (the last conjunct of the pair tail): from the side of the block of the call with the need of the call, to the need handed back.  A caller composes it with the form of ITS blocks: `VwG.then` toward a need, `VwHG.then` toward a goal without a need (`PostN0.toFlat`), the same from a state with `re-gen` set back. -/
theorem direct_tail_vw (env : CallEnv) (code : Bell → Option Nomm) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code p) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    (region : List Nat) {s1 s3 s4 s5 s6 sb : GenSf TM}
    (hlt1 : ∀ o, (HoonMap.get (unpM s1.g) o).isSome = true → o < s1.g.bo) (X : CallExt s1 s3 region)
    (hp3 : pre s3) {thA : Jmp} (hta : thA.args = [])
    (htb : ∃ b, HoonMap.get (unpM s3.g) thA.there = some b ∧ b.par = [])
    (hts : HoonMap.get s3.soft thA.there = none) (htc : CelLab s3 thA.there) {surP : Sure LS}
    (hPr : ∀ r ∈ flattenNeed surP.ned, s1.g.re ≤ r ∧ r < s3.g.re) (hPn : (flattenNeed surP.ned).Nodup)
    (hPc : ∀ r ∈ flattenNeed surP.ned, HoonMap.get s3.g.cond r = none)
    (hPo : ∀ r ∈ flattenNeed surP.ned, NoDef s3 r)
    (hPnorm : NoPNN surP.ned) (hPlax : laxIn false surP.ned = true) (hPnormB : NoBNN surP.ned)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, thA⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) thA) region) s3 = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure surP) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb))
    (hAl : thA.there < s1.g.bo → noLax surP.ned = true)
    (hAo : s1.g.bo ≤ thA.there → noLax surP.ned = false → Own s3 thA.there)
    (hAo' : s1.g.bo ≤ thA.there → Own s3 thA.there) (hC3 : SoftTop s1 → ChainN s1.g.bo s3) :
    Total.VwTodo → Total.VwG s3 sb [] thA.there (flattenNeed surP.ned)
      nex.laz.ents nex.th.there (flattenNeed nex.laz.sure.ned) :=
  (direct_tail_core (gul := gul) env code (pre := pre) hpre (E := E) hE rp rq p q hp hq region (s1 := s1) (s3 := s3) (s4 := s4) (s5 := s5) (s6 := s6) (sb := sb) hlt1 X hp3 (thA := thA) hta htb hts htc (surP := surP) hPr hPn hPc hPo hPnorm hPlax hPnormB (nexFol0 := nexFol0) (nexFol := nexFol) (nexSub := nexSub) (nex := nex) h4 h5 h6 h7 hAl hAo hAo' hC3).1

/-! ## 4. The dropped call -/

/-- **(PURE)** (the Hoon's comment in `+eval-finalized` on the flag `pure`).  A callee whose flag `pure` is set
returns on every subject that fits its bell: when the plain
interpreter has an outcome for its nomm on such a subject, the outcome is a product, and not a crash or a block.
(That it leaves no trace frame and no effect is not asked: (RUN) compares outcomes.)  The flag is read twice in
the model, as the Hoon reads it twice: `env.pure` by the case `%2` (line 4655) and `env.cod` by `+hinted`.  What
`pure` is computed from: `+eval-finalized`, Hoon lines 2203 to 2303. -/
def PureOK (env : CallEnv) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop :=
  ∀ b nb, (env.pure b = true ∨ env.cod b = some true) → code b = some nb → ∀ x, SkaModel.Fits b.less x →
    ∀ m t r, nommF libT gul code m t x nb = some r → ∃ v, r = Tone.zero v

/-- A need in the order of its registers that holds no `%lax`. -/
def ordNoLax : NeedOrd → Bool
  | NeedOrd.none => true
  | NeedOrd.this => true
  | NeedOrd.pair p q => ordNoLax p && ordNoLax q
  | NeedOrd.both p q => ordNoLax p && ordNoLax q
  | NeedOrd.lax _ _ => false

/-- **(SOUND) at a nomm and a need** (`+sound-far`): every product of the nomm, on a subject
that fits it, has the parts of the need. -/
def SoundAt (code : Bell → Option Nomm) (nom : Nomm) (ned : NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ x m t v, Fits (gul := gul) code nom x → nommF libT gul code m t x nom = some (Tone.zero v) → hasPartsOrd ned v = true

/-- **What `+cell-sound` gives.**  When `+cell-sound` holds of a sock `k` and a need, every noun that fits `k`
in the strict reading (`FitsStrict`) has the parts that the need names.  At `%none`, `%this` and `%lax` nothing is
asked.  At a `%pair` or a `%both` `+cell-sound` asks `+cell:so` of `k`, and a noun that strictly fits a sock that
knows a cell is a cell (`fitsStrict_cell`); the head and the tail go on with `+hed:so` and `+tel:so`
(`fitsStrict_hed`, `fitsStrict_tel`).  `%void` has no noun.
Example: `k` = `[[| |] 0 0]` and the need `[%both [%this ~] [%this ~]]`: `+cell-sound` holds, and a noun that
strictly fits `k` is a cell, so it has a head and a tail.  Under the weak reading `Fits` the atom 7 fits `k` and
has no parts, which is why the strict reading is asked. -/
theorem cellSound_parts : ∀ (ned : NeedOrd) (k : Sock) (v : Noun), cellSound k ned = true → FitsStrict k v →
    hasPartsOrd ned v = true
  | NeedOrd.none, _, _, _, _ => rfl
  | NeedOrd.this, _, _, _, _ => rfl
  | NeedOrd.lax _ _, _, _, _, _ => rfl
  | NeedOrd.both h t, k, v, hs, hf => by
    cases k with
    | void => exact absurd hf id
    | mk c d =>
      simp only [cellSound, Bool.and_eq_true] at hs
      obtain ⟨a, b, rfl⟩ := fitsStrict_cell hs.1 hf
      show (hasPartsOrd h a && hasPartsOrd t b) = true
      rw [cellSound_parts h _ a hs.2.1 (fitsStrict_hed hf), cellSound_parts t _ b hs.2.2 (fitsStrict_tel hf)]; rfl
  | NeedOrd.pair h t, k, v, hs, hf => by
    cases k with
    | void => exact absurd hf id
    | mk c d =>
      simp only [cellSound, Bool.and_eq_true] at hs
      obtain ⟨a, b, rfl⟩ := fitsStrict_cell hs.1 hf
      show (hasPartsOrd h a && hasPartsOrd t b) = true
      rw [cellSound_parts h _ a hs.2.1 (fitsStrict_hed hf), cellSound_parts t _ b hs.2.2 (fitsStrict_tel hf)]; rfl

/-- **(SURE) at a callee and its need** (`+need-soft`, with `+callee-sure`, line 5383): a subject
that fits the bell and lacks a part of the need crashes the callee at once, with the trace that the callee was
entered with. -/
def SureAt (code : Bell → Option Nomm) (b : Bell) (ned : NeedOrd) (gul : Noun := A 0) : Prop :=
  ∀ nb, code b = some nb → ∀ x, SkaModel.Fits b.less x → hasPartsOrd ned x = false →
    ∀ m t r, nommF libT gul code m t x nb = some r → r = Tone.two t

/-- **What the case `%2` takes of the analysis that builds `env`**.  It is discharged in one place, where `env` is
built from the real `long-ska`.  `snd` is the model's `+sound`, as `runLCS2` takes it.

* `pure`: (PURE), `+eval-finalized`, Hoon lines 2198 to 2303.
* `sound`: (SOUND), `+sound-far`.  The soft test of a direct call does not ask it (see `sof`): it is used at the
  deferred `%mean` and at `+past-if`, where the Hoon still calls `+sound`.
* `sure`: (SURE), `+need-soft` and `+callee-sure`.
* `sof`: the push of `sof` is as the Hoon has it (`=/  sof=?` of the case `%2`): a call is not soft only when
  `+cell-sound` holds of the sock `a` of the call's info and the callee's need, or `+need-soft` is false and
  neither `p` nor `q` is hinted.  `env.sof` is a function in the model, so this is a fact about how `env` is
  built, true by unfolding there.  What `+cell-sound` gives is `cellSound_parts`.
* `nolax`: the need of a callee holds no `%lax` (`+lax-out`): the oracle is asked with the parts that `split`
  gives, and `split` gives none at a `%lax`.
* `sofThis` (a sharpening of `sof`): `sof` is false at the need `this`.  A call with a
  memo key that is a cell asks `sof` of `b-ned` = `this`, and `+cell-sound` of `%this` is `&`,
  so the first conjunct of `sof` is false.  So a soft call with a cell key never
  occurs.
* `surNoLax` ((SUR-NOLAX)): the sure need of a callee that has a need
  holds no `%lax`.  `+callee-sure` (Hoon line 5383) is `sure.cache.gen`, made by `+sure-of` (Hoon comment at
  8178), which gives no `%lax`, or `[%none ~]` when absent.  A field of `EnvOK`: `envOK_envOf`
  (`proofs/Sound/Compile/FinEnvSure.lean`) proves it for the environment of the driver.
* `bell`: the sock of a callee that has a need is not `%void` (as the premise of the `%mean`
  case, Hoon lines 2200 and 2975).
* `rets`: the product of a callee has the pairs of the shape that `+callee-rets` gives for it (`EnvRets`,
  `RetsAt.lean`): what a caller that receives a product in parts (`+spread`) and `+lay-of` at a direct call read.
  It is the theorem about the shapes (`RetsSound`, `retsSound_nomm` of `proofs/Sound/Rets/RetsSound.lean`). -/
structure EnvOK (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (gul : Noun := A 0) : Prop where
  pure : PureOK (gul := gul) env code
  sound : ∀ nom ned, snd nom ned = true → SoundAt (gul := gul) code nom ned
  sure : ∀ b ned, env.need b = some ned → needSoft ned (env.sure b) b.less = some false → SureAt (gul := gul) code b ned
  sof : ∀ ka p q b ned, env.sof ka p q b ned = false →
    cellSound ka ned = true ∨ (needSoft ned (env.sure b) b.less = some false ∧ hinted env.cod p = some false ∧
      hinted env.cod q = some false)
  nolax : ∀ b ned, env.need b = some ned → ordNoLax ned = true
  sofThis : ∀ ka p q b, env.sof ka p q b NeedOrd.this = false
  surNoLax : ∀ b ned, env.need b = some ned → sureNoLax (env.sure b) = true
  bell : ∀ b ned, env.need b = some ned → b.less ≠ Sock.void
  rets : EnvRets (libS := libS) env.rets code gul

theorem tbind_isSome2 (x y : Option Tone) (k : Noun → Noun → Option Tone)
    (h : (tbind x fun a => tbind y fun b => k a b).isSome = true) : (tbind x fun _ => y).isSome = true := by
  cases x with
  | none => exact h
  | some t =>
    cases t with
    | zero a => exact tbind_isSome _ _ h
    | one a => rfl
    | two a => rfl

set_option maxHeartbeats 1600000 in
/-- **The dropped call** (Hoon lines 4655 to 4665): the callee is pure and the goal's need asks nothing.  The
code is that of `p` and `q` toward a need that asks nothing, and no call is made.  From the laws of `p` and
`q`, `CodeOK` and (PURE). -/
theorem drop_core (env : CallEnv) (code : Bell → Option Nomm) (hc : CodeOK libT code) (hpu : PureOK (gul := gul) env code)
    {pre : GenSf TM → Prop} (hpre : PreOK pre) {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) pre rp env code p) (hq : RunLawNGA ans gul (Ents E) pre rq env code q)
    (region : List Nat) {laz : Lazy LS} {th : Jmp} {sa s4 s5 s6 sb : GenSf TM} (hok : StOK sa) (hps : pre sa)
    (hG : GoalN sa laz th) (hpure : env.pure b = true) (hnone : noneEquivalentL laz = true)
    {nexFol0 nexFol nexSub nex : NextL LS}
    (h4 : (if safeFolFol q = true then (pure ⟨ofSure Sure.bunt, th⟩ : CMS TM (NextL LS))
      else rq (CGoalL.next (ofSure Sure.bunt) th) region) sa = some (nexFol0, s4))
    (h5 : liftS (pastL env.cod nexFol0 p region) s4 = some (nexFol, s5))
    (h6 : rp (CGoalL.next (ofSure Sure.bunt) nexFol.th) region s5 = some (nexSub, s6))
    (h7 : liftS (copyL nexSub nexFol.laz) s6 = some (nex, sb)) :
    pre sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  have X : CallExt sa sa region :=
    ⟨hok, Nat.le_refl _, Nat.le_refl _, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ h => Or.inl h, fun _ _ => rfl, Owns.refl _, fun h => h, CelKeep.refl _, ParKeep.refl _⟩
  obtain ⟨hpb, PP, gb, RUN⟩ := direct_tail (gul := gul) env code hpre hE rp rq p q hp hq region (fun o h => unpM_lt hok h) X hps hG.th_args hG.th_blk
    hG.th_soft hG.cel.thC (surP := Sure.bunt) (fun r hr => by cases hr) List.nodup_nil (fun r hr => by cases hr)
    (fun r hr => by cases hr) trivial rfl trivial
    h4 h5 h6 h7 (fun _ => rfl) (fun _ h => Bool.noConfusion (show true = false from h))
    (fun h => Own.of_ge hok h) (fun hs => ChainN.refl hs)
  refine ⟨hpb, (PP laz.sure th (Jmps.refl _ _) (Defs.refl _ _) (fun _ => rfl) (EJ.refl hok.elt _)
    (fun a => NoJmp.of_ge hok a) (fun hs => BornP.same hs rfl _)
    (FamX.refl (fun x hx => by cases hx) (fun x hx => by cases hx))
    (Names.refl _ _ _)
    -- the form of no block at all (the dropped call), toward a need that asks nothing: the view of the step
    -- that changes nothing (`VwN.same`), the sure need of the goal being `%none`
    (fun _ _ _ => by
      have hn : laz.sure.ned = Need.none := by
        have h := hnone
        unfold noneEquivalentL at h
        simp only [Bool.and_eq_true, List.all_eq_true] at h
        have h1 := h.1
        unfold sureEmpty at h1
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
        exact h1.1
      have h : Total.VwG sa sa [] th.there (flattenNeed laz.sure.ned) [] th.there (flattenNeed laz.sure.ned) :=
        (Total.VwN.same (s := sa) (s' := sa) (laz := ofSure laz.sure) (th := th) rfl rfl rfl rfl).toG
      rw [hn] at h ⊢
      exact h)).unsure hnone, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hLA hO hF hR hS
  obtain ⟨hFp, hFq, hfol, nb, hnb, hfit⟩ := hF.direct hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
  have hn2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
      tbind (nommA libT gul ans n w.trace subj p) fun s' =>
        tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace s' b := rfl
  rw [hn2] at hS
  have hh := hinted_direct (ka := ka) env.cod p q b key
  have hRA' : RidersApart rs := (List.pairwise_cons.1 hRA).2
  have hW1 : WOld w sa (rs.map (·.1)) :=
    ⟨hW.store, fun e he => ⟨(hW.frames e he).1, fun r hr =>
      ⟨((hW.frames e he).2 r hr).1, fun l hl => ((hW.frames e he).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
  have hFr : ∀ e ∈ w.frames, ∀ r ∈ flattenNeed e.sur.ned, r < sa.g.re := fun e he r hr =>
    ((hW.frames e he).2 r hr).1
  obtain ⟨fP, hE1⟩ := RUN w subj rs n f hW1 hN hRA' hO.pred hFp hFq hfol
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr))
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr))
    (fun vp _ => ridesOn_parts env.cod q _ vp (hasParts_bunt vp)) (tbind_isSome2 _ _ _ hS)
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hE1 hS
    cases tp with
    | one x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
          some (Tone.one x) := by rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
          | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | two x =>
      have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
          some (Tone.two x) := by rw [hn2, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
          | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f rs
          | r => r)
      rw [e2]
      exact hE1
    | zero vp =>
      have hS2 : (tbind (nommA libT gul ans n w.trace subj q) fun _ =>
          ans.ask n w.trace vp b).isSome = true := hS
      cases hqv : nommA libT gul ans n w.trace subj q with
      | none => rw [hqv] at hS2; cases hS2
      | some tq =>
        rw [hqv] at hE1 hS2
        cases tq with
        | one x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
              some (Tone.one x) := by rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
              | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1
        | two x =>
          have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
              some (Tone.two x) := by rw [hn2, hpv, hqv]; rfl
          refine ⟨f, ?_⟩
          show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
            RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
              | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f rs
              | r => r)
          rw [e2]
          exact hE1
        | zero g =>
          -- the callee returns: (PURE), on a subject that fits its bell
          have hS3 : (ans.ask n w.trace vp b).isSome = true := hS2
          cases hcv : ans.ask n w.trace vp b with
          | none => rw [hcv] at hS3; cases hS3
          | some r =>
            obtain ⟨v, rfl⟩ := hO.pure hpu n b nb (Or.inl hpure) hnb vp (hfit _ w.trace vp (nommA_prod hO hpv).choose_spec) w.trace r hcv
            have e2 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) =
                some (Tone.zero v) := by
              rw [hn2, hpv, hqv]
              exact hcv
            have hE1' : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
                RunSpec.blur (RunS (gul := gul) w sa th (riders th.there ((ofSure Sure.bunt, vp, fP) :: rs))) := hE1
            have k1 : RunS (gul := gul) w sa th (riders th.there ((ofSure Sure.bunt, vp, fP) :: rs)) =
                RunS (gul := gul) w sa th (riders th.there rs) := by
              rw [riders_cons]
              exact KS_none (gul := gul) hok noneEq_bunt hG.th_args hG.th_blk hG.th_soft w vp fP rs hFr hN
            have k2 : KS (gul := gul) w sa (CGoalL.next laz th) v f rs = RunS (gul := gul) w sa th (riders th.there rs) :=
              KS_none (gul := gul) hok hnone hG.th_args hG.th_blk hG.th_soft w v f rs hFr hN
            refine ⟨f, ?_⟩
            show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
              RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n2 p q (some (b, key, ka))) with
                | some (Tone.zero u) => KS (gul := gul) w sa (CGoalL.next laz th) u f rs
                | r => r)
            rw [e2]
            show _ = RunSpec.blur (KS (gul := gul) w sa (CGoalL.next laz th) v f rs)
            rw [k2, ← k1]
            exact hE1'

/-- **The dropped call at `mono` `|`** (the model `callLS`), whatever soft calls are open: (RUN) of a direct call
toward a goal whose need asks nothing, when the callee is pure. -/
theorem two_dropS (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun) (hp : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rp env code p)
    (hq : RunLawNGA ans gul (Ents E) (EnvIf Ev env.need env.mine) rq env code q) {laz : Lazy LS} {th : Jmp} {region : List Nat}
    {sa sb : GenSf TM} {nex : NextL LS} (hpure : env.pure b = true) (hnone : noneEquivalentL laz = true)
    (h : callLS env rp rq p q (some (b, key, ka)) (CGoalL.next laz th) region sa = some (nex, sb))
    (hps : (EnvIf Ev env.need env.mine) sa) (hok : StOK sa) (hG : GoalN sa laz th) :
    (EnvIf Ev env.need env.mine) sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callLS at h
  simp only [hpure, hnone, Bool.and_self, ite_true] at h
  obtain ⟨nexFol0, s4, h4, h⟩ := bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := bind_some h
  exact drop_core (gul := gul) env code hc hen.pure PreOK.envIf hE rp rq p q b key hp hq region hok hps hG hpure hnone h4 h5 h6
    ((copyLS_noSofp (D := fun _ => False) nexSub nexFol.laz).toLift h7)

/-- **The dropped call at `mono` `&`** (the model `callDMR`, lifted), from a state with no soft call open. -/
theorem two_dropH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (hc : CodeOK libT code) (hen : EnvOK (gul := gul) env snd code)
    {E : GenSf TM → Req → Prop} (hE : EntClass E)
    (rp rq : CGoalL LS → List Nat → CM TM (NextL LS)) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rp g r)) env code p)
    (hq : RunLawNGA ans gul (Ents E) SoftNone (fun g r => liftS (rq g r)) env code q) {laz : Lazy LS} {th : Jmp}
    {region : List Nat} {sa sb : GenSf TM} {nex : NextL LS} (hpure : env.pure b = true)
    (hnone : noneEquivalentL laz = true)
    (h : liftS (callDMR env rp rq p q b key (CGoalL.next laz th) region) sa = some (nex, sb))
    (hps : SoftNone sa) (hok : StOK sa) (hG : GoalN sa laz th) :
    SoftNone sb ∧ PostN sa sb laz th region nex ∧
      RunEqNA ans gul env code (Nomm.n2 p q (some (b, key, ka))) laz th sa sb nex ∧ Ents E sb nex.laz := by
  unfold callDMR at h
  simp only [hpure, hnone, Bool.and_self, ite_true] at h
  obtain ⟨nexFol0, s4, h4, h⟩ := liftS_bind_some h
  obtain ⟨nexFol, s5, h5, h⟩ := liftS_bind_some h
  obtain ⟨nexSub, s6, h6, h7⟩ := liftS_bind_some h
  refine drop_core env code hc hen.pure PreOK.none hE (fun g r => liftS (rp g r)) (fun g r => liftS (rq g r)) p q b key
    hp hq region hok hps hG hpure hnone ?_ h5 h6 h7
  by_cases hs : safeFolFol q = true
  · rw [ite_eq_left hs] at h4 ⊢
    exact h4
  · rw [ite_eq_right hs] at h4 ⊢
    exact h4

end Formalization.SkaModel.RunSpec
