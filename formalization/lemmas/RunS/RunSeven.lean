import lemmas.RunS.RunSixSoft
import lemmas.Ska.NommAgree
import lemmas.RunS.RunVwComb

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) at `[%7 p q]` (track RN1, round of 2026-12-16, Stage 2)

The Hoon (line 4253 of `nock-compilation.hoon`):

```
    [%7 p q]
  =^  nex  gen  $(nomm q, sup `p)
  $(nomm p, goal nex)
```

`q` is compiled first, toward the goal of the whole, and hands back `nex`; then `p` is compiled toward
`[%next nex]`.  At run time `p` runs first, and its product is the subject of `q`.

**The law is the composition of the two laws, in whatever class `G` of needs both are stated in** (`seven_law`):
`q`'s law concludes `G` of the need it hands back, and that is what `p`'s law assumes of the need of its goal.
No class is named, no `EntClass` is asked.  This is what the restatement of 2026-12-16 was made for.

Two things are needed beside the two laws, and both are said here plainly.

1. **`CodeOK libT code`, a premise on the table.**  The law of `q` is used at the subject `v` that `p` yields
   under `nommF`, and takes `FitsS code sup q v`: the annotation of `q` holds on `v`.  From `FitsS code sup [%7 p q] subj`
   the annotation of `q` is on the products of the FORMULA of `p` under `+mink` (`Img`, `Img8`), so one needs that
   a product of `p` under `nommF` is a product of its formula under `+mink`.  That is `nomm_agree`
   (`lemmas/Ska/NommAgree.lean`), which holds of a table whose every nomm is annotated (`CodeOK`); it is false of
   an arbitrary table, where a bell may be given the wrong nomm.  `[%1 k]` and `[%6 p q r]` never asked: they do
   not change the subject.
2. **`GoalOK` says that the targets of a `%pick` are no blocks of a bond** (`RunLawA.lean`, strengthened the same
   day).  `q` toward `[%pick z o]` may hand back `then = z` (`[%1 0]` does), and `p` then runs toward
   `[%next nex z]`, of which `GoalN` asks that `z` is no block of a bond.  Every `%pick` that the Hoon makes is at
   two blocks emitted just before (lines 4108, 4114, 4279), which are no blocks of a bond.

Contents: `annot_cell`, `annot_seven` (the annotation of `[%7 p q]` gives one of `p` and one of `q` on the
products of `p`), `hinted_seven`, `Post.goalN`, `PostN.goalN`, `Post.then`, `PostN.then` (what `q` and then `p`
hand back is what the whole hands back), `seven_eq` (the two equations compose), `seven_flat`, `seven_next`,
`seven_law`, and the two instances `law_seven` (`mono` `|`) and `law_seven_H` (`mono` `&`).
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

/-! ## 1. The annotation of `[%7 p q]` -/

/-- An annotated nomm is the nomm of a formula that is a cell.  (The three constructors that annotate any
formula give `[%0 0]`, a literal, and the indirect call of a literal, which are the nomms of cells too.) -/
theorem annot_cell {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : Annot lib code P f nm) : ∃ a1 a2, Annot lib code P (C a1 a2) nm := by
  cases h with
  | cons h1 h2 => exact ⟨_, _, Annot.cons h1 h2⟩
  | n0 => exact ⟨_, _, Annot.n0⟩
  | n1 => exact ⟨_, _, Annot.n1⟩
  | indirect h1 h2 => exact ⟨_, _, Annot.indirect h1 h2⟩
  | direct h1 h2 h3 h4 h5 => exact ⟨_, _, Annot.direct h1 h2 h3 h4 h5⟩
  | inline h1 h2 h3 h4 => exact ⟨_, _, Annot.inline h1 h2 h3 h4⟩
  | n3 h1 => exact ⟨_, _, Annot.n3 h1⟩
  | n4 h1 => exact ⟨_, _, Annot.n4 h1⟩
  | n5 h1 h2 => exact ⟨_, _, Annot.n5 h1 h2⟩
  | n6 h1 h2 h3 => exact ⟨_, _, Annot.n6 h1 h2 h3⟩
  | n7 h1 h2 => exact ⟨_, _, Annot.n7 h1 h2⟩
  | n8 h1 h2 => exact ⟨_, _, Annot.n8 h1 h2⟩
  | n9 h1 h2 => exact ⟨_, _, Annot.n9 h1 h2⟩
  | n10 h0 h1 h2 => exact ⟨_, _, Annot.n10 h0 h1 h2⟩
  | n11s h1 => exact ⟨_, _, Annot.n11s h1⟩
  | n11d h1 h2 => exact ⟨_, _, Annot.n11d h1 h2⟩
  | n11c h1 h2 => rename_i x y h f p q; exact ⟨_, _, Annot.n11c (x := x) (y := y) h1 h2⟩
  | mean h1 h2 h3 h4 h5 h6 => exact ⟨_, _, Annot.mean h1 h2 h3 h4 h5 h6⟩
  | n12 h1 h2 => exact ⟨_, _, Annot.n12 h1 h2⟩
  | bare _ => exact ⟨_, _, Annot.indirect Annot.n0 Annot.n1⟩
  | memo h1 h2 h3 => exact ⟨_, _, Annot.memo h1 h2 h3⟩
  | crash _ => exact ⟨_, _, Annot.n0⟩
  | fold _ => exact ⟨_, _, Annot.n1⟩
  | six0 h1 h2 h3 => rename_i b c d; exact ⟨_, _, Annot.six0 (d := d) h1 h2 h3⟩
  | six1 h1 h2 h3 => rename_i b c d; exact ⟨_, _, Annot.six1 (c := c) h1 h2 h3⟩
  | n8g h1 h2 h3 => exact ⟨_, _, Annot.n8g h1 h2 h3⟩
  | n8l h1 h2 => exact ⟨_, _, Annot.n8l h1 h2⟩
  | bareLit _ _ => exact ⟨_, _, Annot.indirect Annot.n1 Annot.n1⟩

/-- A product of an annotated nomm under `nommF` is a product of its formula under `+mink`, for a table whose
every nomm is annotated. -/
theorem img_nomm {code : Bell → Option Nomm} (hc : CodeOK libT code) {P : Noun → Prop} {b : Noun} {p : Nomm}
    (hb : Annot libT code P b p) {x gul : Noun} {m : Nat} {t : Trace} {v : Noun} (hx : P x)
    (hv : nommF libT gul code m t x p = some (Tone.zero v)) : Img libT P b v := by
  obtain ⟨n, hn⟩ := (nomm_agree libT gul code hc hb hx t _).mpr ⟨m, hv⟩
  exact img_of hx hn

/-- **The annotation of `[%7 p q]`**: `p` is annotated on the same subjects, and `q` is annotated on a set of
subjects that holds every product of `p` under `nommF`.  Seven constructors of `Annot` yield a `%7`: `[7 b c]`,
an inlined call, `[9 a c]`, and `[8 b c]` in three forms. -/
theorem annot_seven {code : Bell → Option Nomm} (hc : CodeOK libT code) {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : Annot libT code P f nm) : ∀ p q, nm = Nomm.n7 p q →
      (∃ g, Annot libT code P g p) ∧ ∃ (Q : Noun → Prop) (g : Noun), Annot libT code Q g q ∧
        ∀ x gul m t v, P x → nommF libT gul code m t x p = some (Tone.zero v) → Q v := by
  induction h with
  | inline hb _ hq _hfs _ _ =>
    intro p q e; cases e
    exact ⟨⟨_, hb⟩, _, _, hq, fun x gul m t v hx hv => img_nomm hc hb hx hv⟩
  | n7 hb hq _ _ =>
    intro p q e; cases e
    exact ⟨⟨_, hb⟩, _, _, hq, fun x gul m t v hx hv => img_nomm hc hb hx hv⟩
  | n9 hb hq _ _ =>
    intro p q e; cases e
    exact ⟨⟨_, hb⟩, _, _, hq, fun x gul m t v hx hv => img_nomm hc hb hx hv⟩
  | n8 hb hq _ _ =>
    intro p q e; cases e
    obtain ⟨a1, a2, hb'⟩ := annot_cell hb
    refine ⟨⟨_, Annot.cons hb' Annot.n0⟩, _, _, hq, fun x gul m t v hx hv => ?_⟩
    rcases nommF_cons_n0_inv hv with ⟨y, hy, hr⟩ | ⟨_, hnz⟩
    · cases hr
      obtain ⟨n, hn⟩ := (nomm_agree libT gul code hc hb hx t _).mpr ⟨m, hy⟩
      exact ⟨x, y, gul, hx, ⟨n, mink_nil_of_zero hn⟩, rfl⟩
    · exact absurd rfl (hnz v)
  | n8g hb hr hq _ _ _ =>
    intro p q e; cases e
    obtain ⟨a1, a2, hb'⟩ := annot_cell hb
    refine ⟨⟨_, Annot.cons hb' hr⟩, _, _, hq, fun x gul m t v hx hv => ?_⟩
    cases m with
    | zero => simp [nommF, nommA] at hv
    | succ m' =>
      rw [nommF_cons] at hv
      obtain ⟨y, hy, h2⟩ := tbind_zero hv
      obtain ⟨w', hw, h3⟩ := tbind_zero h2
      cases h3
      obtain ⟨n2, hn2⟩ := (nomm_agree libT gul code hc hr hx t _).mpr ⟨m', hw⟩
      have e1 := minkF_det libT gul hn2 (minkF_slot1' libT gul 0 t x)
      cases e1
      obtain ⟨n1, hn1⟩ := (nomm_agree libT gul code hc hb hx t _).mpr ⟨m', hy⟩
      exact ⟨x, y, gul, hx, ⟨n1, mink_nil_of_zero hn1⟩, rfl⟩
  | n8l hb hq _ =>
    intro p q e; cases e
    refine ⟨⟨_, Annot.n1⟩, _, _, hq, fun x gul m t v hx hv => ?_⟩
    cases m with
    | zero => simp [nommF, nommA] at hv
    | succ m' =>
      rw [nommF_n1] at hv
      cases hv
      obtain ⟨hby, hxd⟩ := hb x gul hx
      subst hxd
      exact ⟨_, _, gul, hx, hby, rfl⟩
  | memo _ _ _hfs ih => exact ih
  | six0 _ _ _hfs ih => exact ih
  | six1 _ _ _hfs ih => exact ih
  | _ => intro p q e; cases e

/-- `Fits` of a `%7` gives `Fits` of its head on the same subject, and `Fits` of its tail on every product of
the head under `nommF`. -/
theorem Fits.seven {code : Bell → Option Nomm} (hc : CodeOK libT code) {p q : Nomm} {subj : Noun}
    (h : Fits (gul := gul) code (Nomm.n7 p q) subj) : Fits (gul := gul) code p subj ∧
      ∀ m t v, nommF libT gul code m t subj p = some (Tone.zero v) → Fits (gul := gul) code q v := by
  obtain ⟨⟨P, f, hA, hP⟩, hF⟩ := h
  obtain ⟨⟨gp, hAp⟩, Q, gq, hAq, hQ⟩ := annot_seven hc hA p q rfl
  have hF' : FolAt (gul := gul) code p subj ∧
      ∀ m t v, nommF libT gul code m t subj p = some (Tone.zero v) → FolAt (gul := gul) code q v := by
    simpa only [FolAt] using hF
  exact ⟨⟨⟨P, gp, hAp, hP⟩, hF'.1⟩, fun m t v hv => ⟨⟨Q, gq, hAq, hQ subj gul m t v hP hv⟩, hF'.2 m t v hv⟩⟩

/-- **`FitsS` of `[%7 p q]`**: the head under the same `sup`, and the tail, compiled under the head, on every
product of the head: such a product is a product of the head on a subject that fits it, which is (SUP) for the
tail. -/
theorem FitsS.seven {code : Bell → Option Nomm} (hc : CodeOK libT code) {sup : Option Nomm} {p q : Nomm}
    {subj : Noun} (h : FitsS (gul := gul) code sup (Nomm.n7 p q) subj) : FitsS (gul := gul) code sup p subj ∧
      ∀ m t v, nommF libT gul code m t subj p = some (Tone.zero v) → FitsS (gul := gul) code (some p) q v :=
  ⟨⟨(h.1.seven hc).1, h.2⟩, fun m t v hv => ⟨(h.1.seven hc).2 m t v hv, fun p0 e => by
    cases e; exact ⟨subj, m, t, (h.1.seven hc).1, hv⟩⟩⟩

/-- `+hinted` of a `%7` is false only when it is false of both parts. -/
theorem hinted_seven (cod : Bell → Option Bool) (p q : Nomm) (h : hinted cod (Nomm.n7 p q) = some false) :
    hinted cod p = some false ∧ hinted cod q = some false := by
  simp only [hinted] at h
  cases hp : hinted cod p with
  | none => rw [hp] at h; simp [orB] at h
  | some bp =>
    cases bp with
    | true => rw [hp] at h; simp [orB] at h
    | false => rw [hp] at h; simp only [orB] at h; exact ⟨rfl, h⟩

/-! ## 2. What `q` hands back is a goal for `p` -/

/-- The need that a call toward a goal without a need hands back, with its `then`, is a goal with a need in
the state after.  The target, when it is a target of the goal `%pick`, is no block of a bond by `GoalOK`. -/
theorem Post.goalN {sa s1 : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS} (hok : StOK sa)
    (hG : GoalOK sa goal) (P : Post sa s1 goal region nex) : GoalN s1 nex.laz nex.th := by
  refine ⟨P.th_args, P.th_blk, ?_, fun q hq => (P.ent q hq).2, fun r hr => (P.regs r hr).2, P.nodup, P.ncond,
    P.once, P.own.g, P.celG⟩
  rcases P.th_new with h | h
  · exact P.th_soft h
  · have hlt := GoalOK.pickT_lt hok hG h
    rw [P.soft_old _ hlt]
    cases goal with
    | pick z o =>
      obtain ⟨_, _, _, _, hz, ho, _, _⟩ := hG
      rcases h with h | h
      · rw [h]; exact hz
      · rw [h]; exact ho
    | done => cases h
    | next _ _ => cases h

/-- The same of a call toward a goal with a need.  Since 2026-12-23 (run 46) of `PostN1`, which holds (G). -/
theorem PostN1.goalN {sa s1 : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN1 sa s1 laz th region nex W) : GoalN s1 nex.laz nex.th :=
  ⟨P.th_args, P.th_blk, P.th_soft, fun q hq => (P.ent q hq).2, fun r hr => (P.regs r hr).2, P.nodup, P.ncond,
    P.once, P.own.g, P.celG⟩

/-- `StatPre` toward a goal with a need, from the three facts that `Post` and `PostN` conclude of a need. -/
theorem StatPre.of_next {s : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} (hn : NormA laz)
    (hk : KeysOK laz) (hl : laxOK laz = true) (hb : NormB laz) : StatPre s (CGoalL.next laz th) region :=
  ⟨fun l h => (by rw [List.mem_singleton.1 h]; exact hn), fun l h => (by rw [List.mem_singleton.1 h]; exact hk),
    fun l h => (by rw [List.mem_singleton.1 h]; exact ⟨hl, hb⟩)⟩

/-- **`q` toward a goal without a need, then `p` toward what `q` handed back**: together they hand back what a
call toward the goal hands back. -/
theorem Post.then {sa s1 sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nq nex : NextL LS}
    (Pq : Post sa s1 goal region nq) (Pp : PostN s1 sb nq.laz nq.th region nex) : Post sa sb goal region nex where
  defs := Pq.defs.trans Pp.defs Pq.re_le (fun x hx h => by have := (Pq.regs x h).1; omega)
  once := Pp.once
  ok := Pp.ok
  bo_le := Nat.le_trans Pq.bo_le Pp.bo_le
  re_le := Nat.le_trans Pq.re_le Pp.re_le
  frame := fun o ho => by
    rw [Pp.frame o (Nat.lt_of_lt_of_le ho Pq.bo_le) (fun h => Pq.th_lax (h ▸ ho))
      (fun q hq e => by have := (Pq.ent q hq).1; omega) (Pq.blk o ho)]
    exact Pq.frame o ho
  th_lax := fun h => by
    have h1 : nex.th.there < s1.g.bo := Nat.lt_of_lt_of_le h Pq.bo_le
    have h2 : nex.th.there = nq.th.there := Pp.th_new.resolve_left (by omega)
    exact Pp.th_lax h1 (Pq.th_lax (h2 ▸ h))
  jumps := Pq.jumps.trans Pp.jumps Pq.bo_le (fun t ht h => by
    have h' : t = nq.th.there := h
    rcases Pq.th_new with h2 | h2
    · omega
    · rw [h']; exact h2)
  born := fun hs => Pp.bornAfter Pq.ok.lite Pq.bo_le (Pq.born hs)
  names := (Pq.names).trans (Pp.names) Pq.re_le Pq.bo_le
    (fun x hx h => by have := (Pq.regs x h).1; omega)
    (fun ep hep ⟨q, hq, e⟩ => by have := (Pq.ent q hq).1; omega)
  fam := fun hH => by
    obtain ⟨g1, f1⟩ := Pq.fam hH
    obtain ⟨g2, f2⟩ := Pp.fam g1
    exact ⟨g2, f1.trans f2 Pq.re_le⟩
  shape := fun hS => Pp.shape (Pq.shape hS)
  celKeep := Pq.celKeep.trans Pp.celKeep Pq.bo_le
  parKeep := Pq.parKeep.trans Pp.parKeep Pq.bo_le
  celG := Pp.celG
  edges := fun hok => (Pq.edges hok).seq (Pp.edges Pq.ok.elt) Pq.bo_le Pq.th_new
    (fun h => Pq.th_nojmp (NoJmp.of_elt hok h))
  chain := fun hs => Pp.chainAfter Pq.ok Pq.bo_le (Pq.chain hs) (fun hn _ => (Pq.own.th hn).lp)
  own := OwnP.trans Pq.own.old Pp.own Pq.bo_le (fun h1 h2 => by
    have e : nex.th.there = nq.th.there := Pp.th_new.resolve_left (by omega)
    rw [e] at h1 ⊢; exact Pq.own.th h1)
  vw := fun hT hok hG => Pq.vwThen (Pq.vw hT hok hG) (Pp.vw trivial hT Pq.ok (Pq.goalN hok hG)) rfl rfl rfl rfl rfl Pq.re_le
  th_nojmp := fun h => Pp.th_nojmp (by
    rcases Pp.th_new with h' | h'
    · exact NoJmp.of_ge Pq.ok h'
    · rw [h'] at h ⊢; exact Pq.th_nojmp h)
  soft_old := fun o ho => by
    rw [Pp.soft_old o (Nat.lt_of_lt_of_le ho Pq.bo_le)
      (fun q hq p hp e => by have := Pq.lab_new q hq p hp; omega)]
    exact Pq.soft_old o ho
  sofp_old := fun l hl => by
    rw [Pp.sofp_old l (Nat.lt_of_lt_of_le hl Pq.bo_le) (fun q hq e => by have := (Pq.ent q hq).1; omega)]
    exact Pq.sofp_old l hl
  cond_old := fun k hk => by rw [Pp.cond_old k (Nat.lt_of_lt_of_le hk Pq.re_le)]; exact Pq.cond_old k hk
  th_args := Pp.th_args
  th_new := by
    rcases Pp.th_new with h | h
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [h]; exact Pq.th_new
  th_blk := Pp.th_blk
  ent := fun q hq => by
    obtain ⟨h, he⟩ := Pp.ent q hq
    refine ⟨?_, he⟩
    rcases h with h | ⟨e, he', heq⟩
    · exact Nat.le_trans Pq.bo_le h
    · rw [← heq]; exact (Pq.ent e he').1
  regs := fun r hr => by
    obtain ⟨h, hlt⟩ := Pp.regs r hr
    refine ⟨?_, hlt⟩
    rcases h with h | h
    · exact Nat.le_trans Pq.re_le h
    · exact (Pq.regs r h).1
  nodup := Pp.nodup
  ncond := Pp.ncond
  cond := fun k e he => by
    rcases Pp.cond k e he with h | ⟨hk, h⟩
    · exact Pq.cond k e h
    · refine Or.inr ⟨Nat.le_trans Pq.re_le hk, ?_⟩
      rcases h with h | ⟨q, hq, h⟩
      · exact h
      · exact Pq.ent_tag q hq e.2 h
  tags := fun o ho => by rw [Pp.tags o (Nat.lt_of_lt_of_le ho Pq.bo_le)]; exact Pq.tags o ho
  ent_tag := fun q hq t ht => by
    rcases Pp.ent_tag q hq t ht with h | ⟨q', hq', h⟩
    · exact h
    · exact Pq.ent_tag q' hq' t h
  blk := fun o ho h => Pq.blk o ho (Pp.blk o (Nat.lt_of_lt_of_le ho Pq.bo_le) h)
  lax := Pp.lax
  norm := Pp.norm
  normB := Pp.normB
  keys := Pp.keys
  lab_new := fun q hq p hp => by
    rcases Pp.lab_new q hq p hp with h | ⟨e, he, p', hp', hpo⟩
    · exact Nat.le_trans Pq.bo_le h
    · rw [← hpo]; exact Pq.lab_new e he p' hp'
  th_soft := fun _ => Pp.th_soft

/-- A law whose flag holds is the law of a whole call. -/
theorem PostN1.whole {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS}
    {W : Prop} (P : PostN1 sa sb laz th region nex W) (h : W) : PostN1 sa sb laz th region nex :=
  { P with vw := fun _ => P.vw h }

/-- **`q` toward a goal with a need, then `p` toward what `q` handed back**: together they hand back what a call
toward the goal hands back.  Every field of `PostN` that names the goal's need composes in its own shape: this
is what the fields `blk`, `lab_new` and the second halves of `cond` and `ent_tag` are stated for.

THE FLAGS (2026-12-23, track VL): the two parts carry any flags `W1`, `W2`; the composition is at the flag `W`
(a whole by default), which must give both (`hW`).  Two wholes compose to a whole with no argument, and this is
the only way to a whole that pays nothing; with a half among the parts the caller writes
`Pq.then Pp False (fun h => h.elim)`.  The fields `born` and `chain` are `PostN1.bornAfter` and
`PostN1.chainAfter` of `RunNext.lean` written out (those two are stated for a whole). -/
theorem PostN1.then {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq nex : NextL LS}
    {W1 W2 : Prop} (Pq : PostN1 sa s1 laz th region nq W1) (Pp : PostN1 s1 sb nq.laz nq.th region nex W2)
    (W : Prop := True) (hW : W → W1 ∧ W2 := by intro _; exact ⟨trivial, trivial⟩) :
    PostN1 sa sb laz th region nex W where
  defs := Pq.defs.trans Pp.defs Pq.re_le (fun x hx h => (Pq.regs x h).1.resolve_left (by omega))
  entReg := EntReg.trans Pq.entReg Pp.entReg Pq.bo_le Pq.re_le
  once := Pp.once
  ok := Pp.ok
  bo_le := Nat.le_trans Pq.bo_le Pp.bo_le
  re_le := Nat.le_trans Pq.re_le Pp.re_le
  frame := fun o ho hl hne hnb => by
    rw [Pp.frame o (Nat.lt_of_lt_of_le ho Pq.bo_le) (fun h => by
        have h1 : nq.th.there < sa.g.bo := h ▸ ho
        exact Pq.th_lax h1 (hl (h.trans (Pq.th_new.resolve_left (by omega))))) (fun q hq e => by
        rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
        · omega
        · exact hne e' he' (heq.trans e)) (fun h => hnb (Pq.blk o ho h))]
    exact Pq.frame o ho hl hne hnb
  th_lax := fun h hl => by
    have h1 : nex.th.there < s1.g.bo := Nat.lt_of_lt_of_le h Pq.bo_le
    have h2 : nex.th.there = nq.th.there := Pp.th_new.resolve_left (by omega)
    exact Pp.th_lax h1 (Pq.th_lax (h2 ▸ h) hl)
  jumps := Pq.jumps.trans Pp.jumps Pq.bo_le (fun t ht h => by
    have h' : t = nq.th.there := h
    rcases Pq.th_new with h2 | h2
    · omega
    · exact h'.trans h2)
  born := fun hs => BornP.seqE Pq.ok.lite.epi Pq.bo_le (Pq.born hs) (Pp.born Pq.ok.lite.top)
    (ReqOld.recFr Pp.req_old) (Pp.edges Pq.ok.lite.elt) Pp.th_new
    (fun a => Pp.th_nojmp (NoJmp.of_elt Pq.ok.lite.elt a))
  shape := fun hS => Pp.shape (Pq.shape hS)
  celKeep := Pq.celKeep.trans Pp.celKeep Pq.bo_le
  parKeep := Pq.parKeep.trans Pp.parKeep Pq.bo_le
  celG := Pp.celG
  edges := fun hok => (Pq.edges hok).seq (Pp.edges Pq.ok.elt) Pq.bo_le Pq.th_new
    (fun h => Pq.th_nojmp (NoJmp.of_elt hok h))
  chain := fun hs => (Pq.chain hs).seq (Pp.chain Pq.ok.softTop) (Pp.edges Pq.ok.elt) Pq.ok Pp.ok Pq.bo_le
    (SoftFr.of_rec Pq.ok.softLt (fun o ho c' hc' => by
      obtain ⟨c, hc, _, _, hk, _, _, hout, _⟩ := Pp.req_old o ho c' hc'
      exact ⟨c, hc, hk, hout⟩))
    (fun t ht h1 _ => by
      have e : t = nq.th.there := ht
      subst e
      exact (Pq.own.th h1).lp)
  own := OwnP.trans Pq.own.old Pp.own Pq.bo_le (fun h1 h2 => by
    have e : nex.th.there = nq.th.there := Pp.th_new.resolve_left (by omega)
    rw [e] at h1 ⊢; exact Pq.own.th h1)
  th_nojmp := fun h => Pp.th_nojmp (by
    rcases Pp.th_new with h' | h'
    · exact NoJmp.of_ge Pq.ok h'
    · rw [h'] at h ⊢; exact Pq.th_nojmp h)
  soft_keys := fun o ho h => Pp.soft_keys o (Nat.lt_of_lt_of_le ho Pq.bo_le) (Pq.soft_keys o ho h)
  req_old := Pq.req_old.trans Pp.req_old Pq.bo_le Pq.re_le (fun r hr => Or.inr hr) (fun r hr => (Pq.regs r hr).1)
  soft_old := fun o ho hne => by
    rw [Pp.soft_old o (Nat.lt_of_lt_of_le ho Pq.bo_le) (fun q hq p hp e => by
        rcases Pq.lab_new q hq p hp with h | ⟨e', he', p', hp', hpo⟩
        · omega
        · exact hne e' he' p' hp' (hpo.trans e))]
    exact Pq.soft_old o ho hne
  sofp_old := fun l hl hne => by
    rw [Pp.sofp_old l (Nat.lt_of_lt_of_le hl Pq.bo_le) (fun q hq e => by
        rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
        · omega
        · exact hne e' he' (heq.trans e))]
    exact Pq.sofp_old l hl hne
  cond_old := fun k hk => by rw [Pp.cond_old k (Nat.lt_of_lt_of_le hk Pq.re_le)]; exact Pq.cond_old k hk
  keep := fun o b hb => by
    obtain ⟨b1, hb1, hp1⟩ := Pq.keep o b hb
    obtain ⟨b2, hb2, hp2⟩ := Pp.keep o b1 hb1
    exact ⟨b2, hb2, hp2.trans hp1⟩
  vw := fun w hT hok hG => (Pq.whole (hW w).1).toPostN0.vwThen hG (Pq.vw (hW w).1 hT hok hG)
    (Pp.vw (hW w).2 hT Pq.ok Pq.goalN) rfl rfl rfl rfl rfl Pq.re_le
  front := fun o b ho hb hne => by
    obtain ⟨K1, h1⟩ := Pq.front o b ho hb hne
    exact front_trans h1 (Pp.front o _ (Nat.lt_of_lt_of_le ho Pq.bo_le) h1 (fun q hq e => by
      rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
      · omega
      · exact hne e' he' (heq.trans e)))
  th_args := Pp.th_args
  th_new := by
    rcases Pp.th_new with h | h
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [h]; exact Pq.th_new
  th_blk := Pp.th_blk
  ent := fun q hq => by
    obtain ⟨h, he⟩ := Pp.ent q hq
    refine ⟨?_, he⟩
    rcases h with h | ⟨e, he', heq⟩
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [← heq]; exact (Pq.ent e he').1
  th_soft := Pp.th_soft
  regs := fun r hr => by
    obtain ⟨h, hlt⟩ := Pp.regs r hr
    refine ⟨?_, hlt⟩
    rcases h with h | h
    · exact Or.inl (Nat.le_trans Pq.re_le h)
    · exact (Pq.regs r h).1
  nodup := Pp.nodup
  ncond := Pp.ncond
  cond := fun k e he => by
    rcases Pp.cond k e he with h | ⟨hk, h⟩
    · rcases Pq.cond k e h with h' | ⟨hk', h'⟩
      · exact Or.inl h'
      · exact Or.inr ⟨hk', h'⟩
    · refine Or.inr ⟨Nat.le_trans Pq.re_le hk, ?_⟩
      rcases h with h | ⟨q, hq, h⟩
      · exact Or.inl h
      · exact Pq.ent_tag q hq e.2 h
  tags := fun o ho => by rw [Pp.tags o (Nat.lt_of_lt_of_le ho Pq.bo_le)]; exact Pq.tags o ho
  ent_tag := fun q hq t ht => by
    rcases Pp.ent_tag q hq t ht with h | ⟨q', hq', h⟩
    · exact Or.inl h
    · exact Pq.ent_tag q' hq' t h
  blk := fun o ho h => Pq.blk o ho (Pp.blk o (Nat.lt_of_lt_of_le ho Pq.bo_le) h)
  lax := Pp.lax
  norm := Pp.norm
  normB := Pp.normB
  keys := Pp.keys
  lab_new := fun q hq p hp => by
    rcases Pp.lab_new q hq p hp with h | ⟨e, he, p', hp', hpo⟩
    · exact Or.inl (Nat.le_trans Pq.bo_le h)
    · rw [← hpo]; exact Pq.lab_new e he p' hp'

/-- `PostN1.then` with the step of the families and (NAMES) of the two steps together given apart (a step that
names registers that are not of its goal's need composes only behind the steps that made them). -/
theorem PostN.thenG {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq nex : NextL LS}
    {W1 W2 : Prop} (Pq : PostN sa s1 laz th region nq W1) (Pp : PostN1 s1 sb nq.laz nq.th region nex W2)
    (hF : FamP sa sb laz nex.laz)
    (hN : Names sa sb (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o))
    (W : Prop := True) (hW : W → W1 ∧ W2 := by intro _; exact ⟨trivial, trivial⟩) :
    PostN sa sb laz th region nex W :=
  { toPostN1 := Pq.toPostN1.then Pp W hW, fam := hF, names := hN }

/-- **`q` toward a goal with a need, then `p` toward what `q` handed back**: the steps of the families compose
(`FamP.then`); the other clauses are `PostN.thenG`.  At any flag `W`, the same for both parts and for the whole
(two halves give a half). -/
theorem PostN.then {sa s1 sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nq nex : NextL LS}
    {W : Prop} (Pq : PostN sa s1 laz th region nq W) (Pp : PostN s1 sb nq.laz nq.th region nex W) :
    PostN sa sb laz th region nex W :=
  Pq.thenG Pp.toPostN1 ((Pq.fam).then (Pp.fam) Pq.re_le)
    ((Pq.names).trans (Pp.names) Pq.re_le Pq.bo_le
      (fun x hx h => (Pq.regs x h).1.resolve_left (by omega))
      (fun ep hep ⟨q, hq, e⟩ => by
        rcases (Pq.ent q hq).1 with h | ⟨e', he', heq⟩
        · omega
        · exact ⟨e', he', heq.trans e⟩)) W (fun w => ⟨w, w⟩)

/-! ## 3. The two equations compose -/

/-- **(RUN) at `[%7 p q]` from (RUN) at `p` and at `q`.**  `p` was compiled from `s1` to `sb` toward
`[%next nq]`, and `q` from `sa` to `s1` toward the goal, handing back `nq`.  The right side of `p`'s equation at a
product `v` is `K` of `[%next nq]` at `v`, which is the left side of `q`'s equation on the subject `v`; and
`nommF` of `[%7 p q]` is `nommF` of `q` on the product of `p`. -/
theorem seven_eq (w : World σ) (code : Bell → Option Nomm) (n : Nat) (sa s1 sb : GenSf TM) (p q : Nomm)
    (goal : CGoalL LS) (nq nex : NextL LS) (subj : Noun) (f : Form) (rs : List Rider)
    (hS : (nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q)).isSome = true)
    (hp : ∃ f1, (eqRUNSA ans gul w code n s1 sb p (CGoalL.next nq.laz nq.th) nex subj f f1 rs).blur.holds ∧
      ∀ v, nommA libT gul ans n w.trace subj p = some (Tone.zero v) →
        (nommA libT gul ans n w.trace v q).isSome = true →
        ∃ f', (eqRUNSA ans gul w code n sa s1 q goal nq v f1 f' rs).blur.holds) :
    ∃ f', (eqRUNSA ans gul w code (n + 1) sa sb (Nomm.n7 p q) goal nex subj f f' rs).blur.holds := by
  have hn7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) =
      tbind (nommA libT gul ans n w.trace subj p) fun v => nommA libT gul ans n w.trace v q := rfl
  obtain ⟨f1, hpE0, hqE0⟩ := hp
  have hpE : RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
      RunSpec.blur (match nommA libT gul ans n w.trace subj p with
        | some (Tone.zero v) => RunNexS (gul := gul) w s1 nq v f1 (riders nq.th.there rs)
        | r => r) := hpE0
  cases hpv : nommA libT gul ans n w.trace subj p with
  | none => rw [hn7, hpv] at hS; cases hS
  | some tp =>
    rw [hpv] at hpE
    cases tp with
    | zero v =>
      have e7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) =
          nommA libT gul ans n w.trace v q := by rw [hn7, hpv]; rfl
      rw [e7] at hS
      obtain ⟨f', hqE⟩ := hqE0 v hpv hS
      refine ⟨f', ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f' rs
          | r => r)
      rw [e7]
      exact hpE.trans hqE
    | one x =>
      have e7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) = some (Tone.one x) := by
        rw [hn7, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f rs
          | r => r)
      rw [e7]
      exact hpE
    | two x =>
      have e7 : nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) = some (Tone.two x) := by
        rw [hn7, hpv]; rfl
      refine ⟨f, ?_⟩
      show RunSpec.blur (RunNexS (gul := gul) w sb nex subj f (riders nex.th.there rs)) =
        RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n7 p q) with
          | some (Tone.zero u) => KS (gul := gul) w sa goal u f rs
          | r => r)
      rw [e7]
      exact hpE

/-! ## 4. The law -/

/-- **(RUN) at `[%7 p q]` toward a goal without a need.**  `q` runs its law toward the goal, `p` its law toward
`[%next nex]`, in one class `G`. -/
theorem seven_flat {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hc : CodeOK libT code) (hp : RunLawNGA ans gul G pre rp env code sup p) (hq : RunLawGA ans gul G pre rq env code (some p) q) :
    RunLawGA ans gul G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code sup
      (Nomm.n7 p q) := by
  intro goal region sa sb nex hr hflat hpre hok hG hst
  obtain ⟨nq, s1, hrq, hrp⟩ := bind_some hr
  obtain ⟨hpre1, Pq, Eq, g1⟩ := hq goal region sa s1 nq hrq hflat hpre hok hG hst
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok (Pq.goalN hok hG) g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  refine ⟨hpreb, Pq.then Pp, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hD hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.seven hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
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
  refine seven_eq w code n sa s1 sb p q goal nq nex subj f rs hS ?_
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 hO.pred hFp
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr)) hSp
  exact ⟨f1, hpE, fun v hpv hSq => Eq w v rs n f1 hW hN hRA hD hO.pred (hFq _ w.trace v (nommA_prod hO hpv).choose_spec)
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr)) hSq⟩

/-- **(RUN) at `[%7 p q]` toward a goal with a need in the class `G`.** -/
theorem seven_next {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hc : CodeOK libT code) (hp : RunLawNGA ans gul G pre rp env code sup p) (hq : RunLawNGA ans gul G pre rq env code (some p) q) :
    RunLawNGA ans gul G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code sup
      (Nomm.n7 p q) := by
  intro laz th region sa sb nex hr hpre hok hG hg hst
  obtain ⟨nq, s1, hrq, hrp⟩ := bind_some hr
  obtain ⟨hpre1, Pq, Eq, g1⟩ := hq laz th region sa s1 nq hrq hpre hok hG hg hst
  obtain ⟨hpreb, Pp, Ep, gb⟩ := hp nq.laz nq.th region s1 sb nex hrp hpre1 Pq.ok Pq.goalN g1
    (StatPre.of_next Pq.norm Pq.keys Pq.lax Pq.normB)
  refine ⟨hpreb, Pq.then Pp, ?_, gb⟩
  intro σ w subj rs fuel f hW hN hRA hL hO hF hR hS
  obtain ⟨hFp, hFq⟩ := hF.seven hc
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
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
  refine seven_eq w code n sa s1 sb p q (CGoalL.next laz th) nq nex subj f rs hS ?_
  have hSp := tbind_isSome _ _ hS
  obtain ⟨f1, hpE⟩ := Ep w subj rs n f hW1 hN1 hA1 hL1 hO.pred hFp
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).1) (hR r hr)) hSp
  exact ⟨f1, hpE, fun v hpv hSq => Eq w v rs n f1 hW hN hRA hL hO.pred (hFq _ w.trace v (nommA_prod hO hpv).choose_spec)
    (fun r hr => ridesOn_sub env.cod _ _ r.1 r.2.1 (fun h => (hh h).2) (hR r hr)) hSq⟩

/-- **The law of `[%7 p q]` from the laws of `p` and `q`, in whatever class of needs and under whatever premise
on the soft calls the two are stated in.**  The only other premise is on the table: `CodeOK`. -/
theorem seven_law {G : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {rp rq : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {p q : Nomm}
    (hc : CodeOK libT code) (hp : LawA ans gul G pre rp env code sup p) (hq : LawA ans gul G pre rq env code (some p) q) :
    LawA ans gul G pre (fun goal region => rq goal region >>= fun nex => rp nex.goal region) env code sup (Nomm.n7 p q) :=
  ⟨seven_flat hc hp.next hq.flat, seven_next hc hp.next hq.next⟩

/-- The model of `$` at `[%7 p q]`, `mono` `|`: `q` with `sup` set to `p`, then `p` toward what `q` handed
back. -/
theorem runLCS2_seven (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q : Nomm) :
    (runLCS2 env snd sup (Nomm.n7 p q) : CGoalL LS → List Nat → CMS TM (NextL LS)) =
      fun goal region => runLCS2 env snd (some p) q goal region >>= fun nex =>
        runLCS2 env snd sup p nex.goal region := by
  funext goal region
  rw [runLCS2]

/-- The same at `mono` `&`. -/
theorem runH_seven (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q : Nomm) :
    runH env snd sup (Nomm.n7 p q) =
      fun goal region => runH env snd (some p) q goal region >>= fun nex =>
        runH env snd sup p nex.goal region := by
  funext goal region
  simp only [runH, runLCHR, runLCHG, runLCX]
  rw [liftS_bind]

/-- **The law of `[%7 p q]`, `mono` `|`**, whatever soft calls are open, in every class of needs: from the law
of `p` and the law of `q` compiled with `sup` set to `p`. -/
theorem law_seven (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q : Nomm) {G : GenSf TM → Lazy LS → Prop} (hc : CodeOK libT code)
    (hp : LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd sup p) env code sup p)
    (hq : LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd (some p) q) env code (some p) q) :
    LawA ans gul G (EnvIf Ev env.need) (runLCS2 env snd sup (Nomm.n7 p q)) env code sup (Nomm.n7 p q) := by
  rw [runLCS2_seven]
  exact seven_law (gul := gul) hc hp hq

/-- **The law of `[%7 p q]`, `mono` `&`**, from a state with no soft call open. -/
theorem law_seven_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (p q : Nomm) {G : GenSf TM → Lazy LS → Prop} (hc : CodeOK libT code)
    (hp : LawA ans gul G SoftNone (runH env snd sup p) env code sup p)
    (hq : LawA ans gul G SoftNone (runH env snd (some p) q) env code (some p) q) :
    LawA ans gul G SoftNone (runH env snd sup (Nomm.n7 p q)) env code sup (Nomm.n7 p q) := by
  rw [runH_seven]
  exact seven_law (gul := gul) hc hp hq

end Formalization.SkaModel.RunSpec
