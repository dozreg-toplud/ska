import lemmas.Total.RetGoal
import lemmas.RunS.RunMedeSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `[%0 ax]` above the axis 1 keeps the clauses (track TOT, run three, 2026-12-17)

At an axis above 1 the case `[%0 ax]` of `+run` at mono `|` runs `+soft-from` and then `+from`.  `+soft-from`
(Hoon `++  soft-from`) retires the label of every soft entry and names the part anew at `bo-gen`, the prefix
grown by `ax`; `+from` moves every need and every look under `ax`.  This file proves that the bundle
`Fresh s ∧ GoalOK s laz` of `RetGoal.lean` is KEPT by the two steps, so by the whole case.

* `KeepsF`: the frame of the induction on the nomm.  `KeepsM` (the frame of `[%1 k]`) says that no label comes to
  name a part; `+soft-from` names parts at fresh labels, so the common frame says it only of the labels below the
  old `bo-gen`.
* The one new fact about the Hoon, (SOFT-SANE) under `+peg`: `gep_peg`, `lookOK_from`, `softLook_from`.  A look `a`
  that is not inside the prefix `pre` gives a look `(peg ax a)` that is not inside `(peg ax pre)`; the look at
  `ax` itself, which `+from-sure` adds to a need that asks nothing, is at or above `(peg ax pre)`.
* `softFromEnts_sharp`, `softFrom_sharp`: what `+soft-from` does, entry by entry (`FromRel`) and to the state
  (`FromFrame`): only `bo-gen` and `sofp.gen` change, a label below the old `bo-gen` keeps its part or is the
  label of an entry and names nothing, and no two entries are at one soft label afterwards (`SanePair`).
* `softFrom_fromL_keeps`, `runLCS2_n0_keeps`: the case.

Executed (harness HT1 on the models of the round of 2026-12-17, run T5): every clause of `GoalOK` at the goal of
every sub-run, 73,909 of 73,909 at mono `|`, the goals after `+from` among them.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The frame of the induction -/

/-- What every case of `+run` at mono `|` keeps: `KeepsR` of `gen`, a label below the old `bo-gen` that names a
part afterwards named that part before, and the heads of `soft.gen`. -/
structure KeepsF (s s' : GenSf TM) : Prop where
  g : KeepsR s.g s'.g
  sofp : ∀ l, l < s.g.bo → ∀ p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p
  soft : SoftHeads s s'

theorem KeepsF.refl (s : GenSf TM) : KeepsF s s := ⟨KeepsR.refl _, fun _ _ _ h => h, SoftHeads.refl _⟩

theorem KeepsF.trans {s s' s'' : GenSf TM} (h : KeepsF s s') (h' : KeepsF s' s'') : KeepsF s s'' :=
  ⟨h.g.trans h'.g, fun l hl p hp => h.sofp l hl p (h'.sofp l (Nat.lt_of_lt_of_le hl h.g.keep.bo) p hp),
    h.soft.trans h'.soft h'.g.keep⟩

theorem KeepsM.keepsF {s s' : GenSf TM} (h : KeepsM s s') : KeepsF s s' :=
  ⟨h.g, fun l _ p hp => h.sofp l p hp, h.soft⟩

/-! ## (SOFT-SANE) under `+peg` -/

theorem allO_true {f : Nat → Option Bool} : ∀ (l : List Nat), allO f l = some true ↔ ∀ a ∈ l, f a = some true := by
  intro l
  induction l with
  | nil => simp [allO]
  | cons a rest ih =>
    simp only [allO, List.mem_cons, forall_eq_or_imp]
    cases h : f a with
    | none => simp
    | some b => cases b <;> simp [ih]

/-- No look of `lok` is inside the node whose prefix is `pre`: each look is beside the prefix or above it, or is
the prefix itself. -/
def LookOK (pre : Nat) (lok : LS) : Prop :=
  ∀ a ∈ HoonSet.toList lok, gep pre a = some Option.none ∨ gep pre a = some (some 1)

theorem softLook_true {p : SoftPart} {lok : LS} :
    softLook p lok = some true ↔ (p.node = 0 ∨ LookOK p.pre lok) := by
  unfold softLook
  by_cases h : p.node = 0
  · simp [h]
  · rw [if_neg h, allO_true]
    simp only [h, false_or, LookOK]
    constructor
    · intro H a ha
      have h1 := H a ha
      cases hg : gep p.pre a with
      | none => rw [hg] at h1; simp at h1
      | some d =>
        cases d with
        | none => exact Or.inl rfl
        | some d =>
          rw [hg] at h1
          simp at h1
          right; rw [h1]
    · intro H a ha
      rcases H a ha with e | e <;> simp [e]

theorem gep_self {a : Nat} (ha : a ≠ 0) : gep a a = some (some 1) := by
  unfold gep; simp [ha]

/-- **(SOFT-SANE) under `+peg`**: a look that is not inside the prefix stays outside when both go under `ax`. -/
theorem gep_peg {ax pre a : Nat} (hax : 1 ≤ ax)
    (h : gep pre a = some Option.none ∨ gep pre a = some (some 1)) :
    gep (Hoon.pegF ax pre) (Hoon.pegF ax a) = some Option.none ∨
      gep (Hoon.pegF ax pre) (Hoon.pegF ax a) = some (some 1) := by
  have hpre : 1 ≤ pre := by
    rcases Nat.eq_zero_or_pos pre with e | e
    · exfalso
      have hc : gep pre a = Option.none := gep_crash'.2 (Or.inl e)
      rcases h with h | h <;> rw [hc] at h <;> cases h
    · exact e
  have ha : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with e | e
    · exfalso
      have hc : gep pre a = Option.none := gep_crash'.2 (Or.inr e)
      rcases h with h | h <;> rw [hc] at h <;> cases h
    · exact e
  have hP := mpeg_pos hax hpre
  have hA := mpeg_pos hax ha
  rcases h with h | h
  · left
    cases hg : gep (Hoon.pegF ax pre) (Hoon.pegF ax a) with
    | none => rcases gep_crash'.1 hg with e | e <;> omega
    | some d =>
      cases d with
      | none => rfl
      | some r =>
        exfalso
        obtain ⟨_, hr, e, _⟩ := gep_some' hg
        rw [mpeg_assoc ax hpre r hr] at e
        have e2 := mpeg_inj hax a ha (Hoon.pegF pre r) (mpeg_pos hpre hr) e
        rw [gep_under hpre hr e2] at h
        cases h
  · right
    have e : a = pre := (gep_some' h).2.2.2 rfl
    rw [e]; exact gep_self (by omega)

/-- The looks of `+from-sure` at `ax` are outside the prefix `(peg ax pre)` when the looks before were outside
`pre`.  The look at `ax` itself (a need that asks nothing gets it) is above the prefix, or is the prefix. -/
theorem lookOK_from {ax pre : Nat} (hax : 2 ≤ ax) (hpre : 1 ≤ pre) {sur sur' : Sure LS}
    (hf : fromSure ax sur = some sur') (h : LookOK pre sur.lok) : LookOK (Hoon.pegF ax pre) sur'.lok := by
  intro y hy
  have key : ∀ x ∈ HoonSet.toList sur.lok, gep (Hoon.pegF ax pre) (Hoon.pegF ax x) = some Option.none ∨
      gep (Hoon.pegF ax pre) (Hoon.pegF ax x) = some (some 1) := fun x hx => gep_peg (by omega) (h x hx)
  have one : gep (Hoon.pegF ax pre) ax = some Option.none ∨ gep (Hoon.pegF ax pre) ax = some (some 1) := by
    have hP := mpeg_pos (a := ax) (by omega) hpre
    cases hg : gep (Hoon.pegF ax pre) ax with
    | none => rcases gep_crash'.1 hg with e | e <;> omega
    | some d =>
      cases d with
      | none => exact Or.inl rfl
      | some r =>
        right
        obtain ⟨_, hr, e, _⟩ := gep_some' hg
        rw [mpeg_assoc ax hpre r hr] at e
        have e1 : Hoon.pegF ax 1 = Hoon.pegF ax (Hoon.pegF pre r) := (zpeg_one ax).trans e
        have e2 := mpeg_inj (a := ax) (by omega) 1 (Nat.le_refl 1) (Hoon.pegF pre r) (mpeg_pos hpre hr) e1
        have h3 := zpeg_ge pre r hr
        have hp1 : pre = 1 := by omega
        rw [hp1, zpeg_left r hr] at e2
        rw [← e2]
  rcases fromSure_cases hax hf with ⟨_, _, el⟩ | ⟨_, _, el⟩
  · rw [el] at hy
    split at hy
    · rw [zmem_setOne] at hy
      rw [hy]; exact one
    · rw [zmem_setRun] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      exact key x hx
  · rw [el, zmem_setRun] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact key x hx

/-- (SOFT-SANE) of the part that `+soft-from` names, against the looks that `+from-sure` gives. -/
theorem softLook_from {ax : Nat} (hax : 2 ≤ ax) {p : SoftPart} (hp : p.node = 0 ∨ p.pre ≠ 0) {sur sur' : Sure LS}
    (hf : fromSure ax sur = some sur') (h : softLook p sur.lok = some true) :
    softLook ⟨p.o, p.node, if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩ sur'.lok = some true := by
  rw [softLook_true] at h ⊢
  by_cases hn : p.node = 0
  · exact Or.inl hn
  · right
    show LookOK (if p.node = 0 then 1 else Hoon.pegF ax p.pre) sur'.lok
    rw [if_neg hn]
    exact lookOK_from hax (Nat.pos_of_ne_zero (hp.resolve_left hn)) hf (h.resolve_left hn)

/-! ## `+from` entry by entry -/

theorem fromEnts_rel {ax : Nat} : ∀ (es es' : List (LazyEnt LS)), fromEnts ax es = some es' →
    ∀ e' ∈ es', ∃ e ∈ es, e'.o = e.o ∧ fromSure ax e.sure = some e'.sure := by
  intro es
  induction es with
  | nil =>
    intro es' h e' he'
    simp only [fromEnts, Option.some.injEq] at h
    subst h; cases he'
  | cons e rest ih =>
    intro es' h e' he'
    simp only [fromEnts] at h
    obtain ⟨sr, h1, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨e1, h2, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, h3, rfl⟩ := Option.map_eq_some_iff.1 h
    have he1 : e1 = { e with sure := sr } := by
      unfold entNe at h2
      split at h2
      · cases h2
      · exact (Option.some.inj h2).symm
    rcases List.mem_cons.1 he' with rfl | he'
    · exact ⟨e, List.mem_cons_self, by rw [he1], by rw [he1]; exact h1⟩
    · obtain ⟨e2, he2, h4⟩ := ih r h3 e' he'
      exact ⟨e2, List.mem_cons_of_mem _ he2, h4⟩

theorem fromL_rel {ax : Nat} {laz laz' : Lazy LS} (h : fromL ax laz = some laz') :
    fromSure ax laz.sure = some laz'.sure ∧
      ∀ e' ∈ laz'.ents, ∃ e ∈ laz.ents, e'.o = e.o ∧ fromSure ax e.sure = some e'.sure := by
  unfold fromL at h
  obtain ⟨sr, h1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨es, h2, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨h1, fromEnts_rel _ _ h2⟩

theorem needOK_fromSure {ax n : Nat} (hax : 2 ≤ ax) {sur sur' : Sure LS} (h : fromSure ax sur = some sur')
    (hk : NeedOK n sur.ned) : NeedOK n sur'.ned := by
  rcases fromSure_cases hax h with ⟨h1, h2, _⟩ | ⟨_, h2, _⟩
  · rw [h2, ← h1]; exact hk
  · rw [h2]; unfold NeedOK; rw [flatten_fromPath _ ax (by omega)]; exact hk

/-! ## `+soft-from`, entry by entry -/

/-- What `+soft-from` over the entries `es` does to the state: of `gen` only `bo-gen` moves, `soft.gen` is the
same, a label below the old `bo-gen` keeps what it names or is the label of an entry and names nothing, and
nothing changes at the new `bo-gen` or above. -/
structure FromFrame (s s' : GenSf TM) (es : List (LazyEnt LS)) : Prop where
  re : s'.g.re = s.g.re
  blocks : s'.g.blocks = s.g.blocks
  tags : s'.g.tags = s.g.tags
  drop : s'.g.drop = s.g.drop
  bo : s.g.bo ≤ s'.g.bo
  soft : s'.soft = s.soft
  low : ∀ l, l < s.g.bo → HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
    (HoonMap.get s'.sofp l = none ∧ ∃ e ∈ es, e.o = l)
  high : ∀ l, s'.g.bo ≤ l → HoonMap.get s'.sofp l = HoonMap.get s.sofp l

theorem FromFrame.refl (s : GenSf TM) (es : List (LazyEnt LS)) : FromFrame s s es :=
  ⟨rfl, rfl, rfl, rfl, Nat.le_refl _, rfl, fun _ _ => Or.inl rfl, fun _ _ => rfl⟩

/-- The entry `e'` that `+soft-from` makes of the entry `e`: the same need; at the same label when that names no
part, else at a new label that names the part with the prefix grown by `ax`. -/
def FromRel (ax : Nat) (s s' : GenSf TM) (e e' : LazyEnt LS) : Prop :=
  e'.sure = e.sure ∧
  ((HoonMap.get s.sofp e.o = none ∧ e'.o = e.o) ∨
    ∃ p, HoonMap.get s.sofp e.o = some p ∧ s.g.bo ≤ e'.o ∧ e'.o < s'.g.bo ∧
      HoonMap.get s'.sofp e'.o = some ⟨p.o, p.node, if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩)

/-- No two entries at one soft label (the second clause of `EntsOK`). -/
def SanePair (s : GenSf TM) (es : List (LazyEnt LS)) : Prop :=
  es.Pairwise fun e1 e2 => e1.o = e2.o → HoonMap.get s.sofp e1.o = none

/-- The gate of `+soft-from` at one entry, with the state it leaves. -/
theorem softFromEnt_sharp (ax : Nat) {e : LazyEnt LS} {s : GenSf TM} (h : SoftSaneE s e) (ho : e.o < s.g.bo) :
    Ret (softFromEnt ax e : CMS TM (LazyEnt LS)) s (fun e' s' =>
      (HoonMap.get s.sofp e.o = none ∧ e' = e ∧ s' = s) ∨
      ∃ p, HoonMap.get s.sofp e.o = some p ∧ e'.o = s.g.bo ∧ e'.sure = e.sure ∧
        s'.g = { s.g with bo := s.g.bo + 1 } ∧ s'.soft = s.soft ∧
        HoonMap.get s'.sofp s.g.bo = some ⟨p.o, p.node, if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩ ∧
        HoonMap.get s'.sofp e.o = none ∧
        ∀ l, l ≠ s.g.bo → l ≠ e.o → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) := by
  unfold softFromEnt
  refine Ret.bind (P := fun p s' => HoonMap.get s.sofp e.o = p ∧ s = s') ⟨_, s, rfl, rfl, rfl⟩ fun q s1 hq => ?_
  obtain ⟨rfl, rfl⟩ := hq
  cases hq : HoonMap.get s.sofp e.o with
  | none => exact Ret.pure (Or.inl ⟨rfl, rfl, rfl⟩)
  | some p =>
    have hl := (h p hq).1
    have hz : ¬ (p.node ≠ 0 ∧ p.pre = 0) := fun hc => (h p hq).2.elim hc.1 (fun h1 => h1 hc.2)
    refine Ret.bind (P := fun q s' => p = q ∧ s = s') ⟨p, s, by simp [softSaneGot, hq, hl], rfl, rfl⟩
      fun q s2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    simp only [if_neg hz]
    refine Ret.bind (P := fun _ s' => s' = { s with sofp := HoonMap.del s.sofp e.o }) ⟨(), _, rfl, rfl⟩
      fun _ s3 h3 => ?_
    subst h3
    refine Ret.bind (softName_ret _ _) fun n s4 h4 => ?_
    obtain ⟨rfl, rfl⟩ := h4
    refine Ret.pure (Or.inr ⟨p, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩)
    · show HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo _) s.g.bo = _
      rw [HoonMap.get_put, if_pos rfl]
    · show HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo _) e.o = _
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt ho), HoonMap.get_del, if_pos rfl]
    · intro l h1 h2
      show HoonMap.get (HoonMap.put (HoonMap.del s.sofp e.o) s.g.bo _) l = _
      rw [HoonMap.get_put, if_neg h1, HoonMap.get_del, if_neg h2]

/-- **The `spin` of `+soft-from`, entry by entry**: under (SOFT-SANE), with every entry below `bo-gen` and no two
entries at one soft label. -/
theorem softFromEnts_sharp (ax : Nat) : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, SoftSaneE s e ∧ e.o < s.g.bo) → SanePair s es →
    Ret (softFromEnts ax es : CMS TM (List (LazyEnt LS))) s (fun es' s' => FromFrame s s' es ∧
      (∀ e' ∈ es', ∃ e ∈ es, FromRel ax s s' e e') ∧ SanePair s' es') := by
  intro es
  induction es with
  | nil => intro s _ _; exact Ret.pure ⟨FromFrame.refl s [], fun _ h => (by cases h), List.Pairwise.nil⟩
  | cons e rest ih =>
    intro s h hp
    simp only [softFromEnts]
    have hpc := List.pairwise_cons.1 hp
    have ho := (h e List.mem_cons_self).2
    refine Ret.bind (softFromEnt_sharp ax (h e List.mem_cons_self).1 ho) fun e1 s1 h1 => ?_
    rcases h1 with ⟨hn, rfl, rfl⟩ | ⟨p, hsome, e1o, e1s, hA, hB, hC, hD, hE⟩
    · -- the label of `e` names no part: nothing happens at `e`
      refine Ret.bind (ih s1 (fun e2 he2 => h e2 (List.mem_cons_of_mem _ he2)) hpc.2) fun r s2 ⟨fr, hr, hd⟩ => ?_
      refine Ret.pure ⟨⟨fr.re, fr.blocks, fr.tags, fr.drop, fr.bo, fr.soft, fun l hl => ?_, fr.high⟩,
        fun e' he' => ?_, ?_⟩
      · rcases fr.low l hl with h' | ⟨h', e2, he2, eo⟩
        · exact Or.inl h'
        · exact Or.inr ⟨h', e2, List.mem_cons_of_mem _ he2, eo⟩
      · rcases List.mem_cons.1 he' with rfl | he'
        · exact ⟨_, List.mem_cons_self, rfl, Or.inl ⟨hn, rfl⟩⟩
        · obtain ⟨e2, he2, hrel⟩ := hr e' he'
          exact ⟨e2, List.mem_cons_of_mem _ he2, hrel⟩
      · refine List.pairwise_cons.2 ⟨fun e2' _ _ => ?_, hd⟩
        rcases fr.low _ ho with h' | ⟨h', _⟩
        · rw [h']; exact hn
        · exact h'
    · -- the label of `e` names the part `p`: retired, the part named anew at `bo-gen`
      have hb1 : s1.g.bo = s.g.bo + 1 := by rw [hA]
      have hrest : ∀ e2 ∈ rest, SoftSaneE s1 e2 ∧ e2.o < s1.g.bo := fun e2 he2 => by
        obtain ⟨hs, ho2⟩ := h e2 (List.mem_cons_of_mem _ he2)
        refine ⟨fun p' hp' => ?_, by omega⟩
        by_cases heq : e2.o = e.o
        · rw [heq, hD] at hp'; cases hp'
        · rw [hE _ (Nat.ne_of_lt ho2) heq] at hp'; exact hs p' hp'
      have hprest : SanePair s1 rest := by
        refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab eq => ?_) hpc.2
        have hoa := (h a (List.mem_cons_of_mem _ ha)).2
        by_cases heq : a.o = e.o
        · rw [heq]; exact hD
        · rw [hE _ (Nat.ne_of_lt hoa) heq]; exact hab eq
      refine Ret.bind (ih s1 hrest hprest) fun r s2 ⟨fr, hr, hd⟩ => ?_
      have hb2 := fr.bo
      refine Ret.pure ⟨⟨by rw [fr.re, hA], by rw [fr.blocks, hA], by rw [fr.tags, hA], by rw [fr.drop, hA],
        by omega, fr.soft.trans hB, fun l hl => ?_, fun l hl => ?_⟩, fun e' he' => ?_, ?_⟩
      · rcases fr.low l (by omega) with h' | ⟨h', e2, he2, eo⟩
        · by_cases hle : l = e.o
          · exact Or.inr ⟨by rw [h', hle]; exact hD, e, List.mem_cons_self, hle.symm⟩
          · exact Or.inl (by rw [h']; exact hE l (Nat.ne_of_lt hl) hle)
        · exact Or.inr ⟨h', e2, List.mem_cons_of_mem _ he2, eo⟩
      · rw [fr.high l (by omega)]
        exact hE l (by omega) (by omega)
      · rcases List.mem_cons.1 he' with rfl | he'
        · refine ⟨e, List.mem_cons_self, e1s, Or.inr ⟨p, hsome, by omega, by omega, ?_⟩⟩
          rw [e1o]
          rcases fr.low s.g.bo (by omega) with h' | ⟨_, e2, he2, eo⟩
          · rw [h']; exact hC
          · have := (h e2 (List.mem_cons_of_mem _ he2)).2; omega
        · obtain ⟨e2, he2, hs, hrel⟩ := hr e' he'
          have ho2 := (h e2 (List.mem_cons_of_mem _ he2)).2
          have hne : e2.o ≠ e.o := fun eq => by
            have hx := hpc.1 e2 he2 eq.symm
            rw [hsome] at hx; cases hx
          have hE2 := hE e2.o (Nat.ne_of_lt ho2) hne
          refine ⟨e2, List.mem_cons_of_mem _ he2, hs, ?_⟩
          rcases hrel with ⟨hn1, eo⟩ | ⟨p2, hp2, hlo, hhi, hg⟩
          · exact Or.inl ⟨by rw [← hE2]; exact hn1, eo⟩
          · exact Or.inr ⟨p2, by rw [← hE2]; exact hp2, by omega, hhi, hg⟩
      · refine List.pairwise_cons.2 ⟨fun e2' he2' heq => ?_, hd⟩
        exfalso
        obtain ⟨e2, he2, _, hrel⟩ := hr e2' he2'
        have ho2 := (h e2 (List.mem_cons_of_mem _ he2)).2
        rcases hrel with ⟨_, eo⟩ | ⟨_, _, hlo, _, _⟩ <;> omega

/-- **`+soft-from`, sharp**: the sure part is the same, the state moves by `FromFrame`, every entry is the entry
that `FromRel` describes, and no two entries are at one soft label afterwards. -/
theorem softFrom_sharp {ax : Nat} {laz : Lazy LS} {s : GenSf TM}
    (h : ∀ e ∈ laz.ents, SoftSaneE s e ∧ e.o < s.g.bo) (hp : SanePair s laz.ents) :
    Ret (softFrom ax laz : CMS TM (Lazy LS)) s (fun laz' s' => laz'.sure = laz.sure ∧ FromFrame s s' laz.ents ∧
      (∀ e' ∈ laz'.ents, ∃ e ∈ laz.ents, FromRel ax s s' e e') ∧ SanePair s' laz'.ents) := by
  obtain ⟨es', s', e, fr, hr, hd⟩ := softFromEnts_sharp ax laz.ents s h hp
  unfold softFrom
  by_cases hE : laz.ents.isEmpty = true
  · refine ⟨laz, s, by simp [hE], rfl, FromFrame.refl s _, fun e' he' => ?_, hp⟩
    have hnil : laz.ents = [] := List.isEmpty_iff.1 hE
    rw [hnil] at he'; cases he'
  · by_cases hA : (!(laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome)) = true
    · refine ⟨laz, s, by simp only [hE, hA]; rfl, rfl, FromFrame.refl s _,
        fun e' he' => ⟨e', he', rfl, Or.inl ⟨?_, rfl⟩⟩, hp⟩
      have hany : (laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome) = false := by simpa using hA
      have h2 := List.any_eq_false.1 hany e' he'
      cases hg : HoonMap.get s.sofp e'.o with
      | none => rfl
      | some _ => simp [hg] at h2
    · refine ⟨⟨laz.sure, es'⟩, s', ?_, rfl, fr, hr, hd⟩
      simp only [hE, hA]
      show ((softFromEnts ax laz.ents s).bind fun p => some ((⟨laz.sure, p.1⟩ : Lazy LS), p.2)) = _
      rw [e]; rfl

/-! ## The two steps keep the bundle -/

/-- **`+soft-from` and then `+from` keep the clauses**: at an axis above 1, from a state with `Fresh` and a need
with `GoalOK`, both return, the state has `Fresh`, and the need of `+from` has `GoalOK`.  Of the labels below
the old `bo-gen` only those of the entries of the need stop naming a part. -/
theorem softFrom_fromL_keeps {ax : Nat} (hax : 2 ≤ ax) {laz : Lazy LS} {s : GenSf TM} (hf : Fresh s)
    (hg : GoalOK s laz) :
    Ret (softFrom ax laz : CMS TM (Lazy LS)) s (fun laz' s' => ∃ laz'', fromL ax laz' = some laz'' ∧
      KeepsF s s' ∧ Fresh s' ∧ GoalOK s' laz'' ∧
      (∀ l, l < s.g.bo → HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨ ∃ e ∈ laz.ents, e.o = l) ∧
      (∀ e'' ∈ laz''.ents, (∃ p, HoonMap.get s'.sofp e''.o = some p) → s.g.bo ≤ e''.o) ∧
      OriginW s.g.bo laz.ents laz''.ents ∧ lazRegs laz'' = lazRegs laz) := by
  refine (softFrom_sharp (ax := ax) hg.sane hg.ents.2).eqn.mono fun laz' s' ⟨⟨es, fr, hr, hd⟩, eqn⟩ => ?_
  have hl' : Look0L laz' := ⟨by rw [es]; exact hg.look, fun e' he' => by
    obtain ⟨e, he, ee, _⟩ := hr e' he'
    rw [ee]; exact (hg.ents.1 e he).look⟩
  obtain ⟨laz'', efr, hl'', hmap⟩ := fromL_ret hax hl'
  obtain ⟨hsure, hents⟩ := fromL_rel efr
  have hT := from_tidy hax eqn efr hg.tidy hg.old
  have blkT : ∀ o, Blk s.g o → Blk s'.g o := fun o hb => by
    unfold Blk at hb ⊢; rw [fr.drop, fr.blocks]; exact hb
  have tagT : ∀ o, Tag s.g o → Tag s'.g o := fun o hb => by
    unfold Tag at hb ⊢; rw [fr.drop, fr.tags]; exact hb
  have kR : KeepsR s.g s'.g :=
    ⟨Keeps.same fr.drop fr.blocks fr.tags fr.bo, Nat.le_of_eq fr.re.symm⟩
  have plainN : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none → HoonMap.get s'.sofp e.o = none :=
    fun e he hn => by
      rcases fr.low e.o (hg.old e he) with h' | ⟨h', _⟩
      · rw [h']; exact hn
      · exact h'
  have key : ∀ e'' ∈ laz''.ents, ∃ e ∈ laz.ents, fromSure ax e.sure = some e''.sure ∧
      ((HoonMap.get s.sofp e.o = none ∧ e''.o = e.o) ∨
        ∃ p, HoonMap.get s.sofp e.o = some p ∧ (s.g.bo ≤ e''.o ∧ e''.o < s'.g.bo) ∧
          HoonMap.get s'.sofp e''.o = some ⟨p.o, p.node, if p.node = 0 then 1 else Hoon.pegF ax p.pre⟩) := by
    intro e'' he''
    obtain ⟨e', he', eo, hfs⟩ := hents e'' he''
    obtain ⟨e, he, ee, hrel⟩ := hr e' he'
    refine ⟨e, he, by rw [← ee]; exact hfs, ?_⟩
    rw [eo]
    rcases hrel with ⟨a, b⟩ | ⟨p, a, b, c, d⟩
    · exact Or.inl ⟨a, b⟩
    · exact Or.inr ⟨p, a, ⟨b, c⟩, d⟩
  refine ⟨laz'', efr, ⟨kR, fun l hl p hp => ?_, SoftHeads.of_eq (by rw [fr.soft])⟩,
    fun l hl => ⟨by rw [fr.high l hl]; exact (hf l (Nat.le_trans fr.bo hl)).1,
      by rw [fr.soft]; exact (hf l (Nat.le_trans fr.bo hl)).2.1,
      kR.keep.untag l (Or.inr hl) (hf l (Nat.le_trans fr.bo hl)).2.2.1, kR.keep.term hf.term⟩, ?_,
    fun l hl => (fr.low l hl).imp id (fun h => h.2), fun e'' he'' ⟨q, hq⟩ => ?_, hT.2.1, hT.2.2⟩
  · rcases fr.low l hl with h' | ⟨h', _⟩
    · rw [h'] at hp; exact hp
    · rw [h'] at hp; cases hp
  rotate_left
  · obtain ⟨e, he, _, ⟨hn, eo⟩ | ⟨p, _, c, _⟩⟩ := key e'' he''
    · rw [eo, plainN e he hn] at hq; cases hq
    · exact c.1
  · refine ⟨hl''.1, by rw [fr.re]; exact needOK_fromSure hax hsure (by rw [es]; exact hg.regs),
      ⟨fun e'' he'' => ?_, ?_⟩, fun e'' he'' => ?_, fun e'' he'' => ?_, hT.1⟩
    · -- the gate of `+mede` at the entry
      obtain ⟨e, he, hfs, hcase⟩ := key e'' he''
      have G := hg.ents.1 e he
      refine ⟨hl''.2 e'' he'', by rw [fr.re]; exact needOK_fromSure hax hfs G.regs, ?_, ?_⟩
      · rcases hcase with ⟨hn, eo⟩ | ⟨p, hp, _, hgp⟩
        · rw [eo]
          have hn' := plainN e he hn
          exact ⟨fun _ => blkT _ (G.loop.plain hn), fun sp hsp => by rw [hn'] at hsp; cases hsp⟩
        · obtain ⟨cc, hcc, hbc, hpp⟩ := G.loop.soft p hp
          refine ⟨fun hx => (by rw [hgp] at hx; cases hx), fun sp hsp => ?_⟩
          rw [hgp] at hsp
          cases hsp
          refine ⟨cc, by rw [fr.soft]; exact hcc, blkT _ hbc, ?_⟩
          by_cases hn0 : p.node = 0
          · exact Or.inl hn0
          · right
            show (if p.node = 0 then 1 else Hoon.pegF ax p.pre) ≠ 0
            rw [if_neg hn0]
            have := mpeg_pos (a := ax) (by omega) (Nat.pos_of_ne_zero (hpp.resolve_left hn0))
            omega
      · rcases hcase with ⟨hn, eo⟩ | ⟨p, hp, _, hgp⟩
        · rw [eo]
          have hn' := plainN e he hn
          exact fun sp hsp => by rw [hn'] at hsp; cases hsp
        · obtain ⟨cc, hcc, hbc, hpp⟩ := G.loop.soft p hp
          obtain ⟨hsl, hnl, hbp⟩ := G.soft p hp
          intro sp hsp
          rw [hgp] at hsp
          cases hsp
          exact ⟨softLook_from hax hpp hfs hsl, by rw [noLax_fromSure hax hfs]; exact hnl, blkT _ hbp⟩
    · -- no two entries at one soft label
      have hm : (laz'.ents.map fun e => e.o).Pairwise fun a b => a = b → HoonMap.get s'.sofp a = none :=
        List.pairwise_map.2 hd
      rw [← hmap] at hm
      exact List.pairwise_map.1 hm
    · obtain ⟨e, he, _, ⟨_, eo⟩ | ⟨p, _, c, _⟩⟩ := key e'' he''
      · rw [eo]; exact Nat.lt_of_lt_of_le (hg.old e he) fr.bo
      · exact c.2
    · obtain ⟨e, he, _, ⟨hn, eo⟩ | ⟨p, hp, _, hgp⟩⟩ := key e'' he''
      · have hn' := plainN e he hn
        unfold EntTag
        rw [eo]
        exact ⟨fun _ => ((hg.tag e he).1 hn).keep kR.keep, fun p' hp' => by rw [hn'] at hp'; cases hp'⟩
      · refine ⟨fun hx => (by rw [hgp] at hx; cases hx), fun p' hp' => ?_⟩
        rw [hgp] at hp'
        cases hp'
        exact tagT _ ((hg.tag e he).2 p hp)

/-- **`[%0 ax]` keeps the clauses**, at every axis: from a state with `Fresh`, toward every goal whose need has
`GoalOK`, it returns, the state has `Fresh`, and the need handed back has `GoalOK`. -/
theorem runLCS2_n0_keeps (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (ax : Nat)
    (goal : CGoalL LS) (region : List Nat) (s : GenSf TM) (hf : Fresh s)
    (h0 : ∀ laz th, goal = CGoalL.next laz th → GoalOK s laz) (hgb : GoalB s.g goal) :
    Ret (runLCS2 env snd sup (Nomm.n0 ax) goal region) s
      (fun r s' => KeepsF s s' ∧ Fresh s' ∧ GoalOK s' r.laz) := by
  by_cases hax : ax ≤ 1
  · exact (runLCS2_n0_keeps_low env snd sup ax goal region s hax hf h0 hgb).mono fun r s' h => ⟨h.1.keepsF, h.2⟩
  · simp only [runLCS2]
    split
    · exfalso; omega
    · refine Ret.bind (Ret.liftS (simpleNextL_retG goal s.g hgb)) fun nex s1 h => ?_
      obtain ⟨⟨k1, hc⟩, hsoft, hsofp⟩ := h
      have kl : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
      have hf1 : Fresh s1 := hf.keepM kl.keepsM
      have hg1 : GoalOK s1 nex.laz := by
        rcases hc with ⟨laz, th, rfl, el, eg⟩ | ⟨r, el, hr, _⟩
        · have es : s1 = s := by
            cases s1; cases s; simp only [GenSf.mk.injEq]; exact ⟨eg, hsoft, hsofp⟩
          rw [el, es]; exact h0 laz th rfl
        · rw [el]; exact GoalOK.reg hr
      split
      · exfalso; omega
      · refine Ret.bind (softFrom_fromL_keeps (ax := ax) (by omega) hf1 hg1)
          fun laz' s2 ⟨laz'', efr, kf, hf2, hg2, _, _⟩ => ?_
        rw [efr]
        exact Ret.pure ⟨kl.keepsM.keepsF.trans kf, hf2, hg2⟩

end Formalization.SkaModel.Total
