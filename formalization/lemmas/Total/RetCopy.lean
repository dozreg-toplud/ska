import lemmas.Total.RetPast

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+copy` keeps the clauses (track TOT, run four, 2026-12-17)

`+copy-lazy` unites two needs of one noun.  Its crash sites and what excludes each (report, section 6.5):

* `?>  =(~(wyt by index) (lent ents.second))`: (TAG) of the second need (`tagsOnce_of_nodup`);
* `?<  (~(has by sofp.gen) o.e)`: `SoftApart` of the two needs;
* `%flat-tag-way`: (WAY), the first clause of `ApartT`;
* `+ent-ne` of the united entry: (NE) of the first need and (NORM) of both (`mergeEnt_keeps`);
* `+add-ops`: the block of the entry (`LoopOK.plain`), the new block of `+copy`.

`+copy-need-make-ops` itself always returns (`copyNeed_keeps`), and the need it makes names each register at most
as often as the two needs together, plus new ones (`RegsLe`).  With (REGS) of each need and no register in
common (the second clause of `ApartT`) the need made has (REGS) again: `goalOK_copy`.

The result: `copyLS_keeps`.  From a state where both needs have `GoalOK` and are apart, `+copy` returns, leaves
`sofp.gen` as it is, and the need made has `GoalOK`; each of its entries has the label and the way of an entry
of one of the two needs, each of its registers is new or a register of one of the two.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## `+copy-need-make-ops` -/

theorem flatten_consNeed (a b : Need) : flattenNeed (consNeed a b) = flattenNeed a ++ flattenNeed b := by
  unfold consNeed
  split
  · rename_i h
    rw [h.1, h.2]; rfl
  · rfl

/-- The count of registers, after the needs are opened. -/
macro "cnt" : tactic =>
  `(tactic| (simp only [flattenNeed, flatten_consNeed, List.count_append, List.count_nil, count_cons_c1] at *; omega))

/-- **`+copy-need-make-ops` returns**, moves only `re-gen`, and the need it makes names each register at most as
often as the two needs together, plus new registers once. -/
theorem copyNeed_keeps : ∀ (l r : Need) (ops : List Pole) (g : Gen TM),
    Ret (copyNeed l r ops) g (fun x g' => OnlyRe g g' ∧
      RegsLe g.re g'.re (flattenNeed l ++ flattenNeed r) (flattenNeed x.1))
  | Need.none, r, ops, g => by
    have e : copyNeed (Map := TM) Need.none r ops g = some ((r, ops), g) := by
      cases r <;> simp [copyNeed, pure, StateT.pure]
    exact ⟨_, _, e, OnlyRe.refl g, fun x => by cnt⟩
  | Need.this rl, Need.none, ops, g => ⟨_, _, copyNeed_none _ ops g, OnlyRe.refl g, fun x => by cnt⟩
  | Need.pair p q, Need.none, ops, g => ⟨_, _, copyNeed_none _ ops g, OnlyRe.refl g, fun x => by cnt⟩
  | Need.both x hd tl, Need.none, ops, g => ⟨_, _, copyNeed_none _ ops g, OnlyRe.refl g, fun x => by cnt⟩
  | Need.lax gl rl hl tl, Need.none, ops, g => ⟨_, _, copyNeed_none _ ops g, OnlyRe.refl g, fun x => by cnt⟩
  | Need.lax gl rl hl tl, Need.lax gr rr hr tr, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (copyNeed_keeps hl hr _ g) fun x1 g1 h1 => ?_
    obtain ⟨a, ops1⟩ := x1
    dsimp only
    refine Ret.bind (copyNeed_keeps tl tr _ g1) fun x2 g2 h2 => ?_
    obtain ⟨b, ops2⟩ := x2
    refine Ret.pure ⟨h1.1.trans h2.1, fun x => ?_⟩
    have := h1.2 x
    have := h2.2 x
    have := h1.1.le
    have := h2.1.le
    cnt
  | Need.this x, Need.lax gr rr hr tr, ops, g => by
    have e : copyNeed (Map := TM) (Need.this x) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.this x) ops := by simp only [copyNeed]
    rw [e]
    refine (copyNeed_keeps (Need.lax gr rr hr tr) (Need.this x) ops g).mono fun y g' h => ⟨h.1, fun z => ?_⟩
    have := h.2 z
    cnt
  | Need.both x hd tl, Need.lax gr rr hr tr, ops, g => by
    have e : copyNeed (Map := TM) (Need.both x hd tl) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.both x hd tl) ops := by simp only [copyNeed]
    rw [e]
    refine (copyNeed_keeps (Need.lax gr rr hr tr) (Need.both x hd tl) ops g).mono fun y g' h => ⟨h.1, fun z => ?_⟩
    have := h.2 z
    cnt
  | Need.pair p q, Need.lax gr rr hr tr, ops, g => by
    have e : copyNeed (Map := TM) (Need.pair p q) (Need.lax gr rr hr tr) ops =
        copyNeed (Need.lax gr rr hr tr) (Need.pair p q) ops := by simp only [copyNeed]
    rw [e]
    refine (copyNeed_keeps (Need.lax gr rr hr tr) (Need.pair p q) ops g).mono fun y g' h => ⟨h.1, fun z => ?_⟩
    have := h.2 z
    cnt
  | Need.lax gl rl hl tl, Need.this x, ops, g => by
    simp only [copyNeed]
    exact Ret.pure ⟨OnlyRe.refl g, fun z => by cnt⟩
  | Need.lax gl rl hl tl, Need.both x hd td, ops, g => by
    simp only [copyNeed]
    exact Ret.pure ⟨OnlyRe.refl g, fun z => by cnt⟩
  | Need.lax gl rl hl tl, Need.pair p q, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (copyNeed_keeps hl p _ g) fun x1 g1 h1 => ?_
    obtain ⟨a, ops1⟩ := x1
    dsimp only
    refine Ret.bind (copyNeed_keeps tl q _ g1) fun x2 g2 h2 => ?_
    obtain ⟨b, ops2⟩ := x2
    refine Ret.pure ⟨h1.1.trans h2.1, fun x => ?_⟩
    have := h1.2 x
    have := h2.2 x
    have := h1.1.le
    have := h2.1.le
    cnt
  | Need.this rl, Need.this rr, ops, g => by
    simp only [copyNeed]
    exact Ret.pure ⟨OnlyRe.refl g, fun z => by cnt⟩
  | Need.this rl, Need.both x hd tl, ops, g => by
    simp only [copyNeed]
    exact Ret.pure ⟨OnlyRe.refl g, fun z => by cnt⟩
  | Need.this rl, Need.pair p q, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (re_retR g) fun x g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.pure ⟨OnlyRe.step g, fun z => ?_⟩
    have := c1_spec g.re z
    cnt
  | Need.both x hd tl, Need.this rr, ops, g => by
    simp only [copyNeed]
    exact Ret.pure ⟨OnlyRe.refl g, fun z => by cnt⟩
  | Need.pair p q, Need.this rr, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (re_retR g) fun x g1 h1 => ?_
    obtain ⟨rfl, rfl⟩ := h1
    refine Ret.pure ⟨OnlyRe.step g, fun z => ?_⟩
    have := c1_spec g.re z
    cnt
  | Need.both rl hl tl, Need.both x hr tr, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (copyNeed_keeps hl hr _ g) fun x1 g1 h1 => ?_
    obtain ⟨a, ops1⟩ := x1
    dsimp only
    refine Ret.bind (copyNeed_keeps tl tr _ g1) fun x2 g2 h2 => ?_
    obtain ⟨b, ops2⟩ := x2
    refine Ret.pure ⟨h1.1.trans h2.1, fun z => ?_⟩
    have := h1.2 z
    have := h2.2 z
    have := h1.1.le
    have := h2.1.le
    cnt
  | Need.both rl hl tl, Need.pair p q, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (re_retR g) fun x g0 h0 => ?_
    obtain ⟨rfl, rfl⟩ := h0
    refine Ret.bind (copyNeed_keeps hl p _ _) fun x1 g1 h1 => ?_
    obtain ⟨a, ops1⟩ := x1
    dsimp only
    refine Ret.bind (copyNeed_keeps tl q _ g1) fun x2 g2 h2 => ?_
    obtain ⟨b, ops2⟩ := x2
    refine Ret.pure ⟨(OnlyRe.step g).trans (h1.1.trans h2.1), fun z => ?_⟩
    have := h1.2 z
    have := h2.2 z
    have := h1.1.le
    have := h2.1.le
    have := c1_spec g.re z
    cnt
  | Need.pair pl ql, Need.pair pr qr, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (copyNeed_keeps pl pr _ g) fun x1 g1 h1 => ?_
    obtain ⟨a, ops1⟩ := x1
    dsimp only
    refine Ret.bind (copyNeed_keeps ql qr _ g1) fun x2 g2 h2 => ?_
    obtain ⟨b, ops2⟩ := x2
    refine Ret.pure ⟨h1.1.trans h2.1, fun z => ?_⟩
    have := h1.2 z
    have := h2.2 z
    have := h1.1.le
    have := h2.1.le
    cnt
  | Need.pair pl ql, Need.both x hr tr, ops, g => by
    simp only [copyNeed]
    refine Ret.bind (copyNeed_keeps pl hr _ g) fun x1 g1 h1 => ?_
    obtain ⟨a, ops1⟩ := x1
    dsimp only
    refine Ret.bind (copyNeed_keeps ql tr _ g1) fun x2 g2 h2 => ?_
    obtain ⟨b, ops2⟩ := x2
    refine Ret.pure ⟨h1.1.trans h2.1, fun z => ?_⟩
    have := h1.2 z
    have := h2.2 z
    have := h1.1.le
    have := h2.1.le
    cnt
termination_by l r => (l.size + r.size, if r.isLax then 1 else 0)
decreasing_by
  all_goals simp_wf
  all_goals simp [Need.size, Need.isLax]
  all_goals omega

/-! ## Counting the registers of entries -/

theorem count_regsE_mem {m : LazyEnt LS} {l : List (LazyEnt LS)} (h : m ∈ l) (x : Nat) :
    (flattenNeed m.sure.ned).count x ≤ (regsE l).count x := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    simp only [regsE, List.flatMap_cons, List.count_append]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h
      simp only [regsE] at this
      omega

/-- Two filters that exclude each other, inside a third. -/
theorem count_filter_two (x : Nat) (P Q R : LazyEnt LS → Bool) (hx : ∀ m, P m = true → Q m = true → False)
    (hr : ∀ m, P m = true ∨ Q m = true → R m = true) : ∀ (l : List (LazyEnt LS)),
    (regsE (l.filter P)).count x + (regsE (l.filter Q)).count x ≤ (regsE (l.filter R)).count x := by
  intro l
  induction l with
  | nil => simp [regsE]
  | cons a l ih =>
    by_cases hP : P a = true <;> by_cases hQ : Q a = true
    · exact (hx a hP hQ).elim
    · have hR := hr a (Or.inl hP)
      rw [List.filter_cons_of_pos hP, List.filter_cons_of_neg hQ, List.filter_cons_of_pos hR]
      simp only [regsE, List.flatMap_cons, List.count_append] at ih ⊢
      omega
    · have hR := hr a (Or.inr hQ)
      rw [List.filter_cons_of_neg hP, List.filter_cons_of_pos hQ, List.filter_cons_of_pos hR]
      simp only [regsE, List.flatMap_cons, List.count_append] at ih ⊢
      omega
    · rw [List.filter_cons_of_neg hP, List.filter_cons_of_neg hQ]
      by_cases hR : R a = true
      · rw [List.filter_cons_of_pos hR]
        simp only [regsE, List.flatMap_cons, List.count_append] at ih ⊢
        omega
      · rw [List.filter_cons_of_neg hR]; exact ih

/-- The entries of the second need that the entries `F` of the first are united with are among those whose label
is a label of `F`, each once (the labels of `F` are different). -/
theorem count_matched {second : List (LazyEnt LS)} {g : LazyEnt LS → Option (LazyEnt LS)}
    (hg : ∀ e m, g e = some m → m ∈ second ∧ m.o = e.o) (x : Nat) : ∀ (F : List (LazyEnt LS)),
    (F.map fun e => e.o).Nodup →
    (regsE (F.filterMap g)).count x ≤
      (regsE (second.filter fun m => decide (m.o ∈ F.map fun e => e.o))).count x
  | [], _ => by simp [regsE]
  | e :: rest, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have ih := count_matched hg x rest hnd.2
    have two := count_filter_two x (fun m => decide (m.o = e.o))
      (fun m => decide (m.o ∈ rest.map fun e => e.o))
      (fun m => decide (m.o ∈ (e :: rest).map fun e => e.o))
      (fun m hp hq => by
        simp only [decide_eq_true_eq] at hp hq
        exact hnd.1 (hp ▸ hq))
      (fun m h => by
        simp only [decide_eq_true_eq, List.map_cons, List.mem_cons] at h ⊢
        exact h) second
    rw [List.filterMap_cons]
    cases hge : g e with
    | none =>
      show (regsE (rest.filterMap g)).count x ≤ _
      omega
    | some m =>
      obtain ⟨hm, hmo⟩ := hg e m hge
      have h1 := count_regsE_mem (l := second.filter fun m => decide (m.o = e.o))
        (List.mem_filter.2 ⟨hm, decide_eq_true hmo⟩) x
      show (regsE (m :: rest.filterMap g)).count x ≤ _
      simp only [regsE, List.flatMap_cons, List.count_append] at ih two h1 ⊢
      omega

theorem needOK_of_lazRegs {laz : Lazy LS} {n : Nat} (nd : (lazRegs laz).Nodup) (lt : ∀ x ∈ lazRegs laz, x < n) :
    NeedOK n laz.sure.ned ∧ ∀ e ∈ laz.ents, NeedOK n e.sure.ned := by
  unfold lazRegs at nd lt
  refine ⟨⟨(List.nodup_append.1 nd).1, fun x hx => lt x (List.mem_append_left _ hx)⟩,
    fun e he => ⟨?_, fun x hx => ?_⟩⟩
  · refine List.nodup_iff_count.2 fun x => ?_
    have h1 := count_regsE_mem he x
    have h2 := List.nodup_iff_count.1 nd x
    simp only [List.count_append] at h2
    omega
  · exact lt x (List.mem_append_right _ (List.mem_flatMap.2 ⟨e, he, hx⟩))

theorem tagsOnce_of_nodup : ∀ (l : List Nat), l.Nodup → tagsOnce l = true
  | [], _ => rfl
  | x :: rest, h => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    simp [tagsOnce, h1, tagsOnce_of_nodup rest h2]

/-! ## The gate of `+copy-lazy` at one entry -/

/-- The gate of the `spin` of `+copy-lazy` for an entry `e` that the second need has too (`m`): it returns at a
block, when the ways agree, both needs are normal, and `e` asks something. -/
theorem mergeEnt_keeps {idx : TM (LazyEnt LS)} {e m : LazyEnt LS} {g : Gen TM}
    (hm : HoonMap.get idx e.o = some m) (hb : Blk g e.o) (hw : e.way = m.way) (hne : NoPNN e.sure.ned)
    (hnm : NoPNN m.sure.ned) (hemp : sureEmpty e.sure = false) :
    Ret (mergeEnt idx e : CM TM (LazyEnt LS)) g (fun e' g' => KeepsR g g' ∧ e'.o = e.o ∧ e'.way = e.way ∧
      e'.sure.lok = HoonSet.uni e.sure.lok m.sure.lok ∧ sureEmpty e'.sure = false ∧ NoPNN e'.sure.ned ∧
      RegsLe g.re g'.re (flattenNeed e.sure.ned ++ flattenNeed m.sure.ned) (flattenNeed e'.sure.ned)) := by
  unfold mergeEnt
  rw [hm]
  show Ret (if e.way ≠ m.way then _ else _) g _
  rw [if_neg (fun h => h hw)]
  refine Ret.bind (copyNeed_keeps e.sure.ned m.sure.ned [] g).eqn fun x g1 h1 => ?_
  obtain ⟨n, ops⟩ := x
  obtain ⟨⟨k1, r1⟩, eq1⟩ := h1
  dsimp only
  have hb1 : Blk g1 e.o := hb.keep k1.keepsR.keep
  refine Ret.bind (addOps_retR hb1 ops) fun _ g2 h2 => ?_
  obtain ⟨k2, hre2⟩ := h2
  have hnorm := (copyNeed_rel _ _ _ _ _ _ _ eq1).norm hne hnm
  have hemp' : sureEmpty (⟨n, HoonSet.uni e.sure.lok m.sure.lok⟩ : Sure LS) = false := by
    cases hc : sureEmpty (⟨n, HoonSet.uni e.sure.lok m.sure.lok⟩ : Sure LS) with
    | false => rfl
    | true =>
      exfalso
      simp only [sureEmpty, Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨hn0, hsm⟩ := hc
      have he0 := (hnorm.2 hn0).1
      have hsm' : HoonSet.small e.sure.lok = true := (HoonSet.small_iff _).2 fun x hx =>
        (HoonSet.small_iff _).1 hsm x ((HoonSet.mem_uni _ _ _).2 (Or.inl hx))
      have hh : sureEmpty e.sure = true := by simp [sureEmpty, he0, hsm']
      rw [hemp] at hh; cases hh
  refine ⟨⟨e.o, e.way, ⟨n, HoonSet.uni e.sure.lok m.sure.lok⟩⟩, g2, ?_, k1.keepsR.trans k2, rfl, rfl, rfl,
    hemp', hnorm.1, ?_⟩
  · show (entNe (⟨e.o, e.way, ⟨n, HoonSet.uni e.sure.lok m.sure.lok⟩⟩ : LazyEnt LS)).map (fun e' => (e', g2)) =
      some _
    unfold entNe
    rw [if_neg (by rw [hemp']; exact Bool.false_ne_true)]
    rfl
  · have r1' : RegsLe g.re g1.re (flattenNeed e.sure.ned ++ flattenNeed m.sure.ned) (flattenNeed n) := r1
    rw [hre2]; exact r1'

/-- What the gate needs at the entry `e` of the first need, when the second need has an entry `m` at its label:
the label is no soft label and is a block, the ways agree, both needs are normal, `e` asks something. -/
def MergeOK1 (s : GenSf TM) (idx : TM (LazyEnt LS)) (e : LazyEnt LS) : Prop :=
  ∀ m, HoonMap.get idx e.o = some m → HoonMap.get s.sofp e.o = none ∧ Blk s.g e.o ∧ e.way = m.way ∧
    NoPNN e.sure.ned ∧ NoPNN m.sure.ned ∧ sureEmpty e.sure = false

theorem MergeOK1.keep {s s' : GenSf TM} {idx : TM (LazyEnt LS)} {e : LazyEnt LS} (h : MergeOK1 s idx e)
    (k : KeepsL s s') : MergeOK1 s' idx e := fun m hm => by
  obtain ⟨a, b, c⟩ := h m hm
  exact ⟨by rw [k.sofp]; exact a, b.keep k.g.keep, c⟩

/-- The entry `e'` that the gate makes of `e`: `e` itself where the second need has no entry at its label, else
at the label and with the way of `e`, the looks united, asking something, normal. -/
def Merged (idx : TM (LazyEnt LS)) (e e' : LazyEnt LS) : Prop :=
  e'.o = e.o ∧ e'.way = e.way ∧
  ((e' = e ∧ HoonMap.get idx e.o = none) ∨
    ∃ m, HoonMap.get idx e.o = some m ∧ e'.sure.lok = HoonSet.uni e.sure.lok m.sure.lok ∧
      sureEmpty e'.sure = false ∧ NoPNN e'.sure.ned)

theorem mergeEntS_keeps {idx : TM (LazyEnt LS)} {e : LazyEnt LS} {s : GenSf TM} (h : MergeOK1 s idx e) :
    Ret (mergeEntS idx e : CMS TM (LazyEnt LS)) s (fun e' s' => KeepsL s s' ∧ Merged idx e e' ∧
      RegsLe s.g.re s'.g.re (regsE [e] ++ regsE ([e].filterMap fun e => HoonMap.get idx e.o)) (regsE [e'])) := by
  unfold mergeEntS
  cases hm : HoonMap.get idx e.o with
  | none =>
    refine Ret.pure ⟨KeepsL.refl s, ⟨rfl, rfl, Or.inl ⟨rfl, hm⟩⟩, fun x => ?_⟩
    simp only [List.count_append]
    omega
  | some m =>
    obtain ⟨hsof, hb, hw, hne, hnm, hemp⟩ := h m hm
    refine Ret.bind (P := fun p s' => HoonMap.get s.sofp e.o = p ∧ s = s') ⟨_, s, rfl, rfl, rfl⟩ fun q s1 hq => ?_
    obtain ⟨rfl, rfl⟩ := hq
    rw [hsof]
    show Ret (Comp.liftS (mergeEnt idx e)) s _
    refine (Ret.liftS (mergeEnt_keeps hm hb hw hne hnm hemp)).mono fun e' s' hh => ?_
    obtain ⟨⟨kR, eo, ew, lk, ne, np, rg⟩, hsoft, hsofp⟩ := hh
    refine ⟨⟨kR, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩, ⟨eo, ew, Or.inr ⟨m, hm, lk, ne, np⟩⟩,
      fun x => ?_⟩
    have := rg x
    simp only [regsE, List.flatMap_cons, List.flatMap_nil, List.filterMap_cons, hm, List.filterMap_nil,
      List.count_append, List.append_nil] at this ⊢
    omega

/-- **The `spin` of `+copy-lazy` over the entries of the first need.** -/
theorem mergeEntsS_keeps (idx : TM (LazyEnt LS)) : ∀ (F : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ F, MergeOK1 s idx e) →
    Ret (mergeEntsS idx F : CMS TM (List (LazyEnt LS))) s (fun out s' => KeepsL s s' ∧
      out.map (fun e => e.o) = F.map (fun e => e.o) ∧ (∀ e' ∈ out, ∃ e ∈ F, Merged idx e e') ∧
      RegsLe s.g.re s'.g.re (regsE F ++ regsE (F.filterMap fun e => HoonMap.get idx e.o)) (regsE out)) := by
  intro F
  induction F with
  | nil =>
    intro s _
    simp only [mergeEntsS]
    exact Ret.pure ⟨KeepsL.refl s, rfl, fun _ h => (by cases h), fun x => (by simp [regsE])⟩
  | cons e rest ih =>
    intro s h
    simp only [mergeEntsS]
    refine Ret.bind (mergeEntS_keeps (h e List.mem_cons_self)) fun e1 s1 h1 => ?_
    obtain ⟨k1, hmg, hr1⟩ := h1
    refine Ret.bind (ih s1 fun e2 he2 => (h e2 (List.mem_cons_of_mem _ he2)).keep k1) fun r s2 h2 => ?_
    obtain ⟨k2, hmap, hrel, hreg⟩ := h2
    refine Ret.pure ⟨k1.trans k2, by simp only [List.map_cons, hmg.1, hmap], fun e' he' => ?_, fun x => ?_⟩
    · rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨e, List.mem_cons_self, hmg⟩
      · obtain ⟨e2, he2, hm⟩ := hrel e' he'
        exact ⟨e2, List.mem_cons_of_mem _ he2, hm⟩
    · have a1 := hr1 x
      have a2 := hreg x
      have := k1.g.re
      have := k2.g.re
      cases hg : HoonMap.get idx e.o with
      | none =>
        simp only [regsE, List.flatMap_cons, List.flatMap_nil, List.filterMap_cons, hg, List.filterMap_nil,
          List.count_append, List.append_nil] at a1 a2 ⊢
        omega
      | some m =>
        simp only [regsE, List.flatMap_cons, List.flatMap_nil, List.filterMap_cons, hg, List.filterMap_nil,
          List.count_append, List.append_nil] at a1 a2 ⊢
        omega

/-! ## The need that `+copy-lazy` makes -/

/-- An entry of the need made: an entry of the first need, an entry of the second, or the union of an entry `e`
of the first and an entry `m` of the second at one label, which is no soft label. -/
def CopyEnt (s : GenSf TM) (first second : Lazy LS) (e' : LazyEnt LS) : Prop :=
  e' ∈ first.ents ∨ e' ∈ second.ents ∨
    ∃ e ∈ first.ents, ∃ m ∈ second.ents, m.o = e.o ∧ e'.o = e.o ∧ e'.way = e.way ∧
      HoonMap.get s.sofp e.o = none ∧ e'.sure.lok = HoonSet.uni e.sure.lok m.sure.lok ∧
      sureEmpty e'.sure = false ∧ NoPNN e'.sure.ned

theorem GoalOK.keepL {s s' : GenSf TM} {laz : Lazy LS} (h : GoalOK s laz) (k : KeepsL s s') : GoalOK s' laz :=
  h.keepF k.keepsM.keepsF fun e he p hp => by rw [k.sofp]; exact hp

/-- **The need made has the clauses**, from the facts about its parts. -/
theorem goalOK_copy {s s' : GenSf TM} {first second out : Lazy LS} (k : KeepsL s s')
    (h1 : GoalOK s first) (h2 : GoalOK s second) (ha : ApartT first second)
    (hlok : out.sure.lok = HoonSet.uni first.sure.lok second.sure.lok) (hnp : NoPNN out.sure.ned)
    (hreg : RegsLe s.g.re s'.g.re (lazRegs first ++ lazRegs second) (lazRegs out))
    (hents : ∀ e' ∈ out.ents, CopyEnt s first second e') (hkeys : (out.ents.map fun e => e.o).Nodup) :
    GoalOK s' out ∧
      (∀ e' ∈ out.ents, ∃ e, (e ∈ first.ents ∨ e ∈ second.ents) ∧ e.o = e'.o ∧ e.way = e'.way) ∧
      ∀ x ∈ lazRegs out, s.g.re ≤ x ∨ x ∈ lazRegs first ∨ x ∈ lazRegs second := by
  have hre := k.g.re
  have hbo := k.g.keep.bo
  have ndin : (lazRegs first ++ lazRegs second).Nodup :=
    List.nodup_append.2 ⟨h1.tidy.regs, h2.tidy.regs, fun a ha' b hb eq => ha.regs a ha' (eq ▸ hb)⟩
  have ltin : ∀ x ∈ lazRegs first ++ lazRegs second, x < s.g.re := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact h1.regsLt x hx
    · exact h2.regsLt x hx
  obtain ⟨nd, mem⟩ := hreg.nodup ndin ltin
  have lt' : ∀ x ∈ lazRegs out, x < s'.g.re := fun x hx => by
    rcases mem x hx with ⟨_, hi⟩ | hin
    · exact hi
    · have := ltin x hin; omega
  have nok := needOK_of_lazRegs nd lt'
  have org : ∀ e' ∈ out.ents, ∃ e, (e ∈ first.ents ∨ e ∈ second.ents) ∧ e.o = e'.o ∧ e.way = e'.way := by
    intro e' he'
    rcases hents e' he' with h | h | ⟨e, he, m, hm, _, eo, ew, _⟩
    · exact ⟨e', Or.inl h, rfl, rfl⟩
    · exact ⟨e', Or.inr h, rfl, rfl⟩
    · exact ⟨e, Or.inl he, eo.symm, ew.symm⟩
  have sofpE : s'.sofp = s.sofp := k.sofp
  refine ⟨⟨?look, nok.1, ⟨fun e' he' => ?gate, ?pair⟩, fun e' he' => ?old, fun e' he' => ?tag,
    ⟨hkeys, nd, fun e' he' => ?ne, hnp, fun e' he' => ?norm⟩⟩, org, fun x hx => ?regs⟩
  case look =>
    unfold Look0
    rw [hlok]
    intro h
    rcases (HoonSet.mem_uni _ _ _).1 h with h | h
    · exact h1.look h
    · exact h2.look h
  case gate =>
    rcases hents e' he' with h | h | ⟨e, he, m, hm, hmo, eo, ew, hsof, lk, _, _⟩
    · exact (h1.ents.1 e' h).keep k.keepsM (fun hn => by rw [← sofpE]; exact hn)
    · exact (h2.ents.1 e' h).keep k.keepsM (fun hn => by rw [← sofpE]; exact hn)
    · have G1 := h1.ents.1 e he
      have G2 := h2.ents.1 m hm
      refine ⟨?_, nok.2 e' he', ?_, fun sp hsp => ?_⟩
      · unfold Look0
        rw [lk]
        intro h
        rcases (HoonSet.mem_uni _ _ _).1 h with h | h
        · exact G1.look h
        · exact G2.look h
      · rw [eo]; exact G1.loop.keep k
      · rw [eo, sofpE, hsof] at hsp; cases hsp
  case pair =>
    exact List.Pairwise.imp (fun hne eq => absurd eq hne) (List.pairwise_map.1 hkeys)
  case old =>
    obtain ⟨e, he, eo, _⟩ := org e' he'
    rw [← eo]
    rcases he with he | he
    · exact Nat.lt_of_lt_of_le (h1.old e he) hbo
    · exact Nat.lt_of_lt_of_le (h2.old e he) hbo
  case tag =>
    obtain ⟨e, he, eo, _⟩ := org e' he'
    have T : EntTag s e := he.elim (h1.tag e) (h2.tag e)
    unfold EntTag at T ⊢
    rw [← eo, sofpE]
    exact ⟨fun hn => (T.1 hn).keep k.g.keep, fun p hp => (T.2 p hp).keep k.g.keep⟩
  case ne =>
    rcases hents e' he' with h | h | ⟨e, he, m, hm, _, _, _, _, _, ne, _⟩
    · exact h1.tidy.ne e' h
    · exact h2.tidy.ne e' h
    · exact ne
  case norm =>
    rcases hents e' he' with h | h | ⟨e, he, m, hm, _, _, _, _, _, _, np⟩
    · exact h1.tidy.norm.2 e' h
    · exact h2.tidy.norm.2 e' h
    · exact np
  case regs =>
    rcases mem x hx with ⟨lo, _⟩ | hin
    · exact Or.inl lo
    · rcases List.mem_append.1 hin with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- **`+copy-lazy` keeps the clauses.** -/
theorem copyLazyLS_keeps {o : Nat} {first second : Lazy LS} {s : GenSf TM} (hb : Blk s.g o)
    (h1 : GoalOK s first) (h2 : GoalOK s second) (hs : SoftApart s first.ents second.ents)
    (ha : ApartT first second) :
    Ret (copyLazyLS o first second : CMS TM (Lazy LS)) s (fun out s' => KeepsL s s' ∧ GoalOK s' out ∧
      (∀ e' ∈ out.ents, ∃ e, (e ∈ first.ents ∨ e ∈ second.ents) ∧ e.o = e'.o ∧ e.way = e'.way) ∧
      ∀ x ∈ lazRegs out, s.g.re ≤ x ∨ x ∈ lazRegs first ∨ x ∈ lazRegs second) := by
  unfold copyLazyLS
  refine Ret.bind (Ret.liftS (copyNeed_keeps first.sure.ned second.sure.ned [] s.g).eqn) fun x s1 hh => ?_
  obtain ⟨n, ops⟩ := x
  obtain ⟨⟨⟨hor, hr0⟩, eq0⟩, hsoft1, hsofp1⟩ := hh
  have kl1 : KeepsL s s1 := ⟨hor.keepsR, hsofp1, SoftHeads.of_eq (by rw [hsoft1])⟩
  dsimp only
  refine Ret.bind (Ret.liftS (addOps_retR (hb.keep hor.keepsR.keep) ops)) fun _ s2 hh2 => ?_
  obtain ⟨⟨k2, hre2⟩, hsoft2, hsofp2⟩ := hh2
  have kl2 : KeepsL s1 s2 := ⟨k2, hsofp2, SoftHeads.of_eq (by rw [hsoft2])⟩
  have kl : KeepsL s s2 := kl1.trans kl2
  have hnp : NoPNN n := ((copyNeed_rel _ _ _ _ _ _ _ eq0).norm h1.tidy.norm.1 h2.tidy.norm.1).1
  have hr0' : RegsLe s.g.re s1.g.re (flattenNeed first.sure.ned ++ flattenNeed second.sure.ned)
      (flattenNeed n) := hr0
  have hre2' : s2.g.re = s1.g.re := hre2
  have hre1 : s.g.re ≤ s1.g.re := hor.le
  -- the common finish: from the entries `ents` made in a state `s3`
  have fin : ∀ (ents : List (LazyEnt LS)) (s3 : GenSf TM), KeepsL s2 s3 →
      (∀ e' ∈ ents, CopyEnt s first second e') → (ents.map fun e => e.o).Nodup →
      RegsLe s2.g.re s3.g.re (regsE first.ents ++ regsE second.ents) (regsE ents) →
      KeepsL s s3 ∧ GoalOK s3 ⟨⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩, ents⟩ ∧
      (∀ e' ∈ ents, ∃ e, (e ∈ first.ents ∨ e ∈ second.ents) ∧ e.o = e'.o ∧ e.way = e'.way) ∧
      ∀ x ∈ lazRegs (⟨⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩, ents⟩ : Lazy LS),
        s.g.re ≤ x ∨ x ∈ lazRegs first ∨ x ∈ lazRegs second := by
    intro ents s3 k3 hents hkeys hreg
    have hre3 := k3.g.re
    have R : RegsLe s.g.re s3.g.re (lazRegs first ++ lazRegs second)
        (lazRegs (⟨⟨n, HoonSet.uni first.sure.lok second.sure.lok⟩, ents⟩ : Lazy LS)) := by
      intro x
      have a1 := hr0' x
      have a2 := hreg x
      simp only [lazRegs, List.count_append] at a1 a2 ⊢
      omega
    exact ⟨kl.trans k3, goalOK_copy (kl.trans k3) h1 h2 ha rfl hnp R hents hkeys⟩
  by_cases hE2 : second.ents.isEmpty = true
  · rw [if_pos hE2]
    exact Ret.pure (fin first.ents s2 (KeepsL.refl _) (fun e' he' => Or.inl he') h1.tidy.keys
      (fun x => by simp only [List.count_append]; omega))
  · rw [if_neg hE2]
    by_cases hE1 : first.ents.isEmpty = true
    · rw [if_pos hE1]
      exact Ret.pure (fin second.ents s2 (KeepsL.refl _) (fun e' he' => Or.inr (Or.inl he')) h2.tidy.keys
        (fun x => by simp only [List.count_append]; omega))
    · rw [if_neg hE1]
      have hto : tagsOnce (second.ents.map fun e => e.o) = true := tagsOnce_of_nodup _ h2.tidy.keys
      rw [if_neg (by rw [hto]; exact Bool.false_ne_true)]
      have hM : ∀ e ∈ first.ents,
          MergeOK1 s2 (index (Map := TM) (fun e : LazyEnt LS => e.o) second.ents) e := by
        intro e he m hm
        obtain ⟨hm2, hmo⟩ := index_mem _ _ hm
        have hmo' : m.o = e.o := hmo
        have hsof : HoonMap.get s.sofp e.o = none := hs e he m hm2 hmo'.symm
        exact ⟨by rw [kl.sofp]; exact hsof, ((h1.ents.1 e he).loop.plain hsof).keep kl.g.keep,
          ha.way e he m hm2 hmo'.symm, h1.tidy.norm.2 e he, h2.tidy.norm.2 m hm2, h1.tidy.ne e he⟩
      refine Ret.bind (mergeEntsS_keeps _ first.ents s2 hM) fun merged s3 h3 => ?_
      obtain ⟨k3, hmap, hrel, hreg⟩ := h3
      refine Ret.pure (fin _ s3 k3 ?a ?b ?c)
      case a =>
        intro e' he'
        rcases List.mem_append.1 he' with he' | he'
        · obtain ⟨e, he, eo, ew, hc⟩ := hrel e' he'
          rcases hc with ⟨rfl, _⟩ | ⟨m, hm, lk, ne, np⟩
          · exact Or.inl he
          · obtain ⟨hm2, hmo⟩ := index_mem _ _ hm
            have hmo' : m.o = e.o := hmo
            exact Or.inr (Or.inr ⟨e, he, m, hm2, hmo', eo, ew, hs e he m hm2 hmo'.symm, lk, ne, np⟩)
        · exact Or.inr (Or.inl (List.mem_filter.1 he').1)
      case b =>
        rw [List.map_append, hmap]
        refine List.nodup_append.2 ⟨h1.tidy.keys,
          List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) h2.tidy.keys, fun a ha' b hb' eq => ?_⟩
        obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hb'
        have hns := (List.mem_filter.1 hm).2
        have hin : m.o ∈ first.ents.map (fun e => e.o) := eq ▸ ha'
        have hsn : seen (S := LS) (fun e : LazyEnt LS => e.o) first.ents m.o = true := by
          rw [seen_eq]; exact decide_eq_true hin
        rw [hsn] at hns
        cases hns
      case c =>
        intro x
        have hr := hreg x
        have hmt := count_matched (second := second.ents)
          (g := fun e => HoonMap.get (index (Map := TM) (fun e : LazyEnt LS => e.o) second.ents) e.o)
          (fun e m hm => index_mem _ _ hm) x first.ents h1.tidy.keys
        have two := count_filter_two x (fun m => decide (m.o ∈ first.ents.map fun e => e.o))
          (fun m => !(seen (S := LS) (fun e : LazyEnt LS => e.o) first.ents m.o)) (fun _ => true)
          (fun m hp hq => by
            rw [seen_eq] at hq
            simp only [decide_eq_true_eq] at hp
            rw [decide_eq_true hp] at hq
            cases hq) (fun _ _ => rfl) second.ents
        rw [List.filter_eq_self.2 (fun _ _ => rfl)] at two
        simp only [regsE, List.flatMap_append, List.count_append] at hr hmt two ⊢
        omega

/-- **`+copy` keeps the clauses** (mono `|`): from a state where the two needs have `GoalOK`, share no soft
label, and are apart ((WAY), no register in common), it returns; `sofp.gen` is the same; the need made has
`GoalOK`, and its jump (TH); each of its entries has the label and the way of an entry of one of the two; each of its registers is
new or a register of one of the two. -/
theorem copyLS_keeps {first : NextL LS} {second : Lazy LS} {s : GenSf TM} (hf : Fresh s)
    (h1 : GoalOK s first.laz) (h2 : GoalOK s second) (hs : SoftApart s first.laz.ents second.ents)
    (ha : ApartT first.laz second) (hth : ThOK s first.th) :
    Ret (copyLS first second : CMS TM (NextL LS)) s (fun r s' => KeepsL s s' ∧ GoalOK s' r.laz ∧
      (∀ e' ∈ r.laz.ents, ∃ e, (e ∈ first.laz.ents ∨ e ∈ second.ents) ∧ e.o = e'.o ∧ e.way = e'.way) ∧
      (∀ x ∈ lazRegs r.laz, s.g.re ≤ x ∨ x ∈ lazRegs first.laz ∨ x ∈ lazRegs second) ∧ ThOK s' r.th) := by
  unfold copyLS
  refine Ret.bind (Ret.liftS (emit_retT _ s.g hth.hop)) fun o s1 hh => ?_
  obtain ⟨⟨k1, rfl, hbo, hre, hbo1⟩, hsoft, hsofp⟩ := hh
  have hbo1' : s1.g.bo = s.g.bo + 1 := hbo1
  have kl1 : KeepsL s s1 := ⟨k1, hsofp, SoftHeads.of_eq (by rw [hsoft])⟩
  have hre' : s1.g.re = s.g.re := hre
  refine Ret.bind (copyLazyLS_keeps (o := s.g.bo) hbo (h1.keepL kl1) (h2.keepL kl1)
    (fun e he g hg eq => by rw [hsofp]; exact hs e he g hg eq) ha) fun laz s2 h3 => ?_
  obtain ⟨k2, hg, horg, hregs⟩ := h3
  exact Ret.pure ⟨kl1.trans k2, hg, horg, fun x hx => (hregs x hx).imp (fun h => by omega) id,
    ThOK.fresh hf (kl1.trans k2) (hbo.keep k2.g.keep) (by have := k2.g.keep.bo; omega)⟩

end Formalization.SkaModel.Total
