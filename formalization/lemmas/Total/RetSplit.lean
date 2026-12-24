import lemmas.Total.RetRun
import lemmas.RunS.RunSoftGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+split` at mono `|` keeps the clauses (track TOT, run three, 2026-12-17)

Part one, the sure need: `+split-need`, `+must-at`, `+split-sure` return at a block, and the halves have their
registers distinct and below `re-gen` (`NeedOK`), no `%lax` when the need had none, and looks with no axis 0.
The crash sites: the fold of `+split-sure` on a look at the axis 0 ((LOOK0)); `+add-ops` at the block (`Blk`).

The new fact about the Hoon, (SOFT-SANE) under `+split` (`softLook_half`): `+soft-split` names each half of a soft
entry as the part that `+soft-rel` gives at the axis 2 or 3, and the looks of the half are the looks under that
axis, one step up.  Where the half holds the node (the prefix gets shorter) a look outside the old prefix is
outside the new one (`gep_peg_inv`); where the half is inside the node no look of the entry goes under that
axis at all (a look under it would be inside the node, against (SOFT-SANE) of the entry).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## The sure need -/

theorem re_retN (g : Gen TM) :
    Ret (re : CM TM Nat) g (fun r g' => KeepsR g g' ∧ r = g.re ∧ g'.re = g.re + 1) :=
  (re_retR g).mono fun r g' h => by
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(OnlyRe.step g).keepsR, rfl, rfl⟩

theorem needOK_pair {n : Nat} {p q : Need}
    (h : (flattenNeed p ++ flattenNeed q).Nodup ∧ ∀ x ∈ flattenNeed p ++ flattenNeed q, x < n) :
    NeedOK n p ∧ NeedOK n q :=
  ⟨⟨(List.nodup_append.1 h.1).1, fun x hx => h.2 x (List.mem_append_left _ hx)⟩,
    ⟨(List.nodup_append.1 h.1).2.1, fun x hx => h.2 x (List.mem_append_right _ hx)⟩⟩

theorem needOK_this {n r : Nat} (h : r < n) : NeedOK n (Need.this r) :=
  ⟨by simp [flattenNeed], fun x hx => by simp [flattenNeed] at hx; omega⟩

/-- `+must-at` returns at a block; the need it hands back has its registers distinct and below `re-gen`. -/
theorem mustAt_keeps {h : Need} {o : Nat} {g : Gen TM} (hb : Blk g o) (hk : NeedOK g.re h) :
    Ret (mustAt o h : CM TM (Nat × Need)) g (fun r g' => KeepsR g g' ∧ NeedOK g'.re r.2 ∧
      (noLax h = true → noLax r.2 = true)) := by
  cases h with
  | lax g0 r h1 t1 =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    refine Ret.bind (addOps_retRR (hb.keep k1.keep) _) fun _ g2 k2 => ?_
    have h2 := k2.re
    exact Ret.pure ⟨k1.trans k2, needOK_this (by omega), fun _ => rfl⟩
  | none =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    exact Ret.pure ⟨k1, needOK_this (by omega), fun _ => rfl⟩
  | this r => exact Ret.pure ⟨KeepsR.refl g, hk, fun _ => rfl⟩
  | both r p q => exact Ret.pure ⟨KeepsR.refl g, hk, fun hn => hn⟩
  | pair p q =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    refine Ret.pure ⟨k1, ⟨?_, fun x hx => ?_⟩, fun hn => hn⟩
    · exact List.nodup_cons.2 ⟨fun hm => by have := hk.2 _ hm; omega, hk.1⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hk.2 x hx; omega

/-- `+split-need` returns at a block; the halves have their registers distinct and below `re-gen`, and no `%lax`
when the need had none. -/
theorem splitNeed_keeps {ned : Need} {o : Nat} {g : Gen TM} (hb : Blk g o) (hk : NeedOK g.re ned) :
    Ret (splitNeed ned o : CM TM (Need × Need)) g (fun r g' => KeepsR g g' ∧ NeedOK g'.re r.1 ∧
      NeedOK g'.re r.2 ∧ (noLax ned = true → noLax r.1 = true ∧ noLax r.2 = true)) := by
  cases ned with
  | pair p q =>
    have hp : NeedOK g.re p ∧ NeedOK g.re q := needOK_pair hk
    exact Ret.pure ⟨KeepsR.refl g, hp.1, hp.2, fun hn => by
      have : (noLax p && noLax q) = true := hn
      rw [Bool.and_eq_true] at this
      exact this⟩
  | none => exact Ret.pure ⟨KeepsR.refl g, hk, hk, fun _ => ⟨rfl, rfl⟩⟩
  | this r =>
    refine Ret.bind (re_retN g) fun h g1 ⟨k1, eh, e1⟩ => ?_
    refine Ret.bind (re_retN g1) fun t g2 ⟨k2, et, e2⟩ => ?_
    refine Ret.bind (addOps_retRR ((hb.keep k1.keep).keep k2.keep) _) fun _ g3 k3 => ?_
    have h3 := k3.re
    exact Ret.pure ⟨(k1.trans k2).trans k3, needOK_this (by omega), needOK_this (by omega), fun _ => ⟨rfl, rfl⟩⟩
  | both r h t =>
    have hht : NeedOK g.re h ∧ NeedOK g.re t :=
      needOK_pair ⟨(List.nodup_cons.1 hk.1).2, fun x hx => hk.2 x (List.mem_cons_of_mem _ hx)⟩
    refine Ret.bind (mustAt_keeps hb hht.1) fun hd g1 ⟨k1, n1, l1⟩ => ?_
    refine Ret.bind (mustAt_keeps (hb.keep k1.keep) (hht.2.le k1.re)) fun tl g2 ⟨k2, n2, l2⟩ => ?_
    refine Ret.bind (addOps_retRR ((hb.keep k1.keep).keep k2.keep) _) fun _ g3 k3 => ?_
    exact Ret.pure ⟨(k1.trans k2).trans k3, n1.le (Nat.le_trans k2.re k3.re), n2.le k3.re, fun hn => by
      have : (noLax h && noLax t) = true := hn
      rw [Bool.and_eq_true] at this
      exact ⟨l1 this.1, l2 this.2⟩⟩
  | lax g0 r h t =>
    have hht : NeedOK g.re h ∧ NeedOK g.re t :=
      needOK_pair ⟨(List.nodup_cons.1 (List.nodup_cons.1 hk.1).2).2,
        fun x hx => hk.2 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩
    refine Ret.bind (addOps_retRR hb _) fun _ g1 k1 => ?_
    exact Ret.pure ⟨k1, hht.1.le k1.re, hht.2.le k1.re, fun hn => by cases hn⟩

/-- The fold of `+split-sure` over the looks returns when no look is at the axis 0. -/
theorem splitLok_ret {lok : LS} (h0 : 0 ∉ HoonSet.toList lok) : ∃ r, splitLok lok = some r := by
  unfold splitLok
  rw [← mem_looks] at h0
  generalize looks lok = l at h0
  generalize ((HoonSet.empty, HoonSet.empty) : LS × LS) = acc
  induction l generalizing acc with
  | nil => exact ⟨acc, rfl⟩
  | cons a rest ih =>
    have ha : a ≠ 0 := fun e => h0 (by rw [e]; exact List.mem_cons_self)
    have hr : 0 ∉ rest := fun e => h0 (List.mem_cons_of_mem _ e)
    obtain ⟨h, t⟩ := acc
    simp only [List.foldl_cons, Option.bind_some, if_neg ha]
    split
    · exact ih hr _
    · split
      · exact ih hr _
      · exact ih hr _

/-- **`+split-sure` returns** under (LOOK0) at a block. -/
theorem splitSure_keeps {sur : Sure LS} {o : Nat} {g : Gen TM} (h0 : Look0 sur) (hb : Blk g o)
    (hk : NeedOK g.re sur.ned) :
    Ret (splitSure sur o : CM TM (Sure LS × Sure LS)) g (fun r g' => KeepsR g g' ∧
      splitLok sur.lok = some (r.1.lok, r.2.lok) ∧ NeedOK g'.re r.1.ned ∧ NeedOK g'.re r.2.ned ∧
      (noLax sur.ned = true → noLax r.1.ned = true ∧ noLax r.2.ned = true)) := by
  obtain ⟨⟨lh, lt⟩, hl⟩ := splitLok_ret h0
  obtain ⟨⟨nh, nt⟩, g', e, k, n1, n2, hn⟩ := splitNeed_keeps (ned := sur.ned) (o := o) hb hk
  refine ⟨(⟨nh, lh⟩, ⟨nt, lt⟩), g', ?_, k, hl, n1, n2, hn⟩
  simp [splitSure, hl, e]

/-! ## The looks of the halves, and (SOFT-SANE) under `+split` -/

theorem mas_ge2 {a : Nat} (h : 4 ≤ a) : 2 ≤ mas a := by
  have hp := peg_capmas (a := a) (by omega)
  have hc := cap_23' a (by omega)
  rcases (by omega : mas a = 0 ∨ mas a = 1 ∨ 2 ≤ mas a) with h0 | h1 | h2
  · rw [h0, zpeg_zero] at hp; omega
  · rw [h1, zpeg_one] at hp; omega
  · exact h2

/-- A look of the half `i` of `+split-sure` is `(mas a)` of a look `a` under the axis `2 + i`. -/
theorem half_mem {lok lh lt : LS} (hl : splitLok lok = some (lh, lt)) {i : Nat} (hi : i < 2) {z : Nat}
    (hz : z ∈ HoonSet.toList (if i = 0 then lh else lt)) :
    ∃ a ∈ HoonSet.toList lok, a = Hoon.pegF (2 + i) z ∧ 2 ≤ z := by
  obtain ⟨_, h2, h3⟩ := splitLok_spec hl
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · rw [if_pos rfl] at hz
    obtain ⟨a, ha, h4, hc, rfl⟩ := (h2 z).1 hz
    refine ⟨a, ha, ?_, mas_ge2 h4⟩
    have hp := peg_capmas (a := a) (by omega)
    rw [hc] at hp; exact hp.symm
  · rw [if_neg (by omega)] at hz
    obtain ⟨a, ha, h4, hc, rfl⟩ := (h3 z).1 hz
    have hc3 : cap a = 3 := (cap_23' a (by omega)).resolve_left hc
    refine ⟨a, ha, ?_, mas_ge2 h4⟩
    have hp := peg_capmas (a := a) (by omega)
    rw [hc3] at hp; exact hp.symm

/-- (LOOK0) of the halves. -/
theorem look0_half {lok lh lt : LS} (hl : splitLok lok = some (lh, lt)) :
    0 ∉ HoonSet.toList lh ∧ 0 ∉ HoonSet.toList lt :=
  ⟨fun h => by obtain ⟨_, _, _, h2⟩ := half_mem hl (i := 0) (by omega) (z := 0) h; omega,
    fun h => by obtain ⟨_, _, _, h2⟩ := half_mem hl (i := 1) (by omega) (z := 0) h; omega⟩

/-- The converse of `gep_peg`: a look outside `(peg ax pre)` was outside `pre` before both went under `ax`. -/
theorem gep_peg_inv {ax pre a : Nat} (hax : 1 ≤ ax) (hpre : 1 ≤ pre) (ha : 1 ≤ a)
    (h : gep (Hoon.pegF ax pre) (Hoon.pegF ax a) = some Option.none ∨
      gep (Hoon.pegF ax pre) (Hoon.pegF ax a) = some (some 1)) :
    gep pre a = some Option.none ∨ gep pre a = some (some 1) := by
  cases hg : gep pre a with
  | none => rcases gep_crash'.1 hg with e | e <;> omega
  | some d =>
    cases d with
    | none => exact Or.inl rfl
    | some r =>
      obtain ⟨_, hr, e, _⟩ := gep_some' hg
      have e2 : Hoon.pegF ax a = Hoon.pegF (Hoon.pegF ax pre) r := by rw [e, mpeg_assoc ax hpre r hr]
      rw [gep_under (mpeg_pos hax hpre) hr e2] at h
      rcases h with h | h
      · cases h
      · right; cases h; rfl

/-- **(SOFT-SANE) under `+split`**: the part that `+soft-rel` gives at the axis `2 + i`, against the looks of
the half `i`. -/
theorem softLook_half {p : SoftPart} {lok lh lt : LS} (hl : splitLok lok = some (lh, lt))
    (h : softLook p lok = some true) {i : Nat} (hi : i < 2) {node pre : Nat}
    (hr : softRel p.node p.pre (2 + i) = some (node, pre)) :
    softLook ⟨p.o, node, if node = 0 then 1 else Hoon.pegF 1 pre⟩ (if i = 0 then lh else lt) = some true := by
  rw [softLook_true] at h ⊢
  by_cases hn : node = 0
  · exact Or.inl hn
  · right
    show LookOK (if node = 0 then 1 else Hoon.pegF 1 pre) _
    rw [if_neg hn]
    unfold softRel at hr
    by_cases hpn : p.node = 0
    · rw [if_pos hpn] at hr
      have hr' : ((0 : Nat), (1 : Nat)) = (node, pre) := Option.some.inj hr
      cases hr'; exact absurd rfl hn
    rw [if_neg hpn] at hr
    have hold := h.resolve_left hpn
    intro z hz
    obtain ⟨a, ha, ea, hz2⟩ := half_mem hl hi hz
    have hoa := hold a ha
    cases hg : gep (2 + i) p.pre with
    | none => rw [hg] at hr; cases hr
    | some d =>
      rw [hg] at hr
      cases d with
      | some d =>
        have hr' : (p.node, d) = (node, pre) := Option.some.inj hr
        have hd2 : d = pre := congrArg Prod.snd hr'
        subst hd2
        obtain ⟨_, hd, e, _⟩ := gep_some' hg
        rw [zpeg_left d hd]
        rw [e, ea] at hoa
        exact gep_peg_inv (by omega) hd (by omega) hoa
      | none =>
        cases hg2 : gep p.pre (2 + i) with
        | none => rw [hg2] at hr; cases hr
        | some y =>
          rw [hg2] at hr
          cases y with
          | none =>
            have hr' : ((0 : Nat), (1 : Nat)) = (node, pre) := Option.some.inj hr
            cases hr'; exact absurd rfl hn
          | some y =>
            exfalso
            obtain ⟨hp1, hy, e, _⟩ := gep_some' hg2
            have e3 : a = Hoon.pegF p.pre (Hoon.pegF y z) := by
              rw [ea, e, mpeg_assoc p.pre hy z (by omega)]
            have hyz := mpeg_pos hy (by omega : 1 ≤ z)
            rw [gep_under hp1 hyz e3] at hoa
            rcases hoa with hoa | hoa
            · cases hoa
            · have h1 : Hoon.pegF y z = 1 := by injection hoa with h'; injection h'
              have h5 := zpeg_ge y z (by omega)
              have hy1 : y = 1 := by omega
              rw [hy1, zpeg_left z (by omega)] at h1
              omega

/-! ## `+split` over the entries -/

/-- The frame of `+split` over the entries `es`: `gen` grows, `soft.gen` is the same, a label below the old
`bo-gen` keeps what it names or is the label of an entry and names nothing, and nothing changes at the new
`bo-gen` or above. -/
structure SplitFrame (s s' : GenSf TM) (es : List (LazyEnt LS)) : Prop where
  g : KeepsR s.g s'.g
  soft : s'.soft = s.soft
  low : ∀ l, l < s.g.bo → HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
    (HoonMap.get s'.sofp l = none ∧ ∃ e ∈ es, e.o = l)
  high : ∀ l, s'.g.bo ≤ l → HoonMap.get s'.sofp l = HoonMap.get s.sofp l

theorem SplitFrame.refl (s : GenSf TM) (es : List (LazyEnt LS)) : SplitFrame s s es :=
  ⟨KeepsR.refl _, rfl, fun _ _ => Or.inl rfl, fun _ _ => rfl⟩

theorem SplitFrame.trans {s s1 s2 : GenSf TM} {es1 es2 es : List (LazyEnt LS)} (h1 : SplitFrame s s1 es1)
    (h2 : SplitFrame s1 s2 es2) (hs1 : ∀ e ∈ es1, e ∈ es) (hs2 : ∀ e ∈ es2, e ∈ es) : SplitFrame s s2 es :=
  ⟨h1.g.trans h2.g, h2.soft.trans h1.soft, fun l hl => by
    rcases h2.low l (Nat.lt_of_lt_of_le hl h1.g.keep.bo) with h | ⟨h, e, he, eo⟩
    · rcases h1.low l hl with h' | ⟨h', e, he, eo⟩
      · exact Or.inl (h.trans h')
      · exact Or.inr ⟨h.trans h', e, hs1 e he, eo⟩
    · exact Or.inr ⟨h, e, hs2 e he, eo⟩,
    fun l hl => (h2.high l hl).trans (h1.high l (Nat.le_trans h2.g.keep.bo hl))⟩

/-- The clauses of the gate of `+mede` at a label survive a frame that leaves the label as it is. -/
theorem GateOK.frame {s s' : GenSf TM} {o : Nat} {sur : Sure LS} {es : List (LazyEnt LS)} (h : GateOK s o sur)
    (fr : SplitFrame s s' es) (heq : HoonMap.get s'.sofp o = HoonMap.get s.sofp o) : GateOK s' o sur :=
  ⟨h.look, h.regs.le fr.g.re,
    ⟨fun hn => (h.loop.plain (by rw [← heq]; exact hn)).keep fr.g.keep, fun sp hs => by
      obtain ⟨c, hc, hb, hp⟩ := h.loop.soft sp (by rw [← heq]; exact hs)
      exact ⟨c, by rw [fr.soft]; exact hc, hb.keep fr.g.keep, hp⟩⟩,
    fun sp hs => by
      obtain ⟨h1, h2, h3⟩ := h.soft sp (by rw [← heq]; exact hs)
      exact ⟨h1, h2, h3.keep fr.g.keep⟩⟩

/-- The entry `x` that `+split` makes of the entry `e` in one half: (LOOK0), its registers; at the same label
when that names no part, else at a new label that names a part of the same call, with (SOFT-SANE), no `%lax`,
and node 0 or a prefix that is not 0. -/
def SplitRel (s s' : GenSf TM) (e x : LazyEnt LS) : Prop :=
  Look0 x.sure ∧ NeedOK s'.g.re x.sure.ned ∧
  ((HoonMap.get s.sofp e.o = none ∧ x.o = e.o) ∨
    ∃ p p', HoonMap.get s.sofp e.o = some p ∧ s.g.bo ≤ x.o ∧ x.o < s'.g.bo ∧
      HoonMap.get s'.sofp x.o = some p' ∧ p'.o = p.o ∧ (p'.node = 0 ∨ p'.pre ≠ 0) ∧
      softLook p' x.sure.lok = some true ∧ noLax x.sure.ned = true)

/-- How many entries of a list are at the label `l`. -/
def cntAt (l : Nat) (es : List (LazyEnt LS)) : Nat := es.countP fun x => decide (x.o = l)

theorem cntAt_zero {l : Nat} {es : List (LazyEnt LS)} (h : ∀ x ∈ es, x.o ≠ l) : cntAt l es = 0 :=
  List.countP_eq_zero.2 fun x hx => by simpa using h x hx

theorem cntAt_pos {l : Nat} {es : List (LazyEnt LS)} {x : LazyEnt LS} (hx : x ∈ es) (h : x.o = l) :
    0 < cntAt l es :=
  List.countP_pos_iff.2 ⟨x, hx, by simpa using h⟩

theorem cntAt_le (l : Nat) (es : List (LazyEnt LS)) : cntAt l es ≤ es.length := List.countP_le_length

theorem cntAt_append (l : Nat) (a b : List (LazyEnt LS)) : cntAt l (a ++ b) = cntAt l a + cntAt l b :=
  List.countP_append

theorem cntAt_cons (l : Nat) (a : LazyEnt LS) (es : List (LazyEnt LS)) : cntAt l es ≤ cntAt l (a :: es) := by
  unfold cntAt; rw [List.countP_cons]; omega

theorem cntAt_cons_self (a : LazyEnt LS) (es : List (LazyEnt LS)) : cntAt a.o (a :: es) = cntAt a.o es + 1 :=
  List.countP_cons_of_pos (by simp)

/-- No soft label has two entries: no two entries at one soft label. -/
theorem sanePair_of_cnt {s : GenSf TM} {es : List (LazyEnt LS)}
    (h : ∀ l p, HoonMap.get s.sofp l = some p → cntAt l es ≤ 1) : SanePair s es := by
  induction es with
  | nil => exact List.Pairwise.nil
  | cons a rest ih =>
    refine List.pairwise_cons.2 ⟨fun b hb eq => ?_,
      ih fun l p hp => Nat.le_trans (cntAt_cons l a rest) (h l p hp)⟩
    cases hq : HoonMap.get s.sofp a.o with
    | none => rfl
    | some p =>
      have h1 := h a.o p hq
      rw [cntAt_cons_self] at h1
      have h2 := cntAt_pos hb eq.symm
      omega

/-- The part that `+soft-rel` gives has node 0 or a prefix that is not 0. -/
theorem softRel_pre {node pre x n' p' : Nat} (h : softRel node pre x = some (n', p')) : n' = 0 ∨ 1 ≤ p' := by
  unfold softRel at h
  by_cases hn : node = 0
  · rw [if_pos hn] at h
    have h' : ((0 : Nat), (1 : Nat)) = (n', p') := Option.some.inj h
    exact Or.inl (congrArg Prod.fst h').symm
  · rw [if_neg hn] at h
    cases hg : gep x pre with
    | none => rw [hg] at h; cases h
    | some d =>
      rw [hg] at h
      cases d with
      | some d =>
        have h' : (node, d) = (n', p') := Option.some.inj h
        have e : d = p' := congrArg Prod.snd h'
        obtain ⟨_, hd, _, _⟩ := gep_some' hg
        right; rw [← e]; exact hd
      | none =>
        cases hg2 : gep pre x with
        | none => rw [hg2] at h; cases h
        | some y =>
          rw [hg2] at h
          cases y with
          | none =>
            have h' : ((0 : Nat), (1 : Nat)) = (n', p') := Option.some.inj h
            exact Or.inl (congrArg Prod.fst h').symm
          | some y =>
            have h' : (Hoon.pegF node y, (1 : Nat)) = (n', p') := Option.some.inj h
            have e : (1 : Nat) = p' := congrArg Prod.snd h'
            right; omega

/-- **`+soft-make` returns** at an axis that is not 0, for a part with node 0 or a prefix that is not 0: at most
one entry, at a new label that names a part of the same call. -/
theorem softMake_sharp {p : SoftPart} {x : Nat} (hx : x ≠ 0) (hp : p.node = 0 ∨ p.pre ≠ 0) (way : LazyWay)
    {sur : Sure LS} {s : GenSf TM}
    (hlk : ∀ node pre, softRel p.node p.pre x = some (node, pre) →
      softLook ⟨p.o, node, if node = 0 then 1 else Hoon.pegF 1 pre⟩ sur.lok = some true) :
    Ret (softMake p x 1 way sur : CMS TM (List (LazyEnt LS))) s (fun r s' =>
      KeepsR s.g s'.g ∧ s'.soft = s.soft ∧
      (∀ l, l < s.g.bo ∨ s'.g.bo ≤ l → HoonMap.get s'.sofp l = HoonMap.get s.sofp l) ∧
      r.length ≤ 1 ∧
      ∀ y ∈ r, y.sure = sur ∧ s.g.bo ≤ y.o ∧ y.o < s'.g.bo ∧ ∃ p', HoonMap.get s'.sofp y.o = some p' ∧
        p'.o = p.o ∧ (p'.node = 0 ∨ p'.pre ≠ 0) ∧ softLook p' sur.lok = some true) := by
  unfold softMake
  by_cases he : sureEmpty sur = true
  · rw [if_pos he]
    exact Ret.pure ⟨KeepsR.refl _, rfl, fun _ _ => rfl, Nat.zero_le _, fun _ h => (by cases h)⟩
  · rw [if_neg he]
    obtain ⟨⟨node, pre⟩, hr⟩ := softRel_some (node := p.node) (pre := p.pre) (x := x) hx hp
    rw [hr]
    refine Ret.bind (softName_ret _ _) fun n s4 h4 => ?_
    obtain ⟨rfl, rfl⟩ := h4
    refine Ret.pure ⟨⟨Keeps.same rfl rfl rfl (Nat.le_succ _), Nat.le_refl _⟩, rfl, fun l hl => ?_,
      Nat.le_refl _, fun y hy => ?_⟩
    · have hne : l ≠ s.g.bo := by
        rcases hl with hl | hl
        · omega
        · have : s.g.bo + 1 ≤ l := hl
          omega
      show HoonMap.get (HoonMap.put s.sofp s.g.bo _) l = _
      rw [HoonMap.get_put, if_neg hne]
    · have hy' : y = ⟨s.g.bo, way, sur⟩ := by simpa using hy
      subst hy'
      refine ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _,
        ⟨p.o, node, if node = 0 then 1 else Hoon.pegF 1 pre⟩, ?_, rfl, ?_, hlk node pre hr⟩
      · show HoonMap.get (HoonMap.put s.sofp s.g.bo _) s.g.bo = _
        rw [HoonMap.get_put, if_pos rfl]
      · by_cases hn : node = 0
        · exact Or.inl hn
        · right
          show (if node = 0 then 1 else Hoon.pegF 1 pre) ≠ 0
          rw [if_neg hn]
          have h1 : 1 ≤ pre := (softRel_pre hr).resolve_left hn
          rw [zpeg_left pre h1]; omega

/-- The gate of `+split` at an entry that is no soft label returns: both halves at the block of the entry. -/
theorem splitEnt_keeps {e : LazyEnt LS} {g : Gen TM} (h0 : Look0 e.sure) (hb : Blk g e.o)
    (hk : NeedOK g.re e.sure.ned) :
    Ret (splitEnt e : CM TM (List (LazyEnt LS) × List (LazyEnt LS))) g (fun r g' => KeepsR g g' ∧
      ∀ x, x ∈ r.1 ∨ x ∈ r.2 → x.o = e.o ∧ Look0 x.sure ∧ NeedOK g'.re x.sure.ned) := by
  unfold splitEnt
  refine Ret.bind (splitSure_keeps h0 hb hk) fun ht g1 h1 => ?_
  obtain ⟨h, t⟩ := ht
  obtain ⟨k, hl, n1, n2, -⟩ := h1
  have hl0 := look0_half hl
  refine Ret.pure ⟨k, fun x hx => ?_⟩
  rcases hx with hx | hx
  · have hx' : x ∈ entIf e.o e.way h := hx
    unfold entIf at hx'
    split at hx'
    · cases hx'
    · have hxe : x = ⟨e.o, e.way, h⟩ := by simpa using hx'
      subst hxe; exact ⟨rfl, hl0.1, n1⟩
  · have hx' : x ∈ entIf e.o e.way t := hx
    unfold entIf at hx'
    split at hx'
    · cases hx'
    · have hxe : x = ⟨e.o, e.way, t⟩ := by simpa using hx'
      subst hxe; exact ⟨rfl, hl0.2, n2⟩

/-- **The gate of `+split` at one entry**, with the state it leaves: a soft label is retired and each half that
needs something is a part of its own at a new label; no soft label has two of the entries made. -/
theorem splitEntS_sharp {e : LazyEnt LS} {s : GenSf TM} (hG : GateOK s e.o e.sure) (ho : e.o < s.g.bo) :
    Ret (splitEntS e : CMS TM (List (LazyEnt LS) × List (LazyEnt LS))) s (fun r s' =>
      SplitFrame s s' [e] ∧ (∀ x, x ∈ r.1 ∨ x ∈ r.2 → SplitRel s s' e x) ∧
      ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1 + cntAt l r.2 ≤ 1) := by
  unfold splitEntS
  refine Ret.bind (P := fun p s' => HoonMap.get s.sofp e.o = p ∧ s = s') ⟨_, s, rfl, rfl, rfl⟩ fun q s1 hq => ?_
  obtain ⟨rfl, rfl⟩ := hq
  cases hq : HoonMap.get s.sofp e.o with
  | none =>
    show Ret (Comp.liftS (splitEnt e)) s _
    refine (Ret.liftS (splitEnt_keeps hG.look (hG.loop.plain hq) hG.regs)).mono fun r s' h => ?_
    obtain ⟨⟨k, hx⟩, hsoft, hsofp⟩ := h
    refine ⟨⟨k, hsoft, fun l _ => Or.inl (by rw [hsofp]), fun l _ => by rw [hsofp]⟩, fun x hxm => ?_,
      fun l p hp => ?_⟩
    · obtain ⟨xo, x0, xn⟩ := hx x hxm
      exact ⟨x0, xn, Or.inl ⟨hq, xo⟩⟩
    · have hne : ∀ x, x ∈ r.1 ∨ x ∈ r.2 → x.o ≠ l := fun x hxm eq => by
        rw [← eq, (hx x hxm).1, hsofp, hq] at hp; cases hp
      rw [cntAt_zero fun x hx1 => hne x (Or.inl hx1), cntAt_zero fun x hx2 => hne x (Or.inr hx2)]
      omega
  | some p =>
    obtain ⟨hsl, hnl, hbp⟩ := hG.soft p hq
    obtain ⟨c, hc, hbc, hpp⟩ := hG.loop.soft p hq
    show Ret (softSplit e) s _
    unfold softSplit
    refine Ret.bind (P := fun q s' => p = q ∧ s = s') ⟨p, s, by simp [softSaneGot, hq, hsl], rfl, rfl⟩
      fun q s2 h2 => ?_
    obtain ⟨rfl, rfl⟩ := h2
    refine Ret.bind (P := fun _ s' => s' = { s with sofp := HoonMap.del s.sofp e.o }) ⟨(), _, rfl, rfl⟩
      fun _ s3 h3 => ?_
    subst h3
    refine Ret.bind (Ret.liftS (splitSure_keeps (o := p.o) hG.look hbp hG.regs)) fun ht s4 h4 => ?_
    obtain ⟨h, t⟩ := ht
    obtain ⟨⟨k4, hl, n1, n2, hnx⟩, hsoft4, hsofp4⟩ := h4
    obtain ⟨nl1, nl2⟩ := hnx hnl
    have hl0 := look0_half hl
    refine Ret.bind (softMake_sharp (x := 2) (by omega) hpp e.way (sur := h) (s := s4) fun node pre hr => by
      have h' := softLook_half hl hsl (i := 0) (by omega) hr
      rw [if_pos (rfl : (0 : Nat) = 0)] at h'
      exact h') fun bh s5 h5 => ?_
    obtain ⟨k5, hsoft5, hsame5, len5, hx5⟩ := h5
    refine Ret.bind (softMake_sharp (x := 3) (by omega) hpp e.way (sur := t) (s := s5) fun node pre hr => by
      have h' := softLook_half hl hsl (i := 1) (by omega) hr
      rw [if_neg (by omega : ¬ (1 : Nat) = 0)] at h'
      exact h') fun bt s6 h6 => ?_
    obtain ⟨k6, hsoft6, hsame6, len6, hx6⟩ := h6
    have b4 : s.g.bo ≤ s4.g.bo := k4.keep.bo
    have b5 : s4.g.bo ≤ s5.g.bo := k5.keep.bo
    have b6 : s5.g.bo ≤ s6.g.bo := k6.keep.bo
    have hdel : ∀ l, HoonMap.get s4.sofp l = if l = e.o then none else HoonMap.get s.sofp l := fun l => by
      rw [hsofp4]
      show HoonMap.get (HoonMap.del s.sofp e.o) l = _
      rw [HoonMap.get_del]
    refine Ret.pure ⟨⟨k4.trans (k5.trans k6), by rw [hsoft6, hsoft5, hsoft4], fun l hl' => ?_, fun l hl' => ?_⟩,
      fun x hxm => ?_, fun l q hq' => ?_⟩
    · rw [hsame6 l (Or.inl (by omega)), hsame5 l (Or.inl (by omega)), hdel l]
      by_cases hle : l = e.o
      · rw [if_pos hle]; exact Or.inr ⟨rfl, e, List.mem_cons_self, hle.symm⟩
      · rw [if_neg hle]; exact Or.inl rfl
    · have hl6 : s6.g.bo ≤ l := hl'
      rw [hsame6 l (Or.inr hl6), hsame5 l (Or.inr (by omega)), hdel l, if_neg (by omega)]
    · rcases hxm with hxm | hxm
      · obtain ⟨xs, xlo, xhi, p', hp', po, pn, pl⟩ := hx5 x hxm
        refine ⟨by rw [xs]; exact hl0.1, by rw [xs]; exact (n1.le k5.re).le k6.re,
          Or.inr ⟨p, p', hq, by omega, by omega, ?_, po, pn, by rw [xs]; exact pl, by rw [xs]; exact nl1⟩⟩
        rw [hsame6 x.o (Or.inl xhi)]; exact hp'
      · obtain ⟨xs, xlo, xhi, p', hp', po, pn, pl⟩ := hx6 x hxm
        exact ⟨by rw [xs]; exact hl0.2, by rw [xs]; exact (n2.le k5.re).le k6.re,
          Or.inr ⟨p, p', hq, by omega, xhi, hp', po, pn, by rw [xs]; exact pl, by rw [xs]; exact nl2⟩⟩
    · have c5 := cntAt_le l bh
      have c6 := cntAt_le l bt
      by_cases hlt : l < s5.g.bo
      · have z : cntAt l bt = 0 := cntAt_zero fun x hx eq => by
          have := (hx6 x hx).2.1
          omega
        show cntAt l bh + cntAt l bt ≤ 1
        omega
      · have z : cntAt l bh = 0 := cntAt_zero fun x hx eq => by
          have := (hx5 x hx).2.2.1
          omega
        show cntAt l bh + cntAt l bt ≤ 1
        omega

/-- **The `spin` of a gate of `+split` or `+into`, entry by entry**: under `GateOK` at every entry, with every entry below `bo-gen` and
no two entries at one soft label. -/
theorem spinS_sharp {f : LazyEnt LS → CMS TM (List (LazyEnt LS) × List (LazyEnt LS))}
    (hf : ∀ (e : LazyEnt LS) (s : GenSf TM), GateOK s e.o e.sure → e.o < s.g.bo →
      Ret (f e) s (fun r s' => SplitFrame s s' [e] ∧ (∀ x, x ∈ r.1 ∨ x ∈ r.2 → SplitRel s s' e x) ∧
        ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1 + cntAt l r.2 ≤ 1)) :
    ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, GateOK s e.o e.sure ∧ e.o < s.g.bo) → SanePair s es →
    Ret (spinSplit f es : CMS TM (List (List (LazyEnt LS)) × List (List (LazyEnt LS)))) s
      (fun r s' => SplitFrame s s' es ∧
        (∀ x, x ∈ r.1.flatten ∨ x ∈ r.2.flatten → ∃ e ∈ es, SplitRel s s' e x) ∧
        ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1.flatten + cntAt l r.2.flatten ≤ 1) := by
  intro es
  induction es with
  | nil =>
    intro s _ _
    exact Ret.pure ⟨SplitFrame.refl s [], fun x hx => (by rcases hx with hx | hx <;> simp at hx),
      fun l p _ => by simp [cntAt]⟩
  | cons e rest ih =>
    intro s h hp
    simp only [spinSplit]
    have hpc := List.pairwise_cons.1 hp
    obtain ⟨hG, ho⟩ := h e List.mem_cons_self
    refine Ret.bind (hf e s hG ho) fun bc s1 h1 => ?_
    obtain ⟨b, c⟩ := bc
    obtain ⟨fr1, hr1, hc1⟩ := h1
    have hb1 : s.g.bo ≤ s1.g.bo := fr1.g.keep.bo
    have hsame : ∀ e2 ∈ rest, HoonMap.get s1.sofp e2.o = HoonMap.get s.sofp e2.o := fun e2 he2 => by
      rcases fr1.low e2.o (h e2 (List.mem_cons_of_mem _ he2)).2 with h' | ⟨h', e', he', eo⟩
      · exact h'
      · have ee : e' = e := by simpa using he'
        subst ee
        rw [h', ← eo]; exact (hpc.1 e2 he2 eo).symm
    have hrest : ∀ e2 ∈ rest, GateOK s1 e2.o e2.sure ∧ e2.o < s1.g.bo := fun e2 he2 => by
      obtain ⟨hG2, ho2⟩ := h e2 (List.mem_cons_of_mem _ he2)
      exact ⟨hG2.frame fr1 (hsame e2 he2), by omega⟩
    have hprest : SanePair s1 rest := by
      refine List.Pairwise.imp_of_mem (fun {a b} ha _ hab eq => ?_) hpc.2
      rw [hsame a ha]; exact hab eq
    refine Ret.bind (ih s1 hrest hprest) fun r s2 h2 => ?_
    obtain ⟨bs, cs⟩ := r
    obtain ⟨fr2, hr2, hc2⟩ := h2
    have hb2 : s1.g.bo ≤ s2.g.bo := fr2.g.keep.bo
    have fr : SplitFrame s s2 (e :: rest) := fr1.trans fr2
      (fun e' he' => by
        have ee : e' = e := by simpa using he'
        rw [ee]; exact List.mem_cons_self)
      (fun e' he' => List.mem_cons_of_mem _ he')
    have hX : ∀ x, x ∈ b ∨ x ∈ c → SplitRel s s2 e x := fun x hx => by
      obtain ⟨x0, xn, hcase⟩ := hr1 x hx
      refine ⟨x0, xn.le fr2.g.re, ?_⟩
      rcases hcase with hpl | ⟨p, p', hp, xlo, xhi, hp', more⟩
      · exact Or.inl hpl
      · refine Or.inr ⟨p, p', hp, xlo, by omega, ?_, more⟩
        rcases fr2.low x.o xhi with h' | ⟨_, e2, he2, eo⟩
        · rw [h']; exact hp'
        · have := (h e2 (List.mem_cons_of_mem _ he2)).2
          omega
    have hY : ∀ y, y ∈ bs.flatten ∨ y ∈ cs.flatten →
        ∃ e2 ∈ rest, SplitRel s s2 e2 y ∧ (y.o < s.g.bo ∨ s1.g.bo ≤ y.o) := fun y hy => by
      obtain ⟨e2, he2, y0, yn, hcase⟩ := hr2 y hy
      have ho2 := (h e2 (List.mem_cons_of_mem _ he2)).2
      refine ⟨e2, he2, ⟨y0, yn, ?_⟩, ?_⟩
      · rcases hcase with ⟨hn, eo⟩ | ⟨p, p', hp, ylo, more⟩
        · exact Or.inl ⟨by rw [← hsame e2 he2]; exact hn, eo⟩
        · exact Or.inr ⟨p, p', by rw [← hsame e2 he2]; exact hp, by omega, more⟩
      · rcases hcase with ⟨hn, eo⟩ | ⟨p, p', hp, ylo, more⟩
        · left; rw [eo]; exact ho2
        · right; exact ylo
    refine Ret.pure ⟨fr, fun x hx => ?_, fun l q hq => ?_⟩
    · have hx' : (x ∈ b ++ bs.flatten) ∨ (x ∈ c ++ cs.flatten) := hx
      have hx2 : (x ∈ b ∨ x ∈ c) ∨ (x ∈ bs.flatten ∨ x ∈ cs.flatten) := by
        rcases hx' with hx' | hx' <;> rcases List.mem_append.1 hx' with h' | h'
        · exact Or.inl (Or.inl h')
        · exact Or.inr (Or.inl h')
        · exact Or.inl (Or.inr h')
        · exact Or.inr (Or.inr h')
      rcases hx2 with hx2 | hx2
      · exact ⟨e, List.mem_cons_self, hX x hx2⟩
      · obtain ⟨e2, he2, hrel, _⟩ := hY x hx2
        exact ⟨e2, List.mem_cons_of_mem _ he2, hrel⟩
    · show cntAt l (b ++ bs.flatten) + cntAt l (c ++ cs.flatten) ≤ 1
      rw [cntAt_append, cntAt_append]
      by_cases hin : s.g.bo ≤ l ∧ l < s1.g.bo
      · have z1 : cntAt l bs.flatten = 0 := cntAt_zero fun y hy eq => by
          obtain ⟨_, _, _, hy'⟩ := hY y (Or.inl hy)
          omega
        have z2 : cntAt l cs.flatten = 0 := cntAt_zero fun y hy eq => by
          obtain ⟨_, _, _, hy'⟩ := hY y (Or.inr hy)
          omega
        have hq1 : ∃ q1, HoonMap.get s1.sofp l = some q1 := by
          rcases fr2.low l hin.2 with h' | ⟨h', _⟩
          · exact ⟨q, by rw [← h']; exact hq⟩
          · rw [h'] at hq; cases hq
        obtain ⟨q1, hq1⟩ := hq1
        have hc1' : cntAt l b + cntAt l c ≤ 1 := hc1 l q1 hq1
        omega
      · have hz : ∀ x, x ∈ b ∨ x ∈ c → x.o ≠ l := fun x hx eq => by
          obtain ⟨_, _, hcase⟩ := hr1 x hx
          rcases hcase with ⟨hn, eo⟩ | ⟨p, p', hp, xlo, xhi, _⟩
          · rcases fr.low e.o ho with h' | ⟨h', _⟩
            · rw [← eq, eo, h', hn] at hq; cases hq
            · rw [← eq, eo, h'] at hq; cases hq
          · exact hin ⟨by omega, by omega⟩
        have z1 : cntAt l b = 0 := cntAt_zero fun x hx => hz x (Or.inl hx)
        have z2 : cntAt l c = 0 := cntAt_zero fun x hx => hz x (Or.inr hx)
        have hc2' : cntAt l bs.flatten + cntAt l cs.flatten ≤ 1 := hc2 l q hq
        omega

theorem spinSplitS_sharp : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, GateOK s e.o e.sure ∧ e.o < s.g.bo) → SanePair s es →
    Ret (spinSplit splitEntS es : CMS TM (List (List (LazyEnt LS)) × List (List (LazyEnt LS)))) s
      (fun r s' => SplitFrame s s' es ∧
        (∀ x, x ∈ r.1.flatten ∨ x ∈ r.2.flatten → ∃ e ∈ es, SplitRel s s' e x) ∧
        ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1.flatten + cntAt l r.2.flatten ≤ 1) :=
  spinS_sharp fun _ _ hG ho => splitEntS_sharp hG ho

/-! ## `+split` keeps the bundle -/

/-- The body of `+split` past its block. -/
theorem splitLoopS_sharp {laz : Lazy LS} {o : Nat} {s : GenSf TM} (hg : GoalOK s laz) (hb : Blk s.g o) :
    Ret (splitLoopS laz o : CMS TM (Lazy LS × Lazy LS)) s (fun r s' => SplitFrame s s' laz.ents ∧
      Look0 r.1.sure ∧ Look0 r.2.sure ∧ NeedOK s'.g.re r.1.sure.ned ∧ NeedOK s'.g.re r.2.sure.ned ∧
      (∀ x, x ∈ r.1.ents ∨ x ∈ r.2.ents → ∃ e ∈ laz.ents, SplitRel s s' e x) ∧
      ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l r.1.ents + cntAt l r.2.ents ≤ 1) := by
  unfold splitLoopS
  refine Ret.bind (Ret.liftS (splitSure_keeps hg.look hb hg.regs)) fun ht s1 h1 => ?_
  obtain ⟨sh, st⟩ := ht
  obtain ⟨⟨k1, hl, n1, n2, -⟩, hsoft1, hsofp1⟩ := h1
  have hl0 := look0_half hl
  have fr1 : SplitFrame s s1 [] :=
    ⟨k1, hsoft1, fun l _ => Or.inl (by rw [hsofp1]), fun l _ => by rw [hsofp1]⟩
  dsimp only
  by_cases hE : laz.ents.isEmpty = true
  · rw [if_pos hE]
    have hnil : laz.ents = [] := List.isEmpty_iff.1 hE
    exact Ret.pure ⟨by rw [hnil]; exact fr1, hl0.1, hl0.2, n1, n2,
      fun x hx => (by rcases hx with hx | hx <;> simp at hx), fun l p _ => by simp [cntAt]⟩
  · rw [if_neg hE]
    have hents : ∀ e ∈ laz.ents, GateOK s1 e.o e.sure ∧ e.o < s1.g.bo := fun e he =>
      ⟨(hg.ents.1 e he).frame fr1 (by rw [hsofp1]), Nat.lt_of_lt_of_le (hg.old e he) k1.keep.bo⟩
    have hpair : SanePair s1 laz.ents := by
      refine List.Pairwise.imp (fun {a b} hab eq => ?_) hg.ents.2
      rw [hsofp1]; exact hab eq
    refine Ret.bind (spinSplitS_sharp laz.ents s1 hents hpair) fun r s2 h2 => ?_
    obtain ⟨hed, tel⟩ := r
    obtain ⟨fr2, hr2, hc2⟩ := h2
    refine Ret.pure ⟨fr1.trans fr2 (fun _ h => (by cases h)) (fun _ h => h), hl0.1, hl0.2, n1.le fr2.g.re,
      n2.le fr2.g.re, fun x hx => ?_, hc2⟩
    obtain ⟨e, he, x0, xn, hcase⟩ := hr2 x hx
    refine ⟨e, he, x0, xn, ?_⟩
    rcases hcase with ⟨hn, eo⟩ | ⟨p, p', hp, xlo, more⟩
    · exact Or.inl ⟨by rw [← hsofp1]; exact hn, eo⟩
    · exact Or.inr ⟨p, p', by rw [← hsofp1]; exact hp, Nat.le_trans k1.keep.bo xlo, more⟩

/-- A half of `+split` has the clauses of a need. -/
theorem goalOK_half {s s' : GenSf TM} {laz half : Lazy LS} (hg : GoalOK s laz)
    (fr : SplitFrame s s' laz.ents) (h0 : Look0 half.sure) (hn : NeedOK s'.g.re half.sure.ned)
    (hr : ∀ x ∈ half.ents, ∃ e ∈ laz.ents, SplitRel s s' e x)
    (hc : ∀ l p, HoonMap.get s'.sofp l = some p → cntAt l half.ents ≤ 1) (ht : NeedT half) : GoalOK s' half := by
  have plainN : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none → HoonMap.get s'.sofp e.o = none :=
    fun e he hn => by
      rcases fr.low e.o (hg.old e he) with h' | ⟨h', _⟩
      · rw [h']; exact hn
      · exact h'
  refine ⟨h0, hn, ⟨fun x hx => ?_, sanePair_of_cnt hc⟩, fun x hx => ?_, fun x hx => ?_, ht⟩
  · obtain ⟨e, he, x0, xn, hcase⟩ := hr x hx
    have G := hg.ents.1 e he
    rcases hcase with ⟨hpl, eo⟩ | ⟨p, p', hp, xlo, xhi, hp', po, pn, pl, nl⟩
    · have hn' := plainN e he hpl
      rw [eo]
      exact ⟨x0, xn, ⟨fun _ => (G.loop.plain hpl).keep fr.g.keep, fun sp hsp => by rw [hn'] at hsp; cases hsp⟩,
        fun sp hsp => by rw [hn'] at hsp; cases hsp⟩
    · obtain ⟨c, hc', hbc, _⟩ := G.loop.soft p hp
      obtain ⟨_, _, hbp⟩ := G.soft p hp
      refine ⟨x0, xn, ⟨fun hx' => (by rw [hp'] at hx'; cases hx'), fun sp hsp => ?_⟩, fun sp hsp => ?_⟩
      · rw [hp'] at hsp
        cases hsp
        exact ⟨c, by rw [fr.soft, po]; exact hc', hbc.keep fr.g.keep, pn⟩
      · rw [hp'] at hsp
        cases hsp
        exact ⟨pl, nl, by rw [po]; exact hbp.keep fr.g.keep⟩
  · obtain ⟨e, he, _, _, hcase⟩ := hr x hx
    rcases hcase with ⟨_, eo⟩ | ⟨p, p', _, _, xhi, _⟩
    · rw [eo]; exact Nat.lt_of_lt_of_le (hg.old e he) fr.g.keep.bo
    · exact xhi
  · obtain ⟨e, he, _, _, hcase⟩ := hr x hx
    rcases hcase with ⟨hpl, eo⟩ | ⟨p, p', hp, _, _, hp', po, _⟩
    · have hn' := plainN e he hpl
      unfold EntTag
      rw [eo]
      exact ⟨fun _ => ((hg.tag e he).1 hpl).keep fr.g.keep, fun q hq => by rw [hn'] at hq; cases hq⟩
    · refine ⟨fun hx' => (by rw [hp'] at hx'; cases hx'), fun q hq => ?_⟩
      rw [hp'] at hq
      cases hq
      rw [po]; exact ((hg.tag e he).2 p hp).keep fr.g.keep

/-- **`+split` keeps the clauses** (mono `|`): from a state with `Fresh` and a need with `GoalOK` it returns;
both halves have `GoalOK`; the halves share no soft label (`SoftApart`); only the soft labels of the entries of
the need are retired ((RETIRE)); an entry of a half is at a new label or at the label of an entry of the need
((ORIGIN)); the block made is `bo-gen` of the state before. -/
theorem splitLS_keeps {nex : NextL LS} {s : GenSf TM} (hf : Fresh s) (hg : GoalOK s nex.laz)
    (hth : ThOK s nex.th) :
    Ret (splitLS nex : CMS TM (Lazy LS × Lazy LS × Nat)) s (fun r s' => KeepsF s s' ∧ Fresh s' ∧
      GoalOK s' r.1 ∧ GoalOK s' r.2.1 ∧ SoftApart s' r.1.ents r.2.1.ents ∧ Retire s s' nex.laz.ents ∧
      Origin s s' nex.laz.ents r.1.ents ∧ Origin s s' nex.laz.ents r.2.1.ents ∧ r.2.2 = s.g.bo ∧
      Blk s'.g r.2.2 ∧ ApartT r.1 r.2.1 ∧ OriginW s.g.bo nex.laz.ents r.1.ents ∧
      OriginW s.g.bo nex.laz.ents r.2.1.ents ∧
      (∀ x ∈ lazRegs r.1 ++ lazRegs r.2.1, (s.g.re ≤ x ∧ x < s'.g.re) ∨ x ∈ lazRegs nex.laz) ∧
      HoonMap.get s'.sofp s.g.bo = none ∧ s.g.bo < s'.g.bo) := by
  unfold splitLS
  refine Ret.bind (Ret.liftS (emit_retB _ s.g hth.hop)) fun o s1 h1 => ?_
  obtain ⟨⟨k1, eo, eb, hbo⟩, hsoft1, hsofp1⟩ := h1
  subst eo
  have kl : KeepsL s s1 := ⟨k1, hsofp1, SoftHeads.of_eq (by rw [hsoft1])⟩
  have hg1 : GoalOK s1 nex.laz := hg.keepF kl.keepsM.keepsF fun e he p hp => by rw [hsofp1]; exact hp
  refine Ret.bind (splitLoopS_sharp hg1 eb).eqn fun r s2 h2 => ?_
  obtain ⟨h, t⟩ := r
  obtain ⟨⟨fr, h0, t0, hn, tn, hr, hc⟩, eqn⟩ := h2
  have hb2 : s1.g.bo ≤ s2.g.bo := fr.g.keep.bo
  have hb1 : s.g.bo ≤ s1.g.bo := k1.keep.bo
  obtain ⟨sm, m1, m2, m3, m4, m5⟩ := splitLoopS_tidy eqn
  have hT := halves_tidy (s := s) (s1 := sm) hg.tidy hg.old hg.regsLt (by omega) (Nat.le_trans k1.re m2)
    (m3.mono k1.re (Nat.le_refl _)) m4 m5
  have orig : ∀ x, x ∈ h.ents ∨ x ∈ t.ents → s.g.bo ≤ x.o ∨ ∃ e ∈ nex.laz.ents, e.o = x.o := fun x hx => by
    obtain ⟨e, he, _, _, hcase⟩ := hr x hx
    rcases hcase with ⟨_, eo⟩ | ⟨p, p', _, xlo, _⟩
    · exact Or.inr ⟨e, he, eo.symm⟩
    · exact Or.inl (by omega)
  refine Ret.pure ⟨⟨k1.trans fr.g, fun l hl p hp => ?_, SoftHeads.of_eq (by rw [fr.soft, hsoft1])⟩,
    fun l hl => ?_,
    goalOK_half (half := h) hg1 fr h0 hn (fun x hx => hr x (Or.inl hx)) (fun l p hp => by
      have hc' : cntAt l h.ents + cntAt l t.ents ≤ 1 := hc l p hp
      omega) hT.1,
    goalOK_half (half := t) hg1 fr t0 tn (fun x hx => hr x (Or.inr hx)) (fun l p hp => by
      have hc' : cntAt l h.ents + cntAt l t.ents ≤ 1 := hc l p hp
      omega) hT.2.1,
    fun x hx y hy eq => ?_, fun l p hp => ?_, fun x hx _ => orig x (Or.inl hx),
    fun x hx _ => orig x (Or.inr hx), rfl, eb.keep fr.g.keep, hT.2.2.1, hT.2.2.2.1, hT.2.2.2.2.1,
    hT.2.2.2.2.2, ?_, by omega⟩
  · rcases fr.low l (by omega) with h' | ⟨h', _⟩
    · rw [h', hsofp1] at hp; exact hp
    · rw [h'] at hp; cases hp
  · have hl2 : s2.g.bo ≤ l := hl
    exact ⟨by rw [fr.high l hl2, hsofp1]; exact (hf l (by omega)).1,
      by rw [fr.soft, hsoft1]; exact (hf l (by omega)).2.1,
      (k1.trans fr.g).keep.untag l (Or.inr hl2) (hf l (by omega)).2.2.1, (k1.trans fr.g).keep.term hf.term⟩
  · cases hq : HoonMap.get s2.sofp x.o with
    | none => rfl
    | some p =>
      exfalso
      have hc' : cntAt x.o h.ents + cntAt x.o t.ents ≤ 1 := hc x.o p hq
      have a : 0 < cntAt x.o h.ents := cntAt_pos hx rfl
      have b : 0 < cntAt x.o t.ents := cntAt_pos hy eq.symm
      omega
  · have hlt : l < s.g.bo := by
      rcases Nat.lt_or_ge l s.g.bo with h' | h'
      · exact h'
      · rw [(hf l h').1] at hp; cases hp
    rcases fr.low l (by omega) with h' | ⟨_, e, he, eo⟩
    · exact Or.inl (by rw [h', hsofp1]; exact hp)
    · exact Or.inr ⟨e, he, eo⟩
  · rcases fr.low s.g.bo (by omega) with h' | ⟨h', _⟩
    · rw [h', hsofp1]; exact (hf _ (Nat.le_refl _)).1
    · exact h'

/-! ## (REGS) of the halves of a sure need

For the cons (report 6.5): the two halves of `+split-need` together name every register once, and each register
is new or a register of the need.  So two needs made of the halves name no register in common, which is what
`+copy-need-make-ops` needs for the need it makes to name every register once. -/

/-- The registers of the need that `+must-at` hands back: each is new or a register of the need. -/
theorem mustAt_regs {h : Need} {o : Nat} {g : Gen TM} (hb : Blk g o) (hk : NeedOK g.re h) :
    Ret (mustAt o h : CM TM (Nat × Need)) g (fun r g' => KeepsR g g' ∧ NeedOK g'.re r.2 ∧
      ∀ x ∈ flattenNeed r.2, (g.re ≤ x ∧ x < g'.re) ∨ x ∈ flattenNeed h) := by
  cases h with
  | lax g0 r h1 t1 =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    refine Ret.bind (addOps_retRR (hb.keep k1.keep) _) fun _ g2 k2 => ?_
    have h2 := k2.re
    refine Ret.pure ⟨k1.trans k2, needOK_this (by omega), fun x hx => Or.inl ?_⟩
    simp [flattenNeed] at hx
    constructor <;> omega
  | none =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    refine Ret.pure ⟨k1, needOK_this (by omega), fun x hx => Or.inl ?_⟩
    simp [flattenNeed] at hx
    constructor <;> omega
  | this r => exact Ret.pure ⟨KeepsR.refl g, hk, fun x hx => Or.inr hx⟩
  | both r p q => exact Ret.pure ⟨KeepsR.refl g, hk, fun x hx => Or.inr hx⟩
  | pair p q =>
    refine Ret.bind (re_retN g) fun w g1 ⟨k1, ew, e1⟩ => ?_
    refine Ret.pure ⟨k1, ⟨?_, fun x hx => ?_⟩, fun x hx => ?_⟩
    · exact List.nodup_cons.2 ⟨fun hm => by have := hk.2 _ hm; omega, hk.1⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · omega
      · have := hk.2 x hx; omega
    · rcases List.mem_cons.1 hx with hx | hx
      · left; constructor <;> omega
      · exact Or.inr hx

/-- **(REGS) under `+split-need`**: the halves together name every register once, and each register of a half is
new or a register of the need. -/
theorem splitNeed_regs {ned : Need} {o : Nat} {g : Gen TM} (hb : Blk g o) (hk : NeedOK g.re ned) :
    Ret (splitNeed ned o : CM TM (Need × Need)) g (fun r g' => KeepsR g g' ∧
      (flattenNeed r.1 ++ flattenNeed r.2).Nodup ∧
      ∀ x ∈ flattenNeed r.1 ++ flattenNeed r.2, (g.re ≤ x ∧ x < g'.re) ∨ x ∈ flattenNeed ned) := by
  cases ned with
  | pair p q => exact Ret.pure ⟨KeepsR.refl g, hk.1, fun x hx => Or.inr hx⟩
  | none => exact Ret.pure ⟨KeepsR.refl g, by simp [flattenNeed], fun x hx => by simp [flattenNeed] at hx⟩
  | this r =>
    refine Ret.bind (re_retN g) fun h g1 ⟨k1, eh, e1⟩ => ?_
    refine Ret.bind (re_retN g1) fun t g2 ⟨k2, et, e2⟩ => ?_
    refine Ret.bind (addOps_retRR ((hb.keep k1.keep).keep k2.keep) _) fun _ g3 k3 => ?_
    have h3 := k3.re
    have hne : h ≠ t := by omega
    refine Ret.pure ⟨(k1.trans k2).trans k3, by simp [flattenNeed, hne], fun x hx => Or.inl ?_⟩
    simp [flattenNeed] at hx
    constructor <;> omega
  | both r h t =>
    have hnd := (List.nodup_cons.1 hk.1).2
    have hht : NeedOK g.re h ∧ NeedOK g.re t :=
      needOK_pair ⟨hnd, fun x hx => hk.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨_, _, hdis⟩ := List.nodup_append.1 hnd
    refine Ret.bind (mustAt_regs hb hht.1) fun hd g1 ⟨k1, n1, o1⟩ => ?_
    refine Ret.bind (mustAt_regs (hb.keep k1.keep) (hht.2.le k1.re)) fun tl g2 ⟨k2, n2, o2⟩ => ?_
    refine Ret.bind (addOps_retRR ((hb.keep k1.keep).keep k2.keep) _) fun _ g3 k3 => ?_
    have r1 := k1.re
    have r2 := k2.re
    have r3 := k3.re
    refine Ret.pure ⟨(k1.trans k2).trans k3, List.nodup_append.2 ⟨n1.1, n2.1, fun a ha b hb' eq => ?_⟩,
      fun x hx => ?_⟩
    · subst eq
      rcases o1 a ha with ⟨a1, a2⟩ | a1 <;> rcases o2 a hb' with ⟨b1, b2⟩ | b1
      · omega
      · have := hht.2.2 a b1; omega
      · have := hht.1.2 a a1; omega
      · exact hdis a a1 a b1 rfl
    · rcases List.mem_append.1 hx with hx | hx
      · rcases o1 x hx with ⟨a1, a2⟩ | a1
        · left; constructor <;> omega
        · right; exact List.mem_cons_of_mem _ (List.mem_append_left _ a1)
      · rcases o2 x hx with ⟨a1, a2⟩ | a1
        · left; constructor <;> omega
        · right; exact List.mem_cons_of_mem _ (List.mem_append_right _ a1)
  | lax g0 r h t =>
    have hnd := (List.nodup_cons.1 (List.nodup_cons.1 hk.1).2).2
    refine Ret.bind (addOps_retRR hb _) fun _ g1 k1 => ?_
    exact Ret.pure ⟨k1, hnd, fun x hx => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))⟩

end Formalization.SkaModel.Total
