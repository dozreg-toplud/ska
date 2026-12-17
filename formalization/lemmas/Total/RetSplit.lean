import lemmas.Total.RetRun
import lemmas.RunS.RunSoftGate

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
  generalize HoonSet.toList lok = l at h0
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

end Formalization.SkaModel.Total
