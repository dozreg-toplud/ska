import proofs.Total.ColCover
import proofs.Total.CoWhole
import proofs.Sound.Run.LaxOpen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+coerce-lazy` returns

`coerceLazyLS` (`proofs/Model/Ska/CoerceLazy.lean`; Hoon `++  coerce-lazy`, `++  coerce-sure`) meets the sure
need of the `next` and of every entry from the registers `ned` of the collapsed shape.  Its crash sites, and what
closes each:

* `?>  |(?=(~ sof) (soft-sane o sur))`: (SOFT-SANE) of `GateOK`;
* `+axe-in-less-cape` on the axis 0: (LOOK0); `+axe-in-need` on a `%lax`: the shape has none (`coerceLok_some`);
* `+sure-require-look`: `sureRequireLook_retY`;
* `?>  |(?=(~ sof) =(~ lop))`: the need of a soft entry has no `%lax` (`GateOK.soft`);
* `+add-ops`: the block of the label, or of the part of a soft label (`LoopOK`, `GateOK.soft`);
* the loop `sure-loop` (`sureLoopS_ret`): `%lax-in-a-shape` (the shape has none); `?>  ?=(^ up)`: the target wants
  something where the shape has nothing and no whole register is above: excluded when the shape is ABOVE the
  target in the order `LeO` (the hypothesis `le` of `LoopPre`, asked only while no whole register is above);
  `+kern-need` and the `%mov`s: the registers of the shape are not registers of the target; `+soft-ask`:
  `LoopOK`.

`Cover` is the one clause that this file does not derive from the state behind `+run`: the target of an entry (its
need with the looks that neither the cape nor the shape answers, `coerceLok`, `+look-ord`) is under the shape.
`proofs/Total/ColCover.lean` has the half on shapes.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## 1. Small facts -/

theorem flatten_fromPathT (ned : Need) : ∀ axe, flattenNeed (fromPath ned axe) = flattenNeed ned := by
  intro axe
  induction axe using Nat.strongRecOn with
  | _ axe ih =>
    rw [fromPath]
    split
    · rfl
    · have hm := mas_lt axe (by omega)
      split <;> simp [flattenNeed, ih _ hm]

theorem needToOrd_none {n : Need} (h : needToOrd n = NeedOrd.none) : n = Need.none := by
  cases n <;> simp [needToOrd] at h ⊢

/-- `+axe-in-need` is defined on a need with no `%lax`. -/
theorem axeInNeedL_some : ∀ (ned : Need) (axe : Nat), noLax ned = true → ∃ b, axeInNeedL axe ned = some b
  | Need.none, axe, _ => by rw [axeInNeedL]; split <;> exact ⟨_, rfl⟩
  | Need.this _, axe, _ => by rw [axeInNeedL]; split <;> exact ⟨_, rfl⟩
  | Need.lax _ _ _ _, axe, h => by simp [noLax] at h
  | Need.pair p q, axe, h => by
    simp only [noLax, Bool.and_eq_true] at h
    rw [axeInNeedL]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact axeInNeedL_some p _ h.1
      · exact axeInNeedL_some q _ h.2
  | Need.both _ p q, axe, h => by
    simp only [noLax, Bool.and_eq_true] at h
    rw [axeInNeedL]
    split
    · exact ⟨_, rfl⟩
    · split
      · exact axeInNeedL_some p _ h.1
      · exact axeInNeedL_some q _ h.2

/-- The gate of the fold of `coerceLok`. -/
def cokStep (less : Cape) (ned : Need) (acc : Option LS) (axe : Nat) : Option LS :=
  acc.bind fun s =>
    (axeInLessCape axe less).bind fun inLess =>
      if inLess then some s else
      if axe = 0 then Option.none else
      (axeInNeedL axe ned).map fun inNed => if inNed then s else HoonSet.put s axe

theorem coerceLok_eq (lok : LS) (less : Cape) (ned : Need) :
    coerceLok lok less ned = (looks lok).foldl (cokStep less ned) (some HoonSet.empty) := rfl

theorem cokFold_some (less : Cape) {ned : Need} (hn : noLax ned = true) : ∀ (l : List Nat) (acc : LS), 0 ∉ l →
    ∃ s, l.foldl (cokStep less ned) (some acc) = some s ∧
      ∀ y ∈ HoonSet.toList s, y ∈ HoonSet.toList acc ∨ y ∈ l
  | [], acc, _ => ⟨acc, rfl, fun y h => Or.inl h⟩
  | a :: r, acc, h => by
    have ha : a ≠ 0 := fun e => h (e ▸ List.mem_cons_self)
    obtain ⟨b, hb⟩ := axeInNeedL_some ned a hn
    have hstep : ∃ acc', cokStep less ned (some acc) a = some acc' ∧
        ∀ y ∈ HoonSet.toList acc', y ∈ HoonSet.toList acc ∨ y = a := by
      unfold cokStep axeInLessCape
      rw [ite_eq_right ha]
      by_cases c : axeInCape a less = true
      · exact ⟨acc, by simp [c], fun y hy => Or.inl hy⟩
      · cases b with
        | true => exact ⟨acc, by simp [c, ha, hb], fun y hy => Or.inl hy⟩
        | false =>
          refine ⟨HoonSet.put acc a, by simp [c, ha, hb], fun y hy => ?_⟩
          rcases (HoonSet.mem_put _ _ _).1 hy with e | e
          · exact Or.inr e
          · exact Or.inl e
    obtain ⟨acc', e1, m1⟩ := hstep
    rw [List.foldl_cons, e1]
    obtain ⟨s, hs, hm⟩ := cokFold_some less hn r acc' (fun h' => h (List.mem_cons_of_mem _ h'))
    refine ⟨s, hs, fun y hy => ?_⟩
    rcases hm y hy with h1 | h1
    · rcases m1 y h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr (h2 ▸ List.mem_cons_self)
    · exact Or.inr (List.mem_cons_of_mem _ h1)

/-- The looks of `+coerce-sure`: defined under (LOOK0) for a shape with no `%lax`, and looks of the entry. -/
theorem coerceLok_some {lok : LS} (less : Cape) {ned : Need} (hn : noLax ned = true)
    (h : 0 ∉ HoonSet.toList lok) :
    ∃ l, coerceLok lok less ned = some l ∧ ∀ y ∈ HoonSet.toList l, y ∈ HoonSet.toList lok := by
  obtain ⟨s, hs, hm⟩ := cokFold_some less hn (looks lok) (HoonSet.empty : LS)
    (fun e => h ((mem_looks _ _).1 e))
  refine ⟨s, by rw [coerceLok_eq]; exact hs, fun y hy => ?_⟩
  rcases hm y hy with h1 | h1
  · exact absurd h1 (HoonSet.mem_empty y)
  · exact (mem_looks _ _).1 h1

/-! ## 2. The loop `sure-loop` -/

/-- `+kern-need` from a register that the target does not hold, and the ops into a block. -/
theorem kernAdd_ret {o r : Nat} {tgt : Need} {s : GenSf TM} (hb : Blk s.g o) (hr : r < s.g.re)
    (hn : r ∉ flattenNeed tgt) (ht : ∀ x ∈ flattenNeed tgt, x < s.g.re) :
    Ret (Comp.liftS (do let ops ← kernNeed r tgt; addOps o ops) : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  refine Ret.liftL ?_
  unfold RetR
  exact Ret.bind (kernNeed_ret hr hn ht) fun ops g1 h1 =>
    (addOps_retRR (hb.keep h1.keepsR.keep) ops).mono fun _ _ h2 => h1.keepsR.trans h2

/-- What the loop `sure-loop` needs at a state: the label and its block, the registers, and, while no whole
register is above (`up` is `~`), the shape above the target. -/
structure LoopPre (s : GenSf TM) (o blk : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (x : Nat)
    (nd tgt : Need) : Prop where
  hsof : HoonMap.get s.sofp o = sof
  hblk : Blk s.g blk
  hloop : LoopOK s o
  hx : x ≠ 0
  hup : ∀ u, up = some u → u.2.2 ≠ 0 ∧ u.1 < s.g.re ∧ u.1 ∉ flattenNeed tgt
  hnolax : noLax nd = true
  hle : up = none → LeO (needToOrd tgt) (needToOrd nd)
  hnd : ∀ r ∈ flattenNeed nd, r < s.g.re ∧ r ∉ flattenNeed tgt
  htgt : ∀ r ∈ flattenNeed tgt, r < s.g.re

/-- The step down: to a part of the shape and a part of the target, at a later state. -/
theorem LoopPre.sub {s s' : GenSf TM} {o blk : Nat} {sof : Option SoftPart} {up up' : Option (Nat × Nat × Nat)}
    {x x' : Nat} {nd tgt nd' tgt' : Need} (h : LoopPre s o blk sof up x nd tgt) (k : KeepsL s s') (hx : x' ≠ 0)
    (hnd : ∀ r ∈ flattenNeed nd', r ∈ flattenNeed nd) (htg : ∀ r ∈ flattenNeed tgt', r ∈ flattenNeed tgt)
    (hnl : noLax nd' = true)
    (hup : ∀ u, up' = some u → u.2.2 ≠ 0 ∧ (u.1 ∈ flattenNeed nd ∨ ∃ u0, up = some u0 ∧ u0.1 = u.1))
    (hle : up' = none → up = none ∧ (LeO (needToOrd tgt) (needToOrd nd) → LeO (needToOrd tgt') (needToOrd nd'))) :
    LoopPre s' o blk sof up' x' nd' tgt' where
  hsof := by rw [k.sofp]; exact h.hsof
  hblk := h.hblk.keep k.g.keep
  hloop := h.hloop.keep k
  hx := hx
  hup := fun u hu => by
    obtain ⟨h1, h2⟩ := hup u hu
    refine ⟨h1, ?_⟩
    rcases h2 with h2 | ⟨u0, e0, e1⟩
    · exact ⟨Nat.lt_of_lt_of_le (h.hnd _ h2).1 k.g.re, fun c => (h.hnd _ h2).2 (htg _ c)⟩
    · rw [← e1]
      exact ⟨Nat.lt_of_lt_of_le (h.hup u0 e0).2.1 k.g.re, fun c => (h.hup u0 e0).2.2 (htg _ c)⟩
  hnolax := hnl
  hle := fun hu => (hle hu).2 (h.hle (hle hu).1)
  hnd := fun r hr => ⟨Nat.lt_of_lt_of_le (h.hnd _ (hnd r hr)).1 k.g.re, fun c => (h.hnd _ (hnd r hr)).2 (htg _ c)⟩
  htgt := fun r hr => Nat.lt_of_lt_of_le (h.htgt _ (htg r hr)) k.g.re

theorem xDown_ne (sof : Option SoftPart) {x : Nat} (hx : x ≠ 0) (k : Nat) (hk : k = 2 ∨ k = 3) :
    xDown sof x k ≠ 0 := by
  unfold xDown
  cases sof with
  | none => exact Nat.one_ne_zero
  | some _ =>
    rcases hk with rfl | rfl
    · show Hoon.pegF x 2 ≠ 0
      rw [pegF_two]; omega
    · show Hoon.pegF x 3 ≠ 0
      rw [pegF_three]; omega

theorem upDown_some {up : Option (Nat × Nat × Nat)} {k : Nat} {u : Nat × Nat × Nat} (h : upDownS up k = some u) :
    ∃ u0, up = some u0 ∧ u0.1 = u.1 ∧ u0.2.2 = u.2.2 := by
  unfold upDownS at h
  cases up with
  | none => cases h
  | some u0 => cases h; exact ⟨u0, rfl, rfl, rfl⟩

theorem upDown_none {up : Option (Nat × Nat × Nat)} {k : Nat} (h : upDownS up k = none) : up = none := by
  unfold upDownS at h
  cases up with
  | none => rfl
  | some u0 => cases h

/-- `sure-loop` at a `%none` of the shape, or at a cell of it under a target that wants the noun whole. -/
theorem sureNoneS_ret {o blk : Nat} {sof : Option SoftPart} {up : Option (Nat × Nat × Nat)} {x : Nat} {nd tgt : Need}
    {s : GenSf TM} (h : LoopPre s o blk sof up x nd tgt)
    (hu : tgt ≠ Need.none → up ≠ none) :
    Ret (sureNoneS o sof up tgt : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold sureNoneS
  by_cases ht : tgt = Need.none
  · rw [ite_eq_left ht]; exact Ret.pure (KeepsL.refl s)
  · rw [ite_eq_right ht]
    cases hup : up with
    | none => exact absurd hup (hu ht)
    | some u =>
      obtain ⟨r, a, pos⟩ := u
      obtain ⟨hpos, hr, hn⟩ := h.hup _ hup
      dsimp only
      cases hs : sof with
      | some p =>
        obtain ⟨c, hc, -, hp⟩ := h.hloop.soft p (by rw [h.hsof, hs])
        exact softAsk_ret (by rw [h.hsof, hs]) hc hpos hp
      | none =>
        exact kernAdd_ret (h.hloop.plain (by rw [h.hsof, hs])) hr (by rw [flatten_fromPathT]; exact hn)
          (by rw [flatten_fromPathT]; exact h.htgt)

/-- **The loop `sure-loop` of `+coerce-sure` returns.** -/
theorem sureLoopS_ret {o blk : Nat} {sof : Option SoftPart} : ∀ (nd : Need) (up : Option (Nat × Nat × Nat)) (x : Nat)
    (tgt : Need) (s : GenSf TM), LoopPre s o blk sof up x nd tgt →
    Ret (sureLoopS o blk sof up x nd tgt : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  intro nd
  induction nd with
  | none =>
    intro up x tgt s h
    simp only [sureLoopS]
    refine sureNoneS_ret h fun ht hu => ht (needToOrd_none (leO_of_none (h.hle hu)))
  | lax g r hh t _ _ => intro up x tgt s h; exact absurd h.hnolax (by simp [noLax])
  | this r =>
    intro up x tgt s h
    simp only [sureLoopS]
    have hr := h.hnd r (by simp [flattenNeed])
    cases hs : sof with
    | some p =>
      obtain ⟨c, hc, -, hp⟩ := h.hloop.soft p (by rw [h.hsof, hs])
      exact softAsk_ret (by rw [h.hsof, hs]) hc h.hx hp
    | none => exact kernAdd_ret (h.hloop.plain (by rw [h.hsof, hs])) hr.1 hr.2 h.htgt
  | pair p q ihp ihq =>
    intro up x tgt s h
    have hnl : noLax p = true ∧ noLax q = true := by simpa [noLax] using h.hnolax
    have hupd : ∀ (k : Nat) (u : Nat × Nat × Nat), upDownS up k = some u →
        u.2.2 ≠ 0 ∧ (u.1 ∈ flattenNeed (Need.pair p q) ∨ ∃ u0, up = some u0 ∧ u0.1 = u.1) := by
      intro k u hu
      obtain ⟨u0, e0, e1, e2⟩ := upDown_some hu
      exact ⟨by rw [← e2]; exact (h.hup u0 e0).1, Or.inr ⟨u0, e0, e1⟩⟩
    cases tgt with
    | none => simp only [sureLoopS]; exact Ret.pure (KeepsL.refl s)
    | this d =>
      simp only [sureLoopS]
      refine sureNoneS_ret h fun _ hu => ?_
      have := h.hle hu
      simp [needToOrd, LeO] at this
    | both d th tt =>
      simp only [sureLoopS]
      refine sureNoneS_ret h fun _ hu => ?_
      have := h.hle hu
      simp [needToOrd, LeO] at this
    | lax gg d th tt =>
      simp only [sureLoopS]
      refine Ret.bind (Ret.liftL (addOps_retRR h.hblk _)) fun _ s0 k0 => ?_
      refine Ret.bind (ihp _ _ th s0 (h.sub k0 (xDown_ne sof h.hx 2 (Or.inl rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.1 (hupd 2)
        (fun hu => ⟨upDown_none hu, fun hle => by simp only [needToOrd, LeO] at hle; exact hle.1⟩)))
        fun _ s1 k1 => ?_
      exact (ihq _ _ tt s1 (h.sub (k0.trans k1) (xDown_ne sof h.hx 3 (Or.inr rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.2 (hupd 3)
        (fun hu => ⟨upDown_none hu, fun hle => by simp only [needToOrd, LeO] at hle; exact hle.2⟩))).mono
        fun _ _ k2 => (k0.trans k1).trans k2
    | pair tp tq =>
      simp only [sureLoopS]
      refine Ret.bind (ihp _ _ tp s (h.sub (KeepsL.refl s) (xDown_ne sof h.hx 2 (Or.inl rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.1 (hupd 2)
        (fun hu => ⟨upDown_none hu, fun hle => by simp only [needToOrd, LeO] at hle; exact hle.1⟩)))
        fun _ s1 k1 => ?_
      exact (ihq _ _ tq s1 (h.sub k1 (xDown_ne sof h.hx 3 (Or.inr rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.2 (hupd 3)
        (fun hu => ⟨upDown_none hu, fun hle => by simp only [needToOrd, LeO] at hle; exact hle.2⟩))).mono
        fun _ _ k2 => k1.trans k2
  | both r hh t ihh iht =>
    intro up x tgt s h
    have hnl : noLax hh = true ∧ noLax t = true := by simpa [noLax] using h.hnolax
    have hr := h.hnd r (by simp [flattenNeed])
    have hupn : ∀ (k : Nat) (u : Nat × Nat × Nat), (some (r, k, x) : Option (Nat × Nat × Nat)) = some u →
        u.2.2 ≠ 0 ∧ (u.1 ∈ flattenNeed (Need.both r hh t) ∨ ∃ u0, up = some u0 ∧ u0.1 = u.1) := by
      intro k u hu
      cases hu
      exact ⟨h.hx, Or.inl (by simp [flattenNeed])⟩
    cases tgt with
    | none => simp only [sureLoopS]; exact Ret.pure (KeepsL.refl s)
    | this d =>
      simp only [sureLoopS]
      rw [ite_eq_right (fun e => hr.2 (by simp [flattenNeed, e]))]
      exact Ret.liftL (addOps_retRR h.hblk _)
    | lax gg d th tt =>
      simp only [sureLoopS]
      exact Ret.liftL (addOps_retRR h.hblk _)
    | pair tp tq =>
      simp only [sureLoopS]
      by_cases haw : askWhole sof hh t tp tq = true
      · rw [ite_eq_left haw]
        cases hs : sof with
        | none => rw [hs] at haw; simp [askWhole] at haw
        | some sp =>
          obtain ⟨c, hc, -, hp⟩ := h.hloop.soft sp (by rw [h.hsof, hs])
          exact softAsk_ret (by rw [h.hsof, hs]) hc h.hx hp
      rw [ite_eq_right haw]
      refine Ret.bind (ihh _ _ tp s (h.sub (KeepsL.refl s) (xDown_ne sof h.hx 2 (Or.inl rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.1 (hupn 2)
        (fun hu => by cases hu))) fun _ s1 k1 => ?_
      exact (iht _ _ tq s1 (h.sub k1 (xDown_ne sof h.hx 3 (Or.inr rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.2 (hupn 3)
        (fun hu => by cases hu))).mono fun _ _ k2 => k1.trans k2
    | both d th tt =>
      simp only [sureLoopS]
      rw [ite_eq_right (fun e => hr.2 (by simp [flattenNeed, e]))]
      by_cases haw : askWhole sof hh t th tt = true
      · rw [ite_eq_left haw]
        cases hs : sof with
        | none => rw [hs] at haw; simp [askWhole] at haw
        | some sp =>
          obtain ⟨c, hc, -, hp⟩ := h.hloop.soft sp (by rw [h.hsof, hs])
          exact softAsk_ret (by rw [h.hsof, hs]) hc h.hx hp
      rw [ite_eq_right haw]
      refine Ret.bind (Ret.liftL (addOps_retRR h.hblk _)) fun _ s0 k0 => ?_
      refine Ret.bind (ihh _ _ th s0 (h.sub k0 (xDown_ne sof h.hx 2 (Or.inl rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.1 (hupn 2)
        (fun hu => by cases hu))) fun _ s1 k1 => ?_
      exact (iht _ _ tt s1 (h.sub (k0.trans k1) (xDown_ne sof h.hx 3 (Or.inr rfl))
        (fun r hr => by simp [flattenNeed, hr]) (fun r hr => by simp [flattenNeed, hr]) hnl.2 (hupn 3)
        (fun hu => by cases hu))).mono fun _ _ k2 => (k0.trans k1).trans k2

/-! ## 3.  `+lax-open`: the registers and the ops

The laws are in `proofs/Sound/Run/LaxOpen.lean` (`laxOpen_sub`, `laxOpen_noLax`). -/

/-! ## 4. `+coerce-sure` and `+coerce-lazy` -/

/-- **(COVER)** of one sure need under the registers `ned` of the collapsed shape, for a bell that knows `less`: the
need, opened by `+lax-open` along the looks that neither the cape nor the shape answers and with those looks, is met
from the shape, a cell of the shape that can be consed counting as its noun whole (`LeH`, `WholeOrd.lean`). -/
def Cover (less : Cape) (ned : Need) (sur : Sure LS) : Prop :=
  ∀ l : LS, coerceLok sur.lok less ned = some l →
    ∀ t, lookOrd (needToOrd (laxOpen ned sur.ned (looks l)).1) l = some t → LeH t (needToOrd ned)

/-- What `+coerce-sure` needs of the registers of the shape, for the need `sur`: no `%lax`, defined registers
that are no registers of `sur`, and (COVER). -/
structure CoShape (s : GenSf TM) (less : Cape) (ned : Need) (sur : Sure LS) : Prop where
  nolax : noLax ned = true
  regs : ∀ r ∈ flattenNeed ned, r < s.g.re ∧ r ∉ flattenNeed sur.ned
  cover : Cover less ned sur

theorem CoShape.keep {s s' : GenSf TM} {less : Cape} {ned : Need} {sur : Sure LS} (h : CoShape s less ned sur)
    (k : KeepsL s s') : CoShape s' less ned sur :=
  ⟨h.nolax, fun r hr => ⟨Nat.lt_of_lt_of_le (h.regs r hr).1 k.g.re, (h.regs r hr).2⟩, h.cover⟩

/-- **What `+coerce-sure` hands back** at the label `o`, for the shape `ned`: the state is kept; the need has no
`%lax`, its registers are those of `ned` and new ones, its shape is that of `ned` with a `%both` at the cells
that were consed; and conses are handed back only at a block that is no soft label. -/
structure SureOut (s s' : GenSf TM) (o : Nat) (ned bot : Need) (kon : List Pole) : Prop where
  keeps : KeepsL s s'
  nolax : noLax bot = true
  regs : ∀ r ∈ flattenNeed bot, r ∈ flattenNeed ned ∨ (s.g.re ≤ r ∧ r < s'.g.re)
  up : BothUp (needToOrd ned) (needToOrd bot)
  plain : kon ≠ [] → HoonMap.get s.sofp o = none

/-- From a later state of the same arm. -/
theorem SureOut.from {s s2 s' : GenSf TM} {o : Nat} {ned bot : Need} {kon : List Pole}
    (h : SureOut s2 s' o ned bot kon) (k : KeepsL s s2) : SureOut s s' o ned bot kon :=
  ⟨k.trans h.keeps, h.nolax, fun r hr => (h.regs r hr).imp id fun c => ⟨Nat.le_trans k.g.re c.1, c.2⟩, h.up,
    fun hk => by rw [← k.sofp]; exact h.plain hk⟩

/-- **The end of `+coerce-sure` returns**: `+whole-pre` under a target that is met from the shape with conses,
`sure-loop` on the need that `+whole-pre` hands back (above the target in master's order, so that
`?>  ?=(^ up)` is not met), and the conses: handed back at a block, or to the head block of the call at a soft
label (the head is a block: `LoopOK.soft`). -/
theorem sureTail_ret {s2 : GenSf TM} {o blk : Nat} {sof : Option SoftPart} {ned tgt : Need}
    (hsof : HoonMap.get s2.sofp o = sof) (hblk : Blk s2.g blk) (hloop : LoopOK s2 o)
    (hnl : noLax ned = true) (hle : LeH (needToOrd tgt) (needToOrd ned))
    (hnd : ∀ r ∈ flattenNeed ned, r < s2.g.re ∧ r ∉ flattenNeed tgt)
    (htgt : ∀ r ∈ flattenNeed tgt, r < s2.g.re) :
    Ret (do
      let (bot, kon) ← Comp.liftS (wholePre ned tgt [])
      sureLoopS o blk sof Option.none 1 bot tgt
      coerceKon sof ned bot kon : CMS TM (Need × List Pole)) s2
      (fun x s' => SureOut s2 s' o ned x.1 x.2) := by
  have hpre := wholePre_ret ned tgt [] s2.g hnl hle
  refine Ret.bind (Ret.liftLG (hpre.mono fun x g' h => ⟨h.only.keepsR, h⟩)) fun x s3 h3 => ?_
  obtain ⟨bot, kon⟩ := x
  obtain ⟨k3, o3⟩ := h3
  have o3' : PreOut s2.g s3.g ned tgt bot := o3
  have hreg3 : ∀ r ∈ flattenNeed bot, r ∈ flattenNeed ned ∨ (s2.g.re ≤ r ∧ r < s3.g.re) := o3'.regs
  have hpre3 : LoopPre s3 o blk sof none 1 bot tgt :=
    { hsof := by rw [k3.sofp]; exact hsof
      hblk := hblk.keep k3.g.keep
      hloop := hloop.keep k3
      hx := Nat.one_ne_zero
      hup := fun u hu => by cases hu
      hnolax := o3'.nolax
      hle := fun _ => o3'.le
      hnd := fun r hr => by
        rcases hreg3 r hr with c | c
        · exact ⟨Nat.lt_of_lt_of_le (hnd r c).1 k3.g.re, (hnd r c).2⟩
        · exact ⟨c.2, fun hin => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (htgt r hin) c.1)⟩
      htgt := fun r hr => Nat.lt_of_lt_of_le (htgt r hr) k3.g.re }
  refine Ret.bind (sureLoopS_ret bot none 1 tgt s3 hpre3) fun _ s4 k4 => ?_
  have k34 := k3.trans k4
  have hreg4 : ∀ r ∈ flattenNeed bot, r ∈ flattenNeed ned ∨ (s2.g.re ≤ r ∧ r < s4.g.re) := fun r hr =>
    (hreg3 r hr).imp id fun c => ⟨c.1, Nat.lt_of_lt_of_le c.2 k4.g.re⟩
  unfold coerceKon
  refine Ret.bind (P := fun a s' => s4 = a ∧ s4 = s') ⟨s4, s4, rfl, rfl, rfl⟩ fun a s' e => ?_
  obtain ⟨rfl, rfl⟩ := e
  by_cases hk : (kon.isEmpty || s4.g.drop) = true
  · rw [ite_eq_left hk]
    exact Ret.pure ⟨k34, hnl, fun r hr => Or.inl hr, BothUp.refl _, fun h => (h rfl).elim⟩
  · rw [ite_eq_right hk]
    cases hs : sof with
    | none => exact Ret.pure ⟨k34, o3'.nolax, hreg4, o3'.up, fun _ => by rw [hsof, hs]⟩
    | some sp =>
      obtain ⟨c, hc, hb, -⟩ := (hloop.keep k34).soft sp (by rw [k34.sofp, hsof, hs])
      refine Ret.bind (P := fun h s' => c.head = h ∧ s4 = s') ⟨c.head, s4, by simp [softHead, hc], rfl, rfl⟩
        fun h s' e => ?_
      obtain ⟨rfl, rfl⟩ := e
      refine Ret.bind (Ret.liftL (addOps_retRR hb kon)) fun _ s5 k5 => ?_
      exact Ret.pure ⟨k34.trans k5, hnl, fun r hr => Or.inl hr, BothUp.refl _, fun h => (h rfl).elim⟩

/-- **`+coerce-sure` returns** at a label with `GateOK`, for a shape with `CoShape`, and hands back a need and
conses with `SureOut`. -/
theorem coerceLazyS_ret {s : GenSf TM} {o : Nat} {sur : Sure LS} {less : Cape} {ned : Need}
    (hg : GateOK s o sur) (hs : CoShape s less ned sur) :
    Ret (coerceLazyS ned o sur less : CMS TM (Need × List Pole)) s
      (fun x s' => SureOut s s' o ned x.1 x.2) := by
  obtain ⟨l, hl, hsub⟩ := coerceLok_some less hs.nolax hg.look
  have h0 : Look0 (⟨sur.ned, l⟩ : Sure LS) := fun c => hg.look (hsub 0 c)
  have hlokR : Ret (Comp.liftS (fun g => (coerceLok sur.lok less ned).map fun l => (l, g) : CM TM LS) : CMS TM LS) s
      (fun l' s' => l' = l ∧ s' = s) := ⟨l, s, by simp [Comp.liftS, hl], rfl, rfl⟩
  unfold coerceLazyS
  refine Ret.bind (sofpGet_ret o s) fun sof s0 h0' => ?_
  obtain ⟨rfl, rfl⟩ := h0'
  cases hsf : HoonMap.get s.sofp o with
  | none =>
    refine Ret.bind (P := fun b s' => b = true ∧ s = s') ⟨true, s, rfl, rfl, rfl⟩ fun b s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    show Ret (ite _ crashS _) s _
    rw [ite_eq_right (by simp)]
    refine Ret.bind hlokR fun l' s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    have hsb := laxOpen_sub ned sur.ned (looks l')
    cases hop : laxOpen ned sur.ned (looks l') with
    | mk opn pre =>
    rw [hop] at hsb
    have hregs : NeedOK _ opn := ⟨hg.regs.1.sublist hsb, fun x hx => hg.regs.2 x (hsb.subset hx)⟩
    refine Ret.bind (sureRequireLook_retY (sur := ⟨opn, l'⟩) h0 hregs) fun nl s1 h1 => ?_
    obtain ⟨tgt, lop⟩ := nl
    obtain ⟨k1, -, hreg, hord⟩ := h1
    show Ret (ite _ crashS _) s1 _
    rw [ite_eq_right (by simp)]
    have hb1 : Blk s1.g o := (hg.loop.plain hsf).keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hb1 _)) fun _ s2 k2 => ?_
    have k12 := k1.trans k2
    refine (sureTail_ret (ned := ned) (tgt := tgt) (by rw [k12.sofp]; exact hsf) (hb1.keep k2.g.keep)
      (hg.loop.keep k12) hs.nolax (hs.cover l' hl (needToOrd tgt) (by rw [hop]; exact hord))
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hs.regs r hr).1 k12.g.re, fun c => by
        rcases hreg r c with c1 | c1
        · exact (hs.regs r hr).2 (hsb.subset c1)
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs.regs r hr).1 c1.1)⟩)
      (fun r hr => by
        rcases hreg r hr with c1 | c1
        · exact Nat.lt_of_lt_of_le (hg.regs.2 r (hsb.subset c1)) k12.g.re
        · exact Nat.lt_of_lt_of_le c1.2 k2.g.re)).mono fun _ _ h => h.from k12
  | some sp =>
    obtain ⟨hlook, hnl, hbsp⟩ := hg.soft sp hsf
    refine Ret.bind (P := fun b s' => b = true ∧ s = s')
      ⟨true, s, by simp [softSane, hsf, hlook], rfl, rfl⟩ fun b s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    show Ret (ite _ crashS _) s _
    rw [ite_eq_right (by simp)]
    refine Ret.bind hlokR fun l' s0 e0 => ?_
    obtain ⟨rfl, rfl⟩ := e0
    have hsb := laxOpen_sub ned sur.ned (looks l')
    have hnx := laxOpen_noLax ned sur.ned (looks l') hnl
    cases hop : laxOpen ned sur.ned (looks l') with
    | mk opn pre =>
    rw [hop] at hsb hnx
    obtain ⟨hnlo, hpre⟩ := hnx
    have hpre' : pre = [] := hpre
    subst hpre'
    have hregs : NeedOK _ opn := ⟨hg.regs.1.sublist hsb, fun x hx => hg.regs.2 x (hsb.subset hx)⟩
    refine Ret.bind (sureRequireLook_retY (sur := ⟨opn, l'⟩) h0 hregs) fun nl s1 h1 => ?_
    obtain ⟨tgt, lop⟩ := nl
    obtain ⟨k1, hlop, hreg, hord⟩ := h1
    have hlop' : lop = [] := hlop hnlo
    subst hlop'
    show Ret (ite _ crashS _) s1 _
    rw [ite_eq_right (by simp)]
    have hb1 : Blk s1.g sp.o := hbsp.keep k1.g.keep
    refine Ret.bind (Ret.liftL (addOps_retRR hb1 _)) fun _ s2 k2 => ?_
    have k12 := k1.trans k2
    refine (sureTail_ret (ned := ned) (tgt := tgt) (by rw [k12.sofp]; exact hsf) (hb1.keep k2.g.keep)
      (hg.loop.keep k12) hs.nolax (hs.cover l' hl (needToOrd tgt) (by rw [hop]; exact hord))
      (fun r hr => ⟨Nat.lt_of_lt_of_le (hs.regs r hr).1 k12.g.re, fun c => by
        rcases hreg r c with c1 | c1
        · exact (hs.regs r hr).2 (hsb.subset c1)
        · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hs.regs r hr).1 c1.1)⟩)
      (fun r hr => by
        rcases hreg r hr with c1 | c1
        · exact Nat.lt_of_lt_of_le (hg.regs.2 r (hsb.subset c1)) k12.g.re
        · exact Nat.lt_of_lt_of_le c1.2 k2.g.re)).mono fun _ _ h => h.from k12

/-- The conses that `+coerce-sure` handed back go to the front of the block: with conses the label is no soft
label, and its block is there. -/
theorem konAdd_ret {s : GenSf TM} {o : Nat} {kon : List Pole} (hl : LoopOK s o)
    (hp : kon ≠ [] → HoonMap.get s.sofp o = none) :
    Ret (konAdd o kon : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold konAdd
  cases kon with
  | nil =>
    simp only [List.isEmpty_nil, ite_true]
    exact Ret.pure (KeepsL.refl s)
  | cons a l =>
    rw [ite_eq_right (by simp)]
    exact Ret.liftL (addOps_retRR (hl.plain (hp (by simp))) _)

/-- **The gate of the walk over the entries returns**: `+coerce-sure` at the entry, and its conses to the front
of the block of the entry. -/
theorem coerceEntS_ret {s : GenSf TM} {o : Nat} {sur : Sure LS} {less : Cape} {ned : Need}
    (hg : GateOK s o sur) (hs : CoShape s less ned sur) :
    Ret (coerceEntS ned less o sur : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold coerceEntS
  refine Ret.bind (coerceLazyS_ret hg hs) fun x s1 h1 => ?_
  obtain ⟨bot, kon⟩ := x
  have h1' : SureOut s s1 o ned bot kon := h1
  exact (konAdd_ret (hg.loop.keep h1'.keeps) (fun hk => by rw [h1'.keeps.sofp]; exact h1'.plain hk)).mono
    fun _ _ k2 => h1'.keeps.trans k2

/-- The walk of `+coerce-lazy` over the entries returns. -/
theorem walkEntsCoerce_ret {less : Cape} {ned : Need} : ∀ (es : List (LazyEnt LS)) (s : GenSf TM),
    (∀ e ∈ es, GateOK s e.o e.sure) → (∀ e ∈ es, CoShape s less ned e.sure) →
    Ret (walkEntsS (coerceEntS ned less) es : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  intro es
  induction es with
  | nil => intro s _ _; exact Ret.pure (KeepsL.refl s)
  | cons e r ih =>
    intro s hg hs
    simp only [walkEntsS]
    refine Ret.bind (coerceEntS_ret (hg e List.mem_cons_self) (hs e List.mem_cons_self)) fun _ s1 k1 => ?_
    exact (ih s1 (fun e' he' => (hg e' (List.mem_cons_of_mem _ he')).keep k1.keepsM
        (fun hn => by rw [k1.sofp] at hn; exact hn))
      (fun e' he' => (hs e' (List.mem_cons_of_mem _ he')).keep k1)).mono fun _ _ k2 => k1.trans k2

/-- **`+coerce-lazy` returns**: `GateOK` and `CoShape` at the block of the `next`, and at every entry `GateOK`
and `CoShape` for the need that the block of the sure need hands on: the shape `ned` with a `%both` at the cells
that block consed, whose registers are those of `ned` and new ones. -/
theorem coerceLazyLS_ret {s : GenSf TM} {o : Nat} {laz : Lazy LS} {less : Cape} {ned : Need}
    (hg : GateOK s o laz.sure) (hs : CoShape s less ned laz.sure)
    (hge : ∀ e ∈ laz.ents, GateOK s e.o e.sure)
    (hse : ∀ e ∈ laz.ents, ∀ (s' : GenSf TM) (ned' : Need), KeepsL s s' → noLax ned' = true →
      (∀ r ∈ flattenNeed ned', r ∈ flattenNeed ned ∨ (s.g.re ≤ r ∧ r < s'.g.re)) →
      BothUp (needToOrd ned) (needToOrd ned') → CoShape s' less ned' e.sure) :
    Ret (coerceLazyLS ned less o laz : CMS TM Unit) s (fun _ s' => KeepsL s s') := by
  unfold coerceLazyLS
  refine Ret.bind (coerceLazyS_ret hg hs) fun x s1 h1 => ?_
  obtain ⟨ned1, kon⟩ := x
  have h1' : SureOut s s1 o ned ned1 kon := h1
  have k1 := h1'.keeps
  refine Ret.bind (walkEntsCoerce_ret laz.ents s1
    (fun e he => (hge e he).keep k1.keepsM (fun hn => by rw [k1.sofp] at hn; exact hn))
    (fun e he => hse e he s1 ned1 k1 h1'.nolax h1'.regs h1'.up)) fun _ s2 k2 => ?_
  exact (konAdd_ret (hg.loop.keep (k1.trans k2))
    (fun hk => by rw [(k1.trans k2).sofp]; exact h1'.plain hk)).mono fun _ _ k3 => (k1.trans k2).trans k3

end Formalization.SkaModel.Total
