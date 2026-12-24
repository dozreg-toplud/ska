import lemmas.RunS.RunLaxOrd
import lemmas.Run.Model.Ska.CoerceLazy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+lax-open` (track RL2, the round of 2026-12-20, change (A)): the registers and the ops

`+lax-open` (Hoon line 6225; `laxOpen`, `laxOpenPath` of `Run/Model/Ska/CoerceLazy.lean`) opens the `%lax` needs
of the target of `+coerce-sure` that a kept look goes into while the function's need is plain cells.  Here the
laws that speak of the registers only, for the finish track and the totality track:

* `laxOpen_sub`: it makes no register (the registers of the opened need are registers of the need it is given,
  in their order);
* `laxOpen_noLax`: on a need with no `%lax` it leaves no `%lax` and makes no op;
* `laxOpen_regs`: its ops name registers of the need it is given.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

theorem flatten_consNeedL (a b : Need) : flattenNeed (consNeed a b) = flattenNeed a ++ flattenNeed b := by
  unfold consNeed
  split
  · rename_i h; rw [h.1, h.2]; rfl
  · rfl

theorem noLax_consNeedL {a b : Need} (ha : noLax a = true) (hb : noLax b = true) : noLax (consNeed a b) = true := by
  unfold consNeed
  split
  · rfl
  · simp [noLax, ha, hb]

/-- One look of `+lax-open` makes no register: the registers of the need it leaves are registers of the need it
is given, in their order. -/
theorem laxOpenPath_sub (ned tgt : Need) (axe : Nat) (lop : List Pole) :
    (flattenNeed (laxOpenPath ned tgt axe lop).1).Sublist (flattenNeed tgt) := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact List.Sublist.refl _
  | case2 p q g r h t axe lop _ _ kl ih =>
    show (flattenNeed (consNeed kl.1 t)).Sublist (g :: r :: (flattenNeed h ++ flattenNeed t))
    rw [flatten_consNeedL]
    exact ((ih.append (List.Sublist.refl _)).cons _).cons _
  | case3 p q g r h t axe lop _ _ kl ih =>
    show (flattenNeed (consNeed h kl.1)).Sublist (g :: r :: (flattenNeed h ++ flattenNeed t))
    rw [flatten_consNeedL]
    exact (((List.Sublist.refl _).append ih).cons _).cons _
  | case4 => exact List.Sublist.refl _
  | case5 p q tp tq axe lop _ _ kl ih =>
    show (flattenNeed (consNeed kl.1 tq)).Sublist (flattenNeed tp ++ flattenNeed tq)
    rw [flatten_consNeedL]
    exact ih.append (List.Sublist.refl _)
  | case6 p q tp tq axe lop _ _ kl ih =>
    show (flattenNeed (consNeed tp kl.1)).Sublist (flattenNeed tp ++ flattenNeed tq)
    rw [flatten_consNeedL]
    exact (List.Sublist.refl _).append ih
  | case7 => exact List.Sublist.refl _

/-- One look of `+lax-open` on a need with no `%lax`: no `%lax` after it, and no op. -/
theorem laxOpenPath_noLax (ned tgt : Need) (axe : Nat) (lop : List Pole) (hn : noLax tgt = true) :
    noLax (laxOpenPath ned tgt axe lop).1 = true ∧ (laxOpenPath ned tgt axe lop).2 = lop := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact ⟨hn, rfl⟩
  | case2 => simp [noLax] at hn
  | case3 => simp [noLax] at hn
  | case4 => exact ⟨hn, rfl⟩
  | case5 p q tp tq axe lop _ _ kl ih =>
    simp only [noLax, Bool.and_eq_true] at hn
    exact ⟨noLax_consNeedL (ih hn.1).1 hn.2, (ih hn.1).2⟩
  | case6 p q tp tq axe lop _ _ kl ih =>
    simp only [noLax, Bool.and_eq_true] at hn
    exact ⟨noLax_consNeedL hn.1 (ih hn.2).1, (ih hn.2).2⟩
  | case7 => exact ⟨hn, rfl⟩

theorem laxOpenFold_sub (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole),
    (flattenNeed (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1).Sublist (flattenNeed acc.1)
  | [], _ => List.Sublist.refl _
  | a :: l, acc => by
    rw [List.foldl_cons]
    exact (laxOpenFold_sub ned l _).trans (laxOpenPath_sub ned acc.1 a acc.2)

theorem laxOpenFold_noLax (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole), noLax acc.1 = true →
    noLax (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1 = true ∧
      (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2 = acc.2
  | [], _, h => ⟨h, rfl⟩
  | a :: l, acc, h => by
    rw [List.foldl_cons]
    obtain ⟨h1, h2⟩ := laxOpenPath_noLax ned acc.1 a acc.2 h
    obtain ⟨h3, h4⟩ := laxOpenFold_noLax ned l _ h1
    exact ⟨h3, h4.trans h2⟩

/-- **`+lax-open` makes no register**: the registers of the opened need are registers of the need of the entry,
in their order. -/
theorem laxOpen_sub (ned tgt : Need) (lok : List Nat) :
    (flattenNeed (laxOpen ned tgt lok).1).Sublist (flattenNeed tgt) := laxOpenFold_sub ned lok (tgt, [])

/-- **`+lax-open` of a need with no `%lax`**: no `%lax`, and no op. -/
theorem laxOpen_noLax (ned tgt : Need) (lok : List Nat) (hn : noLax tgt = true) :
    noLax (laxOpen ned tgt lok).1 = true ∧ (laxOpen ned tgt lok).2 = [] := laxOpenFold_noLax ned lok (tgt, []) hn

/-- One look of `+lax-open`: the ops it puts in front name registers of the need it is given. -/
theorem laxOpenPath_regs (ned tgt : Need) (axe : Nat) (lop : List Pole) (S : Nat → Prop)
    (hl : ∀ q ∈ lop, ∀ x ∈ Opt.poleRegs q, S x) (ht : ∀ x ∈ flattenNeed tgt, S x) :
    ∀ q ∈ (laxOpenPath ned tgt axe lop).2, ∀ x ∈ Opt.poleRegs q, S x := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact hl
  | case2 p q g r h t axe lop _ _ kl ih =>
    refine ih (fun q hq x hx => ?_) (fun x hx => ht x (by simp [flattenNeed, hx]))
    rcases List.mem_append.1 hq with hq | hq
    · simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        (simp only [Opt.poleRegs, List.mem_singleton] at hx; subst hx; exact ht _ (by simp [flattenNeed]))
    · exact hl q hq x hx
  | case3 p q g r h t axe lop _ _ kl ih =>
    refine ih (fun q hq x hx => ?_) (fun x hx => ht x (by simp [flattenNeed, hx]))
    rcases List.mem_append.1 hq with hq | hq
    · simp only [laxPartsOps, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;>
        (simp only [Opt.poleRegs, List.mem_singleton] at hx; subst hx; exact ht _ (by simp [flattenNeed]))
    · exact hl q hq x hx
  | case4 => exact hl
  | case5 p q tp tq axe lop _ _ kl ih => exact ih hl (fun x hx => ht x (by simp [flattenNeed, hx]))
  | case6 p q tp tq axe lop _ _ kl ih => exact ih hl (fun x hx => ht x (by simp [flattenNeed, hx]))
  | case7 => exact hl

theorem laxOpenFold_regs (ned : Need) (S : Nat → Prop) : ∀ (lok : List Nat) (acc : Need × List Pole),
    (∀ q ∈ acc.2, ∀ x ∈ Opt.poleRegs q, S x) → (∀ x ∈ flattenNeed acc.1, S x) →
    ∀ q ∈ (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).2, ∀ x ∈ Opt.poleRegs q, S x
  | [], _, h, _ => h
  | a :: l, acc, h, ht => by
    rw [List.foldl_cons]
    exact laxOpenFold_regs ned S l _ (laxOpenPath_regs ned acc.1 a acc.2 S h ht)
      (fun x hx => ht x ((laxOpenPath_sub ned acc.1 a acc.2).subset hx))

/-- **The ops of `+lax-open` name registers of the need of the entry.** -/
theorem laxOpen_regs (ned tgt : Need) (lok : List Nat) :
    ∀ q ∈ (laxOpen ned tgt lok).2, ∀ x ∈ Opt.poleRegs q, x ∈ flattenNeed tgt :=
  laxOpenFold_regs ned (· ∈ flattenNeed tgt) lok (tgt, []) (fun q hq => nomatch hq) (fun _ h => h)

end Formalization.SkaModel.RunSpec
