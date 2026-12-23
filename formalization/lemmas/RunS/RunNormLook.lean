import lemmas.RunS.RunLook
import lemmas.RunS.LaxOpen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+sure-require-look`, `+lax-open` and `+from-sure` keep the normal form of a need

MOVED HERE VERBATIM on 2026-12-23 (track RN1, run 44) from two files of track FIN, whose texts and proofs these
are: section 1 from `lemmas/Fin/FinPre.lean` (FIN run four, 2026-12-20), section 2 from
`lemmas/Fin/FinReqNorm.lean` (FIN run twenty-two, 2026-12-23).  No statement and no proof is changed.  Reason of
the move: the walk of `+run` records at a soft label the need that `+sure-require-look` makes (the gates of
`+kern`, `+mede` and `+collapse-lazy-atom`), so (REQ-NORM) of the walk needs `sureRequireLook_norm` below the
files of the gates, and `lemmas/RunS` does not import `lemmas/Fin`.

* section 1: `+sure-require-look` keeps "no `%lax`" (`lookPath_nolax`, `lookFold_noLax`,
  `sureRequireLook_noLax`), with the small facts `noLax_isLax`, `nolax_split3`, `noLax_consNeed`, `nolax_wrapN`.
* section 2: the normal form `NormT` (`lemmas/Run/Run.lean`) through `+cons-need` (`normT_consNeed`),
  `+lax-open` (`laxOpen_norm`), `+sure-require-look` (`lookPath_norm`, `lookFold_norm`, `sureRequireLook_norm`)
  and `+from-sure` (`fromPath_norm`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. `+sure-require-look` keeps "no `%lax`" (from `lemmas/Fin/FinPre.lean`) -/

theorem noLax_isLax (n : Need) (h : noLax n = true) : n.isLax = false := by
  cases n <;> first | rfl | (simp [noLax] at h)

theorem nolax_split3 (n : Need) (h : noLax n = true) :
    noLax (split3 n).2.1 = true ∧ noLax (split3 n).2.2 = true := by
  cases n with
  | none => exact ⟨rfl, rfl⟩
  | this r => exact ⟨rfl, rfl⟩
  | pair p q => simpa [split3, noLax] using h
  | both r p q => simpa [split3, noLax] using h
  | lax g r p q => simp [noLax] at h

theorem noLax_consNeed (a b : Need) (ha : noLax a = true) (hb : noLax b = true) : noLax (consNeed a b) = true := by
  unfold consNeed
  split
  · rfl
  · simp [noLax, ha, hb]

theorem nolax_wrapN (o : Option Nat) (n : Need) (h : noLax n = true) : noLax (wrapN o n) = true := by
  cases o with
  | none => exact h
  | some r =>
    cases n with
    | pair p q => simpa [wrapN, noLax] using h
    | none => rfl
    | this d => rfl
    | both d p q => rfl
    | lax g d p q => rfl

/-- The loop of `+sure-require-look` at one axis, on a need with no `%lax`: the need returned has none, and no
op is added. -/
theorem lookPath_nolax : ∀ (axe : Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → noLax n = true →
    noLax n' = true ∧ lop' = lop
  | axe, n, lop, g, g', n', lop', h, hn => by
    by_cases h1 : axe ≤ 1
    · rw [lookPath.eq_def] at h
      simp only [h1, dite_true] at h
      cases n with
      | none =>
        obtain ⟨r, g1, e1, h⟩ := bindC_some h
        have h' : some ((Need.this r, lop), g1) = some ((n', lop'), g') := h
        cases h'
        exact ⟨rfl, rfl⟩
      | this r =>
        have h' : some ((Need.this r, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨rfl, rfl⟩
      | pair p q =>
        have h' : some ((Need.pair p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨hn, rfl⟩
      | both r p q =>
        have h' : some ((Need.both r p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨hn, rfl⟩
      | lax gg r p q => simp [noLax] at hn
    · rw [lookPath_step n (noLax_isLax n hn) axe h1 lop] at h
      obtain ⟨hs1, hs2⟩ := nolax_split3 n hn
      by_cases hc : cap axe = 2
      · rw [if_pos hc] at h
        obtain ⟨xl, g1, e1, h⟩ := bindC_some h
        obtain ⟨x, lop1⟩ := xl
        have h' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
        cases h'
        obtain ⟨hx, rfl⟩ := lookPath_nolax (mas axe) _ lop g g' x _ e1 hs1
        exact ⟨nolax_wrapN _ _ (noLax_consNeed _ _ hx hs2), rfl⟩
      · rw [if_neg hc] at h
        obtain ⟨xl, g1, e1, h⟩ := bindC_some h
        obtain ⟨x, lop1⟩ := xl
        have h' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
        cases h'
        obtain ⟨hx, rfl⟩ := lookPath_nolax (mas axe) _ lop g g' x _ e1 hs2
        exact ⟨nolax_wrapN _ _ (noLax_consNeed _ _ hs1 hx), rfl⟩
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem lookFold_noLax : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') → noLax n = true →
    noLax n' = true ∧ lop' = lop
  | [], n, lop, g, g', n', lop', h, hn => by
    have h' : some ((n, lop), g) = some ((n', lop'), g') := h
    cases h'
    exact ⟨hn, rfl⟩
  | a :: l, n, lop, g, g', n', lop', h, hn => by
    simp only [lookFold] at h
    obtain ⟨⟨m, lop1⟩, g1, e1, h2⟩ := bindC_some h
    unfold lookStep at e1
    by_cases ha : a = 1
    · rw [if_pos ha] at e1
      have e1' : some ((n, lop), g) = some ((m, lop1), g1) := e1
      cases e1'
      exact lookFold_noLax l _ _ _ g' n' lop' h2 hn
    · rw [if_neg ha] at e1
      by_cases h0 : a = 0
      · rw [if_pos h0] at e1; cases e1
      · rw [if_neg h0] at e1
        obtain ⟨hm, rfl⟩ := lookPath_nolax a n lop g g1 m _ e1 hn
        exact lookFold_noLax l _ _ _ g' n' lop' h2 hm

/-- **`+sure-require-look` keeps "no `%lax`"**, and on such a need it adds no op. -/
theorem sureRequireLook_noLax {sur : Sure LS} {g g' : Gen TM} {n' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((n', lop), g')) (hn : noLax sur.ned = true) :
    noLax n' = true ∧ lop = [] := by
  rw [sureRequireLook_eq] at h
  exact lookFold_noLax _ _ _ g g' n' lop h hn

/-! ## 2. The normal form (from `lemmas/Fin/FinReqNorm.lean`) -/

/-- `+cons-need` of two normal needs is normal. -/
theorem normT_consNeed {a b : Need} (ha : NormT a) (hb : NormT b) : NormT (consNeed a b) := by
  unfold consNeed
  split
  · trivial
  · rename_i hne
    exact ⟨hne, ha, hb⟩

/-- `+cons-need` with a first half that is not `%none` is the cell. -/
theorem consNeed_left {a b : Need} (ha : a ≠ Need.none) : consNeed a b = Need.pair a b := by
  unfold consNeed
  rw [if_neg (fun h => ha h.1)]

/-- `+cons-need` with a second half that is not `%none` is the cell. -/
theorem consNeed_right {a b : Need} (hb : b ≠ Need.none) : consNeed a b = Need.pair a b := by
  unfold consNeed
  rw [if_neg (fun h => hb h.2)]

/-- The halves of a normal need, as the loop of `+sure-require-look` takes it apart, are normal. -/
theorem normT_split3 (n : Need) (h : NormT n) : NormT (split3 n).2.1 ∧ NormT (split3 n).2.2 := by
  cases n with
  | none => exact ⟨trivial, trivial⟩
  | this r => exact ⟨trivial, trivial⟩
  | pair p q => exact ⟨h.2.1, h.2.2⟩
  | both r p q => exact ⟨h.2.1, h.2.2⟩
  | lax g r p q => exact ⟨trivial, trivial⟩

/-- The wrap at the end of the loop of `+sure-require-look`, on a cell with a half that is not `%none`. -/
theorem normT_wrapN_pair (o : Option Nat) {a b : Need} (hne : ¬(a = Need.none ∧ b = Need.none)) (ha : NormT a)
    (hb : NormT b) : NormT (wrapN o (Need.pair a b)) ∧ wrapN o (Need.pair a b) ≠ Need.none := by
  cases o with
  | none => exact ⟨⟨hne, ha, hb⟩, fun h => nomatch h⟩
  | some r => exact ⟨⟨hne, ha, hb⟩, fun h => nomatch h⟩

/-- One look of `+lax-open` keeps the normal form of the target. -/
theorem laxOpenPath_norm (ned tgt : Need) (axe : Nat) (lop : List Pole) (hn : NormT tgt) :
    NormT (laxOpenPath ned tgt axe lop).1 := by
  fun_induction laxOpenPath ned tgt axe lop with
  | case1 => exact hn
  | case2 p q g r h t axe lop _ _ kl ih => exact normT_consNeed (ih hn.1) hn.2
  | case3 p q g r h t axe lop _ _ kl ih => exact normT_consNeed hn.1 (ih hn.2)
  | case4 => exact hn
  | case5 p q tp tq axe lop _ _ kl ih => exact normT_consNeed (ih hn.2.1) hn.2.2
  | case6 p q tp tq axe lop _ _ kl ih => exact normT_consNeed hn.2.1 (ih hn.2.2)
  | case7 => exact hn

theorem laxOpenFold_norm (ned : Need) : ∀ (lok : List Nat) (acc : Need × List Pole), NormT acc.1 →
    NormT (lok.foldl (fun acc axe => laxOpenPath ned acc.1 axe acc.2) acc).1
  | [], _, h => h
  | a :: l, acc, h => by
    rw [List.foldl_cons]
    exact laxOpenFold_norm ned l _ (laxOpenPath_norm ned acc.1 a acc.2 h)

/-- **`+lax-open` keeps the normal form of the need of the entry.** -/
theorem laxOpen_norm (ned tgt : Need) (lok : List Nat) (hn : NormT tgt) : NormT (laxOpen ned tgt lok).1 :=
  laxOpenFold_norm ned lok (tgt, []) hn

/-- The loop of `+sure-require-look` at one axis, on a normal need with no `%lax`: the need returned is normal;
it is `%none` only where the need was (never below the axis 1: the leaf gets a register). -/
theorem lookPath_norm : ∀ (axe : Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') → noLax n = true → NormT n →
    NormT n' ∧ n' ≠ Need.none
  | axe, n, lop, g, g', n', lop', h, hn, hnt => by
    by_cases h1 : axe ≤ 1
    · rw [lookPath.eq_def] at h
      simp only [h1, dite_true] at h
      cases n with
      | none =>
        obtain ⟨r, g1, e1, h⟩ := bindC_some h
        have h' : some ((Need.this r, lop), g1) = some ((n', lop'), g') := h
        cases h'
        exact ⟨trivial, fun h => nomatch h⟩
      | this r =>
        have h' : some ((Need.this r, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨trivial, fun h => nomatch h⟩
      | pair p q =>
        have h' : some ((Need.pair p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨hnt, fun h => nomatch h⟩
      | both r p q =>
        have h' : some ((Need.both r p q, lop), g) = some ((n', lop'), g') := h
        cases h'
        exact ⟨hnt, fun h => nomatch h⟩
      | lax gg r p q => simp [noLax] at hn
    · rw [lookPath_step n (noLax_isLax n hn) axe h1 lop] at h
      obtain ⟨hs1, hs2⟩ := nolax_split3 n hn
      obtain ⟨ht1, ht2⟩ := normT_split3 n hnt
      by_cases hc : cap axe = 2
      · rw [if_pos hc] at h
        obtain ⟨xl, g1, e1, h⟩ := bindC_some h
        obtain ⟨x, lop1⟩ := xl
        have h' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
        cases h'
        obtain ⟨hx, hx0⟩ := lookPath_norm (mas axe) _ lop g g' x _ e1 hs1 ht1
        rw [consNeed_left hx0]
        exact normT_wrapN_pair _ (fun h => hx0 h.1) hx ht2
      · rw [if_neg hc] at h
        obtain ⟨xl, g1, e1, h⟩ := bindC_some h
        obtain ⟨x, lop1⟩ := xl
        have h' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
        cases h'
        obtain ⟨hx, hx0⟩ := lookPath_norm (mas axe) _ lop g g' x _ e1 hs2 ht2
        rw [consNeed_right hx0]
        exact normT_wrapN_pair _ (fun h => hx0 h.2) ht1 hx
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem lookFold_norm : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookFold l (n, lop) g = some ((n', lop'), g') → noLax n = true → NormT n → NormT n'
  | [], n, lop, g, g', n', lop', h, hn, hnt => by
    have h' : some ((n, lop), g) = some ((n', lop'), g') := h
    cases h'
    exact hnt
  | a :: l, n, lop, g, g', n', lop', h, hn, hnt => by
    simp only [lookFold] at h
    obtain ⟨⟨m, lop1⟩, g1, e1, h2⟩ := bindC_some h
    unfold lookStep at e1
    by_cases ha : a = 1
    · rw [if_pos ha] at e1
      have e1' : some ((n, lop), g) = some ((m, lop1), g1) := e1
      cases e1'
      exact lookFold_norm l _ _ _ g' n' lop' h2 hn hnt
    · rw [if_neg ha] at e1
      by_cases h0 : a = 0
      · rw [if_pos h0] at e1; cases e1
      · rw [if_neg h0] at e1
        obtain ⟨hm, -⟩ := lookPath_nolax a n lop g g1 m _ e1 hn
        exact lookFold_norm l _ _ _ g' n' lop' h2 hm (lookPath_norm a n lop g g1 m _ e1 hn hnt).1

/-- **`+sure-require-look` keeps the normal form** of a need with no `%lax`. -/
theorem sureRequireLook_norm {sur : Sure LS} {g g' : Gen TM} {n' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((n', lop), g')) (hn : noLax sur.ned = true) (hnt : NormT sur.ned) :
    NormT n' := by
  rw [sureRequireLook_eq] at h
  exact lookFold_norm _ _ _ g g' n' lop h hn hnt

/-! ## The walk of the model records normal needs -/

/-- `+from-sure` of a normal need that is not `%none` is normal, and not `%none`. -/
theorem fromPath_norm (t : Need) (ht : NormT t) (h0 : t ≠ Need.none) :
    ∀ a, NormT (fromPath t a) ∧ fromPath t a ≠ Need.none
  | a => by
    rw [fromPath]
    by_cases h1 : a ≤ 1
    · rw [dif_pos h1]; exact ⟨ht, h0⟩
    · rw [dif_neg h1]
      have ih := fromPath_norm t ht h0 (mas a)
      by_cases hc : cap a = 2
      · rw [if_pos hc]; exact ⟨⟨fun h => ih.2 h.1, ih.1, trivial⟩, fun h => nomatch h⟩
      · rw [if_neg hc]; exact ⟨⟨fun h => ih.2 h.2, trivial, ih.1⟩, fun h => nomatch h⟩
termination_by a => a
decreasing_by exact mas_lt a (by omega)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.sureRequireLook_noLax
#print axioms Formalization.SkaModel.RunSpec.sureRequireLook_norm
#print axioms Formalization.SkaModel.RunSpec.laxOpen_norm
#print axioms Formalization.SkaModel.RunSpec.fromPath_norm
