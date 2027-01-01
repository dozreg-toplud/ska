import proofs.Model.Ska.ShapeCollapse
import proofs.Sound.Analysis.Sock

/-!
# The collapse of a shape: the model restated for the link

`+msg-need-ord` calls ITSELF on `[none+~ b less]` (`(msg none+~ b less)`, `(msg none+~ h-double
(hed-lore less))`); the model `msgOrd` (`proofs/Model/Ska/ShapeCollapse.lean`) writes those calls as another function,
`msgNone`, and the case of one flat side as `msgOne`.  The functions are equal, but the induction of `msgOrd`
(`fun_induction msgOrd a b less`) has no hypothesis for the calls that the Nock makes on `[none+~ ..]`.  So here
is the restated function `msgOrdH`: the Hoon's order of tests and the Hoon's recursion, and
`msgOrd_eq : msgOrd = msgOrdH`. A script opens with `rw [msgOrd_eq]; fun_induction msgOrdH a b less <;> intros`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

/-- `?=(%lax -.a)`. -/
def ordLax : NeedOrd → Bool
  | NeedOrd.lax _ _ => true
  | _ => false

/-- `|(?=(%this -.a) ?=(%none -.a))`. -/
def ordFlat : NeedOrd → Bool
  | NeedOrd.this => true
  | NeedOrd.none => true
  | _ => false

/-- The end of the case of `+msg-need-ord` where one side is flat and the lore is not: `res`, passed whole where
the call sites do not hold the parts (`?:  |(?=(^ hel.less) ?=(%none -.res))  res  this+~`, `msgCapL`). -/
def msgRes (less : Lore) (whole : Bool) (l r : NeedOrd) : NeedOrd :=
  msgCapL less (if whole then NeedOrd.both l r else consOrd l r)

theorem ordHed_lt {a : NeedOrd} (h : ordFlat a = false) : ordWt (ordHed a) < ordWt a := by
  cases a <;> simp_all [ordFlat, ordHed, ordWt] <;> omega

theorem ordTel_lt {a : NeedOrd} (h : ordFlat a = false) : ordWt (ordTel a) < ordWt a := by
  cases a <;> simp_all [ordFlat, ordTel, ordWt] <;> omega

theorem ordLax_wt {a : NeedOrd} (h : ordLax a = true) : 0 < ordWt a := by
  cases a <;> simp_all [ordLax, ordWt]

theorem ordLax_flat {a : NeedOrd} (h : ordLax a = true) : ordFlat a = false := by
  cases a <;> simp_all [ordLax, ordFlat]

/-- **`+msg-need-ord` as the Hoon reads**: the test `=(a b)`; a `%lax` on either side (two of them
part by part, one of them through `(msg none+~ b less)` and `+uni-need-ord`); two flat sides; one flat side and
both capes of `less` atoms; one flat side and a cell in `less` (`single`, `double`, the two calls on
`[none+~ ..]`, `res`, the end); a `%both` on either side; two cells. -/
def msgOrdH (a b : NeedOrd) (less : Lore) : NeedOrd :=
  if a = b then a else
  if hl : ordLax a = true ∨ ordLax b = true then
    if hla : ordLax a = true then
      if hlb : ordLax b = true then
        NeedOrd.lax (msgOrdH (ordHed a) (ordHed b) less.hed) (msgOrdH (ordTel a) (ordTel b) less.tel)
      else uniOrd (msgOrdH NeedOrd.none b less) a
    else uniOrd (msgOrdH NeedOrd.none a less) b
  else if hff : ordFlat a = true ∧ ordFlat b = true then NeedOrd.this
  else if capeAtom less.les = true ∧ capeAtom less.hel = true ∧ (ordFlat a = true ∨ ordFlat b = true) then
    NeedOrd.this
  else if hfa : ordFlat a = true then
    msgRes less (a = NeedOrd.this || ordBoth b)
      (msgOrdH NeedOrd.none (ordHed b) less.hed) (msgOrdH NeedOrd.none (ordTel b) less.tel)
  else if hfb : ordFlat b = true then
    msgRes less (b = NeedOrd.this || ordBoth a)
      (msgOrdH NeedOrd.none (ordHed a) less.hed) (msgOrdH NeedOrd.none (ordTel a) less.tel)
  else if ordBoth a = true ∨ ordBoth b = true then
    NeedOrd.both (msgOrdH (ordHed a) (ordHed b) less.hed) (msgOrdH (ordTel a) (ordTel b) less.tel)
  else consOrd (msgOrdH (ordHed a) (ordHed b) less.hed) (msgOrdH (ordTel a) (ordTel b) less.tel)
termination_by ordWt a + ordWt b
decreasing_by
  all_goals simp_wf
  · have := ordHed_lt (ordLax_flat hla); have := ordHed_lt (ordLax_flat hlb); omega
  · have := ordTel_lt (ordLax_flat hla); have := ordTel_lt (ordLax_flat hlb); omega
  · have := ordLax_wt hla; simp only [ordWt]; omega
  · have hb : ordLax b = true := by simpa [hla] using hl
    have := ordLax_wt hb; simp only [ordWt]; omega
  · have hfb : ordFlat b = false := by cases hb : ordFlat b <;> simp_all
    have := ordHed_lt hfb; simp only [ordWt]; omega
  · have hfb : ordFlat b = false := by cases hb : ordFlat b <;> simp_all
    have := ordTel_lt hfb; simp only [ordWt]; omega
  · have := ordHed_lt (Bool.eq_false_iff.mpr hfa); simp only [ordWt]; omega
  · have := ordTel_lt (Bool.eq_false_iff.mpr hfa); simp only [ordWt]; omega
  · have := ordHed_lt (Bool.eq_false_iff.mpr hfa); have := ordHed_lt (Bool.eq_false_iff.mpr hfb); omega
  · have := ordTel_lt (Bool.eq_false_iff.mpr hfa); have := ordTel_lt (Bool.eq_false_iff.mpr hfb); omega
  · have := ordHed_lt (Bool.eq_false_iff.mpr hfa); have := ordHed_lt (Bool.eq_false_iff.mpr hfb); omega
  · have := ordTel_lt (Bool.eq_false_iff.mpr hfa); have := ordTel_lt (Bool.eq_false_iff.mpr hfb); omega

/-- `uniOrd` with a `%none` on the left is the right side. -/
theorem uniOrd_none_left (b : NeedOrd) : uniOrd NeedOrd.none b = b := by
  rw [uniOrd]; cases b <;> simp

/-- **`msgNone` is `msgOrd` on `[none+~ d less]`**: what the Hoon calls. -/
theorem msgNone_eq (d : NeedOrd) (less : Lore) : msgNone d less = msgOrd NeedOrd.none d less := by
  rw [msgOrd.eq_def]
  cases d <;> simp [msgNone, msgOne, uniOrd_none_left, ordHed, ordTel]

/-- **`msgOrd` is its restated function in the Hoon's order and recursion.** -/
theorem msgOrdH_eq (a b : NeedOrd) (less : Lore) : msgOrdH a b less = msgOrd a b less := by
  fun_induction msgOrdH a b less with
  | case1 a less => rw [msgOrd.eq_def]; simp
  | case2 a b less | case3 a b less | case4 a b less | case5 a b less | case6 a b less
  | case7 a b less | case8 a b less | case9 a b less | case10 a b less =>
    rw [msgOrd.eq_def]
    simp only [*]
    cases a <;> cases b <;> cases hles : capeAtom less.les <;> cases hhel : capeAtom less.hel <;>
      simp_all [ordLax, ordFlat, ordBoth, Lore.flat, ordHed, ordTel, msgRes, msgOne, msgNone_eq]

/-- **The equation for the link**: `rw [msgOrd_eq]; fun_induction msgOrdH a b less <;> intros`. -/
theorem msgOrd_eq (a b : NeedOrd) (less : Lore) : msgOrd a b less = msgOrdH a b less :=
  (msgOrdH_eq a b less).symm

/-- `hed:ca` of the library link (`caHed_link`) is the model's `capeHed`. -/
theorem caHed_capeHed (c : Cape) : Ca.hed c = capeHed c := by cases c <;> rfl

/-- `tel:ca` of the library link (`caTel_link`) is the model's `capeTel`. -/
theorem caTel_capeTel (c : Cape) : Ca.tel c = capeTel c := by cases c <;> rfl

end Link
end Formalization
