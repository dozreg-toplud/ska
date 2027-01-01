import proofs.Model.Ska.ShapeCollapse

/-! # `+msg-need-ord` under a lore: how its cases unfold

`+msg-need-ord` takes a `$lore`: the cape of the bell and what every call site holds (`Lore`,
`proofs/Model/Ska/Lore.lean`).  The laws about it are stated for every lore, and they all go through the same
few case splits, which this file states once:

* `msgCapL_cases`: the end of the one-branch case gives `[%this ~]` or the split as it is;
* `msgNone_pair_flat`, `msgNone_both_flat`: where neither cape of the lore is a cell, a cell or a `%both` met with
  `[%none ~]` is `[%this ~]`;
* `msgNone_pair_split`, `msgNone_both_split`: elsewhere it is the cut of the split of its halves, under the head
  and the tail of the lore;
* `msgOne_this_cases`: a cell or a `%both` met with `[%this ~]` is `[%this ~]` or the cut of the `%both` of its
  halves.

So a law that holds of `[%this ~]` and of a split of parts for which it holds, holds of what `+msg-need-ord` makes,
whatever the call sites hold. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-- The end of the one-branch case under a lore gives `%this` or the split. -/
theorem msgCapL_cases (less : Lore) (res : NeedOrd) : msgCapL less res = NeedOrd.this ∨ msgCapL less res = res := by
  unfold msgCapL
  split
  · cases res <;> first | exact Or.inr rfl | exact Or.inl rfl
  · exact Or.inr rfl

theorem msgNone_pair_flat {less : Lore} (p q : NeedOrd) (h : less.flat = true) :
    msgNone (NeedOrd.pair p q) less = NeedOrd.this := by
  simp only [msgNone, h, ite_true]

theorem msgNone_both_flat {less : Lore} (p q : NeedOrd) (h : less.flat = true) :
    msgNone (NeedOrd.both p q) less = NeedOrd.this := by
  simp only [msgNone, h, ite_true]

theorem msgNone_pair_split {less : Lore} (p q : NeedOrd) (h : less.flat = false) :
    msgNone (NeedOrd.pair p q) less = msgCapL less (consOrd (msgNone p less.hed) (msgNone q less.tel)) := by
  simp only [msgNone, h, Bool.false_eq_true, ite_false]

theorem msgNone_both_split {less : Lore} (p q : NeedOrd) (h : less.flat = false) :
    msgNone (NeedOrd.both p q) less = msgCapL less (NeedOrd.both (msgNone p less.hed) (msgNone q less.tel)) := by
  simp only [msgNone, h, Bool.false_eq_true, ite_false]

/-- `msgOne` with `%this`: `%this`, or the `%both` of the halves at the end of the one-branch case. -/
theorem msgOne_this_cases (d : NeedOrd) (less : Lore) :
    msgOne NeedOrd.this d less = NeedOrd.this ∨
      msgOne NeedOrd.this d less =
        msgCapL less (NeedOrd.both (msgNone (ordHed d) less.hed) (msgNone (ordTel d) less.tel)) := by
  unfold msgOne
  split
  · exact Or.inl rfl
  · exact Or.inr (by simp)

end Formalization.SkaModel.Total
