import proofs.Total.WholeOrd
import proofs.Model.Ska.ShapeCollapse
import proofs.Model.Ska.BakeNeed

/-! # What `+full-ord` and `+held-out` return

The two arms of the made-anew rule (`fullOrd`, `heldOut` of `proofs/Model/Ska/ShapeCollapse.lean`) read `fre`, the
cape of what every call site of the function makes anew for the call.  No law reads `fre` as a fact about the call
sites: every statement here holds for every cape.

* `fullOrd_full`: what `+full-ord` returns can be consed back (`FullO` of `proofs/Total/WholeOrd.lean`): it has no
  `%none` and no `%lax` outside a `%both`.  The entry code that conses a noun from its parts rests on this.
* `HeldFree n fre`: the shape `n` has no `%both` and no `%lax` where `fre` is a cell.  `+held-out` returns such a
  shape (`heldOut_free`) and leaves such a shape as it is (`heldOut_of_free`); `+bake-need-ord` keeps the property
  (`bakeNeedOrd_free`).  So every shape that `member` of `+compile-scc-in` stores for a function is `HeldFree`
  under the `fre` of the function, which is what the measure of the sweep loop needs
  (`proofs/Total/HeldKept.lean`).
* `heldOut_atom`: where `fre` is no cell the shape stands.  `heldOut_none`: `+held-out` returns `[%none ~]` only
  of `[%none ~]`.  `fullOrd_ne_none`: `+full-ord` never returns `[%none ~]`.

For example the shape `[%both [%this ~] [%none ~]]` under the cape `[| |]` is not `HeldFree`; `+held-out` returns
the cell `[[%this ~] [%this ~]]`, which is `HeldFree` and `FullO`, and which `+held-out` returns again as it is. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler

/-! ## `+full-ord` -/

/-- **What `+full-ord` returns can be consed back.** -/
theorem fullOrd_full : ∀ (a : NeedOrd) (f : Cape) (r : NeedOrd), fullOrd a f = some r → FullO r = true := by
  intro a
  induction a with
  | none => intro f r h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | this => intro f r h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | lax a b _ _ => intro f r h; simp [fullOrd] at h
  | both p q _ _ => intro f r h; simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
  | pair p q ihp ihq =>
    intro f r h
    cases f with
    | cell fh ft =>
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [FullO, ihp _ _ ha, ihq _ _ hb, Bool.and_self]
    | yes => simp only [fullOrd, Option.some.injEq] at h; subst h; rfl
    | no => simp only [fullOrd, Option.some.injEq] at h; subst h; rfl

/-- `+full-ord` never returns `[%none ~]`. -/
theorem fullOrd_ne_none {a : NeedOrd} {f : Cape} {r : NeedOrd} (h : fullOrd a f = some r) : r ≠ NeedOrd.none := by
  intro e
  have := fullOrd_full a f r h
  rw [e] at this
  simp [FullO] at this

/-! ## `+held-out` -/

/-- Where `fre` is no cell, `+held-out` returns the shape as it is. -/
theorem heldOut_atom (n : NeedOrd) {f : Cape} (h : capeAtom f = true) : heldOut n f = some n := by
  cases f with
  | cell a b => simp [capeAtom] at h
  | yes => cases n <;> rfl
  | no => cases n <;> rfl

/-- `+held-out` returns `[%none ~]` only of `[%none ~]`. -/
theorem heldOut_none {n : NeedOrd} {f : Cape} (h : heldOut n f = some NeedOrd.none) : n = NeedOrd.none := by
  cases f with
  | yes => rw [heldOut_atom n rfl] at h; cases h; rfl
  | no => rw [heldOut_atom n rfl] at h; cases h; rfl
  | cell fh ft =>
    cases n with
    | none => rfl
    | this => simp [heldOut] at h
    | lax a b => simp [heldOut] at h
    | pair p q =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, _, b, _, e⟩ := h
      cases e
    | both p q =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, _, a', _, b, _, b', _, e⟩ := h
      cases e

/-! ## Shapes with no `%both` where `fre` is a cell -/

/-- **The shape has no `%both` and no `%lax` where `fre` is a cell.** -/
def HeldFree : NeedOrd → Cape → Prop
  | NeedOrd.pair p q, Cape.cell fh ft => HeldFree p fh ∧ HeldFree q ft
  | NeedOrd.both _ _, Cape.cell _ _ => False
  | NeedOrd.lax _ _, Cape.cell _ _ => False
  | _, _ => True

theorem heldFree_atom (n : NeedOrd) {f : Cape} (h : capeAtom f = true) : HeldFree n f := by
  cases f with
  | cell a b => simp [capeAtom] at h
  | yes => cases n <;> simp [HeldFree]
  | no => cases n <;> simp [HeldFree]

theorem heldFree_none (f : Cape) : HeldFree NeedOrd.none f := by cases f <;> simp [HeldFree]

theorem heldFree_this (f : Cape) : HeldFree NeedOrd.this f := by cases f <;> simp [HeldFree]

/-- `+held-out` leaves a `HeldFree` shape as it is. -/
theorem heldOut_of_free : ∀ (n : NeedOrd) (f : Cape), HeldFree n f → heldOut n f = some n := by
  intro n
  induction n with
  | none => intro f _; cases f <;> rfl
  | this => intro f _; cases f <;> rfl
  | lax a b _ _ =>
    intro f h
    cases f with
    | cell fh ft => simp [HeldFree] at h
    | yes => rfl
    | no => rfl
  | both p q _ _ =>
    intro f h
    cases f with
    | cell fh ft => simp [HeldFree] at h
    | yes => rfl
    | no => rfl
  | pair p q ihp ihq =>
    intro f h
    cases f with
    | cell fh ft =>
      simp only [HeldFree] at h
      simp only [heldOut, ihp fh h.1, ihq ft h.2, Option.bind_some, Option.map_some]
    | yes => rfl
    | no => rfl

/-- `+full-ord` keeps `HeldFree`. -/
theorem fullOrd_free : ∀ (a : NeedOrd) (f : Cape) (r : NeedOrd), HeldFree a f → fullOrd a f = some r → HeldFree r f := by
  intro a
  induction a with
  | none => intro f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact heldFree_this f
  | this => intro f r _ h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact heldFree_this f
  | lax a b _ _ => intro f r _ h; simp [fullOrd] at h
  | both p q _ _ => intro f r hf h; simp only [fullOrd, Option.some.injEq] at h; subst h; exact hf
  | pair p q ihp ihq =>
    intro f r hf h
    cases f with
    | cell fh ft =>
      simp only [HeldFree] at hf
      simp only [fullOrd, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [HeldFree]
      exact ⟨ihp _ _ hf.1 ha, ihq _ _ hf.2 hb⟩
    | yes => exact heldFree_atom _ rfl
    | no => exact heldFree_atom _ rfl

/-- **What `+held-out` returns is `HeldFree`.** -/
theorem heldOut_free : ∀ (n : NeedOrd) (f : Cape) (m : NeedOrd), heldOut n f = some m → HeldFree m f := by
  intro n
  induction n with
  | none =>
    intro f m h
    cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact heldFree_none _)
  | this =>
    intro f m h
    cases f <;> (simp only [heldOut, Option.some.injEq] at h; subst h; exact heldFree_this _)
  | lax a b _ _ =>
    intro f m h
    cases f with
    | cell fh ft => simp [heldOut] at h
    | yes => exact heldFree_atom _ rfl
    | no => exact heldFree_atom _ rfl
  | pair p q ihp ihq =>
    intro f m h
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, b, hb, rfl⟩ := h
      simp only [HeldFree]
      exact ⟨ihp _ _ ha, ihq _ _ hb⟩
    | yes => exact heldFree_atom _ rfl
    | no => exact heldFree_atom _ rfl
  | both p q ihp ihq =>
    intro f m h
    cases f with
    | cell fh ft =>
      simp only [heldOut, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨a, ha, a', ha', b, hb, b', hb', rfl⟩ := h
      simp only [HeldFree]
      exact ⟨fullOrd_free _ _ _ (ihp _ _ ha) ha', fullOrd_free _ _ _ (ihq _ _ hb) hb'⟩
    | yes => exact heldFree_atom _ rfl
    | no => exact heldFree_atom _ rfl

/-- `+held-out` is the identity on what it returns. -/
theorem heldOut_idem {n m : NeedOrd} {f : Cape} (h : heldOut n f = some m) : heldOut m f = some m :=
  heldOut_of_free m f (heldOut_free n f m h)

/-- `+cons-need` of two `HeldFree` halves is `HeldFree`. -/
theorem consOrd_free {a b : NeedOrd} {fh ft : Cape} (ha : HeldFree a fh) (hb : HeldFree b ft) :
    HeldFree (consOrd a b) (Cape.cell fh ft) := by
  unfold consOrd
  split
  · exact heldFree_none _
  · simp only [HeldFree]; exact ⟨ha, hb⟩

/-- **`+bake-need-ord` keeps `HeldFree`**: it makes no `%both` where there was none. -/
theorem bakeNeedOrd_free : ∀ (n : NeedOrd) (k : Sock) (f : Cape) (r : NeedOrd), HeldFree n f →
    bakeNeedOrd n k = some r → HeldFree r f := by
  intro n
  induction n with
  | none =>
    intro k f r _ h
    simp only [bakeNeedOrd, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    exact heldFree_none _
  | this =>
    intro k f r _ h
    simp only [bakeNeedOrd, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨fit, _, rfl⟩ := h
    cases fit
    · exact heldFree_this _
    · exact heldFree_none _
  | lax a b _ _ =>
    intro k f r _ h
    simp only [bakeNeedOrd, Option.bind_eq_some_iff] at h
    obtain ⟨fit, _, h⟩ := h
    cases fit
    · simp at h
    · simp only [ite_true, Option.some.injEq] at h; subst h; exact heldFree_none _
  | pair p q ihp ihq =>
    intro k f r hf h
    simp only [bakeNeedOrd, Option.bind_eq_some_iff] at h
    obtain ⟨fit, _, h⟩ := h
    cases fit with
    | true => simp only [ite_true, Option.some.injEq] at h; subst h; exact heldFree_none _
    | false =>
      simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
      obtain ⟨l, hl, r', hr, rfl⟩ := h
      cases f with
      | cell fh ft =>
        simp only [HeldFree] at hf
        exact consOrd_free (ihp _ _ _ hf.1 hl) (ihq _ _ _ hf.2 hr)
      | yes => exact heldFree_atom _ rfl
      | no => exact heldFree_atom _ rfl
  | both p q _ _ =>
    intro k f r hf h
    cases f with
    | cell fh ft => simp [HeldFree] at hf
    | yes => exact heldFree_atom _ rfl
    | no => exact heldFree_atom _ rfl

end Formalization.SkaModel.Total
