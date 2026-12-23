import lemmas.Link.ModelEq.SoftCut

/-!
# `+soft-fits` and the loop of `+soft-emit` over the requests, on maps (track L2M)

* `+soft-fits` (Hoon line 5703) reads `axs=(map @uvre @)`, the result of `+soft-axes`; the model `softFits` reads
  an association list.  Twin `softFitsT` on a map of atom keys; `softFitsT_eq`: EQUAL on related tables.
* The loop of `+soft-emit` over the requests (Hoon line 5449), model `softCutsM`, reads `axs` and threads `got` and
  `chk` through `+soft-cut`.  Twin `softCutsT`; `softCutsT_rel`: from related tables, the same crash, result and
  state (the tables do not leave the loop), so `softCutsT_eq`: the two are EQUAL.
* `softEmit_tables`: the head of `+soft-emit` (`+soft-axes` from the empty table, then the loop from the empty
  `got` and `chk`) is the same computation on the maps, for every continuation.

Nothing is asked of the tables: the relations `MapOf`, `TblOf`, `SetOf` hold of the empty tables and are kept by
every write.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Ana

variable {Map : Type → Type} [HoonMap Map]
variable {M : Type → Type → Type} [Treap M] [TKey (Nat × Nat)]

/-- The gate `ok` of `+soft-fits` with `axs` a map. -/
def softOkT (axs : Map Nat) (node pre x r : Nat) : Option Bool :=
  match HoonMap.get axs r with
  | Option.none => some true
  | some a =>
    if node = 0 then some false else
    (gep pre x).map fun y => match y with
      | Option.none => false
      | some y => decide (a = Hoon.pegF node y)

theorem softOkT_eq {axs : Map Nat} {l : List (Nat × Nat)} (h : MapOf axs l) (node pre x r : Nat) :
    softOkT axs node pre x r = softOk l node pre x r := by
  rw [softOkT, softOk, h r]; cases l.lookup r <;> rfl

/-- **`+soft-fits`** (Hoon line 5703) with `axs` a map. -/
def softFitsT (axs : Map Nat) (node pre : Nat) : Need → Nat → Option Bool
  | Need.lax _ _ _ _, _ => Option.none
  | Need.none, _ => some true
  | Need.this r, x => softOkT axs node pre x r
  | Need.pair h t, x =>
      andB (softFitsT axs node pre h (Hoon.pegF x 2)) (softFitsT axs node pre t (Hoon.pegF x 3))
  | Need.both r h t, x =>
      andB (softOkT axs node pre x r)
        (andB (softFitsT axs node pre h (Hoon.pegF x 2)) (softFitsT axs node pre t (Hoon.pegF x 3)))

theorem softFitsT_eq {axs : Map Nat} {l : List (Nat × Nat)} (h : MapOf axs l) (node pre : Nat) :
    ∀ (ned : Need) (x : Nat), softFitsT axs node pre ned x = softFits l node pre ned x := by
  intro ned
  induction ned with
  | none => intro x; rw [softFitsT, softFits]
  | lax g r p q _ _ => intro x; rw [softFitsT, softFits]
  | this r => intro x; rw [softFitsT, softFits, softOkT_eq h]
  | pair p q ihp ihq => intro x; rw [softFitsT, softFits, ihp, ihq]
  | both r p q ihp ihq => intro x; rw [softFitsT, softFits, softOkT_eq h, ihp, ihq]

/-- The loop of `+soft-emit` over the requests (Hoon line 5449), with `axs` and `got` maps and `chk` a set. -/
def softCutsT (axs : Map Nat) (sur : NeedOrd) (k : Sock) :
    List (Nat × Need × Nat × Nat) → M (Nat × Nat) Nat → M (Nat × Nat) Unit →
      List Pole × List (Nat × Nat × Need) → CM Map (List Pole × List (Nat × Nat × Need))
  | [], _, _, acc => pure acc
  | (src, ned, node, pre) :: rest, got, chk, acc =>
    match softFitsT axs node pre ned 1 with
    | some true => do
      let g ← get
      let org := match HoonMap.get g.cond src with
        | Option.none => src
        | some e => e.1
      let (o, t, got, chk) ← softCutT sur k org src ned 1 node pre got chk
      softCutsT axs sur k rest got chk (acc.1 ++ o, acc.2 ++ t)
    | _ => crashM

/-- Related by equality is equal. -/
theorem CRel.eq {α : Type} {a b : CM Map α} (h : CRel (fun x y => x = y) a b) : a = b := by
  funext g
  have h0 := h g
  cases ha : a g with
  | none =>
    cases hb : b g with
    | none => rfl
    | some y => rw [ha, hb] at h0; exact h0.elim
  | some x =>
    cases hb : b g with
    | none => rw [ha, hb] at h0; exact h0.elim
    | some y =>
      rw [ha, hb] at h0
      obtain ⟨x1, x2⟩ := x
      obtain ⟨y1, y2⟩ := y
      obtain ⟨hr, he⟩ := h0
      simp only at hr he
      rw [hr, he]

/-- The loop on the maps against the model: the same crash, result and state. -/
theorem softCutsT_rel {axs : Map Nat} {axsL : List (Nat × Nat)} (ha : MapOf axs axsL) (sur : NeedOrd)
    (k : Sock) : ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : M (Nat × Nat) Nat) (chk : M (Nat × Nat) Unit)
      (gotL : SoftGot) (chkL : SoftChk) (acc : List Pole × List (Nat × Nat × Need)),
      TblOf got gotL → SetOf chk chkL →
      CRel (Map := Map) (fun x y => x = y) (softCutsT axs sur k reqs got chk acc)
        (softCutsM axsL sur k reqs gotL chkL acc)
  | [], got, chk, gotL, chkL, acc, hg, hc => by
      rw [softCutsT, softCutsM]; exact CRel.pure rfl
  | (src, ned, node, pre) :: rest, got, chk, gotL, chkL, acc, hg, hc => by
      rw [softCutsT, softCutsM, softFitsT_eq ha]
      cases softFits axsL node pre ned 1 with
      | none => exact CRel.crash
      | some b =>
        cases b
        · exact CRel.crash
        · refine CRel.bind_same _ fun g => ?_
          refine CRel.bind (softCutT_rel sur k _ ned _ _ _ _ _ _ _ _ hg hc) ?_
          rintro ⟨o, t, got1, chk1⟩ ⟨o', t', gotL1, chkL1⟩ ⟨e1, e2, hg1, hc1⟩
          simp only at e1 e2 hg1 hc1
          subst e1 e2
          exact softCutsT_rel ha sur k rest _ _ _ _ _ hg1 hc1

theorem TblOf.empty {ν : Type} : TblOf (Treap.empty : M (Nat × Nat) ν) [] := by
  intro k; simp [Treap.get_empty]

theorem SetOf.empty : SetOf (Treap.empty : M (Nat × Nat) Unit) [] := by
  intro k; simp [Treap.get_empty]

/-- The loop from the empty tables IS the model's. -/
theorem softCutsT_eq {axs : Map Nat} {axsL : List (Nat × Nat)} (ha : MapOf axs axsL) (sur : NeedOrd)
    (k : Sock) (reqs : List (Nat × Need × Nat × Nat)) (acc : List Pole × List (Nat × Nat × Need)) :
    softCutsT (M := M) axs sur k reqs Treap.empty Treap.empty acc = softCutsM axsL sur k reqs [] [] acc :=
  (softCutsT_rel ha sur k reqs _ _ _ _ acc TblOf.empty SetOf.empty).eq

/-- **The head of `+soft-emit`** (Hoon line 5437): `+soft-axes` of the callee's need from the empty table, then
the loop over the requests from the empty `got` and `chk`, on the maps, for every continuation `F`. -/
theorem softEmit_tables {α : Type} (ned : Need) (sur : NeedOrd) (k : Sock)
    (reqs : List (Nat × Need × Nat × Nat)) (F : List Pole × List (Nat × Nat × Need) → CM Map α) :
    (match softAxes ned 1 [] with
      | Option.none => crashM
      | some axs => softCutsM axs sur k reqs [] [] ([], []) >>= F) =
    (match softAxesT (Map := Map) ned 1 HoonMap.empty with
      | Option.none => crashM
      | some axs => softCutsT (M := M) axs sur k reqs Treap.empty Treap.empty ([], []) >>= F) := by
  have h := softAxesT_entry (Map := Map) ned
  cases hl : softAxes ned 1 [] with
  | none =>
    cases hm : softAxesT (Map := Map) ned 1 HoonMap.empty with
    | none => rfl
    | some m => rw [hl, hm] at h; exact h.elim
  | some l =>
    cases hm : softAxesT (Map := Map) ned 1 HoonMap.empty with
    | none => rw [hl, hm] at h; exact h.elim
    | some m =>
      rw [hl, hm] at h
      simp only [softCutsT_eq (M := M) h]

end Link
end Formalization

#print axioms Formalization.Link.softFitsT_eq
#print axioms Formalization.Link.softCutsT_eq
#print axioms Formalization.Link.softEmit_tables
