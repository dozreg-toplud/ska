import lemmas.Link.ModelEq.MiddleLink
import lemmas.Link.Mold.Op

/-!
# `readers` of `+remove-empty-middle` as the Nock of the pill builds it (track L2M, run four)

The gates that build the jug call `+get-regs` (helper k5's link, `lemmas/Link/Mold/Op.lean`), whose Nock answers
`~` on a terminator `%lti` (`getRegsH`).  The entries of the gates are stated on the forms below, written with
`getRegsH` and with the library's `putJuB`:

* `rdPutsL o rs acc`: one `+roll` of `put` (the twin's `rdPuts`, by `rfl`);
* `rdOpL o op acc`: the gate of the inner `+roll` at one op;
* `rdBlockH o b acc`: the gate of the `+rep:by` at one block; `rdBlockH_eq`: the twin's `rdBlock` where the block
  does not end in `%lti`;
* `readersH bl`: the jug; `readersH_eq`: the twin's `readersT bl` where no block ends in `%lti` (the condition of
  `bbTopoC_eq`; the caller pays it).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-- One `+roll` of `put`: the label `o` under every register of the list. -/
noncomputable def rdPutsL (o : Nat) (rs : List Nat) (acc : FinMap Nat (FinMap Nat Unit)) : FinMap Nat (FinMap Nat Unit) :=
  rs.foldl (fun a r => putJuB a r o) acc

theorem rdPutsL_eq (o : Nat) (rs : List Nat) (acc : FinMap Nat (FinMap Nat Unit)) :
    rdPutsL o rs acc = rdPuts o rs acc := rfl

/-- The gate of the inner `+roll`, at one op of the body: `(roll (get-regs op) put(acc acc))`. -/
noncomputable def rdOpL (o : Nat) (op : Pole) (acc : FinMap Nat (FinMap Nat Unit)) : FinMap Nat (FinMap Nat Unit) :=
  rdPutsL o (getRegsH (Sum.inl op)) acc

/-- The gate of the `+rep:by` at one block, as the Nock computes it. -/
noncomputable def rdBlockH (o : Nat) (b : Blob) (acc : FinMap Nat (FinMap Nat Unit)) : FinMap Nat (FinMap Nat Unit) :=
  b.body.foldl (fun a op => rdOpL o op a) (rdPutsL o (getRegsH (Sum.inr b.fin)) acc)

/-- **The twin's gate** where the block does not end in `%lti`. -/
theorem rdBlockH_eq (o : Nat) (b : Blob) (acc : FinMap Nat (FinMap Nat Unit))
    (h : ∀ n s z o', b.fin ≠ Termin.lti n s z o') : rdBlockH o b acc = rdBlock o b acc := by
  have e : getRegsH (Sum.inr b.fin) = finRegs b.fin := finRegsH_eq b.fin h
  unfold rdBlockH rdBlock
  rw [e]
  rfl

/-- The `+rep:by` that builds the jug, as the Nock computes it. -/
noncomputable def rdFoldH (bl : TreapMap mugF Blob) (keys : List Nat) (acc : FinMap Nat (FinMap Nat Unit)) :
    FinMap Nat (FinMap Nat Unit) :=
  keys.foldl (fun acc o =>
    match HoonMap.get bl o with
    | some b => rdBlockH o b acc
    | none => acc) acc

theorem rdFoldH_eq (bl : TreapMap mugF Blob)
    (h : ∀ o b, HoonMap.get bl o = some b → ∀ n s z o', b.fin ≠ Termin.lti n s z o') :
    ∀ (keys : List Nat) (acc : FinMap Nat (FinMap Nat Unit)), rdFoldH bl keys acc = rdFold bl keys acc
  | [], _ => rfl
  | o :: keys, acc => by
    unfold rdFoldH rdFold
    rw [List.foldl_cons, List.foldl_cons]
    have e : (match HoonMap.get bl o with
        | some b => rdBlockH o b acc
        | none => acc) = (match HoonMap.get bl o with
        | some b => rdBlock o b acc
        | none => acc) := by
      cases hb : HoonMap.get bl o with
      | none => rfl
      | some b => exact rdBlockH_eq o b acc (h o b hb)
    rw [e]
    exact rdFoldH_eq bl h keys _

/-- **`readers`** as the Nock of the pill computes it. -/
noncomputable def readersH (bl : TreapMap mugF Blob) : FinMap Nat (FinMap Nat Unit) :=
  if (HoonMapKeys.keys bl).any (fun o =>
      match HoonMap.get bl o with
      | some b => emptyHop b
      | none => false)
  then rdFoldH bl (HoonMapKeys.keys bl) Treap.empty
  else Treap.empty

end Link
end Formalization

#print axioms Formalization.Link.rdBlockH_eq
#print axioms Formalization.Link.rdFoldH_eq
