import proofs.Model.Ska.Rets
import proofs.Link.Library.All
import proofs.Link.Compile.Callee
import proofs.Link.Hoon.TreapKey
import proofs.Total.TapKeys

/-!
# The arms of "Products in parts" as the Nock computes them

What the entries of the table `Forms` (`proofs/generated/tools/linkgen/spec-41.txt`) name beside the models of
`proofs/Model/Ska/Rets.lean`:

* `calleesInto`, `nommCalleesS`: `+nomm-callees` builds a SET with an accumulator, the model `nommCallees` is the
  list of the walk with repeats.  `has_calleesInto`, `has_nommCalleesS`: the set has the members of the list.
* `formKnowL`: `formKnow` with one case for each constructor, the halves written out (`formKnow_eqL`).
* the reads of `+form-of` in its tables, as the run leaves them: `mem_tapKeys_has` for `(~(has in scc) b)`,
  `gutTop_form` for `(~(gut by loc) b %top)`, `gutNil_rets` for `(~(gut by ext) b ~)`.
* `ProdForm.toNoun_inj_iff`: the noun of a form determines it (the test `=(a b)` of `+form-meet`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana SkaModel.Total Compiler

/-! ## `+nomm-callees` -/

/-- **The loop of `+nomm-callees`**: the callees of a nomm put into the set `out`, in the Hoon's order. -/
noncomputable def calleesInto : Nomm → FinMap Bell Unit → FinMap Bell Unit
  | Nomm.cons p q, out => calleesInto q (calleesInto p out)
  | Nomm.n0 _, out => out
  | Nomm.n1 _, out => out
  | Nomm.n2 p q Option.none, out => calleesInto q (calleesInto p out)
  | Nomm.n2 p q (some (b, _, _)), out => calleesInto q (calleesInto p (Treap.ins out b))
  | Nomm.n3 p, out => calleesInto p out
  | Nomm.n4 p, out => calleesInto p out
  | Nomm.n5 p q, out => calleesInto q (calleesInto p out)
  | Nomm.n6 p q r, out => calleesInto r (calleesInto q (calleesInto p out))
  | Nomm.n7 p q, out => calleesInto q (calleesInto p out)
  | Nomm.n10 _ v q, out => calleesInto q (calleesInto v out)
  | Nomm.n11s _ q _, out => calleesInto q out
  | Nomm.n11d _ h q _, out => calleesInto q (calleesInto h out)
  | Nomm.n12 p q, out => calleesInto q (calleesInto p out)
  | Nomm.mean p _ q _ _, out => calleesInto q (calleesInto p out)

/-- **`+nomm-callees`**: the set. -/
noncomputable def nommCalleesS (nomm : Nomm) : FinMap Bell Unit := calleesInto nomm Treap.empty

theorem has_calleesInto (b : Bell) : ∀ (nomm : Nomm) (out : FinMap Bell Unit),
    Treap.has (calleesInto nomm out) b = true ↔ b ∈ nommCallees nomm ∨ Treap.has out b = true := by
  intro nomm out
  fun_induction calleesInto nomm out <;>
    simp_all [nommCallees, or_assoc, or_left_comm, or_comm, Treap.has, Treap.ins, Treap.get_put]
  all_goals (rename_i c _ _ _ _ _; by_cases h : b = c <;> simp_all)

/-- **The set of `+nomm-callees` has the callees of the model.** -/
theorem has_nommCalleesS (nomm : Nomm) (b : Bell) :
    Treap.has (nommCalleesS nomm) b = true ↔ b ∈ nommCallees nomm := by
  unfold nommCalleesS
  rw [has_calleesInto]
  simp [Treap.has, Treap.get_empty]

/-! ## `+form-know` -/

/-- `formKnow` by the constructor of the form. -/
def formKnowL (axe : Nat) (f : ProdForm) (cel : Bool) : Option ProdForm :=
  match f with
  | ProdForm.top => some ProdForm.top
  | ProdForm.a => some (if cel || axe != 1 then ProdForm.top else ProdForm.a)
  | ProdForm.k x => some (ProdForm.k x)
  | ProdForm.one =>
    if h1 : axe = 1 then some (if cel then ProdForm.n ProdForm.one ProdForm.one else ProdForm.one) else
    if h0 : axe = 0 then Option.none else
    if cap axe = 2 then (formKnowL (mas axe) ProdForm.one cel).map fun x => ProdForm.n x ProdForm.one
    else (formKnowL (mas axe) ProdForm.one cel).map fun x => ProdForm.n ProdForm.one x
  | ProdForm.c h t =>
    if h1 : axe = 1 then some (ProdForm.c h t) else
    if h0 : axe = 0 then Option.none else
    if cap axe = 2 then (formKnowL (mas axe) h cel).map fun x => ProdForm.c x t
    else (formKnowL (mas axe) t cel).map fun x => ProdForm.c h x
  | ProdForm.n h t =>
    if h1 : axe = 1 then some (ProdForm.n h t) else
    if h0 : axe = 0 then Option.none else
    if cap axe = 2 then (formKnowL (mas axe) h cel).map fun x => ProdForm.n x t
    else (formKnowL (mas axe) t cel).map fun x => ProdForm.n h x
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

theorem formKnow_eqL (axe : Nat) (f : ProdForm) (cel : Bool) : formKnow axe f cel = formKnowL axe f cel := by
  fun_induction formKnowL axe f cel <;> rw [formKnow] <;> simp_all [formPair]
  cases cel <;> rfl

/-! ## The reads of `+form-of` in its tables -/

/-- `(~(has in scc) b)` on the members in the order of `~(tap in scc)`. -/
theorem mem_tapKeys_has (s : FinMap Bell Unit) (b : Bell) : (b ∈ tapKeys s) = (Treap.has s b = true) :=
  propext <| by
    unfold tapKeys Treap.has
    rw [List.mem_map, Option.isSome_iff_exists]
    constructor
    · rintro ⟨⟨k, v⟩, h, rfl⟩
      exact ⟨v, (Treap.mem_tap s k v).mp h⟩
    · rintro ⟨v, h⟩
      exact ⟨(b, v), (Treap.mem_tap s b v).mpr h, rfl⟩

/-- `(~(gut by loc) b %top)` as the run leaves it. -/
theorem gutTop_form (o : Option ProdForm) :
    (o.map ProdForm.toNoun).getD (A 7368564) = (o.getD ProdForm.top).toNoun := by
  cases o <;> rfl

/-- `(~(gut by ext) b ~)` as the run leaves it. -/
theorem gutNil_rets (o : Option Rets) : (o.map Rets.toNoun).getD (A 0) = (o.getD Rets.one).toNoun := by
  cases o <;> rfl

/-- **`+has:in`** on a set of bells, under the encoders that an entry writes (`FinMap.setNoun`, `Bell.toNoun`). -/
theorem hasInS_link (lib : Lib) (s : FinMap Bell Unit) (k : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.has.battery (C k.toNoun (C Pill.in.battery (C (FinMap.setNoun s) Pill.layer2))))
      Pill.in.has.battery = some (Tone.zero (flag (Treap.has s k))) :=
  hasInT_link lib s k gul tr

/-- The empty set of bells, as the encoder of an entry writes it. -/
theorem setEmpty_noun : A 0 = FinMap.setNoun (Treap.empty : FinMap Bell Unit) := fs_empty.symm

/-- **`+put:in`** on a set of bells, under the same encoders. -/
theorem putInS_link (lib : Lib) (s : FinMap Bell Unit) (k : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.in.put.battery (C k.toNoun (C Pill.in.battery (C (FinMap.setNoun s) Pill.layer2))))
      Pill.in.put.battery = some (Tone.zero (FinMap.setNoun (Treap.ins s k))) :=
  putInT_link lib s k gul tr

/-! ## The noun of a form -/

theorem ProdForm.toNoun_inj_iff : ∀ {f g : ProdForm}, f.toNoun = g.toNoun ↔ f = g := by
  intro f
  induction f with
  | top => intro b; cases b <;> simp [ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA]
  | one => intro b; cases b <;> simp [ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA]
  | a => intro b; cases b <;> simp [ProdForm.toNoun, Tag.formTop, Tag.formOne, Tag.formA]
  | k x => intro b; cases b <;> simp [ProdForm.toNoun, Tag.formK, Tag.formC, Tag.formN]
  | c h t ih it => intro b; cases b <;> simp [ProdForm.toNoun, Tag.formK, Tag.formC, Tag.formN, ih, it]
  | n h t ih it => intro b; cases b <;> simp [ProdForm.toNoun, Tag.formK, Tag.formC, Tag.formN, ih, it]

end Link
end Formalization
