import lemmas.Ska.SoftShape
import lemmas.Ska.DatFacts

/-! # What the scan can produce, and the soft shape (tracks K51, K52)

`softForm true dn n` (`Ska/SoftShape.lean`) is the static shape of the soft class.  It has a line
for every constructor of `Nomm`, and since track K52 with `kp = true` it is `false` at exactly ONE
kind of node (every other line asks its parts only, and the flag `dn` is read by `%6` alone, under
`dn || kp`):

* `[%10 [0 v] q]`: a `%10` at axis `0` (outside a `safe-nomm` clue of a dropped hint).

It is a node the SCAN never makes (a statement about `+fol-loop`, lines 2536 to 2720 of
`desk/lib/nock-compilation.hoon`, and `+inlined`, which copies a `%10`; NOT proved here, it is a
fact about the pill's `+fol-loop`): `+fol-loop` at `[%10 [a v] q]` with `a = 0` returns `[%0 0]`
(line 2671), and the type `nomm` says `p.p` is not `0` (line 655).

`ScanNomm n` states it, and it is `Bake.NoAx0 n`, which the library already had: proved of the
scan's model (`Ana.folLoop_noAx0`, `Ska/DatFacts.lean`), a clause of the invariant of the code
table (`InvB.codeOK`: `invB_noAx0`), and what the hinted shape follows from
(`Glue.hintOkM_of_noAx0`).  HISTORY.  K51's `ScanNomm` was its own definition with a second clause,
"a call with a memo key is `[%2 [%0 1] [%1 f] ..]`" (line 2710 is the one place that sets
`memo-key`), and `softForm_of_scan` had a second hypothesis, `AtomKeys` (no memo key is a cell).
Track K52: the shape takes a call at any key, a cell too, at any `p`, `q` (the record of a cell key
is `Compiler.softCallOk_of_stepK`, the dropped call is linked at any `p`, `q`), so neither is read
any more: the clause and `AtomKeys` are GONE, and what was left was `Bake.NoAx0` clause for clause.

* **`softForm_of_scan`**: `Bake.NoAx0 n → softForm true dn n = true`, at either flag.

So the shape conjunct of BOTH disjuncts of the classes follows from `Bake.NoAx0` of the nomm
(`softForm_of_scan`, `Glue.hintOkM_of_noAx0`).  What is not here: `Bake.NoAx0` of the nomm
`+inlined` RETURNS from `Bake.NoAx0` of the entries (a lemma about the model of `+inlined`). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- **What the scan produces, as far as the soft shape reads it**: no `%10` at axis `0`.  It IS
`Bake.NoAx0` (`Ska/DatFacts.lean`; track K52: K51's definition, once its clause of the memo key was
gone, was `Bake.NoAx0` clause for clause, so it is the name of that predicate here and no second
definition).  `Bake.NoAx0` is PROVED of the scan's model (`Ana.folLoop_noAx0`) and is a clause of
the invariant of the code table (`InvB.codeOK`, `invB_noAx0`; in the gate's record `CodeAna`,
`Glue.codeAna_of_good`). -/
abbrev ScanNomm : Nomm → Prop := Bake.NoAx0

/-- **A nomm the scan can produce is of the soft shape with kept hints**, at either flag (track
K51; track K52: with no hypothesis on the memo keys). -/
theorem softForm_of_scan : ∀ (n : Nomm) (dn : Bool), Bake.NoAx0 n → softForm true dn n = true
  | Nomm.n0 _, _, _ => rfl
  | Nomm.n1 _, _, _ => rfl
  | Nomm.n2 p q _, dn, hs => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1, softForm_of_scan q false hs.2⟩
  | Nomm.n3 p, dn, hs => by
    simp only [softForm]
    exact softForm_of_scan p false hs
  | Nomm.n4 p, dn, hs => by
    simp only [softForm]
    exact softForm_of_scan p false hs
  | Nomm.n5 p q, dn, hs => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1, softForm_of_scan q false hs.2⟩
  | Nomm.n6 p q r, dn, hs => by
    simp only [softForm, Bool.and_eq_true, Bool.or_true, true_and]
    exact ⟨⟨softForm_of_scan p dn hs.1, softForm_of_scan q dn hs.2.1⟩, softForm_of_scan r dn hs.2.2⟩
  | Nomm.n7 p q, dn, hs => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan q dn hs.2, softForm_of_scan p false hs.1⟩
  | Nomm.cons p q, dn, hs => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1, softForm_of_scan q false hs.2⟩
  | Nomm.n10 a v q, dn, hs => by
    simp only [softForm, Bool.and_eq_true, bne_iff_ne, ne_eq]
    exact ⟨⟨hs.1, softForm_of_scan v false hs.2.1⟩, softForm_of_scan q false hs.2.2⟩
  | Nomm.n11s tag q _, dn, hs => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and, Bool.not_eq_true']
    cases ht : hintStatic tag with
    | false => exact Or.inl ⟨rfl, softForm_of_scan q dn hs⟩
    | true => exact Or.inr ⟨rfl, softForm_of_scan q false hs⟩
  | Nomm.n11d tag h q _, dn, hs => by
    simp only [softForm, Bool.and_eq_true, Bool.or_eq_true, Bool.true_and, Bool.not_eq_true']
    cases ht : hintDynamic tag with
    | false => exact Or.inl ⟨⟨rfl, Or.inr (softForm_of_scan h false hs.1)⟩, softForm_of_scan q dn hs.2⟩
    | true => exact Or.inr ⟨⟨rfl, softForm_of_scan q false hs.2⟩, softForm_of_scan h false hs.1⟩
  | Nomm.n12 p q, dn, hs => by
    simp only [softForm, Bool.and_eq_true]
    exact ⟨softForm_of_scan p false hs.1, softForm_of_scan q false hs.2⟩
  | Nomm.mean p _ q _ _, dn, hs => by
    simp only [softForm, Bool.and_eq_true, Bool.true_and]
    exact ⟨softForm_of_scan p false hs.1, softForm_of_scan q false hs.2⟩

end Comp
end SkaModel
end Formalization

#check @Formalization.SkaModel.Comp.ScanNomm
#check @Formalization.SkaModel.Comp.softForm_of_scan
#print axioms Formalization.SkaModel.Comp.softForm_of_scan
