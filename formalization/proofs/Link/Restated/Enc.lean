import proofs.Link.Restated.Attr
import proofs.Sound.Interpreter.Types
import proofs.Link.Support.SecondFactBase
import proofs.Link.Support.MoldsGen

/-!
# Encoders that are not recursive, by constructor

A second-fact script (`proofs/generated/tools/linkgen/secondfact.py`) runs the Nock with `simp`, and opens an encoded value where the
Nock reads it (`link_peek`: a read `slot? n (enc e)` whose `e` is no constructor is answered by `cases`).  For a
RECURSIVE encoder (`NeedOrd.toNoun`, `needNoun`) the name of the encoder in the simp set is its equations, which
fire on a constructor only.  A NON-RECURSIVE encoder written by `match` (`Termin.toNoun`) has one equation, its
unfolding: named in the simp set, it turns `Termin.toNoun b.fin` into a `match b.fin with ..` in the subject of the
run, which `link_peek` does not read (it looks for an encoder applied to a value), and the run stops there
(`+insert-hop` after `(~(got by blocks.gen) a)`, at the test `?=(%hop -.fin.blob-from)`).

So such an encoder is given here by ONE EQUATION PER CONSTRUCTOR, collected in a simp set; a script names the
simp set (SPEC key `extra`) in place of the encoder.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-! ## `=(a b)` on shapes, one side opened

`NeedOrd.toNoun_inj_iff` (`proofs/Link/Support/SecondFactBase.lean`) turns `a.toNoun = b.toNoun` into `a = b`.  Where the run has
opened one side by `cases` (the Nock read its tag first), the test stands as `a.toNoun = C (A 7889260) (C
h.toNoun t.toNoun)`, the encoder written out with the tag a numeral, and no lemma turns it into `a = lax h t`:
a hypothesis `∀ h t, ¬a = lax h t` of the model's case then does not close the branch (`+msg-need-ord-fix-aware`,
the case `| a, lax h t`).  The simp set `link_need_ord_eq`: both directions, the five constructors. -/

@[link_need_ord_eq] theorem ordNoun_eq_pair (a p q : NeedOrd) :
    (a.toNoun = C p.toNoun q.toNoun) = (a = NeedOrd.pair p q) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.pair p q))
@[link_need_ord_eq] theorem ordNoun_eq_both (a h t : NeedOrd) :
    (a.toNoun = C (A 1752461154) (C h.toNoun t.toNoun)) = (a = NeedOrd.both h t) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.both h t))
@[link_need_ord_eq] theorem ordNoun_eq_lax (a h t : NeedOrd) :
    (a.toNoun = C (A 7889260) (C h.toNoun t.toNoun)) = (a = NeedOrd.lax h t) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.lax h t))
@[link_need_ord_eq] theorem ordNoun_eq_this (a : NeedOrd) :
    (a.toNoun = C (A 1936287860) (A 0)) = (a = NeedOrd.this) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.this))
@[link_need_ord_eq] theorem ordNoun_eq_none (a : NeedOrd) :
    (a.toNoun = C (A 1701736302) (A 0)) = (a = NeedOrd.none) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.none))
@[link_need_ord_eq] theorem pair_eq_ordNoun (a p q : NeedOrd) :
    (C p.toNoun q.toNoun = a.toNoun) = (NeedOrd.pair p q = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.pair p q) (b := a))
@[link_need_ord_eq] theorem both_eq_ordNoun (a h t : NeedOrd) :
    (C (A 1752461154) (C h.toNoun t.toNoun) = a.toNoun) = (NeedOrd.both h t = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.both h t) (b := a))
@[link_need_ord_eq] theorem lax_eq_ordNoun (a h t : NeedOrd) :
    (C (A 7889260) (C h.toNoun t.toNoun) = a.toNoun) = (NeedOrd.lax h t = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.lax h t) (b := a))
@[link_need_ord_eq] theorem this_eq_ordNoun (a : NeedOrd) :
    (C (A 1936287860) (A 0) = a.toNoun) = (NeedOrd.this = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.this) (b := a))
@[link_need_ord_eq] theorem none_eq_ordNoun (a : NeedOrd) :
    (C (A 1701736302) (A 0) = a.toNoun) = (NeedOrd.none = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.none) (b := a))

/-! ## A `unit` result that is a variable

A `partial` arm whose model is not recursive is stated as `∀ r, model args = some r → .. = enc r` and its model
is opened in the HYPOTHESIS.  At the end of the run the hypothesis reads `none = r` or `some x = r` (the value on
the left), which the closing `simp_all` does not use to rewrite `r` in the goal `.. = unitNoun f r` (`+gep`).  The
closing `grind` does, given the two equations of `unitNoun` as its own rules. -/

@[grind =] theorem unitNoun_none_g {α : Type} (f : α → Noun) : unitNoun f Option.none = A 0 := rfl
@[grind =] theorem unitNoun_some_g {α : Type} (f : α → Noun) (x : α) : unitNoun f (some x) = C (A 0) (f x) := rfl

end Link
end Formalization
