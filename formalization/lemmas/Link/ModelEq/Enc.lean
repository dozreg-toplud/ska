import lemmas.Link.ModelEq.Attr
import lemmas.Ska.Types
import lemmas.Link.L2Base
import lemmas.Link.MoldsGen

/-!
# Encoders that are not recursive, by constructor (track L2M)

A layer-two script (`tools/linkgen/l2gen.py`) runs the Nock with `simp`, and opens an encoded value where the
Nock reads it (`l2_peek`: a read `slot? n (enc e)` whose `e` is no constructor is answered by `cases`).  For a
RECURSIVE encoder (`NeedOrd.toNoun`, `needNoun`) the name of the encoder in the simp set is its equations, which
fire on a constructor only.  A NON-RECURSIVE encoder written by `match` (`Termin.toNoun`) has one equation, its
unfolding: named in the simp set, it turns `Termin.toNoun b.fin` into a `match b.fin with ..` in the subject of the
run, which `l2_peek` does not read (it looks for an encoder applied to a value), and the run stops there
(`+insert-hop` after `(~(got by blocks.gen) a)`, at the test `?=(%hop -.fin.blob-from)`).

So such an encoder is given here by ONE EQUATION PER CONSTRUCTOR, collected in a simp set; a script names the
simp set (SPEC key `extra`) in place of the encoder.
-/

namespace Formalization
namespace Link

open Nock SkaModel

@[l2_termin] theorem termin_clq (s : Nat) (z o : Jmp) :
    (Termin.clq s z o).toNoun = C (A Tag.clq) (C (A s) (C z.toNoun o.toNoun)) := rfl
@[l2_termin] theorem termin_eqq (l r : Nat) (z o : Jmp) :
    (Termin.eqq l r z o).toNoun = C (A Tag.eqq) (C (A l) (C (A r) (C z.toNoun o.toNoun))) := rfl
@[l2_termin] theorem termin_brn (s : Nat) (z o : Jmp) :
    (Termin.brn s z o).toNoun = C (A Tag.brn) (C (A s) (C z.toNoun o.toNoun)) := rfl
@[l2_termin] theorem termin_brz (s : Nat) (z o : Jmp) :
    (Termin.brz s z o).toNoun = C (A Tag.brz) (C (A s) (C z.toNoun o.toNoun)) := rfl
@[l2_termin] theorem termin_hop (t : Jmp) : (Termin.hop t).toNoun = C (A Tag.hop) t.toNoun := rfl
@[l2_termin] theorem termin_jmp (a : Bell) (v : List Nat) :
    (Termin.jmp a v).toNoun = C (A Tag.jmp) (C a.toNoun (listNoun A v)) := rfl
@[l2_termin] theorem termin_jmf (a : Bell) (v : List Nat) (n : Ring) :
    (Termin.jmf a v n).toNoun = C (A Tag.jmf) (C a.toNoun (C (listNoun A v) n.toNoun)) := rfl
@[l2_termin] theorem termin_jsp (a : Bell) (s : Nat) :
    (Termin.jsp a s).toNoun = C (A Tag.jsp) (C a.toNoun (A s)) := rfl
@[l2_termin] theorem termin_jsf (a : Bell) (s : Nat) (n : Ring) :
    (Termin.jsf a s n).toNoun = C (A Tag.jsf) (C a.toNoun (C (A s) n.toNoun)) := rfl
@[l2_termin] theorem termin_don (s : Nat) : (Termin.don s).toNoun = C (A Tag.don) (A s) := rfl
@[l2_termin] theorem termin_bom (o : Option Nat) : (Termin.bom o).toNoun = C (A Tag.bom) (unitNoun A o) := rfl
@[l2_termin] theorem termin_lti (n s : Nat) (z o : Jmp) :
    (Termin.lti n s z o).toNoun = C (A Tag.lti) (C (A n) (C (A s) (C z.toNoun o.toNoun))) := rfl

/-! ## `=(a b)` on shapes, one side opened

`NeedOrd.toNoun_inj_iff` (`lemmas/Link/L2Base.lean`) turns `a.toNoun = b.toNoun` into `a = b`.  Where the run has
opened one side by `cases` (the Nock read its tag first), the test stands as `a.toNoun = C (A 7889260) (C
h.toNoun t.toNoun)`, the encoder written out with the tag a numeral, and no lemma turns it into `a = lax h t`:
a hypothesis `∀ h t, ¬a = lax h t` of the model's case then does not close the branch (`+msg-need-ord-fix-aware`,
the case `| a, lax h t`).  The simp set `l2_ordeq`: both directions, the five constructors. -/

@[l2_ordeq] theorem ordNoun_eq_pair (a p q : NeedOrd) :
    (a.toNoun = C p.toNoun q.toNoun) = (a = NeedOrd.pair p q) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.pair p q))
@[l2_ordeq] theorem ordNoun_eq_both (a h t : NeedOrd) :
    (a.toNoun = C (A 1752461154) (C h.toNoun t.toNoun)) = (a = NeedOrd.both h t) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.both h t))
@[l2_ordeq] theorem ordNoun_eq_lax (a h t : NeedOrd) :
    (a.toNoun = C (A 7889260) (C h.toNoun t.toNoun)) = (a = NeedOrd.lax h t) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.lax h t))
@[l2_ordeq] theorem ordNoun_eq_this (a : NeedOrd) :
    (a.toNoun = C (A 1936287860) (A 0)) = (a = NeedOrd.this) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.this))
@[l2_ordeq] theorem ordNoun_eq_none (a : NeedOrd) :
    (a.toNoun = C (A 1701736302) (A 0)) = (a = NeedOrd.none) :=
  propext (NeedOrd.toNoun_inj_iff (a := a) (b := NeedOrd.none))
@[l2_ordeq] theorem pair_eq_ordNoun (a p q : NeedOrd) :
    (C p.toNoun q.toNoun = a.toNoun) = (NeedOrd.pair p q = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.pair p q) (b := a))
@[l2_ordeq] theorem both_eq_ordNoun (a h t : NeedOrd) :
    (C (A 1752461154) (C h.toNoun t.toNoun) = a.toNoun) = (NeedOrd.both h t = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.both h t) (b := a))
@[l2_ordeq] theorem lax_eq_ordNoun (a h t : NeedOrd) :
    (C (A 7889260) (C h.toNoun t.toNoun) = a.toNoun) = (NeedOrd.lax h t = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.lax h t) (b := a))
@[l2_ordeq] theorem this_eq_ordNoun (a : NeedOrd) :
    (C (A 1936287860) (A 0) = a.toNoun) = (NeedOrd.this = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.this) (b := a))
@[l2_ordeq] theorem none_eq_ordNoun (a : NeedOrd) :
    (C (A 1701736302) (A 0) = a.toNoun) = (NeedOrd.none = a) :=
  propext (NeedOrd.toNoun_inj_iff (a := NeedOrd.none) (b := a))

/-- The encoder of `cape` is injective: `=(a b)` on the nouns is `a = b` (for the SPEC key `extra`). -/
theorem capeNoun_inj_iff : ∀ {a b : Cape}, a.toNoun = b.toNoun ↔ a = b := by
  intro a
  induction a with
  | yes => intro b; cases b <;> simp [Cape.toNoun, A, C]
  | no => intro b; cases b <;> simp [Cape.toNoun, A, C]
  | cell h t ihh iht => intro b; cases b <;> simp [Cape.toNoun, A, C, ihh, iht]

/-! ## A `unit` result that is a variable

A `partial` arm whose model is not recursive is stated as `∀ r, model args = some r → .. = enc r` and its model
is opened in the HYPOTHESIS.  At the end of the run the hypothesis reads `none = r` or `some x = r` (the value on
the left), which the closing `simp_all` does not use to rewrite `r` in the goal `.. = unitNoun f r` (`+gep`).  The
closing `grind` does, given the two equations of `unitNoun` as its own rules. -/

@[grind =] theorem unitNoun_none_g {α : Type} (f : α → Noun) : unitNoun f Option.none = A 0 := rfl
@[grind =] theorem unitNoun_some_g {α : Type} (f : α → Noun) (x : α) : unitNoun f (some x) = C (A 0) (f x) := rfl

#print axioms termin_hop
#print axioms capeNoun_inj_iff
#print axioms ordNoun_eq_lax

end Link
end Formalization
