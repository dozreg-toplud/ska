import lemmas.Link.ModelEq.Attr
import lemmas.Ska.Types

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

#print axioms termin_hop

end Link
end Formalization
