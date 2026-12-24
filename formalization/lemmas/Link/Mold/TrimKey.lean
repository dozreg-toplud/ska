import lemmas.Link.L2Base
import lemmas.Link.MoldsGen
import lemmas.Link.ModelEq.TrimT

/-!
# The mold `key` of `+trim-trace-hints` (track TRM, run one)

`key` is the local mold of the gate (Hoon 9272): `$%([%clue hint reg] [%defer a v f] [%konst n f])`, in the model
`Opt.TKey` (`lemmas/Ska/OptTrim.lean`) under the encoder `tkeyNoun` (`lemmas/Link/ModelEq/TrimT.lean`).  The
equations of the encoder at each constructor (the scripts open it there only), the shape (every key is a cell),
injectivity for the Hoon's `=(a b)`, and the folds that read a written tuple as the encoding.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt Compiler

theorem tkeyNoun_clue (h r : Nat) : tkeyNoun (Opt.TKey.clue h r) = C (A 1702194275) (C (A h) (A r)) := rfl

theorem tkeyNoun_defer (a : Bell) (v : List Nat) (f : Noun) :
    tkeyNoun (Opt.TKey.defer a v f) = C (A 491327481188) (C a.toNoun (C (listNoun A v) f)) := rfl

theorem tkeyNoun_konst (n f : Noun) : tkeyNoun (Opt.TKey.konst n f) = C (A 500152823659) (C n f) := rfl

theorem tkeyNoun_wut (k : Opt.TKey) : wut (tkeyNoun k) = A 0 := by
  cases k <;> simp [tkeyNoun, nock_exec]

theorem tkeyNoun_ne_atom (k : Opt.TKey) (a : Nat) : tkeyNoun k ≠ A a := by
  cases k <;> simp [tkeyNoun]

theorem atom_ne_tkeyNoun (k : Opt.TKey) (a : Nat) : A a ≠ tkeyNoun k := fun h => tkeyNoun_ne_atom k a h.symm

@[simp] theorem tkeyNoun_inj_iff (a b : Opt.TKey) : tkeyNoun a = tkeyNoun b ↔ a = b :=
  ⟨tkeyNoun_inj a b, fun h => h ▸ rfl⟩

/-- The folds: a written tuple read as the encoding of a key (named in an entry's `extra`, never in the mold's
`simp`). -/
theorem tkey_fold_clue (h r : Nat) : C (A 1702194275) (C (A h) (A r)) = tkeyNoun (Opt.TKey.clue h r) := rfl

theorem tkey_fold_defer (a : Bell) (v : List Nat) (f : Noun) :
    C (A 491327481188) (C a.toNoun (C (listNoun A v) f)) = tkeyNoun (Opt.TKey.defer a v f) := rfl

theorem tkey_fold_konst (n f : Noun) : C (A 500152823659) (C n f) = tkeyNoun (Opt.TKey.konst n f) := rfl

#print axioms tkeyNoun_wut
#print axioms tkeyNoun_inj_iff

end Link
end Formalization
