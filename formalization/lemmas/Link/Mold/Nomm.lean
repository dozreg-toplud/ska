import lemmas.Link.L2Base
import lemmas.Link.Mold.Bell
import lemmas.Ska.NommSem

/-!
# The mold `nomm` (helper k2)

`+$  nomm` of the compiler (annotated Nock).  The model's type is `Nomm` (`lemmas/Run/Model/Ska/NommSem.lean`) with
the encoder `Nomm.toNoun` (`lemmas/Ska/NommSem.lean`).  The type is recursive: the entry names the definition
`Nomm.toNoun`, whose equations open at a constructor only, the tag `%mean`, and the three shape lemmas (every
nomm is a cell: `[p=^ q=^]` tests the two halves of an autocons).
-/

namespace Formalization
namespace Link

open Nock SkaModel

theorem Nomm.toNoun_wut (n : Nomm) : wut n.toNoun = A 0 := by
  cases n <;> rfl

theorem Nomm.toNoun_ne_atom (n : Nomm) (a : Nat) : n.toNoun ≠ A a := by
  cases n <;> simp [Nomm.toNoun, A, C]

theorem Nomm.atom_ne_toNoun (n : Nomm) (a : Nat) : A a ≠ n.toNoun := fun h => Nomm.toNoun_ne_atom n a h.symm

end Link
end Formalization

#print axioms Formalization.Link.Nomm.toNoun_wut
#print axioms Formalization.Link.Nomm.atom_ne_toNoun
