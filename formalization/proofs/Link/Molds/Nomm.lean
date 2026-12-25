import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Bell
import proofs.Sound.Analysis.NommSem

/-!
# The mold `nomm`

`+$  nomm` of the compiler (annotated Nock).  The model's type is `Nomm` (`proofs/Model/Ska/NommSem.lean`) with
the encoder `Nomm.toNoun` (`proofs/Sound/Analysis/NommSem.lean`).  The type is recursive: the entry names the definition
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
