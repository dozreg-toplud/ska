module

public import core.Nock
public import proofs.Model.Fuel
public import proofs.Model.Hoon.Bits
public import proofs.Model.Hoon.MapModel
public import proofs.Model.Hoon.Muk
public import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Link/Hoon/Mug.lean`, which holds the declarations that go with them. -/

@[expose] public section

namespace Formalization
namespace Hoon

open Nock

/-- Try `f s`, `f (s + 1)`, ... at most `n` times until one is not `0`; `fal`
if all are. -/
def retry (f : Nat → Nat) (fal : Nat) : Nat → Nat → Nat
  | 0, _ => fal
  | n + 1, s => if f s = 0 then retry f fal n (s + 1) else f s

/-- The fold of a noun: `fa` at the atoms, `fc` at the cells. -/
def foldNoun (fa : Nat → Nat) (fc : Nat → Nat → Nat) : Noun → Nat
  | Noun.atom a => fa a
  | Noun.cell h t => fc (foldNoun fa fc h) (foldNoun fa fc t)

/-- The 31-bit hash that `mum` tries with seed `s`. -/
def mumHam (key s : Nat) : Nat :=
  mukF s (metF 3 key) key / 2 ^ (2 ^ 0 * 31) ^^^ mukF s (metF 3 key) key % 2 ^ (2 ^ 0 * 31)

/-- The arm `mum` of `+mug`. -/
def mumF (syd fal key : Nat) : Nat := retry (mumHam key) fal 8 syd

/-- `+mug`. -/
def mugF : Noun → Nat :=
  foldNoun (fun a => mumF 0xcafebabe 0x7fff a)
    (fun x y => mumF 0xdeadbeef 0xfffe (y * 2 ^ (2 ^ 5 * metF 5 x) + x))

end Hoon
end Formalization

end
