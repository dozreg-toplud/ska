import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Analysis/FolLoop.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

/-- `+$hint-safe`: `?(%hunk %hand %lose %mean %spot)`, the tags that
`+mink` keeps on its trace. -/
def hintSafe (tag : Nat) : Bool := stopTag tag

/-- `?(hint-safe %memo)`. -/
def hintSafeMemo (tag : Nat) : Bool := hintSafe tag || tag == Tag.memo

/-- `+safe-nomm`: a nomm of constants and safe hints, which cannot crash. -/
def safeNomm : Nomm → Bool
  | Nomm.cons p q => safeNomm p && safeNomm q
  | Nomm.n1 _ => true
  | Nomm.n11s tag q _ => hintSafeMemo tag && safeNomm q
  | Nomm.n11d tag h q _ => hintSafeMemo tag && safeNomm h && safeNomm q
  | Nomm.mean p _ q _ _ => safeNomm p && safeNomm q
  | _ => false

/-- `+safe-fol-fol`: may the formula of a formula, with this nomm, be dropped? As `+safe-nomm`, and a Nock 0 is
allowed, since the code it reads is known; but for axis 0, which is a crash and is not safe (the Hoon's `[%0 @] !=(0
p.nomm)`). -/
def safeFolFol : Nomm → Bool
  | Nomm.n0 a => a != 0
  | Nomm.cons p q => safeFolFol p && safeFolFol q
  | Nomm.n1 _ => true
  | Nomm.n11s tag q _ => hintSafeMemo tag && safeFolFol q
  | Nomm.n11d tag h q _ => hintSafeMemo tag && safeNomm h && safeFolFol q
  | Nomm.mean p _ q _ _ => safeNomm p && safeFolFol q
  | _ => false

end SkaModel
end Formalization
