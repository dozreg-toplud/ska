import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/FolLoop.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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

/-- `+safe-fol-fol`: may the formula of a formula, with this nomm, be dropped?
As `+safe-nomm`, and a Nock 0 is allowed, since the code it reads is known; but for axis 0, which is a
crash and is not safe (the Hoon round of 2026-12-22, `[%0 @]  !=(0 p.nomm)`). -/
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
