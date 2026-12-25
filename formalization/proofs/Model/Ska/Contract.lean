import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Interpreter/Contract.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

/-- A cape that knows nothing: `|`, or cells of such. -/
def Cape.isNo : Cape → Bool
  | Cape.yes => false
  | Cape.no => true
  | Cape.cell h t => h.isNo && t.isNo

/-- The noun `n` agrees with the data `d` wherever the cape knows.  A cell
of capes that knows nothing is `|` (the normalization `[| |] -> |`); one that
knows something says that the noun is a cell. -/
def FitsCape : Cape → Noun → Noun → Prop
  | Cape.yes, d, n => n = d
  | Cape.no, _, _ => True
  | Cape.cell h t, d, n =>
      (h.isNo && t.isNo) = true ∨
      ∃ dh dt nh nt, d = C dh dt ∧ n = C nh nt ∧ FitsCape h dh nh ∧ FitsCape t dt nt

/-- The noun `n` is one of the nouns of the sock.  `%void` has none. -/
def Fits : Sock → Noun → Prop
  | Sock.void, _ => False
  | Sock.mk c d, n => FitsCape c d n

/-- The arguments of a function with the subject shape `need`, on the subject
`n`: the leaves of the need in preorder.  A pair or a `%both` needs a cell. -/
def split : NeedOrd → Noun → Option (List Noun)
  | NeedOrd.none, _ => some []
  | NeedOrd.this, n => some [n]
  | NeedOrd.pair p q, Noun.cell h t =>
      (split p h).bind fun a => (split q t).bind fun b => some (a ++ b)
  | NeedOrd.both p q, Noun.cell h t =>
      (split p h).bind fun a => (split q t).bind fun b => some (C h t :: (a ++ b))
  | NeedOrd.pair _ _, Noun.atom _ => none
  | NeedOrd.both _ _, Noun.atom _ => none
  -- the need of a function holds no `%lax` (`+lax-out`)
  | NeedOrd.lax _ _, _ => none

end SkaModel
end Formalization
