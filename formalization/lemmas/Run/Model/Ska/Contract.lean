import core.Nock
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/Contract.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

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

/-- `FitsCape` in the strict reading (round of 2026-12-17, the cell capes): a
cell cape says that the data and the noun are cells, also where it knows
nothing more (`[| |]`, which `+knit:so` keeps).  `&` over data is the noun
itself, a cell where the data is one, as `+cell:so` reads it. -/
def CellFitsCape : Cape → Noun → Noun → Prop
  | Cape.yes, d, n => n = d
  | Cape.no, _, _ => True
  | Cape.cell h t, d, n =>
      ∃ dh dt nh nt, d = C dh dt ∧ n = C nh nt ∧ CellFitsCape h dh nh ∧ CellFitsCape t dt nt

/-- The noun `n` is one of the nouns of the sock in the strict reading.
`%void` has none. -/
def CellFits : Sock → Noun → Prop
  | Sock.void, _ => False
  | Sock.mk c d, n => CellFitsCape c d n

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
