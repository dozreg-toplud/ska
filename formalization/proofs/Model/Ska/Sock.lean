import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Contract
import proofs.Model.Ska.Interp
import proofs.Model.Ska.Mink
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Analysis/Sock.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

/-- `+cap`: `2` if the axis is in the head, `3` if in the tail (for `a ≥ 2`). -/
def cap : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | a + 4 => cap ((a + 4) / 2)
decreasing_by omega

/-- `+mas`: the axis within the head or the tail (for `a ≥ 2`). -/
def mas : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 1
  | a + 4 => (a + 4) % 2 + mas ((a + 4) / 2) * 2
decreasing_by omega

theorem mas_lt : ∀ a, 2 ≤ a → mas a < a
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => by simp [mas]
  | 3, _ => by simp [mas]
  | a + 4, _ => by
    have ih := mas_lt ((a + 4) / 2) (by omega)
    rw [mas]
    omega
decreasing_by omega

/-- The unknown sock, `*sock`: `[| ~]`. -/
def Sock.dunno : Sock := Sock.mk Cape.no (A 0)

/-- The sock `[[| |] 0 0]`: a cell of which nothing else is known. -/
def Sock.darkCell : Sock := Sock.mk (Cape.cell Cape.no Cape.no) (C (A 0) (A 0))

/-- `+con:ca`: the cons of two capes, `[| |]` normalized to `|`. -/
def Ca.con (h t : Cape) : Cape := if h = Cape.no ∧ t = Cape.no then Cape.no else Cape.cell h t

namespace So

/-- `+knit:so`: the cons of two socks.  The product is a cell, and the cape says so: the cell `[| |]` of two
unknown capes is kept, where `+knit-fold:so` folds it into `|`. -/
def knit (one two : Sock) : Sock :=
  match one, two with
  | Sock.mk l d1, Sock.mk r d2 => Sock.mk (Cape.cell l r) (C d1 d2)
  | _, _ => Sock.void

/-- `+knit-fold:so`: the cons that folds `[| |]` into `|` (through `+con:ca`), for masks and for the parts of a
noun that may be an atom.  It is the `+knit:so` of before the cell capes. -/
def knitFold (one two : Sock) : Sock :=
  match one, two with
  | Sock.mk l d1, Sock.mk r d2 =>
    let c := Ca.con l r
    if c = Cape.no then Sock.dunno else Sock.mk c (C d1 d2)
  | _, _ => Sock.void

/-- `+cell:so`: the sock knows a cell: a cell cape, or the cape `&` over cell data.  `%void` knows none. -/
def cell : Sock → Bool
  | Sock.mk (Cape.cell _ _) _ => true
  | Sock.mk Cape.yes (Noun.cell _ _) => true
  | _ => false

/-- The loop of `+dark:so` on a cape: no `&` anywhere. -/
def capeDark : Cape → Bool
  | Cape.no => true
  | Cape.yes => false
  | Cape.cell h t => capeDark h && capeDark t

/-- `+dark:so`: nothing is known but that the noun is a cell, at some depth: a cell cape with no `&` in it.
`%void` and a sock whose cape is an atom are not dark. -/
def dark : Sock → Bool
  | Sock.mk (Cape.cell h t) _ => capeDark h && capeDark t
  | _ => false

/-- `+hed:so`. -/
def hed : Sock → Sock
  | Sock.void => Sock.void
  | Sock.mk c d =>
    match c, d with
    | Cape.no, _ => Sock.dunno
    | _, Noun.atom _ => Sock.dunno
    | Cape.yes, Noun.cell h _ => Sock.mk Cape.yes h
    | Cape.cell ch _, Noun.cell h _ => Sock.mk ch h

/-- `+tel:so`. -/
def tel : Sock → Sock
  | Sock.void => Sock.void
  | Sock.mk c d =>
    match c, d with
    | Cape.no, _ => Sock.dunno
    | _, Noun.atom _ => Sock.dunno
    | Cape.yes, Noun.cell _ t => Sock.mk Cape.yes t
    | Cape.cell _ ct, Noun.cell _ t => Sock.mk ct t

end So

/-! ## The strict reading of a sock

`Fits` (`Contract.lean`) reads a cell of capes that knows nothing as `|`: the atom `7` fits `[[| |] 0 0]`.
That is the reading of a bell and of an identity, where `[| |]` is folded.  The analysis keeps `[| |]` as the
claim "a cell", and the soft test of a direct call (`+cell-sound`) trusts it. -/

/-- The cell capes of `c` hold of `n`: wherever the cape is a cell, also `[| |]`, the noun is a cell. -/
def CapeCells : Cape → Noun → Prop
  | Cape.cell h t, n => ∃ nh nt, n = C nh nt ∧ CapeCells h nh ∧ CapeCells t nt
  | _, _ => True

/-- The noun `n` fits the sock in the strict reading: it fits (`Fits`), and every cell of the cape is a cell
of the noun.  Example: the atom `7` fits `[[| |] 0 0]` under `Fits` and does not fit it here; the cell
`[7 8]` fits it under both; on a sock with no `[| |]` in its cape the two readings agree
(`fitsStrict_iff_fits`). -/
def FitsStrict : Sock → Noun → Prop
  | Sock.void, _ => False
  | Sock.mk c d, n => FitsCape c d n ∧ CapeCells c n

/-- The part of a cape at a path.  Under `&` and under `|` there is no cape of a part: `|`. -/
def capeAt : Cape → List Bool → Cape
  | c, [] => c
  | Cape.cell h _, false :: π => capeAt h π
  | Cape.cell _ t, true :: π => capeAt t π
  | _, _ :: _ => Cape.no

/-- The cape of a sock; `|` for `%void`. -/
def Sock.capeD : Sock → Cape
  | Sock.void => Cape.no
  | Sock.mk c _ => c

/-- No `[| |]` in the cape, at any depth: the socks of bells (`+norm-sock`) and of identities (`+fold-dark`). -/
def Cape.noDark : Cape → Bool
  | Cape.cell Cape.no Cape.no => false
  | Cape.cell h t => h.noDark && t.noDark
  | _ => true

end SkaModel
end Formalization
