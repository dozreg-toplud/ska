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

/-- `+con:ca`: the cons of two capes, `[| |]` normalized to `|`. -/
def Ca.con (h t : Cape) : Cape := if h = Cape.no ∧ t = Cape.no then Cape.no else Cape.cell h t

namespace So

/-- `+knit:so`: the cons of two socks. -/
def knit (one two : Sock) : Sock :=
  match one, two with
  | Sock.mk l d1, Sock.mk r d2 =>
    let c := Ca.con l r
    if c = Cape.no then Sock.dunno else Sock.mk c (C d1 d2)
  | _, _ => Sock.void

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

end SkaModel
end Formalization
