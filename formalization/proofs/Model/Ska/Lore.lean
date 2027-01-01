import proofs.Model.Ska.Types

/-! # `$lore`: what the collapse of a shape knows of a subject

`+$  lore  [les=cape hel=cape]` of `desk/lib/nock-compilation.hoon`: the cape of the bell (`les`), and what every
call site holds of the subject in registers of their own (`hel`, `+heft`).  `+hed-lore` and `+tel-lore` take the
head and the tail of both (`Lore.hed`, `Lore.tel`), by `hed:ca` and `tel:ca` (`capeHed`, `capeTel`: an atom of a
cape is its own head and tail).

`hel` only chooses a shape: at a fork that reads a noun on one branch only, the noun is split where `hel` is a
cell.  No law reads it as a fact about the callers, so every law about the collapse is stated for an arbitrary
lore. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- `hed:ca`. -/
def capeHed : Cape → Cape
  | Cape.cell h _ => h
  | c => c

/-- `tel:ca`. -/
def capeTel : Cape → Cape
  | Cape.cell _ t => t
  | c => c

/-- `?=(@ c)` of a cape: it is `&` or `|`. -/
def capeAtom : Cape → Bool
  | Cape.cell _ _ => false
  | _ => true

/-- `$lore`. -/
structure Lore where
  les : Cape
  hel : Cape
  deriving DecidableEq, Repr

namespace Lore

/-- `+hed-lore`. -/
def hed (l : Lore) : Lore := ⟨capeHed l.les, capeHed l.hel⟩

/-- `+tel-lore`. -/
def tel (l : Lore) : Lore := ⟨capeTel l.les, capeTel l.hel⟩

/-- `&(?=(@ les.less) ?=(@ hel.less))`: neither the bell nor the call sites have a cell here. -/
def flat (l : Lore) : Bool := capeAtom l.les && capeAtom l.hel

/-- The noun of a lore. -/
def toNoun (l : Lore) : Noun := C l.les.toNoun l.hel.toNoun

/-- The lore of a bell of which no call site holds a part: `[les |]`. -/
def ofCape (les : Cape) : Lore := ⟨les, Cape.no⟩

end Lore

end Comp
end SkaModel
end Formalization
