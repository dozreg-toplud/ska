import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRunLC
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.CompUnproxyTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.Sock
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

/-- **`+cell-sure`**: `none` is `-.k` of the sock `%void`. -/
def cellSure (sur : NeedOrd) (k : Sock) : Option Bool :=
  match sur with
  | NeedOrd.both _ _ => some true
  | NeedOrd.pair _ _ => some true
  | _ => match k with
    | Sock.void => Option.none
    | Sock.mk (Cape.cell _ _) _ => some true
    | Sock.mk Cape.yes (Noun.cell _ _) => some true
    | Sock.mk _ _ => some false

/-- **`+need-soft`**. -/
def needSoft : NeedOrd → NeedOrd → Sock → Option Bool
  | NeedOrd.none, _, _ => some false
  | NeedOrd.this, _, _ => some false
  | NeedOrd.lax _ _, _, _ => some false
  | NeedOrd.pair h t, sur, k => (cellSure sur k).bind fun c =>
      if c then orB (needSoft h (ordHed sur) (So.hed k)) (needSoft t (ordTel sur) (So.tel k)) else some true
  | NeedOrd.both h t, sur, k => (cellSure sur k).bind fun c =>
      if c then orB (needSoft h (ordHed sur) (So.hed k)) (needSoft t (ordTel sur) (So.tel k)) else some true

/-- **`+cell-sound`**: no noun of unknown shape is taken apart to meet the need `ned` of the subject of a call:
where parts are wanted, the sock `k` of the subject at the call site knows a cell (`+cell:so`).  A `%none`, a
`%this` and a `%lax` want no part; under `%void` no execution reaches the call. -/
def cellSound : Sock → NeedOrd → Bool
  | _, NeedOrd.none => true
  | _, NeedOrd.this => true
  | _, NeedOrd.lax _ _ => true
  | Sock.void, _ => true
  | k, NeedOrd.both h t => So.cell k && (cellSound (So.hed k) h && cellSound (So.tel k) t)
  | k, NeedOrd.pair h t => So.cell k && (cellSound (So.hed k) h && cellSound (So.tel k) t)

end Comp
end SkaModel
end Formalization
