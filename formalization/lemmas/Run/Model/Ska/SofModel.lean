import core.Nock
import lemmas.Run.Model.Compiler.CompSetTreapKeys
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRunLC
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.CompUnproxyTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.ShapeCol
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/SofModel.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

/-- `+cell-sound` (round of 2026-12-17; it replaces `+sound` of `(made p sup)`
at the two soft tests of `%2`): no noun of unknown shape is taken apart to
meet the need `ned` of the subject of a call.  Where parts are wanted, the
call site knows a cell (`k` is `a` of the info, the sock of the subject at
the call site that `+know` wrote).  A `%void` sock: no execution reaches
the call. -/
def cellSound : Sock → NeedOrd → Bool
  | _, NeedOrd.none => true
  | _, NeedOrd.this => true
  | _, NeedOrd.lax _ _ => true
  | Sock.void, _ => true
  | k, NeedOrd.both h t => So.cell k && (cellSound (So.hed k) h && cellSound (So.tel k) t)
  | k, NeedOrd.pair h t => So.cell k && (cellSound (So.hed k) h && cellSound (So.tel k) t)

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

end Comp
end SkaModel
end Formalization
