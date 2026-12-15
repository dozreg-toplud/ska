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
import lemmas.Run.Model.Ska.CompDirectM
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CoerceSoft.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **`+soft-cons`** (line 5665): the callee's subject from `tom`, the need and the sock. -/
def softConsM (tom : List (Nat × Nat)) : Need → Nat → Sock → CM Map (List Pole × Nat)
  | ned, axe, k => match tom.lookup axe with
    | some r => pure ([], r)
    | none => match ned with
      | Need.this r => pure ([], r)
      | Need.both r _ _ => pure ([], r)
      | Need.none => do
        let r ← re
        match k with
        | Sock.mk _ d => pure ([Pole.imm d r], r)
        | Sock.void => crashM
      -- `%lax-in-a-shape`: the need of a callee holds no `%lax`
      | Need.lax _ _ _ _ => crashM
      | Need.pair h t => do
        let (oh, rh) ← softConsM tom h (Hoon.pegF axe 2) (So.hed k)
        let (ot, rt) ← softConsM tom t (Hoon.pegF axe 3) (So.tel k)
        let r ← re
        pure (oh ++ ot ++ [Pole.con rh rt r], r)

end Comp
end SkaModel
end Formalization
