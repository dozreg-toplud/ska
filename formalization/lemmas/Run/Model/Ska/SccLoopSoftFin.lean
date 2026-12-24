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
import lemmas.Run.Model.Ska.SccLoopSoft
import lemmas.Run.Model.Ska.ShapeCol
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.SofModel
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/SccLoopSoftFin.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`+soft-axes`** (Hoon line 5665): the place of each register of the callee's need in its
subject, as an association list whose first match is the last `+put:by`.  `none` is the crash
`%lax-in-a-shape`: the need of a callee holds no `%lax`. -/
def softAxes : Need → Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | Need.none, _, m => some m
  | Need.lax _ _ _ _, _, _ => Option.none
  | Need.this r, axe, m => some ((r, axe) :: m)
  | Need.pair h t, axe, m => (softAxes h (Hoon.pegF axe 2) m).bind fun m => softAxes t (Hoon.pegF axe 3) m
  | Need.both r h t, axe, m =>
      (softAxes h (Hoon.pegF axe 2) ((r, axe) :: m)).bind fun m => softAxes t (Hoon.pegF axe 3) m

/-- The moves of the parts the callee takes whole (line 5338). -/
def softMoves (tops : List (Nat × Nat × Need)) : List Pole :=
  tops.filterMap fun (_, r, ned) =>
    match ned with
    | Need.this d => if r = d then none else some (Pole.mov r d)
    | Need.both d _ _ => if r = d then none else some (Pole.mov r d)
    | _ => none

/-- **`+soft-done`** (line 5299) on the list `~(tap by soft.gen)`, `+soft-emit` of each entry `[o s]`
by the model `E` (`fun _ => softEmitT` here, `softEmit` of `SccLoopSoftTry.lean`). -/
def softDoneL (E : Nat → SoftCall → CM Map Unit) : List (Nat × SoftCall) → CM Map Unit
  | [] => pure ()
  | (o, s) :: rest => do E o s; softDoneL E rest

/-- `+soft-done` on a state: nothing when dropping. -/
def softDone (E : Nat → SoftCall → CM Map Unit) (tapS : Map SoftCall → List (Nat × SoftCall)) (st : GenSf Map) :
    Option (Gen Map) :=
  if st.g.drop then some st.g else (softDoneL E (tapS st.soft) st.g).map (·.2)

end Comp
end SkaModel
end Formalization
