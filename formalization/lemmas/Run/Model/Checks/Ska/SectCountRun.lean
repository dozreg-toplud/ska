import core.Nock
import lemmas.Run.Model.Checks.Ska.RawStGenCheck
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
import lemmas.Run.Model.Ska.CoerceSoft
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompDirect
import lemmas.Run.Model.Ska.CompDirectM
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.CompRingRunH
import lemmas.Run.Model.Ska.CompRunLC
import lemmas.Run.Model.Ska.CompRunLCH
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
import lemmas.Run.Model.Ska.Opt
import lemmas.Run.Model.Ska.OptAliasField
import lemmas.Run.Model.Ska.RawInvCLSpec
import lemmas.Run.Model.Ska.SccLoopSoft
import lemmas.Run.Model.Ska.SccLoopSoft2
import lemmas.Run.Model.Ska.SccLoopSoftFin
import lemmas.Run.Model.Ska.SccLoopSoftTry
import lemmas.Run.Model.Ska.ShapeCol
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.SofModel
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `checks/Ska/SectCountRun.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

namespace Formalization.SkaModel.Raw.SectCountCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)

abbrev El := CGoalL LS × List (Lazy LS)
abbrev Stk := List El
/-- Track U12: what a sub-run sees of the runs around it: an enclosing run's start (its `Gen`, goal and region, the
length of the stack below its goal and of its goal's riders, to cut the stack down to the run's own), or the
test register of a `+fork` whose branches are being compiled (the mark `Pd` puts on the pending element); track U13:
or the atom register `+collapse-lazy-atom` returned, from that step until the step that defines it (`+forl`'s block
parameter in `%3` / `%5`, the tail block's `inc` in `%4`). -/
inductive Cx where
  | run (g : Comp.Gen TM) (goal : CGoalL LS) (region : List Nat) (nG nR : Nat)
  | pend (rc : Nat)
  | atom (r : Nat)

abbrev WrS := List Cx → List (Lazy LS) → Stk → (List Cx → CGoalL LS → List Nat → CMS TM (NextL LS)) → CGoalL LS → List Nat →
  CMS TM (NextL LS)

/-- The definitions of the blocks, as `defD` counts them (`Opt.blockDefs`). -/
def defsOf (s : GenSf TM) : List Nat := (TreapMap.tap s.g.blocks).flatMap fun (_, b) => Opt.blockDefs b

end Formalization.SkaModel.Raw.SectCountCheck
