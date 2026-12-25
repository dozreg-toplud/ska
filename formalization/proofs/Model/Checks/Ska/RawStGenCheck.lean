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
import proofs.Model.Ska.CoerceSoft
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompDirect
import proofs.Model.Ska.CompDirectM
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRingCall
import proofs.Model.Ska.CompRingRunH
import proofs.Model.Ska.CompRunLC
import proofs.Model.Ska.CompRunLCH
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
import proofs.Model.Ska.Opt
import proofs.Model.Ska.OptAliasField
import proofs.Model.Ska.SccLoopSoft
import proofs.Model.Ska.SccLoopSoft2
import proofs.Model.Ska.SccLoopSoftFin
import proofs.Model.Ska.SccLoopSoftTry
import proofs.Model.Ska.Sock
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

namespace Formalization.SkaModel.Raw.RawStGenCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

abbrev TM := Formalization.Compiler.TreapMap Formalization.Hoon.mugF

end Formalization.SkaModel.Raw.RawStGenCheck
