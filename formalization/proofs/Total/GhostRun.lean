import proofs.Sound.Compile.FinShapeStart
import proofs.Total.DrvStatic
import proofs.Sound.Compile.FinMono
import proofs.Sound.Compile.FinEnvCong

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The needs of a ghost table

A ghost table is the table of all the straights that some run of the driver made, never cut (the model cuts the cache
behind a compile, `pruneC`, so an entry that stays in the cache can lose the need of a bell that its compile read, and
`NaryOK (tabNeed c) ..` of the cache of the state is false after a cut).  This file has the needs `gneed` of such a
table and the statement `NeedSame`: a bell that a run compiled again gets the need the ghost table has.  `NeedSame` is
proved for the run of a poke in `GhostKeepsI.lean` (`ghost_poke_run`), from the congruence of `+compile-scc`
(`Drv.sccCongA`, `proofs/Sound/Compile/FinSccCong.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.Compiler (TreapMap)

variable {gul : Noun}

/-! ## The ghost table -/

/-! ### Its needs -/

/-- The needs of a ghost table. -/
def gneed (G : Bell → Option (Straight TM)) (a : Bell) : Option NeedOrd := (G a).map (·.need)

/-- **A bell that the run compiled again gets the need the ghost table has.**  Proved for the run of a
poke inside `ghost_poke_run` (`GhostKeepsI.lean`). -/
def NeedSame (c : Drv.Tbl (Straight TM)) (Q : Bell → Option (Straight TM)) : Prop :=
  ∀ b s s', Drv.get c b = some s → Q b = some s' → s.need = s'.need

/-! `NeedSame` is used by `ghost_poke_run` (`GhostKeepsI.lean`). -/

end Formalization.SkaModel.Total
