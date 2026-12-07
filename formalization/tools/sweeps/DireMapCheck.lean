import checks.Sweep
import checks.Ska.DireMapCheck

/-!
# The full sweeps of `checks/Ska/DireMapCheck.lean` (moved by track T5, 2026-12-07)

`+compile-unary` and the ring model on the 241 / 223 tables of `tabdump.py` (`tabsT`): the same expressions
compared with the same values as the guards at `bea76ba6` (52 s of the file's 78 s).  Run from
`formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/DireMapCheck.lean
-/

open Formalization.SkaModel.Raw.DireMapCheck
open Formalization.SkaModel.SccLoop
open Formalization.Sweep

namespace Formalization.SkaModel.Raw.DireMapCheck.Sweeps

def sweepsDM : List (IO Bool) := [
  Formalization.Sweep.sweep "unaryOf tabsT" (· == ·) (fun _ => let u := unaryOf tabsT; (u.1, u.2.1, tallyF u.2.2))
    (241, 241, 241, [0, 0, 0, 0, 0, 0, 0, 0], 6199, 240),
  Formalization.Sweep.sweep "ringOf tabsT" (· == ·) (fun _ => let u := ringOf tabsT; (u.1, u.2.1, tallyF u.2.2))
    (223, 223, 223, [0, 0, 0, 0, 0, 0, 0, 0], 5058, 222)]

end Formalization.SkaModel.Raw.DireMapCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.DireMapCheck.Sweeps.sweepsDM
