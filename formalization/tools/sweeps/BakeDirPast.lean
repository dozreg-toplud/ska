import checks.Sweep
import checks.Glue.BakeDirPast

/-!
# The full run of `checks/Glue/BakeDirPast.lean` (track BP1, 2026-12-09)

The candidate's contract (the frame of `NextGC0`, the sites' steps, the semantics against `+mink` at
three callees) on all 4,128 nomms of the `+past-fork` row it takes in (the guard there runs every 32nd;
here about 420 s): the frame at all 99,072 runs at each env; the sites' steps at the 24 goals phase S 90,112,
`+leap` 1,888, `+kerf` 10,856, `+fork` 2,360; the 123,840 compiles' sites `%done` 1,056, phase S 107,808,
`+leap` 2,832, `+kerf` 12,744, `+fork` 7,080; all 990,720 runs agree with `+mink`, 232,100 give a value,
53,120 of those at a compile with a site at a goal with an entry.
Run from `formalization/` (in no library; `checks.Glue.BakeDirPast` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/BakeDirPast.lean
-/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck.Past
open Formalization.Sweep

def sweepsPast : List (IO Bool) := [
  Formalization.Sweep.sweep "contract inP" (· == ·) (fun _ => contract inP)
    ([99072, 0, 0, 0, 0, 0, 0, 0, 0, 0], [99072, 0, 0, 0, 0, 0, 0, 0, 0, 0],
     [0, 90112, 1888, 10856, 2360, 0, 0, 0, 0, 0], [1056, 107808, 2832, 12744, 7080, 0, 0, 0, 0, 0],
     [990720, 0, 0, 0, 0, 0, 0, 0, 0, 0], 232100, 53120)]

end Formalization.SkaModel.SccLoop.BakeDirCheck.Past

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.SccLoop.BakeDirCheck.Past.sweepsPast
