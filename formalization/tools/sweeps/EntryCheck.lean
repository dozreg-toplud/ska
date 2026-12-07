import checks.Sweep
import checks.Glue.EntryCheck

/-!
# The full sweeps of `checks/Glue/EntryCheck.lean` (moved by track T5, 2026-12-07)

`EntryOK` through the oracle runs (`statsN`) of the whole `enumX` (both final passes) and `enumCX` (four
oracles), the static facts and the split / gap / `~` counts on the whole lists: the same expressions
compared with the same values as the guards at `bea76ba6` (106 s of the file's 122 s).  Run from
`formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/EntryCheck.lean
-/

namespace Formalization.SkaModel.Glue.EntryCheck
open Nock Opt Comp Raw Path Formalization.Sweep

def sweepsE : List (IO Bool) := [
  sweep "statsN (oraE 0) (enumX.map mono)" (· == ·) (fun _ => statsN (oraE 0) (enumX.map mono))
    [183600, 183600, 0, 0, 0, 0, 0, 0],
  sweep "statsN (oraE 0) (enumX.map naryX)" (· == ·) (fun _ => statsN (oraE 0) (enumX.map naryX))
    [183600, 183600, 0, 0, 0, 0, 0, 0],
  sweep "(List.range 4).all: statsN (oraE k) (enumCX.map (finishLUC envR))" (· == ·)
    (fun _ => (List.range 4).all fun k => statsN (oraE k) (enumCX.map (finishLUC (S := LS) (Map := FM) envR)) ==
      [178200, 178200, 0, 0, 0, 0, 0, 0]) true,
  sweep "(List.range 4).all: statsN (oraE k) (enumCX.map naryC)" (· == ·)
    (fun _ => (List.range 4).all fun k => statsN (oraE k) (enumCX.map naryC) == [178200, 178200, 0, 0, 0, 0, 0, 0]) true,
  sweep "(enumX.map mono ++ enumX.map naryX).all staticB" (· == ·)
    (fun _ => (enumX.map mono ++ enumX.map naryX).all staticB) true,
  sweep "(enumCX.map (finishLUC envR) ++ enumCX.map naryC).all staticB" (· == ·)
    (fun _ => (enumCX.map (finishLUC (S := LS) (Map := FM) envR) ++ enumCX.map naryC).all staticB) true,
  sweep "countB hasSplitB (enumX.map mono ++ enumX.map naryX)" (· == ·)
    (fun _ => countB hasSplitB (enumX.map mono ++ enumX.map naryX)) 8064,
  sweep "countB gapB (enumX.map mono ++ enumX.map naryX)" (· == ·)
    (fun _ => countB gapB (enumX.map mono ++ enumX.map naryX)) 1824,
  sweep "countB (fun c => !allNoneFreeB c.blocks) (enumX.map mono ++ enumX.map naryX)" (· == ·)
    (fun _ => countB (fun c => !allNoneFreeB c.blocks) (enumX.map mono ++ enumX.map naryX)) 0]

end Formalization.SkaModel.Glue.EntryCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Glue.EntryCheck.sweepsE
