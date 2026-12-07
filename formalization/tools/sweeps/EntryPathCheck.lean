import checks.Sweep
import checks.Glue.EntryPathCheck

/-!
# The full sweeps of `checks/Glue/EntryPathCheck.lean` (moved by track T5, 2026-12-07)

The tallies `tallyKL` of `CelAnn` / `CelGuardP` on the 7,920 nomms of `enumDX` (`+mono-try-call` and n-ary)
and on the 3,960 of `enumCX`, and the path-only splits: the same expressions compared with the same values
as the guards at `bea76ba6` (306 s of the file's 310 s).  Run from `formalization/` (in no library;
`checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/EntryPathCheck.lean
-/

namespace Formalization.SkaModel.Glue.EntryPathCheck
open Nock Opt Comp Raw Path EntryCheck Formalization.Sweep

def sweepsEP : List (IO Bool) := [
  sweep "tallyKL dxMono" (· == ·) (fun _ => tallyKL dxMono) [0, 5806, 0, 77, 0, 2037],
  sweep "countB (fun c => pathOnlyB c.blocks) dxMono" (· == ·) (fun _ => countB (fun c => pathOnlyB c.blocks) dxMono) 7920,
  sweep "tallyKL dxNary" (· == ·) (fun _ => tallyKL dxNary) [0, 5921, 0, 0, 0, 1999],
  sweep "countB (fun c => pathOnlyB c.blocks) dxNary" (· == ·) (fun _ => countB (fun c => pathOnlyB c.blocks) dxNary) 0,
  sweep "tallyKL cxMono" (· == ·) (fun _ => tallyKL cxMono) [0, 3011, 0, 0, 0, 949],
  sweep "tallyKL (enumCX.map naryC)" (· == ·) (fun _ => tallyKL (enumCX.map naryC)) [0, 3011, 0, 0, 0, 949]]

end Formalization.SkaModel.Glue.EntryPathCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Glue.EntryPathCheck.sweepsEP
