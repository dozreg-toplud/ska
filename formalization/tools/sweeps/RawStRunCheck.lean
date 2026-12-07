import checks.Sweep
import checks.Ska.RawStRunCheck

/-!
# The full sweeps of `checks/Ska/RawStRunCheck.lean` (moved by track T5, 2026-12-07)

`allW mode` at every mode the file checked, on the 257 + 171 + 55 registered `%done` runs: the same
expressions compared with the same values as the guards at `bea76ba6` (430 s of the file's 439 s; `allW 63`
alone 328 s).  Run from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/RawStRunCheck.lean
-/

namespace Formalization.SkaModel.Raw.RawStRunCheck
open Formalization.Sweep

def sweepsW : List (IO Bool) := [
  sweep "allW 0" (fun a b => decide (a = b)) (fun _ => allW 0) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 63" (fun a b => decide (a = b)) (fun _ => allW 63) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 64" (fun a b => decide (a = b)) (fun _ => allW 64) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 128" (fun a b => decide (a = b)) (fun _ => allW 128) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 256" (fun a b => decide (a = b)) (fun _ => allW 256) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 512" (fun a b => decide (a = b)) (fun _ => allW 512) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 1024" (fun a b => decide (a = b)) (fun _ => allW 1024) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 2048" (fun a b => decide (a = b)) (fun _ => allW 2048) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 4096" (fun a b => decide (a = b)) (fun _ => allW 4096) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allW 8192 (FAILS: DefFirst with the tree's entries as entries)" (fun a b => decide (a = b)) (fun _ => allW 8192)
    [(257, 257, 98, [159, 159, 159]), (171, 171, 23, [441, 441, 441]), (55, 55, 27, [141, 141, 913])],
  sweep "allW 16384" (fun a b => decide (a = b)) (fun _ => allW 16384) [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])]]

end Formalization.SkaModel.Raw.RawStRunCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.RawStRunCheck.sweepsW
