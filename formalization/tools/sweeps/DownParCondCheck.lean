import checks.Sweep
import checks.Ska.DownParCondCheck

/-!
# The full sweeps of `checks/Ska/DownParCondCheck.lean` (moved by track T5, 2026-12-07)

`allC hm` at every hook mode the file checked, on the 257 + 171 + 55 registered `%done` runs: the same
expressions compared with the same values as the guards at `bea76ba6` (135 s of the file's 136 s).  Run
from `formalization/` (in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/DownParCondCheck.lean
-/

namespace Formalization.SkaModel.Raw.DownParCondCheck
open Formalization.Sweep

def sweepsC : List (IO Bool) := [
  sweep "allC 0" (fun a b => decide (a = b)) (fun _ => allC 0)
    [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allC 32" (fun a b => decide (a = b)) (fun _ => allC 32)
    [(257, 257, 0, []), (171, 171, 9, [517, 517, 517]), (55, 55, 2, [2289, 2289])],
  sweep "allC (1 + 2 + 4 + 8 + 16 + 64 + 128 + 256 + 512)" (fun a b => decide (a = b)) (fun _ => allC (1 + 2 + 4 + 8 + 16 + 64 + 128 + 256 + 512))
    [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allC 1024" (fun a b => decide (a = b)) (fun _ => allC 1024)
    [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allC (8192 + 16384 + 32768 + 65536 + 131072 + 262144 + 524288 + 1048576)" (fun a b => decide (a = b)) (fun _ => allC (8192 + 16384 + 32768 + 65536 + 131072 + 262144 + 524288 + 1048576))
    [(257, 257, 0, []), (171, 171, 0, []), (55, 55, 0, [])],
  sweep "allC 2097152" (fun a b => decide (a = b)) (fun _ => allC 2097152)
    [(257, 257, 0, []), (171, 171, 9, [517, 517, 517]), (55, 55, 5, [2289, 2289, 3681])],
  sweep "allC 4194304" (fun a b => decide (a = b)) (fun _ => allC 4194304)
    [(257, 257, 0, []), (171, 171, 9, [517, 517, 517]), (55, 55, 5, [2289, 2289, 3681])],
  sweep "allC 8388608" (fun a b => decide (a = b)) (fun _ => allC 8388608)
    [(257, 257, 0, []), (171, 171, 3, [1307, 1307, 1307]), (55, 55, 3, [3681, 3823, 3823])]]

end Formalization.SkaModel.Raw.DownParCondCheck

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.Raw.DownParCondCheck.sweepsC
