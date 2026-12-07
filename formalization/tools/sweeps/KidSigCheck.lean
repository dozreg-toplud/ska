import checks.Sweep
import checks.Ska.KidSigCheck

/-!
# The full sweeps of `checks/Ska/KidSigCheck.lean` (moved by track O50g, 2026-12-07)

The parameters with a `~` edge on all 1,076 raw straights (`rawSigs`, `twoSig`) and mode `2` after every pass (`corpusG`; 310 s of the file's 337 s).  The same expressions compared with the same values as the guards at `b0a08191`.  Run from `formalization/`
(in no library; `checks` built):

    tools/heavy.sh 8G lake env lean --run tools/sweeps/KidSigCheck.lean
-/

open Formalization SkaModel Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck KidSigCheck Formalization.Sweep

namespace Formalization.SkaModel.KidSigCheck.Sweeps

def sweepsKSg : List (IO Bool) := [
  sweep "rawSigs" (· == ·) (fun _ => let r := rawSigs data; ((r.map fun x => (x.1, x.2.1)).eraseDups.length, r.length, r.all (·.2.2.2.2)))
    (70, 265, true),
  sweep "twoSig" (· == ·) (fun _ => twoSig data) [(549, 2983, 0, [4390, 2982]), (549, 3122, 0, [4324, 3121]), (549, 3331, 0, [4258, 3330]),
    (549, 3610, 0, [4192, 3609]), (954, 1390, 0, [2655, 2654])],
  sweep "corpusG 2, every pass" (· == ·) (fun _ => corpusG 2 []) (1076, 7628, 535, 1, [])]

end Formalization.SkaModel.KidSigCheck.Sweeps

def main : IO UInt32 := Formalization.Sweep.runAll Formalization.SkaModel.KidSigCheck.Sweeps.sweepsKSg
