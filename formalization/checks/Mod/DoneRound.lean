import checks.Mod.Decode
import checks.Mod.RoundData

/-! Track RL2 (2026-12-20): the model of the compile of one function at `%done` against the compiler of the Hoon
round of 2026-12-20 on the witnesses of its three changes (`RoundData`: 114 pokes, 229 `%done` compiles).  Every
item of `doneOk` on every record: the run, the lazy need, the soft map, `+coerce-lazy` (changes (A) and (B)) and
the straight of `(finish ~)` with its blocks (change (C): the walks in front of a fall). -/

namespace Formalization.SkaModel.Mod.DoneRound

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard RoundData.recs.length = 229
#guard diffsD (tabOf RoundData.codes) RoundData.recs = []

end Formalization.SkaModel.Mod.DoneRound
