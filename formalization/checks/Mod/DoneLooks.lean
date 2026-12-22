import checks.Mod.Decode
import checks.Mod.LooksData

/-! Track RN1, run 39 (2026-12-22): the model of the compile of one function at `%done` against the compiler of
the Hoon round of 2026-12-22 (`+looks`: every fold over a look set takes the axes from the largest down), on
track FIN's programs with looks under looks (`LooksData`: 28 pokes, 84 `%done` compiles).  Every item of
`doneOk` on every record: the run, the lazy need, the soft map, `+coerce-lazy` and the straight of `(finish ~)`
with its blocks.  Control (not kept here): the same pokes dumped at the library before the round differ from
this model. -/

namespace Formalization.SkaModel.Mod.DoneLooks

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard LooksData.recs.length = 84
#guard diffsD (tabOf LooksData.codes) LooksData.recs = []

end Formalization.SkaModel.Mod.DoneLooks
