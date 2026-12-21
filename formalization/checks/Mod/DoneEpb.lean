import checks.Mod.Decode
import checks.Mod.EpbData

/-! Track RN1, run 37 (2026-12-22): the model of the compile of one function at `%done` against the compiler of
the Hoon round of 2026-12-21 (the `epb` fix of `+soft-emit`) with baking off, on the witness of the fix
(`EpbData`: 16 pokes, 48 `%done` compiles).  Every item of `doneOk` on every record: the run, the lazy need, the
soft map, `+coerce-lazy` and the straight of `(finish ~)` with its blocks, among them the two copies of the
epilogue that `+soft-emit` makes.  Control (not kept here): the same dump at the library before the fix differs
from this model. -/

namespace Formalization.SkaModel.Mod.DoneEpb

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard EpbData.recs.length = 48
#guard diffsD (tabOf EpbData.codes) EpbData.recs = []

end Formalization.SkaModel.Mod.DoneEpb
