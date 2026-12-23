import checks.Mod.Decode
import checks.Mod.EpbData

/-! Track RN1, run 37 (2026-12-22), on the data of run 40: the model of the compile of one function at `%done`
against the compiler of the Hoon round of 2026-12-22 (the deferred `%mean` of `+soft-emit`: the goal's ops stay in
the epilogue block and the two copies hold the pop alone) with baking off, on the witness of the `epb` fix of
2026-12-21 (`EpbData`: 16 pokes, 48 `%done` compiles).  Every item of `doneOk` on every record: the run, the lazy need, the
soft map, `+coerce-lazy` and the straight of `(finish ~)` with its blocks, among them the two copies of the
epilogue that `+soft-emit` makes.  Control (not kept here): the same dump at the library before the round (the data of
run 37) differs from this model at item 16 (the blocks) on the 10 records of the five bodies that reach an
epilogue of more than one op, and on no other.  RUN 41 (2026-12-23): the data is the dump at the compiler of the
seventh Hoon round (`kno` of `+soft-emit`); the dump of run 40 fails this guard on the model of the seventh round
(the `checks` build `c6` of run 41), as it must: the witness reaches the cold path of a deferred `%mean`. -/

namespace Formalization.SkaModel.Mod.DoneEpb

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard EpbData.recs.length = 48
#guard diffsD (tabOf EpbData.codes) EpbData.recs = []

end Formalization.SkaModel.Mod.DoneEpb
