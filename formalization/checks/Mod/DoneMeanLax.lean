import checks.Mod.Decode
import checks.Mod.MeanLaxData

/-! Track RN1, run 40 (2026-12-22): the model of the compile of one function at `%done` against the compiler of
the Hoon round of 2026-12-22 (the deferred `%mean` of `+soft-emit`: the goal's ops stay in the epilogue block and
the two copies hold the pop alone), under the default bake mode, on track TOT's programs (`MeanLaxData`: 14
pokes, 42 `%done` compiles).  Every item of `doneOk` on every record: the run, the lazy need, the soft map,
`+coerce-lazy` and the straight of `(finish ~)` with its blocks, among them the epilogue block and its two
copies.  Control (not kept here): the same pokes dumped at the library before the round differ from this model
at item 16 (the blocks) on the 8 records of the programs 2, 4, 5 and 7, and on no other. -/

namespace Formalization.SkaModel.Mod.DoneMeanLax

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard MeanLaxData.recs.length = 42
#guard diffsD (tabOf MeanLaxData.codes) MeanLaxData.recs = []

end Formalization.SkaModel.Mod.DoneMeanLax
