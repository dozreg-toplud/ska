import checks.Mod.Decode
import checks.Mod.HeadData

/-! Track RN1, run 41 (2026-12-23): the model of the compile of one function at `%done` against the compiler of the
seventh Hoon round of 2026-12-23 (`kno` of `+soft-emit`: the head of the trap rebuilt on the cold path of a deferred
`%mean` is the arm's formula), under the default bake mode, on track FIN's hand programs (`HeadData`: 12 pokes, 51
`%done` compiles).  Every item of `doneOk` on every record: the run, the lazy need, the soft map, `+coerce-lazy`
and the straight of `(finish ~)` with its blocks.  Control (not kept here): the same pokes dumped at the library
before the round (51 compiles) differ from this model on 6 records, at item 16 (the blocks): the three pokes of
`repro` and the three of `h16`, which runs in the same threaded state. -/

namespace Formalization.SkaModel.Mod.DoneHead

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard HeadData.recs.length = 51
#guard diffsD (tabOf HeadData.codes) HeadData.recs = []

end Formalization.SkaModel.Mod.DoneHead
