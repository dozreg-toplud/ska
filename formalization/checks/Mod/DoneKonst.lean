import checks.Mod.Decode
import checks.Mod.KonstData

/-! Track RN1, run 41 (2026-12-22): the model of the compile of one function at `%done` against the compiler of the
fifth Hoon round of 2026-12-22 (`+mean-konst` takes the bell alone), under the default bake mode, on track FIN's
hand programs (`KonstData`: 12 pokes, 22 `%done` compiles).  Every item of `doneOk` on every record: the run, the
lazy need, the soft map, `+coerce-lazy` and the straight of `(finish ~)` with its blocks.  In the dump the compiler
pushes a constant (`%hcp`) at `const0` `const1` `gain0` `gain1` and defers the arm (`%hmp`) at the eight others:
the kinds of track FIN's twelve lines after the round.  Control (not kept here): the same pokes dumped at the
library before the round (14 compiles) differ from this model on 10 records (`stale0` `stale1` `stale2` `memo0`
`memo1` `nest0` `nest1` `kform0` at item 2, `gain0` `gain1` at item 16), the ten pokes whose kind the round
changes. -/

namespace Formalization.SkaModel.Mod.DoneKonst

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard KonstData.recs.length = 22
#guard diffsD (tabOf KonstData.codes) KonstData.recs = []

end Formalization.SkaModel.Mod.DoneKonst
