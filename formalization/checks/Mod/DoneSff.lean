import checks.Mod.Decode
import checks.Mod.SffData

/-! Track RN1, run 40 (2026-12-22): the model of the compile of one function at `%done` against the compiler of the
second Hoon round of 2026-12-22 (`+safe-fol-fol` answers `|` for `[%0 0]`: a crash is no safe formula part), under
the default bake mode, on track FIN's hand programs (`SffData`: 60 pokes, 158 `%done` compiles).  Every item of
`doneOk` on every record: the run, the lazy need, the soft map, `+coerce-lazy` and the straight of `(finish ~)`
with its blocks.  Control (not kept here): the same pokes dumped at the library before the round (148 compiles)
differ from this model on 32 records (the programs `b1` to `b5`, `d5`, `d6` at item 4, `e1`, `e2` at item 3), and
with baking off the two libraries dump the same bytes. -/

namespace Formalization.SkaModel.Mod.DoneSff

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard SffData.recs.length = 158
#guard diffsD (tabOf SffData.codes) SffData.recs = []

end Formalization.SkaModel.Mod.DoneSff
