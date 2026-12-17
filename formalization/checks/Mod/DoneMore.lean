import checks.Mod.Decode
import lemmas.Ska.SccLoopHintData
import lemmas.Ska.SccLoopFlagData
import lemmas.Ska.SccLoopMedeData

/-! Track MOD: the model of the compile of one function at `%done` against the older sets of `%done` records
(`DoneRec` with no ring list: the ring of a callee is read from its jet flag). -/

namespace Formalization.SkaModel.Mod.DoneMore

open Formalization.SkaModel.Mod Formalization.SkaModel.SccLoop

def diffsD (tab : List (Nock.Noun × Nomm × Bool)) (recs : List RealData.DoneRec) : List (Nat × String × Nat) :=
  (recs.zipIdx.map fun (r, i) => (i, r.cs, doneOk tab none r)).filter fun x => x.2.2 != 0

#guard HintData.recs.length = 47
#guard diffsD (tabOf HintData.codes) HintData.recs = []

/-! `RealData` has no code table: `+sound-far` and `+hinted` then read no callee, and the 65 compiles agree so. -/
#guard RealData.recs.length = 65
#guard diffsD [] RealData.recs = []

/-! `FlagData` and `MedeData` are OLD dumps (2026-12-06, before the relink of 2026-12-15 to the flat lazy need): their
`laz` is in the old layout of `need-lazy` and no record decodes.  Pinned, so that a regenerated file shows here. -/
#guard (FlagData.recs.map fun r => doneOk [] none r).all (· == 1) && FlagData.recs.length == 87
#guard (MedeData.recs.map fun r => doneOk [] none r).all (· == 1) && MedeData.recs.length == 24

end Formalization.SkaModel.Mod.DoneMore
