import lemmas.Glue.NeedCoverDrop
import checks.Ska.SccLoopShapeRegCheck

/-!
# `DropFree` on the sweep compiles of the REGISTERED sets (track SR4)

`Glue.DropFree` (`lemmas/Glue/NeedCoverDrop.lean`: the may need of `+run-shape`'s run reads at least what
the run with every callee impure reads; false where the run drops a pure call that the need would read)
on every sweep compile of the dumps of `checks/Ska/SccLoopShapeRegCheck.lean` (the `%must` / `%may`
compiles of `member` in the hint runs of the registered sets, track X13), at the environment `envS` of
that file (`pure` from the case's code table, as the Hoon reads it), over `TSet`.  Per set: the compiles,
those with a pure callee in the views (`mem ++ out`) or the code table, those whose run is `none`, and
those that are NOT drop-free; then the first few of the latter (case, mug, mode).  Run from
`formalization/` (in no library; `lemmas` and those `checks` data modules built):

    tools/heavy.sh 4G lake env lean --run tools/sweeps/NeedCoverDropReg.lean

It ends with `same` when every compile decodes and runs (the counts are the finding), else `DIFF`.
-/

namespace Formalization.SkaModel.Glue.NeedCoverDropReg

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.ShapeData (ShapeRec)
open Formalization.SkaModel.SccLoop.ShapeRegCheck (envS pureOf)
open Formalization.Compiler (TSet)

/-- The environment of a sweep compile at `envS`. -/
def envOfRec (codes : List (String × List String)) (r : ShapeRec) (d : ShapeCheck.Dec) : ShapeEnv :=
  shapeEnvOf (ShapeCheck.shapeXOf codes r.cs d.mem d.out) (envS codes r.cs d.mem d.out)

/-- Per compile: decodes, has a pure callee (views or code table), runs, drop-free. -/
def recInfo (codes : List (String × List String)) (r : ShapeRec) : Option (Bool × Bool × Bool) :=
  (ShapeCheck.decode r).map fun d =>
    let env := envOfRec codes r d
    let pu := (d.mem ++ d.out).any (·.pure) || (pureOf codes r.cs).any (·.2)
    let runs := (runShape (S := TSet) env none d.nm GoalS.done rsSt0).isSome
    (pu, runs, Glue.DropFree (S := TSet) env none d.nm rsSt0 d.cape)

def sets : List (String × List ShapeRec × List (String × List String)) :=
  [("mutual", ShapeMutualData.recs, ShapeMutualData.codes),
   ("mutsoft", ShapeMutSoftData.recs, ShapeMutSoftData.codes),
   ("order", ShapeOrderData.recs, ShapeOrderData.codes),
   ("finish", ShapeFinishData.recs, ShapeFinishData.codes),
   ("zero", ShapeZeroData.recs, ShapeZeroData.codes),
   ("soft", ShapeSoftData.recs, ShapeSoftData.codes),
   ("call", ShapeCallData.recs, ShapeCallData.codes),
   ("regsmall", ShapeRegSmallData.recs, ShapeRegSmallData.codes),
   ("sweep", ShapeSweepData.recs, ShapeSweepData.codes),
   ("later", ShapeLaterData.recs, ShapeLaterData.codes)]

def run (_ : List String) : IO UInt32 := do
  let mut ok := true
  let mut tot := 0
  let mut totPure := 0
  let mut totDrop := 0
  for (nm, recs, codes) in sets do
    let infos := recs.map fun r => (r, recInfo codes r)
    let nDec := (infos.filter fun p => p.2.isSome).length
    let nPure := (infos.filter fun p => p.2.any (·.1)).length
    let nRun := (infos.filter fun p => p.2.any (·.2.1)).length
    let bad := infos.filter fun p => p.2.any fun x => !x.2.2
    IO.println s!"{nm}: compiles {recs.length} decode {nDec} pure-callee {nPure} run {nRun} not-drop-free {bad.length}"
    for (r, _) in bad.take 5 do
      IO.println s!"  {r.cs} {r.b} must {r.must}"
    (← IO.getStdout).flush
    ok := ok && nDec == recs.length && nRun == recs.length
    tot := tot + recs.length
    totPure := totPure + nPure
    totDrop := totDrop + bad.length
  IO.println s!"total: compiles {tot} pure-callee {totPure} not-drop-free {totDrop}"
  IO.println (if ok then "same" else "DIFF")
  return if ok then 0 else 1

end Formalization.SkaModel.Glue.NeedCoverDropReg

def main (args : List String) : IO UInt32 := Formalization.SkaModel.Glue.NeedCoverDropReg.run args
