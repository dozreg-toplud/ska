import lemmas.Glue.NeedCoverDrop
import lemmas.Ska.SccLoopShapeCheck
import lemmas.Glue.SoftContractFallsData

/-! # `DropFree` executed (track SR4)

* **The two live falls of real code with a dump**, `u4-8` and `u5-41` (`SccLoop.PessFalls.falls`, the
  pessimized `%done` compiles of S6's `sccreal.py --pess --falls`): the model's `runShape` with the
  environment of the dump (`envOf` of the members and outside callees, the code table holding the bell's
  own nomm) reproduces the dumped plain need `need-new` (`%must` collapse, baked); every callee is a
  member of the SCC (`out` empty: one member at `u4-8`, two at `u5-41`) and none is pure, so the run
  drops nothing (`dropFree_of_noPure`: no pure callee, no drop) and `DropFree` is true.  The other three
  live falls of `pess0` (`u4-9`, `u4-53`, `u5-57`) have no dump of their compile: not executed.
* **The 109 sweep compiles of `Ska/SccLoopShapeCheck.lean`** (`%must` and `%may` compiles of the 18
  formulas of `sccloop.py`, the environment of `runOf`): the counts of `DropFree`, and every compile
  where it is false has a pure callee.
* The model runs over `TSet` (the theorems' `CSet` in the order of `+rep:in`, as in
  `Glue/NeedCoverCheck.lean`).  About 2 s. -/

namespace Formalization.SkaModel.Glue.NeedCoverDropCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.ShapeData
open Formalization.SkaModel.SccLoop.ShapeCheck
open Formalization.Compiler (TSet)

/-! ## The live falls -/

/-- The environment of a `%done` compile: the members' and outside callees' views, `pure` and jets;
the code table holds the bell's own nomm. -/
def fallEnv (d : RealCheck.Dec) (b : Bell) : ShapeEnv :=
  shapeEnvOf ⟨fun b' => ((RealCheck.look (d.mem ++ d.out) b'.toNoun).map (·.jet)).getD false,
    fun b' => if b'.toNoun == b.toNoun then some d.nm else none⟩ (RealCheck.envOf d.mem d.out)

/-- At a live fall: no outside callee, no pure member, the model's run reproduces `need-new`, and
`DropFree`. -/
def fallOk (pr : PessData.PessRec) : Bool :=
  match RealCheck.decode pr.d, bellOf (nounOfStr pr.c.bell) with
  | some d, some b =>
    let env := fallEnv d b
    d.out.isEmpty && d.mem.all (fun e => !e.pure) &&
      ((runShape (S := TSet) env none d.nm GoalS.done rsSt0).bind fun p =>
        (collapseOf Mode.must p.1 d.cape).map fun c => bakeNeedOrd c (Sock.mk d.cape d.data)) == some d.nn &&
      Glue.DropFree (S := TSet) env none d.nm rsSt0 d.cape
  | _, _ => false

#guard PessFalls.falls.map (·.d.cs) == ["u4-8", "u5-41"]
#guard PessFalls.falls.map (fun pr => ((RealCheck.decode pr.d).map (·.mem.length))) == [some 1, some 2]
#guard PessFalls.falls.all fallOk

/-! ## The sweep compiles -/

/-- `DropFree` on a sweep compile, and whether it has a pure callee. -/
def sweepDF (r : ShapeRec) : Option (Bool × Bool) :=
  (ShapeCheck.decode r).map fun d =>
    (Glue.DropFree (S := TSet) (shapeEnvOf (shapeXOf codes r.cs d.mem d.out) (envOf d.mem d.out)) none
      d.nm rsSt0 d.cape, (d.mem ++ d.out).any (·.pure))

#eval recs.length
#eval (recs.filter fun r => (sweepDF r).any (·.1)).length
#eval (recs.filter fun r => (sweepDF r).any (·.2)).length
#eval (recs.filter fun r => (sweepDF r).any fun p => !p.1).map (·.cs)

#check @fallEnv
#check @fallOk
#check @sweepDF

end Formalization.SkaModel.Glue.NeedCoverDropCheck
