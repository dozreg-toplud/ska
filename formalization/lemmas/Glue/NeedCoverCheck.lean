import lemmas.Ska.SccLoopShapeCheck
import lemmas.Glue.NeedCover

/-! # `NeedCover`'s statements executed (track SR3)

On the 109 `%must` / `%may` compiles of `Ska/SccLoopShapeCheck.lean` (the real compiler's
`+run-shape` laze, reproduced by the model, `runOk`): the collapsed need reads at least what every
branch reads, `coverLe (lazeCollapseT l cape) (lazeMay l cape)` (**`coverLe_collapse_may`**), and the
trees are normal. -/

namespace Formalization.SkaModel.Glue.NeedCoverCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.ShapeData
open Formalization.SkaModel.SccLoop.ShapeCheck
open Formalization.Compiler (TSet)

mutual
/-- Every sure of a tree is normal (a Bool). -/
def i2N : I2 → Bool
  | I2.mk s f => ordNormal s && i2NF f
def i2NF : List (I2 × I2) → Bool
  | [] => true
  | (y, n) :: r => i2N y && i2N n && i2NF r
end

/-- The collapse, the may need, and whether the collapse covers it, on a compile. -/
def colMay (r : ShapeRec) : Option (NeedOrd × NeedOrd × Bool) :=
  match decode r with
  | none => none
  | some d => match runOf TSet codes r d with
    | none => none
    | some (l, _) =>
      match lazeCollapseT l d.cape, lazeMay l d.cape, i12 d.cape (lazeToI1 l) with
      | some c, some m, some t => some (c, m, i2N t)
      | _, _, _ => none

def coverOk (r : ShapeRec) : Bool :=
  match colMay r with
  | some (c, m, n) => Glue.coverLe c m && n
  | none => false

#guard recs.all coverOk
-- the collapse reads strictly more than the may need on some compiles
#eval (recs.filter fun r => (colMay r).any fun (c, m, _) => c != m).length
#eval (recs.filter fun r => (colMay r).any fun (c, m, _) => Glue.coverLe m c && c != m).length

end Formalization.SkaModel.Glue.NeedCoverCheck
