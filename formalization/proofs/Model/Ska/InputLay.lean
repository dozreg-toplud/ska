import proofs.Model.Ska.CompTop
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.SccLoopSoftTry

namespace Formalization.SkaModel.Comp

/-- The input layout of a nary entry, before baking or trimming. -/
def shapeToLay : NeedOrd → Lay
  | .pair l r => .cell (shapeToLay l) (shapeToLay r)
  | _ => .w

/-- Test whether the producer already holds all the requested cells in parts. -/
def layFits : Lay → NeedOrd → Bool
  | .cell l r, .pair a b => layFits l a && layFits r b
  | _, .pair _ _ => false
  | _, _ => true

/-- A missing split must be safe at the callee entry. Only the first reads
of this callee and the known part of the subject enter this test. -/
def layFitsLocal : Lay → NeedOrd → NeedOrd → Sock → Option Bool
  | .cell l r, .pair a b, sur, k =>
    andB (layFitsLocal l a (ordHed sur) (So.hed k)) (layFitsLocal r b (ordTel sur) (So.tel k))
  | _, .pair a b, sur, k => (!·) <$> needSoft (.pair a b) sur k
  | _, _, _, _ => some true

end Formalization.SkaModel.Comp
