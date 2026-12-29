import proofs.Model.Ska.CompTop
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.SccLoopSoftTry

namespace Formalization.SkaModel.Comp

/-- The virtual layout of a worker's input, before baking or trimming. -/
def workerLay : NeedOrd → Lay
  | .pair l r => .cell (workerLay l) (workerLay r)
  | _ => .w

/-- Test whether the producer already offers all the requested cells. -/
def offerFits : Lay → NeedOrd → Bool
  | .cell l r, .pair a b => offerFits l a && offerFits r b
  | _, .pair _ _ => false
  | _, _ => true

/-- A missing split must be safe at the callee entry. Only the first reads
of this callee and the known part of the subject enter this test. -/
def fitsLocal : Lay → NeedOrd → NeedOrd → Sock → Option Bool
  | .cell l r, .pair a b, sur, k =>
    andB (fitsLocal l a (ordHed sur) (So.hed k)) (fitsLocal r b (ordTel sur) (So.tel k))
  | _, .pair a b, sur, k => (!·) <$> needSoft (.pair a b) sur k
  | _, _, _, _ => some true

end Formalization.SkaModel.Comp
