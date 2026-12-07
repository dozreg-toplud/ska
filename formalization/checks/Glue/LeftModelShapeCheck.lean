import lemmas.Ska.RunShapeAgree
import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.ShapeColTot
import lemmas.Ska.SccLoopShape
import lemmas.Ska.CollapseRun

/-! # L1 beyond the fragment, executed first (track L7)

`Hyp.shape` (the compiler's assert `%shape-mismatch`, `finalStillT_of`'s `hsh`) on the fragment is
`compRealS2_shape_frag` from `CollapseAgree` (`collapseAgree_frag`).  Before track L7 the fragment
left out the kept hints and the memo-keyed direct calls; neither corpus has a memo key or a kept
static hint, so there the inner equation was NOT executed.  Here it is, on the 631 nomms of
`RunShapeAgree.lean` (the driver's and 400 random ones, 146 with hints), with the model of `+run`
that has the hints and the soft calls (`runLCS2`, where `RunShapeAgree` has `runLC`): under
`[%done ~]` from a fresh state, `+shape-collapse` of the lazy need of `runLCS2` against
`+laze-collapse` of the `laze` of `runShape`, at the capes `|` and `[| |]`.  The environment is
`rsEnv` with the soft test `tsof` of `+run` that `SofAgreeAt` asks (`softTest` read as `|` where it
crashes) and `+sound` `tsnd` as `MeanOK` asks.

RESULT: all 631 nomms answer on both sides and give the same shape: 525 in `simFrag false` without
a memo key or a kept hint, 48 with a memo-keyed call, 25 with a kept static hint (and no memo key),
33 with a kept dynamic hint (and neither).  Track L7 then proved the kept hints (`sim_run`), so
`simFrag false` is "no memo-keyed call" (`simFrag_iff` below, on these nomms). -/

namespace Formalization.SkaModel.Glue.LeftModelShapeCheck

open Nock Formalization.Compiler Formalization.SkaModel.Comp Formalization.SkaModel.Comp.RunShapeCheck
open Formalization.SkaModel.SccLoop

/-- What `+run-shape` reads beside the environment. -/
def tx : ShapeX := ⟨fun _ => false, rsEnv.cod⟩

/-- The soft test of `+run` that `SofAgreeAt` asks: `+run-shape`'s `softTest` with no memo key. -/
def tsof : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool := fun m p q b ned =>
  match soundS rsEnv m ned with
  | some false => (orB (needSoft ned (rsEnv.sure b) b.less) (orB (hinted rsEnv.pure p) (hinted rsEnv.pure q))).getD false
  | _ => false

/-- `rsEnv` as the `CallEnv` of `runLCS2`. -/
def tEnv : CallEnv :=
  ⟨rsEnv.need, rsEnv.sure, fun b => (rsEnv.pure b).getD false, fun _ => Option.none, rsEnv.pure, tsof⟩

/-- `+sound` as `MeanOK` asks it. -/
def tsnd : Nomm → NeedOrd → Bool := fun m ned => (soundS rsEnv m ned).getD false

/-- A sub-nomm with a property. -/
def anyN (f : Nomm → Bool) : Nomm → Bool
  | n@(Nomm.cons p q) => f n || anyN f p || anyN f q
  | n@(Nomm.n2 p q _) => f n || anyN f p || anyN f q
  | n@(Nomm.n3 p) => f n || anyN f p
  | n@(Nomm.n4 p) => f n || anyN f p
  | n@(Nomm.n5 p q) => f n || anyN f p || anyN f q
  | n@(Nomm.n6 p q r) => f n || anyN f p || anyN f q || anyN f r
  | n@(Nomm.n7 p q) => f n || anyN f p || anyN f q
  | n@(Nomm.n10 _ v q) => f n || anyN f v || anyN f q
  | n@(Nomm.n11s _ q _) => f n || anyN f q
  | n@(Nomm.n11d _ h q _) => f n || anyN f h || anyN f q
  | n@(Nomm.mean p _ q _ _) => f n || anyN f p || anyN f q
  | n@(Nomm.n12 p q) => f n || anyN f p || anyN f q
  | n => f n

def isMemo : Nomm → Bool
  | Nomm.n2 _ _ (some (_, some _)) => true
  | _ => false
def isKS : Nomm → Bool
  | Nomm.n11s t _ _ => hintStatic t
  | _ => false
def isKD : Nomm → Bool
  | Nomm.n11d t _ _ _ => hintDynamic t
  | _ => false

/-- `1` a memo-keyed call, else `2` a kept static hint, else `3` a kept dynamic hint, else `0`. -/
def cat (n : Nomm) : Nat :=
  if anyN isMemo n then 1 else if anyN isKS n then 2 else if anyN isKD n then 3 else 0

/-- `0` `runLCS2` has no result, `1` `runShape` has none, `2` the same shape at both capes, `4` not. -/
def kindS (n : Nomm) : Nat :=
  match (runLCS2 (S := RL) (Map := FM) tEnv tsnd Option.none n CGoalL.done [] (GenSf.ofGen gen0)).map (·.1.laz),
        (runShape (S := RL) rsEnv Option.none n GoalS.done ⟨0, ⟨[]⟩⟩).map (·.1) with
  | Option.none, _ => 0
  | _, Option.none => 1
  | some a, some b =>
    if [Cape.no, Cape.cell Cape.no Cape.no].all (fun c => shapeColT a c == lazeCollapseT b c) then 2 else 4

/-- Per category: the number of nomms, then of each kind `0`, `1`, `2`, `4`. -/
def tal (c : Nat) : List Nat :=
  let ns := agNomms.filter fun n => cat n == c
  [ns.length] ++ [0, 1, 2, 4].map fun k => (ns.filter fun n => kindS n == k).length

-- every nomm answers on both sides with the same shape
#guard tal 0 = [525, 0, 0, 525, 0]
#guard tal 1 = [48, 0, 0, 48, 0]
#guard tal 2 = [25, 0, 0, 25, 0]
#guard tal 3 = [33, 0, 0, 33, 0]
-- `simFrag false` is "no memo-keyed call" (track L7)
#guard agNomms.all fun n => simFrag false n == !anyN isMemo n

end Formalization.SkaModel.Glue.LeftModelShapeCheck
