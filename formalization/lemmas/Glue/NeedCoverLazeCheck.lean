import lemmas.Glue.NeedCoverRun
import lemmas.Glue.NeedCoverDropCheck

/-! # The premises of the induction executed (track SR5)

On the two live falls with a dump (`u4-8`, `u5-41`, the environment of `NeedCoverDropCheck.fallEnv`,
which has no pure callee, so it is its own impure environment) and on the 109 sweep compiles of
`Ska/SccLoopShapeCheck.lean` (the impure environment of `runOf`'s):

* **`KeysNodup`** (the premise of `lzHolds_copy`) holds of the laze of the run (`keysOk`, a Bool of it);
* the cape is normal (`CapeNorm`, the premise of the top bridge `lzHolds_of_may`; `capeOk`);
* the count of `%mean` nodes in the nomm (the case of `not_needCoverImp_mean`): none at the falls.

The model runs over `TSet`, as in `Glue/NeedCoverCheck.lean`.  About 2 s. -/

namespace Formalization.SkaModel.Glue.NeedCoverLazeCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.ShapeData
open Formalization.SkaModel.SccLoop.ShapeCheck
open Formalization.Compiler (TSet)

/-- No key twice. -/
def nodupB : List Nat → Bool
  | [] => true
  | a :: r => !r.contains a && nodupB r

mutual
/-- `KeysNodup` as a Bool. -/
def keysOk : Laze TSet → Bool
  | Laze.mk _ f b => nodupB (f.map (·.1.1)) && nodupB (b.map (·.1)) && keysOkF f && keysOkB b
def keysOkF : List ((Nat × Laze TSet) × (Nat × Laze TSet)) → Bool
  | [] => true
  | ((_, a), (_, c)) :: r => keysOk a && keysOk c && keysOkF r
def keysOkB : List (Nat × Laze TSet) → Bool
  | [] => true
  | (_, a) :: r => keysOk a && keysOkB r
end

/-- `CapeNorm` as a Bool. -/
def capeOk : Cape → Bool
  | Cape.cell h t => !(h.isNo && t.isNo) && capeOk h && capeOk t
  | _ => true

/-- The `%mean` nodes of a nomm. -/
def means : Nomm → Nat
  | Nomm.cons p q => means p + means q
  | Nomm.n2 p q _ => means p + means q
  | Nomm.n3 p => means p
  | Nomm.n4 p => means p
  | Nomm.n5 p q => means p + means q
  | Nomm.n6 p q r => means p + means q + means r
  | Nomm.n7 p q => means p + means q
  | Nomm.n10 _ v q => means v + means q
  | Nomm.n11s _ q _ => means q
  | Nomm.n11d _ h q _ => means h + means q
  | Nomm.n12 p q => means p + means q
  | Nomm.mean p _ q _ _ => 1 + means p + means q
  | _ => 0

/-! ## The live falls -/

/-- At a live fall: the run's laze has unique keys, the cape is normal, and the `%mean` count. -/
def fallKeys (pr : PessData.PessRec) : Option (Bool × Bool × Nat) :=
  match RealCheck.decode pr.d, bellOf (nounOfStr pr.c.bell) with
  | some d, some b =>
    (runShape (S := TSet) (NeedCoverDropCheck.fallEnv d b) none d.nm GoalS.done rsSt0).map fun p =>
      (keysOk p.1, capeOk d.cape, means d.nm)
  | _, _ => none

#guard PessFalls.falls.map fallKeys == [some (true, true, 0), some (true, true, 0)]

/-! ## The sweep compiles -/

/-- On a sweep compile: the impure run's laze has unique keys, the cape is normal, the `%mean` count. -/
def sweepKeys (r : ShapeRec) : Option (Bool × Bool × Nat) :=
  (ShapeCheck.decode r).bind fun d =>
    (runShape (S := TSet) (impureEnv (shapeEnvOf (shapeXOf codes r.cs d.mem d.out) (envOf d.mem d.out))) none
      d.nm GoalS.done rsSt0).map fun p => (keysOk p.1, capeOk d.cape, means d.nm)

#guard recs.length == 109
#guard recs.all fun r => (sweepKeys r).any fun (k, c, _) => k && c
#eval (recs.filter fun r => (sweepKeys r).any fun (_, _, m) => m > 0).length

#check @keysOk
#check @capeOk
#check @means
#check @fallKeys
#check @sweepKeys

end Formalization.SkaModel.Glue.NeedCoverLazeCheck
