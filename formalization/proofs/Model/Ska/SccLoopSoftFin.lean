import core.Nock
import proofs.Model.Hoon.CompSetTreapKeys
import proofs.Model.Hoon.TreapList
import proofs.Model.Hoon.TreapMap
import proofs.Model.Fuel
import proofs.Model.Hoon.Axis
import proofs.Model.Hoon.Bits
import proofs.Model.Hoon.Canon
import proofs.Model.Hoon.DelBy
import proofs.Model.Hoon.MapModel
import proofs.Model.Hoon.Maps
import proofs.Model.Hoon.Mug
import proofs.Model.Hoon.Muk
import proofs.Model.Hoon.RepBy
import proofs.Model.Hoon.TapBy
import proofs.Model.Hoon.Treap
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall
import proofs.Model.Ska.CompDirectM
import proofs.Model.Ska.CompLazy
import proofs.Model.Ska.CompLazyArms
import proofs.Model.Ska.CompLazyRun
import proofs.Model.Ska.CompLeap
import proofs.Model.Ska.CompModel
import proofs.Model.Ska.CompRingCall
import proofs.Model.Ska.CompRunLC
import proofs.Model.Ska.CompStraightMap
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.CompUnproxy
import proofs.Model.Ska.CompUnproxyTop
import proofs.Model.Ska.Contract
import proofs.Model.Ska.FolLoop
import proofs.Model.Ska.Interp
import proofs.Model.Ska.MedeSpec
import proofs.Model.Ska.Mink
import proofs.Model.Ska.NommSem
import proofs.Model.Ska.SccLoopSoft
import proofs.Model.Ska.Sock
import proofs.Model.Ska.SofModel
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- **`+soft-axes`**: the place of each register of the callee's need in its
subject, as an association list whose first match is the last `+put:by`.  `none` is the crash
`%lax-in-a-shape`: the need of a callee holds no `%lax`. -/
def softAxes : Need → Nat → List (Nat × Nat) → Option (List (Nat × Nat))
  | Need.none, _, m => some m
  | Need.lax _ _ _ _, _, _ => Option.none
  | Need.this r, axe, m => some ((r, axe) :: m)
  | Need.pair h t, axe, m => (softAxes h (Hoon.pegF axe 2) m).bind fun m => softAxes t (Hoon.pegF axe 3) m
  | Need.both r h t, axe, m =>
      (softAxes h (Hoon.pegF axe 2) ((r, axe) :: m)).bind fun m => softAxes t (Hoon.pegF axe 3) m

/-- The moves of the parts the callee takes whole. -/
def softMoves (tops : List (Nat × Nat × Need)) : List Pole :=
  tops.filterMap fun (_, r, ned) =>
    match ned with
    | Need.this d => if r = d then none else some (Pole.mov r d)
    | Need.both d _ _ => if r = d then none else some (Pole.mov r d)
    | _ => none

/-- **`+soft-done`** on the list `~(tap by soft.gen)`, `+soft-emit` of each entry `[o s]`
by the model `E` (`fun _ => softEmitT` here, `softEmit` of `SccLoopSoftTry.lean`). -/
def softDoneL (E : Nat → SoftCall → CM Map Unit) : List (Nat × SoftCall) → CM Map Unit
  | [] => pure ()
  | (o, s) :: rest => do E o s; softDoneL E rest

/-- `+soft-done` on a state: nothing when dropping. -/
def softDone (E : Nat → SoftCall → CM Map Unit) (tapS : Map SoftCall → List (Nat × SoftCall)) (st : GenSf Map) :
    Option (Gen Map) :=
  if st.g.drop then some st.g else (softDoneL E (tapS st.soft) st.g).map (·.2)

end Comp
end SkaModel
end Formalization
