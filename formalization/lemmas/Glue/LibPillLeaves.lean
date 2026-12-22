import lemmas.Glue.LibPill
import lemmas.Compiler.MookTon
import lemmas.Hoon.ScowUd
import lemmas.Hoon.SoftTank
import lemmas.Hoon.CueLink

/-!
# The `lib` fields of `Gap` at `libP`, with no hypothesis (track PIL, run one, 2026-12-22)

`Assembly.Gap` takes three fields about `lib` alone: `libSlam`, `libFormat`, `mookFormat`.  At the `lib` of the pill
(`libP`, `LibPill.lean`) all three are theorems, and none of them depends on a model of the compiler:

* **`libSlam_libP`** : `Assembly.LibSlam libP` (`libP_slam`: the slam of `libP` is `slamGate nock`);
* **`libFormat_libP`** : `Assembly.LibFormat libP`;
* **`mookFormat_libP`** : `Assembly.MookFormat libP`.

The four leaves about the pill alone (`RendRestTonFree`, `SoftTankUnit`, `SkipMsgTonFree`, `EvalMookSame`) were proved
in `LibPillFormat.lean`, which imports `Assemble13.lean` (for the record `FormatLeaves13`) and with it the old model of
`+comp`, which does not build on this head.  Their proofs are moved here unchanged (they use `Compiler/MookTon.lean`,
`Hoon/ScowUd.lean`, `Hoon/SoftTank.lean`, all of which build); `LibPillFormat.lean` keeps the record.
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Pill Hoon Compiler

/-- **Leaf F1 proved.** -/
theorem rendRestTonFree : RendRestTonFree :=
  ⟨fun h t ton => rend_hunk_ton layer4 h t ton (A 0), fun dat ton => rend_spot_ton layer4 dat ton (A 0)⟩

/-- **Leaf F4 proved.** -/
theorem evalMookSame : EvalMookSame := fun yel ton cr hc _ => mookMsg_same yel ton (A 0) cr hc

/-- What is left of `SkipMsgTonFree`: the cord of `+skip` returns. -/
def SkipMsgReturns : Prop := ∀ yel, 1024 < yel → (skipN yel).isSome

/-- Leaf F3 from the return of the cord. -/
theorem skipMsgTonFree_of (h : SkipMsgReturns) : SkipMsgTonFree :=
  fun yel ton hy => ⟨skip_msg_ton layer4 ton (A 0) yel, h yel hy⟩

/-- **The open half of leaf F3**: `+scow %ud` of the pill returns a tape on
every atom. -/
def ScowUdTape : Prop :=
  ∀ m : Nat, ∃ l, nock (C scow.battery (C (C (A 0x6475) (A m)) layer4)) scow.battery = some (tape l)

theorem crip_at : slot? armtab.«s13/crip».cax layer4 = some armtab.«s13/crip».arm := by kernel_rfl

theorem rap_at : slot? armtab.«s15/rap».cax layer2 = some armtab.«s15/rap».arm := by kernel_rfl

theorem skipMsgReturns_of (h : ScowUdTape) : SkipMsgReturns := by
  obtain ⟨_, hsub, _⟩ := Hoon.arith_layer1
  exact fun yel hy => skip_msg_some layer4 layer2 layer1 (A 0) crip_at scow.arm_at mook.layer2.arm_at
    layer2_layer1 hsub rap_at mugNeeds_layer2.2.2.2 h yel hy

/-- **The open half of leaf F3 proved.** -/
theorem scowUdTape : ScowUdTape := Hoon.scow_ud_tape

/-- **Leaf F3 proved.** -/
theorem skipMsgTonFree : SkipMsgTonFree := skipMsgTonFree_of (skipMsgReturns_of scowUdTape)

/-- **Leaf F2 proved**: the pill's `(soft tank)` is `[~ n]` on a tank and `~`
on any other noun. -/
theorem softTankUnit : SoftTankUnit := fun n =>
  ⟨_, Hoon.soft_tank Hoon.softIn_layer4 Hoon.tankIn_layer2 libP libP_slam n⟩

/-- **`LibSlam` at the `lib` of the pill.** -/
theorem libSlam_libP : Assembly.LibSlam libP := libP_slam

/-- **`LibFormat` at the `lib` of the pill**, with no hypothesis. -/
theorem libFormat_libP : Assembly.LibFormat libP := libP_format rendRestTonFree softTankUnit skipMsgTonFree

/-- **`MookFormat` at the `lib` of the pill**, with no hypothesis. -/
theorem mookFormat_libP : Assembly.MookFormat libP := libP_evalMook evalMookSame skipMsgTonFree

end Glue
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Glue.libSlam_libP
#print axioms Formalization.SkaModel.Glue.libFormat_libP
#print axioms Formalization.SkaModel.Glue.mookFormat_libP
#print axioms Formalization.Assembly.cueLink
