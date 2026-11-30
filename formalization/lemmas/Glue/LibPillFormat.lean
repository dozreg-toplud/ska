import lemmas.Glue.LibPill
import lemmas.Glue.Assemble13
import lemmas.Compiler.MookTon
import lemmas.Hoon.ScowUd
import lemmas.Hoon.SoftTank

/-!
# Glue: the format leaves of `libP` (`FormatLeaves13`)

Proved here: `rendRestTonFree` (`RendRestTonFree`) and `evalMookSame`
(`EvalMookSame`), from `Compiler/MookTon.lean`; `SkipMsgTonFree` from the
return of the cord alone (`skipMsgTonFree_of`), the tone half being
`skip_msg_ton`.

`SkipMsgReturns` from `ScowUdTape` (`skipMsgReturns_of`, by `skip_msg_some`):
`+sub`, the interpolation loop and `+crip` return.

`scowUdTape`: `+scow %ud` of layer 4 returns a tape on every atom
(`Hoon.scow_ud_tape`, `lemmas/Hoon/ScowUd.lean`), so `SkipMsgTonFree` holds
(`skipMsgTonFree`).

`softTankUnit`: `(soft tank)` of the pill is `~` or `[~ n]` on every noun
(`Hoon.soft_tank`, `lemmas/Hoon/SoftTank.lean`: the mold `+tank` returns or
crashes under `+mink`, `minkR`).

**`formatLeaves13`: `FormatLeaves13` proved**, with no hypothesis.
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

/-- **`FormatLeaves13` from its leaf F2.** -/
theorem formatLeaves13_of (h2 : SoftTankUnit) : FormatLeaves13 :=
  ⟨rendRestTonFree, h2, skipMsgTonFree, evalMookSame⟩

/-- **Leaf F2 proved**: the pill's `(soft tank)` is `[~ n]` on a tank and `~`
on any other noun. -/
theorem softTankUnit : SoftTankUnit := fun n =>
  ⟨_, Hoon.soft_tank Hoon.softIn_layer4 Hoon.tankIn_layer2 libP libP_slam n⟩

/-- **`FormatLeaves13` proved.** -/
theorem formatLeaves13 : FormatLeaves13 := formatLeaves13_of softTankUnit

end Glue
end SkaModel
end Formalization
