import lemmas.Run.SoftRingDefs

/-! # The soft walk keeps the rings of the soft calls (track DRV, run nine, 2026-12-24)

`+run` in the soft mode (the model `runLCS2 env ..`) from a state where every entry of `soft.gen` is of kind 2
or holds the ring `env.ring b` of its own bell returns such a state: **`runLCS2_softQ`**.  No hypothesis on the
environment, the formula, the goal or the rest of the state.  The fourth site of `+soft-new` (the deferred
`%mean`, kind 2) is the side goal of the walk here.

`+coerce-lazy` (`coerceLazyLS`) keeps the same for every `rg`: **`coerceLazyLS_softQ`** (it writes `soft.gen`
through `+soft-ask` only).

The forms for the callers (`memberRes`, `finishS`, `SoftRing`) are in `lemmas/Link/Drv/SoftRingRun.lean`. -/

namespace Formalization.SkaModel.SR

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] {rg : Bell → Option Noun}

set_option maxHeartbeats 3200000 in
/-- By the induction on the formula; the recursive calls (also those handed over as runs) are the induction
hypotheses.  The side goal left is the entry of the deferred `%mean`: kind 2. -/
theorem ok_runLCS2 [HoonMapKeys Map] : Ok.ok rg (@Comp.runLCS2 S _ Map _ _) := by
  intro env henv snd _ sup _ nm _
  induction nm generalizing sup <;> intro goal _ region _ <;> simp only [runLCS2] <;> sr_run
  all_goals exact Or.inl rfl

/-- **The soft walk keeps `SoftQ env.ring`**, for any look set and any map. -/
theorem runLCS2_softQ [HoonMapKeys Map] (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm)
    (nm : Nomm) (goal : CGoalL S) (region : List Nat) (s s' : GenSf Map) (nex : NextL S)
    (e : runLCS2 env snd sup nm goal region s = some (nex, s')) (h : SoftQ env.ring s) : SoftQ env.ring s' :=
  (ok_runLCS2 (rg := env.ring) env rfl snd (OkTriv.triv _ _) sup (OkTriv.triv _ _) nm (OkTriv.triv _ _) goal
    (OkTriv.triv _ _) region (OkTriv.triv _ _)).keep s nex s' e h

/-- **`+coerce-lazy` keeps `SoftQ rg`**, for every `rg`. -/
theorem coerceLazyLS_softQ (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) (s s' : GenSf Map) (u : Unit)
    (e : coerceLazyLS ned less o laz s = some (u, s')) (h : SoftQ rg s) : SoftQ rg s' :=
  (ok_coerceLazyLS (rg := rg) ned (OkTriv.triv _ _) less (OkTriv.triv _ _) o (OkTriv.triv _ _) laz
    (OkTriv.triv _ _)).keep s u s' e h

end Formalization.SkaModel.SR

#print axioms Formalization.SkaModel.SR.ok_runLCS2
#print axioms Formalization.SkaModel.SR.runLCS2_softQ
#print axioms Formalization.SkaModel.SR.coerceLazyLS_softQ
