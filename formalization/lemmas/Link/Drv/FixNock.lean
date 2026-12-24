import lemmas.Link.Drv.ClassNock
import lemmas.Link.Lib.RunBy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The fixed point of `+compile-scc-in` on the pill: `top` and the gate of the `%may` roll (track DRV, run six)

The parts of `csiFixF` (`ClassNock.lean`, section Parts) that are opened so far:

* **`csiTop_run`**: `csiTopF` (Hoon 3720: `(~(run by may) |=(s=straight need.s))`) on a subject whose head is the
  map `may` and whose tail has the library at axis 16777215: the map of the needs (`needsOf`).  This is
  `ClassLaws.top` of the pill's formula, for every tail of the subject.
* **`mayG`**, **`csiMayGate_run`**: the gate of the `%may` roll (Hoon 3717, 3718) reads of its core only the gate
  `member`: on the accumulator `[m c]` and the bell `b`, `(member b %may | m ~ c)`, then `[ray cache]`.

Not opened yet: the DFS of `order` (`csiOrderF`), the `%may` roll itself (`csiMayF`: the bunt of `(map bell
straight)` is computed there by arm 12198 of the library), the loop (`csiLoopBody`). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- The needs of a map of straights (`top` of Hoon 3720). -/
def needsOf (m : FinMap Bell (Straight TM)) : FinMap Bell NeedOrd :=
  ⟨fun k => (m.1 k).map (·.need), by
    obtain ⟨l, hl⟩ := m.2
    exact ⟨l, fun k hk => hl k (fun h => hk (congrArg (Option.map fun x : Straight TM => x.need) h))⟩⟩

theorem needsOf_get (m : FinMap Bell (Straight TM)) (a : Bell) :
    Treap.get (needsOf m) a = (Treap.get m a).map (·.need) := rfl

/-- **`top` on the pill.** -/
theorem csiTop_run (m : FinMap Bell (Straight TM)) (R : Noun) (hl2 : slot? 16777215 R = some layer2) :
    nock (C (mapN m) R) csiTopF = some (FinMap.toNoun NeedOrd.toNoun (needsOf m)) := by
  have hrun := nock_of_minkR (runByT_l2 rpLib Straight.toNoun NeedOrd.toNoun (fun s : Straight TM => s.need)
    (m := m) (u := needsOf m) (mn := mapN m) (bp := C (A 0) (A 12))
    (bs := C (C (A 1701736302) (A 0)) (C (A 0) (A 0))) (bc := C (mapN m) R) rfl (fun k => needsOf_get m k)
    (fun k v _ gul tr => minkR_of_nock rpLib gul tr (by
      simp [nock_exec, Straight.toNoun, slot?, axisPath, axisPathFuel, slotAtPath])) (A 0) [])
  unfold csiTopF
  generalize mapN m = mN at *
  simp [nock_exec, hl2, by.arm_at, by_arm, by.run.arm_at, hrun]
  rfl

/-- **The gate of the `%may` roll** as a function of the gate `member` (battery `mb`, context `mc`): on the
accumulator `[m c]` and the bell `b`, `(member b %may | m ~ c)`, then `[ray cache]` (`[+6 +7]` of the product). -/
def mayG (mb mc : Noun) (acc b : Noun) : Option Noun :=
  match acc with
  | Noun.cell m c =>
    (nock (C mb (C (C b (C (A 7954797) (C (A 1) (C m (C (A 0) c))))) mc)) mb).bind fun r =>
      (slot? 6 r).bind fun x => (slot? 7 r).bind fun y => some (C x y)
  | Noun.atom _ => none

/-- The gate of the `%may` roll, on its core: the context is `[order final member ..]`. -/
theorem csiMayGate_run (ord fin mb mu mc rest x acc : Noun) :
    nock (C csiMayGate (C (C x acc) (C ord (C fin (C (C mb (C mu mc)) rest))))) csiMayGate = mayG mb mc acc x := by
  unfold csiMayGate mayG
  cases acc with
  | atom n => simp [nock_exec]
  | cell m c =>
    simp [nock_exec]

end Formalization.Link

#print axioms Formalization.Link.csiTop_run
#print axioms Formalization.Link.csiMayGate_run
