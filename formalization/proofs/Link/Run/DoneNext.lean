import proofs.Link.Run.SoftEmitArm
import proofs.Model.Ska.CompRets
import proofs.Link.Support.SecondFactFold
import proofs.Sound.Run.DropDefs

/-!
# `+simple-next` and `+done-next` of `+run`, for their links

`mineOf`: the shape that `+rets-mine` gives, from `mono` and `mine.gen`.  `simpleNextM_split`: `+simple-next` as the Hoon
has it, `+done-next` at the goal `%done` for every shape.  The instances: `+rets-need`, `+done-next` and `+simple-next`
keep the mode of `gen`.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Hoon Compiler

/-- `+rets-mine` at the noun of `mine.gen`. -/
def mineOf (mono : Bool) (mine : Rets) : Rets := if mono then Rets.one else mine

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+simple-next`: `+done-next` at `%done`, for every shape. -/
theorem simpleNextM_split (M : Rets) (goal : CGoalL S) :
    (simpleNextM M goal : CM Map (NextL S)) = match goal with
      | CGoalL.done => doneNext M
      | g => simpleNextL g := by
  cases M <;> cases goal <;> rfl

/-- `+done-next` of a shape with two parts, by its calls in the order of the Hoon; the list of the registers has a first one
(`?>  ?=(^ v)`). -/
theorem doneNext_pair {p q : Rets} {g : Gen Map} {r : NextL S × Gen Map} (h : doneNext (Rets.pair p q) g = some r) :
    ∃ (ned : Need) (g1 : Gen Map) (v0 : Nat) (vs : List Nat) (o : Nat) (g2 : Gen Map),
      retsNeed (Rets.pair p q) g = some (ned, g1) ∧ flattenNeed ned = v0 :: vs ∧
      emit ⟨[], [], Termin.dox (v0 :: vs) (Rets.pair p q)⟩ g1 = some (o, g2) ∧
      r = (⟨Lazy.ofSure ⟨ned, HoonSet.empty⟩, jmp0 o⟩, g2) := by
  unfold doneNext at h
  simp only [bind, StateT.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ned, g1⟩, h1, h⟩ := h
  dsimp only at h
  rcases hv : flattenNeed ned with _ | ⟨v0, vs⟩
  · simp [hv] at h
  · simp only [hv, reduceCtorEq, ↓reduceIte, bind, StateT.bind, Option.bind_eq_some_iff, pure, StateT.pure,
      Option.some.injEq] at h
    obtain ⟨⟨o, g2⟩, h2, h3⟩ := h
    exact ⟨ned, g1, v0, vs, o, g2, h1, hv, h2, h3.symm⟩

local macro "dk_triv" : term => `(by first | exact trivial | exact Formalization.SkaModel.DK.OkTriv.triv _)

instance keepsDrop_retsNeed (ret : Rets) : KeepsDrop (retsNeed ret : CM Map Need) :=
  ⟨fun g r h => (Formalization.SkaModel.DK.ok_retsNeed ret dk_triv).keep g r.1 r.2 h⟩

instance keepsDrop_doneNext (ret : Rets) : KeepsDrop (doneNext ret : CM Map (NextL S)) :=
  ⟨fun g r h => (Formalization.SkaModel.DK.ok_doneNext ret dk_triv).keep g r.1 r.2 h⟩

instance keepsDrop_simpleNextM (mine : Rets) (goal : CGoalL S) :
    KeepsDrop (simpleNextM mine goal : CM Map (NextL S)) :=
  ⟨fun g r h => (Formalization.SkaModel.DK.ok_simpleNextM mine dk_triv goal dk_triv).keep g r.1 r.2 h⟩

end Link
end Formalization
