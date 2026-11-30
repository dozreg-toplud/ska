import lemmas.Ska.CompWalk
import lemmas.Ska.CompMede

/-!
# `[1 k]` for a goal whose need has entries

`+mede` emits a block that hops to the goal's jump and walks the goal's lazy
need: at its own block and at every entry it puts ops that write the
constant into the registers of the need (after `+sure-require-look`), or
crash when the constant has not the need's shape.  Those ops read no
register, so no proxy is made.  The result has no entry: every entry of the
goal is consumed, and the ops `F` at it alone fill its need (`runOKE_n1`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- What the ops of `+mede` at one block do: write `som` into the registers
of the sure need, keeping every register outside it and outside the
registers `[lo, hi)` of the walk, or crash. -/
def MedeP (som : Noun) (lo hi : Nat) (_o : Nat) (sur : Sure S) (A : List Pole) : Prop :=
  ∀ (lib : Lib) (σ : Type) (O : Oracle σ) (c : Straight Map) (gul : Noun) (st : σ) (t : Trace)
    (regs : Map (Option Noun)), Distinct sur.ned → (∀ r, NMem sur.ned r → r < lo) →
    (FitsS sur som → ∃ regs', Runs lib O c gul st t A regs regs' ∧ HoldsS sur regs' som ∧
      ∀ r, ¬ NMem sur.ned r → ¬ (lo ≤ r ∧ r < hi) → SkaModel.read r regs' = SkaModel.read r regs) ∧
    (¬ FitsS sur som → Crashes lib O c gul st t A regs)

theorem medeP_mono (som : Noun) : PMono (MedeP (S := S) (Map := Map) som) := by
  intro lo hi lo' hi' o s A h h1 h2 lib σ O c gul st t regs hd hr
  obtain ⟨F, C⟩ := h lib σ O c gul st t regs hd (fun r hm => Nat.lt_of_lt_of_le (hr r hm) h1)
  exact ⟨fun f => by
    obtain ⟨R, a, b, k⟩ := F f
    exact ⟨R, a, b, fun r hn hl => k r hn (fun ⟨x, y⟩ => hl ⟨Nat.le_trans h1 x, Nat.lt_of_lt_of_le y h2⟩)⟩, C⟩

/-- The gate of `+mede`. -/
def medeGate (som : Noun) : Nat → Sure S → CM Map Unit := fun o sur => do
  let ned ← sureRequireLook sur
  medeLoop o som ned

theorem medeL_eq (th : Jmp) (som : Noun) (laz : Lazy S) :
    (medeL th som laz : CM Map Nat) = (do
      let o ← emit ⟨[], [], Termin.hop th⟩
      let g ← get
      if g.drop then pure o else do
        walkLazy (medeGate som) o laz
        pure o) := rfl

end Comp
end SkaModel
end Formalization
