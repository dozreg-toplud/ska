import lemmas.Ska.DownParVRun

/-!
# The jump bound of the run (track C9z, U12's ask (ii))

`CondFam`'s reach clause (`CondWhy`: no entry of the start's goal tree reaches the label `o`) survives a neutral step
only if the step's new blocks join no path from an old label.  A neutral step (`NC`, its `FreshNJ`) keeps every label
below the old `bo` (parameters, end, or the lack of a block) and puts its blocks from the old `bo` on; so a path from an
old label can enter a new block only through an old jump at or above the old `bo`.  The bound excludes that:

* `JBelow bo0 bl`: every jump of a block at a label below `bo0` targets a label below `bo0`; `JB g` is it at `g.bo`.
  `RG.jb`: `Ranked`'s third part gives `JB`; so does `DI` (`DI.jb`), whose `RG` every step of the DI family keeps.
* **`JBelow.keep`**, **`JBelow.freshNJ`**: a bound new blocks cannot break: a step that keeps every label below `bo0`
  (`SameAt`; every `NC` step, from `bo0 ≤ g.bo`) keeps the bound at `bo0`.
* **`rFrom_below`**: under the bound at `bo0`, a path from a label below `bo0` stays below `bo0`, so it is a path of any
  blocks that agree below `bo0`.
* **`NC.rFrom`**: an `NC` step from a state under the jump bound (`JB`) makes no new path from an old label:
  `RFrom g'.blocks a z → a < g.bo → RFrom g.blocks a z`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The jump bound at `bo0`** (track C9z, U12's ask (ii)): every jump of a block at a label below `bo0` targets a
label below `bo0`. -/
def JBelow (bo0 : Nat) (bl : Map Blob) : Prop :=
  ∀ k b, k < bo0 → HoonMap.get bl k = some b → ∀ j ∈ getJmps b.fin, j.there < bo0

/-- **The jump bound of a state**: at its own `bo` (with `LabLt`, every jump of every block is below `bo`). -/
abbrev JB (g : Comp.Gen Map) : Prop := JBelow g.bo g.blocks

theorem mem_finJumps_of_getJmps {f : Termin} {j : Jmp} (h : j ∈ getJmps f) : j ∈ finJumps f := by
  cases f <;> exact h

/-- `RG` gives the jump bound (`Ranked`'s third part). -/
theorem RG.jb {g : Comp.Gen Map} (h : RG g) : JB g :=
  fun k b _ hk j hj => h.rk.2.2 k b hk j (mem_finJumps_of_getJmps hj)

/-- The DI family holds the jump bound at every state (its `RG`). -/
theorem DI.jb {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : DI Gs s) : JB s.g := h.rg.jb

/-- **A bound new blocks cannot break**: blocks that agree below `bo0` (`SameAt`) have the same jump bound at
`bo0`. -/
theorem JBelow.keep {bo0 : Nat} {bl bl' : Map Blob} (h : JBelow bo0 bl) (hs : ∀ k, k < bo0 → SameAt k bl bl') :
    JBelow bo0 bl' := fun k b' hk e j hj => by
  cases e0 : HoonMap.get bl k with
  | none => rw [(hs k hk).2 e0] at e; cases e
  | some b =>
    obtain ⟨b1, e1, -, hf⟩ := (hs k hk).1 b e0
    rw [e1] at e; cases e
    exact h k b hk e0 j (hf ▸ hj)

/-- **Every `FreshNJ` step keeps the jump bound at any `bo0` up to the old `bo`** (so every `NC` step: `hm.fnj`). -/
theorem JBelow.freshNJ {α : Type} {m : CM Map α} (hm : FreshNJ m) {g : Comp.Gen Map} {x : α} {g' : Comp.Gen Map}
    (hl : LabLt g) (e : m g = some (x, g')) {bo0 : Nat} (hb : bo0 ≤ g.bo) (h : JBelow bo0 g.blocks) :
    JBelow bo0 g'.blocks :=
  h.keep fun k hk => (hm g x g' hl e).2.2.1 k (Nat.lt_of_lt_of_le hk hb)

/-- **A path under the jump bound stays below it** and is a path of any blocks that agree below the bound. -/
theorem rFrom_below {bo0 : Nat} {bl bl' : Map Blob} (hj : JBelow bo0 bl') (hs : ∀ k, k < bo0 → SameAt k bl bl')
    {a z : Nat} (h : RFrom bl' a z) (ha : a < bo0) : RFrom bl a z ∧ z < bo0 := by
  induction h with
  | refl x => exact ⟨RFrom.refl x, ha⟩
  | @step x z b' j hb hjm _ ih =>
    have ht : j.there < bo0 := hj x b' ha hb j hjm
    obtain ⟨r, hz⟩ := ih ht
    cases e0 : HoonMap.get bl x with
    | none => rw [(hs x ha).2 e0] at hb; cases hb
    | some b =>
      obtain ⟨b1, e1, -, hf⟩ := (hs x ha).1 b e0
      rw [e1] at hb; cases hb
      exact ⟨RFrom.step e0 (hf ▸ hjm) r, hz⟩

/-- **A neutral step makes no new path from an old label** (track C9z, U12's ask (ii)): from a state under the jump
bound, every path of the new blocks from a label below the old `bo` is a path of the old blocks. -/
theorem NC.rFrom {α : Type} {m : CM Map α} (hm : NC m) {g : Comp.Gen Map} {x : α} {g' : Comp.Gen Map}
    (hl : LabLt g) (hj : JB g) (e : m g = some (x, g')) {a z : Nat} (ha : a < g.bo) (h : RFrom g'.blocks a z) :
    RFrom g.blocks a z :=
  (rFrom_below (JBelow.freshNJ hm.fnj hl e (Nat.le_refl _) hj) (hm.fnj g x g' hl e).2.2.1 h ha).1

#check @JBelow
#check @JB
#check @mem_finJumps_of_getJmps
#check @RG.jb
#check @DI.jb
#check @JBelow.keep
#check @JBelow.freshNJ
#check @rFrom_below
#check @NC.rFrom

end Raw
end SkaModel
end Formalization
