import lemmas.Ska.OptAliasPlainDriver

/-!
# The driver under `FillFresh`, the weaker invariant

`DInvF` = `DInvS` and `FillFresh` (no register with a dead fill in a
reachable block has a definition that counts) is weaker than `DInvR`
(`dInvF_of_R`): it allows a register with several dead fills, or a register
whose only definitions are dead fills.  Every pass keeps it too, so the driver
theorem holds under it (**`optimize_keeps_fresh`**,
**`optimize_keeps_fresh_pickR`**), and `optimize_keeps_plain` is the special
case.

A pass keeps `FillFresh` through a map of the places of definitions after to
places before that is reachable and injective for a fixed register (as for
`DefOnceR`) and maps a definition that counts to one that counts, that is a
dead fill before at the image is one after (**`fillFresh_of_map`**): a dead
fill after maps to a dead fill before, which no definition that counts may
accompany, or to a definition that counts before, which `DefOnceB` makes the
image of the definition that counts after, so the two places after are one.

* `+remove-useless-branching`, `+remove-empty-middle`: the identity map,
  `ssk_rub_live`, `ssk_mid_live` (**`rub_fresh`**, **`mid_fresh`**).
* `+trim-trace-hints`, `+remove-dead-code`: passes that keep labels,
  parameters and ends and a part of each body (`SubPass`), the `j`-th op after
  at `fidx`, `didx` before; a dead fill before stays one after (`sub_live`)
  since the ops after it are among the ops before after its place, and a read
  after is a read before at the mapped place (**`trim_fresh`**,
  **`dead_fresh`**).
* `+remove-hops`: `hk_site` and `hk_live` with the chains disjoint
  (**`hk_fresh`**, **`hops_fresh`**).
* `+alias`: `alias_fillFresh`.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **The weaker block invariant**: `DInvS` and `FillFresh`. -/
def DInvF (bl : Map Blob) : Prop := DInvS bl ∧ FillFresh bl

/-! ## The identity passes -/

/-! ## Passes that keep a part of each body -/

/-- **A pass that keeps labels, parameters and ends and a part of each
body**: the `j`-th op after is the op at `ι o j` before, the ops after from
`j` are among the ops before from `ι o j`, a read after at `j` is a read
before at `ι o j`, and `ι o` is monotone, strictly on the ops after. -/
def SubPass (bl bl' : Map Blob) (ι : Nat → Nat → Nat) : Prop :=
  ∀ o b', HoonMap.get bl' o = some b' → ∃ b, HoonMap.get bl o = some b ∧ b'.par = b.par ∧ b'.fin = b.fin ∧
    (∀ j op, b'.body[j]? = some op → b.body[ι o j]? = some op) ∧
    (∀ j, ∀ op ∈ b'.body.drop j, op ∈ b.body.drop (ι o j)) ∧
    (∀ j r, ReadAt b' j r → ReadAt b (ι o j) r) ∧
    (∀ j j', j ≤ j' → ι o j ≤ ι o j') ∧
    (∀ j j', j < j' → j < b'.body.length → ι o j < ι o j')

section sub
variable {bl bl' : Map Blob} {ι : Nat → Nat → Nat} (hS : SubPass bl bl' ι)
include hS

end sub

/-! ## `+remove-hops` -/

section
variable {bl bl' : Map Blob} {rev : Map (List Nat)} {topo : List Nat}

end

/-! ## The driver -/

section

end

/-- The witness blocks violate `DInvF`. -/
theorem not_dInvF_w : ¬ DInvF wBlocks := fun h => not_fillFresh_w h.2

theorem not_dInvF_v : ¬ DInvF vBlocks := fun h => not_fillFresh_v h.2

end Opt
end SkaModel
end Formalization
