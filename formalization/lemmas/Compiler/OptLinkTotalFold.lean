import lemmas.Compiler.OptLinkTotalAvail

/-!
# `ReadsIn` outside the blocks `+alias` folds away (track O8)

`ReadsIn` fails on 20 of the 1,076 raw straights of the registered corpus (`checks/Ska/RawInvRegCheck`):
a block with no op passes a register nothing defines, behind the re-test of a `%6` whose crashing
side is a `%bom` with a label.  `+optimize` returns on them because `+alias` folds the re-test first
and never walks the block.  Executed (`checks/Ska/RawInvRegFold.lean`): such a block is FOLD-DEAD,
and `ReadsIn` holds outside the fold-dead blocks on all 1,076, before and after the model's
structural loop.  Here the totality of `+optimize` takes `ReadsIn` outside ANY set `Dead` of blocks,
given what `Dead` owes:

* **`FoldSound pick N J Dead`**: the three structural passes keep `ReadsIn N` outside `Dead` (the
  first `+alias` runs after `structLoop`), and the walk of `+alias` keeps no block of `Dead`
  (`KeptBy`, `OptLinkTotalWalk.lean`);
* **`foldSound_none`**: the empty set owes nothing (the passes keep `ReadsIn`);
* **`firstKeep_fold`**: `FoldSound` gives `FirstKeep` (`OptLinkTotalN.lean`) for passes whose
  `+alias` is the model: `+alias` returns (`aliasRetN_of` at `K` = not `Dead`) and its output has
  `ReadsIn N` (`alias_readsIn` at the same `K`), so the later rounds run on `ReadsIn N`.

`Compiler.optTotal_of_inv` (`PokeLinkOpt.lean`) takes `FoldSound` and `ReadsIn` outside `Dead`; its
old statement (plain `ReadsIn`) is the instance at `Dead` empty.
-/

namespace Formalization
namespace Compiler

open Nock SkaModel Opt

set_option linter.unusedVariables false

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **`ReadsIn N` outside `Dead bl`.** -/
abbrev ReadsOut (N : Nat) (Dead : Map Blob → Nat → Prop) (bl : Map Blob) : Prop :=
  ReadsInK N bl fun o => ¬ Dead bl o

/-- **What a set of DEAD blocks owes** for `ReadsIn N` outside it to make `+optimize` return: the
structural passes keep `ReadsIn N` outside it (on blocks with `J`, with `TopoInvR` where the driver
has it), and the walk of `+alias` (`pick`, at `N`) keeps none of its blocks. -/
structure FoldSound (pick : List Nat → Nat) (N : Nat) (J : Map Blob → Prop) (Dead : Map Blob → Nat → Prop) :
    Prop where
  hops : ∀ fuel bl topo rev ch bl', J bl → TopoInvR bl topo rev → ReadsOut N Dead bl →
    removeHops fuel bl rev topo = some (ch, bl') → ReadsOut N Dead bl'
  rub : ∀ bl ch bl', J bl → ReadsOut N Dead bl → removeUselessBranching bl = some (ch, bl') →
    ReadsOut N Dead bl'
  middle : ∀ fuel bl ch bl', J bl → ReadsOut N Dead bl → removeEmptyMiddle fuel bl = some (ch, bl') →
    ReadsOut N Dead bl'
  walk : ∀ (ρ : Nat → Nat) (L : List Nat) bl topo rev, StInv ρ L bl → J bl → TopoInvR bl topo rev →
    ReadsOut N Dead bl → ∀ o, KeptBy pick N bl topo rev o → ¬ Dead bl o

/-- **The empty set owes nothing**: `ReadsIn` outside it is `ReadsIn`, which the passes keep. -/
theorem foldSound_none (pick : List Nat → Nat) (N : Nat) (Br : Map Blob → Prop) :
    FoldSound pick N (fun bl => DInvR bl Br) (fun (_ : Map Blob) _ => False) where
  hops := fun _ _ _ _ _ _ hJ hT hR h =>
    (hops_reads hT.1.1.1 hT.1.1.2.1 hJ.2.1 h (readsIn_of_k hR fun _ => not_false)).k _
  rub := fun _ _ _ _ hR h => (rub_reads h (readsIn_of_k hR fun _ => not_false)).k _
  middle := fun _ _ _ _ _ hR h => (mid_reads h (readsIn_of_k hR fun _ => not_false)).k _
  walk := fun _ _ _ _ _ _ _ _ _ _ _ => not_false

/-- **`FoldSound` gives what the first round owes** for passes whose `+alias` is the model (any
`pick` that picks a member): `+alias` returns on blocks with `ReadsIn` outside `Dead` and its output
has `ReadsIn N`. -/
theorem firstKeep_fold {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {P : Passes Map} (ha : P.alias = aliasM pick) {N : Nat} {Br : Map Blob → Prop}
    {Dead : Map Blob → Nat → Prop} (F : FoldSound pick N (fun bl => DInvR bl Br) Dead)
    (ρ : Nat → Nat) (L : List Nat) : FirstKeep P ρ L N (fun bl => DInvR bl Br) (ReadsOut N Dead) where
  hops := F.hops
  rub := F.rub
  middle := F.middle
  alias := fun bl topo rev hI hJ hR hT => by
    have hK := F.walk ρ L bl topo rev hI hJ hT hR
    obtain ⟨⟨f, bl'⟩, e⟩ := Option.isSome_iff_exists.1
      (aliasRetN_of pick hpick ρ L N bl topo rev hI hJ hR hK hT)
    obtain ⟨I', l', s'⟩ := aliasM_step hI hT e
    obtain ⟨gF, hw, he⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, _, by rw [ha]; exact e, I', alias_readsIn hpick (dInvR_dInvS hJ) hT hR hK hw, l', s'⟩

end Compiler
end Formalization
