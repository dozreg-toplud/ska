import proofs.Total.OptCarry.OptLinkTotalFinal

/-!
# `+alias` keeps `ReadsIn N`

The availability invariant of `OptAliasAvail.lean` at **`UN bl N y := y ∈ allDefs bl ∨ y < N`**, which needs no path:
the immediates, the registers that facts name and the `old` of every register done are defined before or below `N`.

* **`alias_readsIn`**: `alias_readAv` (`OptAliasFirst.lean`) at `UN`, and the case split: a renamed read `old y` that
  is undefined before is below `N`.
* **`aliasReadsN`**: so the model of `+alias` keeps `ReadsIn N`, for every `pick` that picks a member.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
open Formalization.Compiler

open Nock SkaModel Opt

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **The registers defined before or below `N`.** -/
def UN (bl : Map Blob) (N : Nat) (y : Nat) : Prop := y ∈ allDefs bl ∨ y < N

end

/-! ## `+alias` keeps `ReadsIn` -/

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map] {pick : List Nat → Nat} {nargs : Nat} {bl : Map Blob}
  {topo : List Nat} {rev : Map (List Nat)} {gF : AGen Map}

/-- **`+alias` keeps `ReadsIn`**: `alias_readAv` at `AvP ∧ UN` with `E := UN`, with the case split on a renamed read
that it gives as undefined before (at `UN`).  The input needs `ReadsIn` only on a set `K` holding every block the walk
keeps (`KeptBy`; the output has only those). -/
theorem alias_readsIn (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (hD : DInvS bl Br) (hT : TopoInvR bl topo rev)
    {K : Nat → Prop} (hRd : ReadsInK nargs bl K) (hK : ∀ o, KeptBy pick nargs bl topo rev o → K o) (h : aliasWalk pick nargs bl topo (aliasInit rev) = some gF) :
    ReadsIn nargs gF.new := by
  intro o b' i r hro hb' hread
  obtain ⟨p, hπG⟩ := awi_reach_bpath hro
  have hdefb : ∀ x ∈ blockDefs b', x ∈ allDefs gF.new := fun x hx => bdef_allDefs hb' hx
  rcases alias_readAv hpick hD hT (Av := fun p y => AvP bl gF.new p y ∧ UN bl nargs y) (E := UN bl nargs)
    (fun _ _ _ hs hy => ⟨AvP.mono hs hy.1, hy.2⟩) (fun _ _ hy hu => ⟨Or.inl hy, hu⟩)
    (fun q _ _ _ hb hy => ⟨Or.inr ⟨q, List.mem_cons_self, _, hb, hy⟩, Or.inl (alias_allDefs hT h (bdef_allDefs hb hy))⟩)
    (fun o b k x hR hk hb hr => hRd o b k x hR (hK o hk) hb hr) h hπG hb' hread
    with ⟨hav | ⟨o', -, b'', hb'', hd⟩, hu⟩ | hav | hav
  · exact Or.inr (Or.resolve_left hu hav)
  · exact Or.inl (bdef_allDefs hb'' hd)
  · exact Or.inl (hdefb r (List.mem_append_left _ hav))
  · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp hav
    exact Or.inl (hdefb r (List.mem_append_right _ (List.mem_filterMap.mpr ⟨op, List.mem_of_mem_take hop, hd⟩)))

end

/-! ## The model of `+alias` keeps `ReadsIn N` -/

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **The model of `+alias` keeps `ReadsIn N`** for every `pick` that picks a member, at `DInvR`
with any clause `Br` on the trace hints. -/
theorem aliasReadsN {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {Br : Map Blob → Prop} : ∀ N (bl : Map Blob) topo rev f bl', DInvR bl Br → TopoInvR bl topo rev →
      ReadsIn N bl → aliasM pick N bl rev topo = some (f, bl') → ReadsIn N bl' := by
  intro N bl topo rev f bl' hJ hT hR h
  obtain ⟨gF, hw, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact alias_readsIn hpick (dInvR_dInvS hJ) hT (hR.k _) (fun _ _ => trivial) hw

end

section
open Comp Raw Pill Hoon
variable {S : Type} [HoonSet S]

end

end TotOpt
end SkaModel
end Formalization
