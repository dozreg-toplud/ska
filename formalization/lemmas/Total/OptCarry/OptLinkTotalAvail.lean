import lemmas.Total.OptCarry.OptLinkTotalFinal

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Compiler/OptLinkTotalAvail.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# `+alias` keeps `ReadsIn N` (track H, Gaps 13)

Track E's availability invariant (`TAv`, `TInvA` of `OptAliasAvail.lean`) at
**`UN bl N y := y ∈ allDefs bl ∨ y < N`**, which needs no path: the
immediates, the registers facts name and the `old` of every register done are
defined before or below `N`.  `Done` is cut to `UN` (`DoneS ∧ UN`): a
register done with no definition keeps its name, and a register read is in
`UN` by `ReadsIn N` (`bodyOK_restrict`, `bodyDone_restrict`).  The entry
facts `entryInfo nargs` name nothing.  Since track M40 `TInvA` takes the
availability predicate as a parameter (the copies `TInvU`, `tavU_start`,
`tavU_pre`, `tavU_step`, `tavU_walk`, `tavU_at` went), and since track M44
the body of `alias_defFirst` is stated once over it (`alias_readAv`,
`OptAliasFirst.lean`).

**`alias_readsIn`**: `alias_readAv` at `AvP ∧ UN` with `Done` cut to `UN`,
and the case split: a renamed read `old y` that it gives as undefined
before is below `N` by the `UN` half.
**`aliasReadsN`**: `AliasReadsN` (`OptLinkTotalFinal.lean`) for every `pick`
that picks a member, so **`gateTotalN`** and the final corollaries
**`optimize_total_finishLFX`** and **`optimize_total_finishLUX`** hold with no
hypothesis on the optimizer.  The decidable form of the invariant is checked
in `OptLinkTotalAvailCheck.lean`.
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

/-- **`+alias` keeps `ReadsIn`**: `alias_readAv` at `AvP ∧ UN` with `E := UN`,
with the case split on a renamed read that it gives as undefined before (at `UN`).  Since track O8
the input needs `ReadsIn` only on a set `K` holding every block the walk keeps
(`KeptBy`; the output has only those). -/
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

/-! ## `AliasReadsN` and the totality of `+optimize` -/

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **`AliasReadsN` holds** for every `pick` that picks a member, at `DInvR`
with any clause `Br` on the trace hints (`AliasReadsN` is the bracket). -/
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
