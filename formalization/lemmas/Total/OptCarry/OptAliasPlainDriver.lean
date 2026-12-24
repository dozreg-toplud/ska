import lemmas.Total.OptCarry.OptAliasPlain

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasPlainDriver.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# The driver under plain single assignment

**`driverHypR_of`**: with the model of `+alias` (any `pick` that picks a
member of its list), the real `+trim-trace-hints` and the model of
`+switch-chains`, every field of `DriverHyp` holds at the block invariant
`DInvR` (`OptAliasPlain.lean`) and `TopoInvR`: each pass keeps `DInvS` by the
theorems stated at `DInvS` (`DInvR` implies it), and `DefOnceR` by
`hops_onceR`, `rub_onceR`, `mid_onceR`, `alias_onceR`, `trim_onceR`,
`dead_onceR`; for `+alias`, `DefOnceB` of the result is `alias_onceB` with
`FillFresh` from `DefOnceR` (`alias_fieldR`).

**`optimize_keeps_plain`**: `optimizeF` keeps the code (`Keeps`) on blocks
with `DInvR`, given only `hpick`; **`optimize_keeps_plain_pickR`** is the
same for the passes of the Hoon (`pickR`, the first key of `rap` of a
`+silt`), with no hypothesis but `DInvR` of the input blocks.  It replaces
`optimize_keeps_aliasO`, whose hypothesis `AliasOnceB` is false.

**`OptIn`**: the invariant of raw `+comp` output that the optimizer needs,
written out field by field (`optIn_iff`: it is `DInvR`), for track C.

The witnesses of `OptAliasWitness.lean` violate it: in `vBlocks` and in
`wBlocks` register `2` has two definitions in reachable blocks, the `%inc`
of block `0` and a fill of the shape `+crash-need` emitted before commit
`af5cc39` (`not_defOnceR_v`,
`not_defOnceR_w`), and neither has `FillFresh` (`not_fillFresh_v`,
`not_fillFresh_w`).

The two passes that turn an ordinary `%imm` into a dead fill, on the
examples of the header of `OptAliasPlain.lean`, evaluated on `LM`:
`ex_hops` (`+remove-hops` merges the block `[%bom ~]` into
`[%imm 5 1]`, `[%hop [~ 1]]`) and `ex_alias` (`+alias` turns
`[%brn 1 [~ 1] [~ 2]]` into `[%bom ~]` after `[%imm 5 1]`, and drops blocks
`1` and `2`).
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock

section
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- **The field `alias`** for the model, whatever the clause `Br` on the
trace hints: the result has `TotInv`, the bracket again if the input had it,
and `TopoInvR` of the filtered `topo` with its `+rev-cfg`.  (`KeepsB` is
`alias_keepsB`.) -/
theorem alias_fieldR {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {n : Nat}
    {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {f : Bool} {bl' : Map Blob} {Br : Map Blob → Prop}
    (hD : DInvR bl Br) (hT : TopoInvR bl topo rev) (h : aliasM pick n bl rev topo = some (f, bl')) :
    TotInv bl' ∧ ((∃ K, TrimBr bl K) → ∃ K, TrimBr bl' K) ∧
      TopoInvR bl' (topo.filter fun o => (HoonMap.get bl' o).isSome)
        (revCfg bl' (topo.filter fun o => (HoonMap.get bl' o).isSome)) := by
  have hS := dInvR_dInvS hD
  unfold aliasM at h
  obtain ⟨g, hg, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  have hdt := hD.1
  exact ⟨dInvR_of ⟨⟨⟨⟨alias_parNodup hT hdt.1.1.1 hg, alias_passOK hpick hS hT hg⟩, alias_acyclic hT hdt.1.2.1 hg,
      alias_downPar hpick hS hT hg⟩, trivial⟩,
      ⟨alias_onceB hpick hS hT hg (fillFresh_of_R hD.2.2.2), alias_defFirst hpick hS hT hg⟩,
      alias_nolti hT hD.2.2.1 hg⟩ (alias_onceR hT hg hD.2.2.2),
    fun hK => alias_trimBr hpick ⟨⟨hS.1.1, hK⟩, hS.2⟩ hT hg, alias_topoInvR hT hg⟩

/-- **Every field of `DriverHyp` at `TotInv`, the invariants only** (`Kp` is
`True`), with the model of `+alias` and the real trim pass: no pass needs the
bracket of the trace hints to keep `TotInv` and `TopoInvR`.  This is what the
totality of `+optimize` reads (`Compiler/OptLinkTotalN.lean`). -/
theorem driverTot_of {fuel : Nat} {P : Passes Map} {pick : List Nat → Nat}
    (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) (ha : P.alias = aliasM pick) (ht : P.trim = trimTraceHints) :
    DriverHyp fuel P TotInv TopoInvR (fun _ _ => True) where
  topo := fun bl topo hb h => ⟨topo_field hb.1.1 h, revCfg_sound bl topo⟩
  hops := fun bl topo rev ch bl' hb hi h => by
    have hS := dInvR_dInvS hb
    obtain ⟨-, d, t⟩ := hops_fieldD hb.1.1 hi.1 h
    have hB := hops_blocks hi.1.1.1 hi.1.1.2.1 h
    have hss : AliasSSAB bl' := ⟨hk_once hB hi.1 hb.1.1.2.1 hb.1.1.1.1 hS.2.1.1, ssk_hops_first hB hS.2.1.2⟩
    refine ⟨trivial, dInvR_of ⟨⟨d, trivial⟩, hss, nolti_hops hb.2.2.1 hi.1.1.1 hi.1.1.2.1 h⟩
      (hops_onceR hb.1 hi.1 h hb.2.2.2), fun e => ⟨t e, ?_⟩⟩
    subst e
    exact rvs_eq hi.2 (hops_same hi.1.1.1 h).1
  rub := fun bl topo rev ch bl' hb h => by
    have hS := dInvR_dInvS hb
    obtain ⟨-, d, t⟩ := rub_fieldD hb.1.1 h
    refine ⟨trivial, dInvR_of ⟨⟨d, trivial⟩, ssk_rub h hS.2.1, nolti_rub hb.2.2.1 h⟩
      (rub_onceR h hb.2.2.2), fun hi e => ⟨t hi.1 e, ?_⟩⟩
    subst e
    exact rvs_rub hi.2 h
  middle := fun bl topo rev ch bl' hb h => by
    have hS := dInvR_dInvS hb
    obtain ⟨-, d, t⟩ := middle_fieldD hb.1.1 h
    refine ⟨trivial, dInvR_of ⟨⟨d, trivial⟩, ssk_mid h hS.2.1, nolti_mid hb.2.2.1 h⟩
      (mid_onceR h hb.2.2.2), fun hi e => ⟨t hi.1 e, ?_⟩⟩
    subst e
    exact rvs_eq hi.2 fun k _ => mid_same h k
  alias := fun n bl topo rev f bl' hb hi h => by
    rw [ha] at h
    obtain ⟨d, -, t⟩ := alias_fieldR hpick hb hi h
    exact ⟨trivial, d, t⟩
  trim := fun bl topo rev bl' hb hi h => by
    rw [ht] at h
    obtain ⟨d, t⟩ := trim_fieldD hb.1.1 hi.1 h
    have hs := trim_shape h
    exact ⟨trivial, ⟨⟨d, trivial⟩, (trim_ssa h (dInvR_dInvS hb).2.1).2, nolti_shape hb.2.2.1 hs.1,
      trim_onceR h hb.2.2.2⟩, t, rvs_shape hi.2 hs.1 fun k hk => by rw [hs.2 k]; exact hi.1.1.2.2.1 k hk⟩
  dead := fun bl topo rev bl' hb hi h => by
    obtain ⟨d, t⟩ := dead_inv hb.1.1 hi.1 h
    have hs := dead_shape h
    exact ⟨trivial, ⟨⟨d, trivial⟩, (ssk_dead hi.1.1 h (dInvR_dInvS hb).2.1).2, nolti_shape hb.2.2.1 hs.1,
        dead_onceR hi.1.1 h hb.2.2.2⟩, t,
      rvs_shape hi.2 hs.1 fun k hk => hs.2 k (List.mem_reverse.mpr hk)⟩
  switch := fun _ _ _ _ => trivial

/-! ## What raw `+comp` output owes the optimizer -/

end

/-! ## The witnesses violate the invariant -/

/-! ## The two passes that make dead fills, on examples -/

end Opt
end TotOpt
end SkaModel
end Formalization
