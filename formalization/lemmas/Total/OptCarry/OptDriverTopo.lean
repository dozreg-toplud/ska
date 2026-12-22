import lemmas.Total.OptTopoT
import lemmas.Total.OptCarry.OptDriverFields
import lemmas.Total.OptCarry.OptDeadSim

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptDriverTopo.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# `topo` and `rev` through the structural passes

The three structural passes keep `Acyclic` whatever they report
(`rub_acyclic`, `hops_acyclic`, `mid_acyclic`): `+remove-useless-branching`
keeps or drops jumps (`rub_sub`), a block merged by `+remove-hops` ends as the
last block of its chain, which lies down the chain in the rank
(`mtail_rank`), and a jump redirected by `+remove-empty-middle` lands down a
chain of empty blocks (`rewriteJump_rank`, `rewriteHop_rank`).

After a pass that reports no change, the old `topo` and `rev` still meet
`TopoInv` (`topoInv_sub`, for blocks whose jumps go to targets of the old
ones and whose labels on `topo` hold blocks): `+remove-useless-branching`
with any flag, since its new jumps are old ones; `+remove-hops` without a
merge leaves every block of `topo` as it was and drops the others
(`hops_same`); `+remove-empty-middle` without a change leaves every block as
it was (`mid_same`).

`+remove-dead-code` keeps the parameters and the end of every block it
keeps, and keeps every block of `rev-topo` (`dead_shape`), so it keeps
`DInv` and `TopoInv` (`dead_inv`); its semantic half is `dead_keeps`
(`OptDeadSim.lean`).

With `DInv` (`BlkInv`, `Acyclic` and `DownPar` of `OptDownPar.lean`) as the
block invariant and `TopoInv` as the invariant of `topo` and `rev`, the
fields `topo`, `hops`, `rub` and `middle` of `DriverHyp` hold (`PassOK` of
the result of `+remove-empty-middle` comes from `DownPar` of its input,
`mid_passOK_of`), and `dead` (`dead_keeps`, `dead_inv`).  `DriverRest` is
what is still assumed, the three passes that are parameters of the driver
(`driverHyp_of`, `optimize_keeps_rest`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt

open Nock

variable {Map : Type → Type} [HoonMap Map]

/-! ## Jumps to old targets -/

/-! ## `+remove-useless-branching` -/

section
variable [MapKeys Map]

end

/-! ## `+remove-hops` -/

/-! ## `+remove-empty-middle` -/

section
variable [MapKeys Map]

end

/-! ## `+remove-dead-code` -/

/-- The block invariant of the driver: `BlkInv`, `Acyclic` and `DownPar`. -/
def DInv (bl : Map Blob) : Prop := BlkInv bl ∧ Acyclic bl ∧ DownPar bl

theorem sameShape_inv {bl bl' : Map Blob} (hs : SameShape bl bl') (hb : DInv bl) : DInv bl' := by
  obtain ⟨⟨hn, hp⟩, ha, hd⟩ := hb
  refine ⟨⟨fun o b' hb' => ?_, fun o b' j b2' hb' hj hb2' => ?_⟩,
    acyclic_sub ha fun k b' hb' => ?_, downPar_of (bl := bl) (fun z bz' hz => ?_) (fun y b' j' hb' hj' => ?_)⟩
  · obtain ⟨b, hb, hpar, -⟩ := hs o b' hb'
    rw [hpar]; exact hn o b hb
  · obtain ⟨b, hb, -, hfin⟩ := hs o b' hb'
    obtain ⟨b2, hb2, hpar2, -⟩ := hs j.there b2' hb2'
    rw [hpar2]
    exact hp o b j b2 hb (by rw [← hfin]; exact hj) hb2
  · obtain ⟨b, hb, -, hfin⟩ := hs k b' hb'
    exact ⟨b, hb, fun j' hj' => ⟨j', by rw [← hfin]; exact hj', rfl⟩⟩
  · obtain ⟨bz, hbz, hpar, -⟩ := hs z bz' hz
    exact ⟨bz, hbz, hpar⟩
  · obtain ⟨b, hb, -, hfin⟩ := hs y b' hb'
    rw [hfin] at hj'
    exact ⟨RFrom.one hb hj', hd y b j' hb hj'⟩

/-- **`+remove-dead-code` keeps `DInv` and `TopoInv`.** -/
theorem dead_inv {bl bl' : Map Blob} {topo : List Nat} {rev : Map (List Nat)} (hb : DInv bl)
    (hi : TopoInv bl topo rev) (h : removeDeadCode bl topo.reverse = some bl') : DInv bl' ∧ TopoInv bl' topo rev := by
  obtain ⟨hs, hm⟩ := dead_shape h
  refine ⟨sameShape_inv hs hb, topoInv_sub hi (fun k b' hb' => ?_) fun o ho => hm o (List.mem_reverse.mpr ho)⟩
  obtain ⟨b, hb, -, hfin⟩ := hs k b' hb'
  exact ⟨b, hb, fun j' hj' => ⟨j', by rw [← hfin]; exact hj', rfl⟩⟩

/-! ## The fields of `DriverHyp` -/

section
variable [MapKeys Map]

/-- **The field `topo`.** -/
theorem topo_field {fuel : Nat} {bl : Map Blob} {topo : List Nat} (hb : DInv bl) (h : bbTopo fuel bl = some topo) :
    TopoInv bl topo (revCfg bl topo) :=
  topoInv_revCfg (bbTopo_ok hb.2.1 h)

/-- **The field `hops`.** -/
theorem hops_fieldD {fuel : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {ch : Bool}
    {bl' : Map Blob} (hb : DInv bl) (hi : TopoInv bl topo rev) (h : removeHops fuel bl rev topo = some (ch, bl')) :
    KeepsB bl bl' ∧ DInv bl' ∧ (ch = false → TopoInv bl' topo rev) := by
  obtain ⟨k, j⟩ := hops_field hb.1 hi h
  refine ⟨k, ⟨j, hops_acyclic hi.1.1 hi.1.2.1 h hb.2.1, hops_downPar hi.1.1 hi.1.2.1 h hb.2.2⟩, fun hc => ?_⟩
  subst hc
  exact hops_topoInv hi h

/-- **The field `rub`.** -/
theorem rub_fieldD {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {ch : Bool} {bl' : Map Blob}
    (hb : DInv bl) (h : removeUselessBranching bl = some (ch, bl')) :
    KeepsB bl bl' ∧ DInv bl' ∧ (TopoInv bl topo rev → ch = false → TopoInv bl' topo rev) := by
  obtain ⟨k, j⟩ := rub_field hb.1 h
  exact ⟨k, ⟨j, rub_acyclic h hb.2.1, rub_downPar h hb.2.2⟩, fun hi _ => rub_topoInv h hi⟩

/-- **The field `middle`.** -/
theorem middle_fieldD {fuel : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {ch : Bool}
    {bl' : Map Blob} (hb : DInv bl) (h : removeEmptyMiddle fuel bl = some (ch, bl')) :
    KeepsB bl bl' ∧ DInv bl' ∧ (TopoInv bl topo rev → ch = false → TopoInv bl' topo rev) := by
  obtain ⟨k, j⟩ := middle_field hb.1 h (mid_passOK_of h hb.2.2)
  refine ⟨k, ⟨j, mid_acyclic h hb.2.1, mid_downPar h hb.2.2⟩, fun hi hc => ?_⟩
  subst hc
  exact mid_topoInv h hi

end

end Opt
end TotOpt
end SkaModel
end Formalization
