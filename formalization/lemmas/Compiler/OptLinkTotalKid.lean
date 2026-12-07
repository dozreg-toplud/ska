import lemmas.Compiler.OptLinkTotalFold
import lemmas.Ska.OptKidGate

/-!
# `ReadsLoop` from `KidGate` (track O23)

`ReadsLoop` (`OptLinkTotalFold.lean`) asks `ReadsIn` at the blocks the walk of the first `+alias`
keeps, on every output of the structural loop.  Track X17 found the generator's fact that gives it,
`KidGate` (`lemmas/Ska/OptKidGate.lean`, executed as `kidGate` in `checks/Ska/KidGateCheck.lean`: on
all 1,076 raw straights, after the structural loop too, and on the 483 compiles): every reachable
block that reads a register defined nowhere is a `+fork` kid, DIRECT or COPY.

* **`readsKept_of_kidGate`**: `KidGate` at the walk's input gives `ReadsKept`: a block dominated by a
  DIRECT kid is dropped (`Opt.kidDirect_dropped`, then `Opt.kg_dropped_below`), one dominated by a
  COPY kid guarded at it too (`Opt.kidCopy_dropped`, track O25: the parameter rule R3 of
  `+param-info`, or the guard and the drop of what a dropped block dominates; track O27: the bad block
  dominated by the kid, not the kid itself, `Opt.kid_dropped`); so **`CopyDropped`**, once O23's
  premise, is the theorem `copyDropped`;
* **`KidLoop`**: `KidGate` on every output of the structural loop; **`readsLoop_of_kidGate`**: it gives
  `ReadsLoop` (the loop keeps `TotInv` and `TopoInvR`).  `Compiler.optTotal_of_kidGate`
  (`PokeLinkOpt.lean`) is the use.
-/

namespace Formalization
namespace Compiler

open Nock SkaModel Opt

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

/-- **What COPY owes** (DIRECT is `Opt.kidDirect_dropped`): the walk of `+alias` reaches a block `G`
that a COPY kid `B` guarded at `G` dominates with an empty `rev.gen` (its `Src` meets skipping blocks
of the edges `ex` excluded, which have left `rev.gen` (`ExGone`, track O33)).  PROVED: `copyDropped`. -/
def CopyDropped (Map : Type → Type) [HoonMap Map] [MapKeys Map] (pick : List Nat → Nat) : Prop :=
  ∀ (nargs : Nat) (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) (ex : Nat → Nat → Prop) (B G : Nat)
    (pre l : List Nat) (g : AGen Map), TotInv bl → TopoInvR bl topo rev →
    ExGone pick nargs bl topo rev ex →
    KidCopy bl ex false B G → Dom bl B G → Reach bl G →
    topo = pre ++ G :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev G = [] ∧ G ≠ 0

/-- **COPY kids are dropped** (`Opt.kidCopy_dropped`). -/
theorem copyDropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) : CopyDropped Map pick :=
  fun _ _ _ _ _ _ _ _ _ _ hJ hT hex hc hd hR hto hw =>
    kidCopy_dropped hpick (dInvR_dInvS hJ) hT hex hc hd hR hto hw

/-- **`KidGate` at the walk's input gives `ReadsKept`**: a kept block reading a register that is not
defined and not below `N` would be dominated by a DIRECT or COPY kid of some level, so dropped
(`Opt.deadN_dropped`). -/
theorem readsKept_of_kidGate {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {N : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)}
    (hJ : TotInv bl) (hT : TopoInvR bl topo rev) (hK : KidGate false N bl) : ReadsKept pick N (topo, rev, bl) := by
  intro o b i r ho hk hb hr
  refine Classical.byContradiction fun hbad => ?_
  obtain ⟨pre, l, g, hto, hw, hnk⟩ := hk
  have hB : BadAt N bl o := ⟨b, i, r, hb, hr, fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
  obtain ⟨k, hk⟩ := hK o ho hB
  exact hnk (deadN_dropped hpick (dInvR_dInvS hJ) hT k o hk ho pre l g hto hw)

/-- **`KidGate` on every output of the structural loop** of `+optimize-once` run on `bl`. -/
def KidLoop (N : Nat) (bl : Map Blob) : Prop :=
  ∀ fuel topo r, bbTopo fuel bl = some topo → structLoop fuel fuel bl topo (revCfg bl topo) = some r →
    KidGate false N r.2.2

/-- **`KidLoop` gives `ReadsLoop`.** -/
theorem readsLoop_of_kidGate {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {P : Passes Map} {N : Nat}
    (hD : ∀ fuel, DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) {bl : Map Blob} (hJ : TotInv bl)
    (hK : KidLoop N bl) : ReadsLoop pick N bl := by
  intro fuel topo r ht h
  have tR0 := (hD fuel).topo _ _ hJ ht
  obtain ⟨-, Jl, tRl⟩ := structLoop_keeps (hD fuel) (fun _ _ => trivial) fuel bl topo _ r hJ tR0 h
  exact readsKept_of_kidGate hpick Jl tRl (hK fuel topo r ht h)

#check @readsKept_of_kidGate
#check @readsLoop_of_kidGate
#check @CopyDropped
#check @copyDropped
#check @KidLoop

#print axioms Opt.kidDirect_dropped
#print axioms Opt.kidCopy_dropped
#print axioms Opt.kid_dropped
#print axioms Opt.deadN_dropped
#print axioms Opt.exN_gone
#print axioms Opt.kg_drop_gone
#print axioms Opt.src_dom
#print axioms Opt.guard_of_knower
#print axioms Opt.kinv_src
#print axioms copyDropped
#print axioms readsKept_of_kidGate
#print axioms readsLoop_of_kidGate
#print axioms Opt.src_mono
#print axioms Opt.kidGate_mono
#print axioms Opt.kidGate_of_pass

end Compiler
end Formalization
