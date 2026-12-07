import lemmas.Compiler.OptLinkTotalFold
import lemmas.Ska.OptKidGate
import lemmas.Ska.OptKidHops
import lemmas.Ska.OptKidPar
import lemmas.Ska.OptKidParHops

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
    KidCopy bl ex false false B G → Dom bl B G → Reach bl G →
    topo = pre ++ G :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev G = [] ∧ G ≠ 0

/-- **COPY kids are dropped** (`Opt.kidCopy_dropped`, through `Opt.kid_dropped`: a dominator dominates over
the kept edges, `Opt.dom_kept`). -/
theorem copyDropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) : CopyDropped Map pick :=
  fun _ _ _ _ _ _ _ _ _ _ hJ hT hex hc hd _ hto hw =>
    kid_dropped hpick (dInvR_dInvS hJ) hT hex (fun h => absurd h Bool.false_ne_true) (Or.inr (Or.inl hc)) (dom_kept hd) hto hw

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

/-- **What `+remove-useless-branching` and `+remove-empty-middle` owe O33's pass form** (track O36,
executed after every pass of every round on all 1,076 raw straights, `corpusG 2` in
`checks/Ska/KidSigCheck.lean`; `+remove-hops` keeps it, PROVED: `Opt.kidGate_hops`).  Only `TotInv` is
asked: the driver keeps `TopoInvR` across these two passes only when nothing changed.  It was FALSE for
the old form (track O38: `+remove-useless-branching` broke it on `witCopyTwin`, a map with every clause
of `TotInv`, `checks/Ska/KidRubWitness.lean`).  Track O40: `KidAt`'s kids now dominate over the KEPT
edges (`Opt.KeptDom`), and the form is executed true after every pass of every round on all 1,076 raw
straights and on `witCopyTwin` (`checks/Ska/KidKeptCheck.lean`).  FALSE again (track O43):
`witMeetTwin` (`checks/Ska/KidMeetTwinWitness.lean`, every clause of `TotInv`, the form raw at level `2`)
loses it at `+remove-useless-branching`: a decided test whose sides are twins becomes a hop into the side
it decided against, which is a join, and the join's meet then has two kept edges.  The model's `+alias`
keeps the bad block on the loop's output there, so no per-pass form that the raw `KidPass` gives can hold
(`RawLevelOneReads` states what the raw side has to give instead). -/
def PassKeepsKid (Map : Type → Type) [HoonMap Map] [MapKeys Map] (fuel : Nat) : Prop :=
  ∀ (n : Nat) (bl bl' : Map Blob) (ch : Bool), TotInv bl → KidPass n bl →
    (removeUselessBranching bl = some (ch, bl') ∨ removeEmptyMiddle fuel bl = some (ch, bl')) → KidPass n bl'

/-- **The structural loop keeps the pass form**, given `PassKeepsKid` (`+remove-hops`: `kidGate_hops`). -/
theorem structLoop_kidPass {P : Passes Map} {fuel N : Nat}
    (hD : DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) (hP : PassKeepsKid Map fuel) :
    ∀ (n : Nat) (bl : Map Blob) topo rev r, TotInv bl → TopoInvR bl topo rev → KidPass N bl →
      structLoop fuel n bl topo rev = some r → KidPass N r.2.2
  | 0, _, _, _, _, _, _, _, h => by cases h
  | n + 1, bl, topo, rev, r, hJ, hT, hK, h => by
    simp only [structLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, b1⟩, h1, ⟨c2, b2⟩, h2, ⟨c3, b3⟩, h3, h⟩ := h
    obtain ⟨-, j1, -⟩ := hD.hops _ _ _ _ _ hJ hT h1
    obtain ⟨-, j2, -⟩ := hD.rub b1 topo rev _ _ j1 h2
    obtain ⟨-, j3, -⟩ := hD.middle b2 topo rev _ _ j2 h3
    have k1 : KidPass N b1 := kidGate_hops hJ hT.1 h1 hK
    have k3 : KidPass N b3 := hP N b2 b3 c3 j2 (hP N b1 b2 c2 j1 k1 (Or.inl h2)) (Or.inr h3)
    by_cases hc : (c1 || c2 || c3) = false
    · simp only [hc, Bool.not_false, if_true, Option.some.injEq] at h
      subst h; exact k3
    · simp only [Bool.not_eq_false] at hc
      simp only [hc, Bool.not_true, if_false, Bool.false_eq_true] at h
      obtain ⟨topo', ht, h⟩ := Option.bind_eq_some_iff.mp h
      exact structLoop_kidPass hD hP n b3 topo' _ r j3 (hD.topo _ _ j3 ht) k3 h

/-- **`KidLoop` from the RAW straight's pass form** (track O36), given `PassKeepsKid`. -/
theorem kidLoop_of_pass {P : Passes Map} {N : Nat}
    (hD : ∀ fuel, DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) (hP : ∀ fuel, PassKeepsKid Map fuel)
    {bl : Map Blob} (hJ : TotInv bl) (hK : KidPass N bl) : KidLoop N bl := by
  intro fuel topo r ht h
  exact kidGate_of_pass
    (structLoop_kidPass (hD fuel) (hP fuel) fuel bl topo _ r hJ ((hD fuel).topo _ _ hJ ht) hK h)

/-- **What the raw side has to give instead** (track O43; OPEN, a hypothesis of nothing): the structural
loop and the walk of `+alias` keep no bad block of a raw map each of whose bad blocks has a kid of LEVEL `1`
(`DeadN bl true 1`: nothing excluded, so `KeptDom` is `Dom`, `OnlyPred` the one predecessor, `Src` over
every edge, and no ORPHAN).  The raw `KidPass` (any level) does not give `ReadsLoop`: `witMeetTwin`
(`checks/Ska/KidMeetTwinWitness.lean`) needs level `2` raw and `+alias` keeps its bad block.  Executed: the
five hand witnesses with level `1` raw (`witHop`, `witRub`, `witGuard`, `witOpen`, `witOne`) keep `ReadsIn`,
and level `1` holds raw and after every pass on all 1,076 straights (`corpusK`,
`checks/Ska/KidKeptCheck.lean`).  Level `1` is not kept pass by pass (`witOpen`, `witOne` need level `2`
from the first `+remove-useless-branching` on), so a proof carries the raw level-`1` kids through the loop
rather than a per-pass form.  Track O44: its HYPOTHESIS is false on real code, so it cannot be the raw side of
`ReadsLoop` alone: four raw straights of the real compiler (`checks/Ska/KidSearchCheck.lean`, `TotInv`
holds) have a bad block with no kid at any level up to `8`, and `+alias` still drops it.  A per-pass form it
gives, executed: `checks/Ska/KidTwinFreeCheck.lean` (no level excludes an edge out of a twin test).
Track O48b (the name is historical): the hypothesis is now the ROBUST parameter-rule kid at level `3`
(`Opt.KidAtR bl (ExN bl true 2) true`, `lemmas/Ska/OptKidPar.lean`), which the old one gives
(`kidAtR_of_kidAt`, `kidAtR_mono`) and which holds raw on real code: on the four straights, `wits10` where
`aliasReads` holds, the corpus at every pass, and two searches of the real compiler
(`checks/Ska/KidParCheck.lean`, `checks/Ska/KidParRobust.lean`); one level of it the walk drops
(`Opt.kidAtR_dropped`). -/
def RawLevelOneReads (Map : Type → Type) [HoonMap Map] [MapKeys Map] (pick : List Nat → Nat) : Prop :=
  ∀ (N : Nat) (bl : Map Blob), TotInv bl → (∀ B, Reach bl B → BadAt N bl B → KidAtR bl (ExN bl true 2) true B) →
    ReadsLoop pick N bl

#check @PassKeepsKid
#check @RawLevelOneReads
#check @structLoop_kidPass
#check @kidLoop_of_pass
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
#print axioms Opt.KSim.kidGate
#print axioms Opt.kh_ksim
#print axioms Opt.kidGate_hops
#print axioms structLoop_kidPass
#print axioms kidLoop_of_pass

end Compiler
end Formalization
