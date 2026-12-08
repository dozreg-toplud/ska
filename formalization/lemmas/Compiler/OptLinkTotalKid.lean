import lemmas.Compiler.OptLinkTotalFold
import lemmas.Compiler.OptLinkTotalHops
import lemmas.Ska.OptKidGate
import lemmas.Ska.OptKidHops
import lemmas.Ska.OptKidPar
import lemmas.Ska.OptKidParHops
import lemmas.Ska.OptKidParRub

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
    KidCopy bl ex false false false B G → Dom bl B G → Reach bl G →
    topo = pre ++ G :: l → aliasWalk pick nargs bl pre (aliasInit rev) = some g → g.rev G = [] ∧ G ≠ 0

/-- **COPY kids are dropped** (`Opt.kidCopy_dropped`, through `Opt.kid_dropped`: a dominator dominates over
the kept edges, `Opt.dom_kept`). -/
theorem copyDropped {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) : CopyDropped Map pick :=
  fun _ _ _ _ _ _ _ _ _ _ hJ hT hex hc hd _ hto hw =>
    kid_dropped hpick (dInvR_dInvS hJ) hT hex (fun h => absurd h Bool.false_ne_true) (Or.inr (Or.inl hc)) (dom_kept hd) hto hw

/-- **Robust kids at the walk's input give `ReadsKept`** (track O50; in either mode): a kept block reading a
register that is not defined and not below `N` would have a robust kid of some level, so be dropped
(`Opt.kidAtR_dropped`, at the levels of mode `false`, whose excluded edges are gone, `Opt.exN_gone`). -/
theorem readsKept_of_kidAtR {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {one : Bool}
    {N : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} (hJ : TotInv bl) (hT : TopoInvR bl topo rev)
    (hK : ∀ B, Reach bl B → BadAt N bl B → ∃ k, KidAtR bl (ExN bl one cp ge k) one cp B) : ReadsKept pick N (topo, rev, bl) := by
  intro o b i r ho hk hb hr
  refine Classical.byContradiction fun hbad => ?_
  obtain ⟨pre, l, g, hto, hw, hnk⟩ := hk
  have hB : BadAt N bl o := ⟨b, i, r, hb, hr, fun h => hbad (Or.inl h), fun h => hbad (Or.inr h)⟩
  obtain ⟨k, hk⟩ := hK o ho hB
  have hD := dInvR_dInvS hJ
  exact hnk (kidAtR_dropped hpick hD hT (exN_gone hpick hD hT k).1
    (kidAtR_mono (fun _ _ _ h => exN_mono (fun h => absurd h Bool.false_ne_true) id id k _ _ h)
      (fun h => absurd h Bool.false_ne_true) id hk) hto hw)

/-- **`KidGate` at the walk's input gives `ReadsKept`** (a kid of level `k + 1` is a robust one at level `k`,
`Opt.kidAtR_of_deadN`). -/
theorem readsKept_of_kidGate {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l) {N : Nat} {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)}
    (hJ : TotInv bl) (hT : TopoInvR bl topo rev) (hK : KidGate false false N bl) : ReadsKept pick N (topo, rev, bl) := by
  refine readsKept_of_kidAtR (one := false) (cp := false) (ge := false) hpick hJ hT fun B hR hB => ?_
  obtain ⟨k, h⟩ := hK B hR hB
  cases k with
  | zero => exact h.elim
  | succ k => exact ⟨k, kidAtR_of_deadN h (Nat.le_refl k)⟩

/-- **`KidGate` on every output of the structural loop** of `+optimize-once` run on `bl`. -/
def KidLoop (N : Nat) (bl : Map Blob) : Prop :=
  ∀ fuel topo r, bbTopo fuel bl = some topo → structLoop fuel fuel bl topo (revCfg bl topo) = some r →
    KidGate false false N r.2.2

/-- **`KidLoop` gives `ReadsLoop`.** -/
theorem readsLoop_of_kidGate {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {P : Passes Map} {N : Nat}
    (hD : ∀ fuel, DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) {bl : Map Blob} (hJ : TotInv bl)
    (hK : KidLoop N bl) : ReadsLoop pick N bl := by
  intro fuel topo r ht h
  have tR0 := (hD fuel).topo _ _ hJ ht
  obtain ⟨-, Jl, tRl⟩ := structLoop_keeps (hD fuel) (fun _ _ => trivial) fuel bl topo _ r hJ tR0 h
  exact readsKept_of_kidGate hpick Jl tRl (hK fuel topo r ht h)

/-- **What `+remove-useless-branching` (on a map with `Rb`) and `+remove-empty-middle` owe an invariant `Q`**
of the maps with `TotInv` (track O50: `PassKeepsKid`'s form made a parameter). -/
def PassKeeps (Map : Type → Type) [HoonMap Map] [MapKeys Map] (fuel : Nat) (Q Rb : Map Blob → Prop) : Prop :=
  ∀ (bl bl' : Map Blob) (ch : Bool), TotInv bl → Q bl →
    ((Rb bl ∧ removeUselessBranching bl = some (ch, bl')) ∨ removeEmptyMiddle fuel bl = some (ch, bl')) → Q bl'

/-- **The maps the structural loop hands to `+remove-useless-branching`** (track O50), from `bl` at `topo`,
`rev`: the output of `+remove-hops` in the first round, and in the rounds after (the next round's
`+bb-topo` included; at a fixed point the next round is the same). -/
inductive RubIn (fuel : Nat) : Map Blob → List Nat → Map (List Nat) → Map Blob → Prop
  | here {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {ch : Bool} {m : Map Blob} :
      removeHops fuel bl rev topo = some (ch, m) → RubIn fuel bl topo rev m
  | next {bl : Map Blob} {topo : List Nat} {rev : Map (List Nat)} {r1 r2 r3 : Bool × Map Blob} {topo' : List Nat}
      {m : Map Blob} : removeHops fuel bl rev topo = some r1 → removeUselessBranching r1.2 = some r2 →
      removeEmptyMiddle fuel r2.2 = some r3 → bbTopo fuel r3.2 = some topo' →
      RubIn fuel r3.2 topo' (revCfg r3.2 topo') m → RubIn fuel bl topo rev m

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
  ∀ n, PassKeeps Map fuel (KidPass n) (fun _ => True)

/-- **The structural loop keeps an invariant `Q`** (track O50: `structLoop_kidPass` made general) that
`+remove-hops` keeps and `+remove-useless-branching` keeps at the maps with `Rb` it gets (`RubIn`). -/
theorem structLoop_inv {P : Passes Map} {fuel : Nat}
    (hD : DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) {Q Rb : Map Blob → Prop}
    (hH : ∀ bl topo rev ch bl', TotInv bl → TopoInvR bl topo rev → Q bl →
      removeHops fuel bl rev topo = some (ch, bl') → Q bl')
    (hP : PassKeeps Map fuel Q Rb) :
    ∀ (n : Nat) (bl : Map Blob) topo rev r, TotInv bl → TopoInvR bl topo rev → Q bl →
      (∀ m, RubIn fuel bl topo rev m → Rb m) → structLoop fuel n bl topo rev = some r → Q r.2.2
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | n + 1, bl, topo, rev, r, hJ, hT, hQ, hR, h => by
    simp only [structLoop, Option.bind_eq_some_iff] at h
    obtain ⟨⟨c1, b1⟩, h1, ⟨c2, b2⟩, h2, ⟨c3, b3⟩, h3, h⟩ := h
    obtain ⟨-, j1, -⟩ := hD.hops _ _ _ _ _ hJ hT h1
    obtain ⟨-, j2, -⟩ := hD.rub b1 topo rev _ _ j1 h2
    obtain ⟨-, j3, -⟩ := hD.middle b2 topo rev _ _ j2 h3
    have k1 : Q b1 := hH bl topo rev c1 b1 hJ hT hQ h1
    have k3 : Q b3 := hP b2 b3 c3 j2 (hP b1 b2 c2 j1 k1 (Or.inl ⟨hR b1 (RubIn.here h1), h2⟩)) (Or.inr h3)
    by_cases hc : (c1 || c2 || c3) = false
    · simp only [hc, Bool.not_false, if_true, Option.some.injEq] at h
      subst h; exact k3
    · simp only [Bool.not_eq_false] at hc
      simp only [hc, Bool.not_true, if_false, Bool.false_eq_true] at h
      obtain ⟨topo', ht, h⟩ := Option.bind_eq_some_iff.mp h
      exact structLoop_inv hD hH hP n b3 topo' _ r j3 (hD.topo _ _ j3 ht) k3
        (fun m hm => hR m (RubIn.next h1 h2 h3 ht hm)) h

/-- **The structural loop keeps the pass form**, given `PassKeepsKid` (`+remove-hops`: `kidGate_hops`). -/
theorem structLoop_kidPass {P : Passes Map} {fuel N : Nat}
    (hD : DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) (hP : PassKeepsKid Map fuel) :
    ∀ (n : Nat) (bl : Map Blob) topo rev r, TotInv bl → TopoInvR bl topo rev → KidPass N bl →
      structLoop fuel n bl topo rev = some r → KidPass N r.2.2 :=
  fun n bl topo rev r hJ hT hK h => structLoop_inv hD (fun _ _ _ _ _ hJ hT hK h => kidGate_hops hJ hT.1 h hK)
    (hP N) n bl topo rev r hJ hT hK (fun _ _ => trivial) h

/-- **`KidLoop` from the RAW straight's pass form** (track O36), given `PassKeepsKid`. -/
theorem kidLoop_of_pass {P : Passes Map} {N : Nat}
    (hD : ∀ fuel, DriverHyp fuel P TotInv TopoInvR (fun _ _ => True)) (hP : ∀ fuel, PassKeepsKid Map fuel)
    {bl : Map Blob} (hJ : TotInv bl) (hK : KidPass N bl) : KidLoop N bl := by
  intro fuel topo r ht h
  exact kidGate_of_pass
    (structLoop_kidPass (hD fuel) (hP fuel) fuel bl topo _ r hJ ((hD fuel).topo _ _ hJ ht) hK h)

/-- **`+remove-useless-branching` drops no jump of a reachable block** (track O50b): no reachable test has two
argument-free sides that are DIFFERENT blocks with equal blobs (a test with one target on both sides becomes a hop
to it, which keeps its one jump).  Then the pass keeps the robust kids (`rubKeeps_robust`).  EXECUTED on the corpus:
2,184 maps handed to the pass, no such test (`track-o50/R50.lean`); the pass changes 151 reachable tests there,
all with one target (`track-o50b/R50b.lean`).  Track O50's first form (a twin test that the pass turns into a hop
to its first side has that edge excluded at a level only with all its edges) was not enough: `witUnd`
(`checks/Ska/KidUndTwinWitness.lean`) has `TotInv`, raw robust kids, that form at every map the loop hands to the
pass (its twin test is decided at no level), and the model's `+alias` keeps its bad block on the loop's output.
It is the first form's witnesses' shape without a decision: the twins' own tests use the knowledge of the twin
test's sides, which the pass merges away.  `witMeetTwin` and `witHopTwin` fail this form too. -/
def RubSafe (bl : Map Blob) : Prop :=
  ∀ P bP e, Reach bl P → HoonMap.get bl P = some bP → rubFin bl bP.fin = some e →
    ∀ j ∈ getJmps bP.fin, j ∈ getJmps e.2

/-- **`RubSafe` at every map the structural loop hands to `+remove-useless-branching`** (track O50). -/
def RubLoop (bl : Map Blob) : Prop :=
  ∀ fuel topo m, bbTopo fuel bl = some topo → RubIn fuel bl topo (revCfg bl topo) m → RubSafe m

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
(`Opt.kidAtR_dropped`).
Track O50: that form was FALSE (`checks/Ska/KidHopTwinWitness.lean`).  `witMeetTwin` has `TotInv` and a raw
kid of level `2` (so the hypothesis, `Opt.kidAtR_of_deadN`), and `+alias` keeps its bad block on the loop's
output; the execution used TWIN-FREE levels, which `witMeetTwin` fails raw, but `witHopTwin` (the same map
with each twin one hop further down) passes them raw, becomes `witMeetTwin` at `+remove-hops`, and fails the
same way.  In both a test decided toward its second side has (or gets) equal sides, and
`+remove-useless-branching` hops to the first.  So the Prop now also asks `RubLoop` (`RubSafe` at every map
the loop hands to that pass), executed: it holds on the corpus (no twin test reaches the pass at all) and on
every hand witness where `aliasReads` holds, and fails on the two above.  `rawLevelOneReads_of_pass` reduces
it to `+remove-useless-branching` (on `RubSafe` maps) and `+remove-empty-middle` keeping `RobustKids`.
Track O50b: FALSE again with that `RubSafe` (`witUnd`, `checks/Ska/KidUndTwinWitness.lean`: an UNDECIDED twin
test, see `RubSafe`); `RubSafe` now asks that the pass drop no jump of a reachable block (executed on the corpus),
and `+remove-useless-branching` keeps `RobustKids` there (PROVED, `rubKeeps_robust`), so
`rawLevelOneReads_of_pass` asks `+remove-empty-middle` alone (`MidKeeps`).  Track O50r: it also asks `StInv` (the
structural loop's invariant: every pass keeps it, `hops_inv_step`, `rub_inv_step`, `mid_inv_step`), whose arity
`MidKeeps` asks at every middle step. -/
def RawLevelOneReads (Map : Type → Type) [HoonMap Map] [MapKeys Map] (pick : List Nat → Nat) : Prop :=
  ∀ (N : Nat) (bl : Map Blob), TotInv bl → (∃ ρ L, StInv ρ L bl) →
    (∀ B, Reach bl B → BadAt N bl B → KidAtR bl (ExN bl true true true 2) true true B) →
    RubLoop bl → ReadsLoop pick N bl

/-- **Robust kids at every bad block**, at some level each (track O50; the per-pass form of
`RawLevelOneReads`, kept by `+remove-hops`: `Opt.kidAtR_hops`).  Track O50k: the levels with the COPY guard as an
edge (`Opt.GuardEdge`; without it `MidKeeps` is false, `witJG2`). -/
def RobustKids (N : Nat) (bl : Map Blob) : Prop :=
  ∀ B, Reach bl B → BadAt N bl B → ∃ k, KidAtR bl (ExN bl true true true k) true true B

/-- **A bad block after `+remove-useless-branching` is a bad block before** (a read after is a read before,
`ssk_rub_read`; the definitions only grow, `ssk_rub_defs`). -/
theorem rub_bad {bl bl' : Map Blob} {ch : Bool} (h : removeUselessBranching bl = some (ch, bl')) {n B : Nat}
    (hR : Reach bl' B) (hB : BadAt n bl' B) : Reach bl B ∧ BadAt n bl B := by
  obtain ⟨b', i, r, hb, hr, h1, h2⟩ := hB
  obtain ⟨b, e, hb0, he, rfl⟩ := (rub_blocks h).back hb
  refine ⟨reach_sub (rub_sub h) hR, b, _, r, hb0, ssk_rub_read he hr, fun hd => h1 ?_, h2⟩
  obtain ⟨o, b1, hb1, hm⟩ := allDefs_iff.mp hd
  obtain ⟨e1, he1, hb1'⟩ := ((rub_blocks h) o).2 b1 hb1
  exact allDefs_iff.mpr ⟨o, _, hb1', (ssk_rub_defs he1) ▸ hm⟩

/-- **A bad block after `+remove-empty-middle` is a bad block before, or one of its jumps reaches a bad bypassed
block** (track O50c).  `rub_bad` has no second case: `rewriteHop` substitutes the arguments of a bypassed block `m`
whose parameters only it reads, so a register that `m` passes on (not its parameter) is read by `G` after.  Then
`m` is reached from a jump of `G` by a chain of bypassable blocks (`SskChain`), and it is bad before. -/
theorem mid_bad {fuel : Nat} {bl bl' : Map Blob} {ch : Bool} (h : removeEmptyMiddle fuel bl = some (ch, bl'))
    {n G : Nat} (hR : Reach bl' G) (hB : BadAt n bl' G) :
    Reach bl G ∧ (BadAt n bl G ∨ ∃ bG j l m, HoonMap.get bl G = some bG ∧ j ∈ getJmps bG.fin ∧
      SskChain bl j.there l m ∧ BadAt n bl m) := by
  have hM := mid_blocks h
  refine ⟨ssk_mid_reach hM hR, ?_⟩
  obtain ⟨b', i, r, hb', hr, h1, h2⟩ := hB
  obtain ⟨b, f', hb0, hf, rfl⟩ := hM.back hb'
  have hd : r ∉ allDefs bl := fun hd => h1 (by
    obtain ⟨o, b1, hb1, hm⟩ := allDefs_iff.mp hd
    obtain ⟨f1, -, hb1'⟩ := (hM o).2 b1 hb1
    exact allDefs_iff.mpr ⟨o, _, hb1', hm⟩)
  rcases hr with hr | ⟨hi, hrf⟩
  · exact Or.inl ⟨b, i, r, hb0, Or.inl hr, hd, h2⟩
  · rcases (ssk_mfin hf).2 r hrf with hrf | ⟨j, hj, l, m, bm, hc, hbm, hbe, hrm, -⟩
    · exact Or.inl ⟨b, i, r, hb0, Or.inr ⟨hi, hrf⟩, hd, h2⟩
    · exact Or.inr ⟨b, j, l, m, hb0, hj, hc, bm, 0, r, hbm, Or.inr ⟨by rw [hbe]; rfl, hrm⟩, hd, h2⟩

/-- **`+remove-useless-branching` on a `RubSafe` map keeps `RobustKids`** (track O50b: it is a `KSim` at `id`
there, `Opt.rub_ksim`, `Opt.kidAtR_rub`). -/
theorem rubKeeps_robust {N : Nat} {bl bl' : Map Blob} {ch : Bool} (hJ : TotInv bl) (hS : RubSafe bl)
    (h : removeUselessBranching bl = some (ch, bl')) (hK : RobustKids N bl) : RobustKids N bl' :=
  kidAtR_rub hJ h hS (fun _ hR hB => rub_bad h hR hB) hK

/-- **What `+remove-empty-middle` owes an invariant `Q`** of the maps with `TotInv` (track O50b: the half of
`PassKeeps` that is still open for `RobustKids`).  Track O50d: FALSE for `RobustKids 2` (`witCopyRelay`,
`checks/Ska/KidMidRelayCheck.lean`, executed and argued by hand): `ExN`'s decided clause reads `Src` at
`pz = false`, so a test decided by COPY keeps its edge; the pass bypasses the relay below such a COPY kid (dead,
its hop excluded), and the new kept edge gives the bad block a second kept predecessor.  The same shape as a raw
straight with `RubLoop` loses the form at its first middle step (`witCopyRelayLoop`); `+alias` drops the bad block
in both.  Track O50e: `RobustKids` now uses the levels with COPY decisions (`Opt.Src.copy`); for it `MidKeeps` is
OPEN, executed on both witnesses, `wits10`, O50c's relay search and the corpus at every middle step
(`checks/Ska/KidMidRelayCheck.lean`, `scratch-2026-12-07/track-o50e/CP.lean`).  Track O50f: the key step of its
simulation (`Opt.MidKey`: a kept after-edge into a block without a kid has a kept lift before) is executed over the
union of the levels (0 misses on the one-relay variants and the corpus middle steps), and the path side is proved
from it (`Opt.mid_keptLift`, `Opt.mid_keptDom`, `lemmas/Ska/OptKidMid.lean`).  Track O50g: the key step in its WORLD
form (`ExS` of the union before at `SS`, of the union after at `S'`, a kid after at `S'` with the parameter rule) is
executed with 0 misses (`scratch-2026-12-07/track-o50g/W.lean`); the frame of its level induction is proved
(`Opt.midKey_zero`, `Opt.midKey_union`).  Track O50h: the step reduced to its open cases (`Opt.midKey_ExU_open`,
`lemmas/Ska/OptKidMidStep.lean`): the kid transport at a DIRECT, COPY or bypassable kid, and `Opt.MidTestSide` (a
decided side, a COPY guard on a relay); the hop blocks and the ORPHAN that is not bypassable are proved.
Track O50j: FALSE for `RobustKids N` (`3 ≤ N ≤ 99`) with COPY decisions too: `witJG2`
(`checks/Ska/KidJoinedGuardWitness.lean`, 13 blocks; `TotInv`, `RubLoop`, the robust form raw and after
`+remove-hops` and `+remove-useless-branching`; the model's `+alias` drops the bad block before and after).  It is
O50i's JOINED shape: the pass joins both sides of a test whose relay side was dead (a COPY kid guarded there), the
block below loses its `Behind` fact and keeps its edge into the bad block, and the bad block, guarded before by the
same COPY kid through its ONE kept predecessor's test, has two kept predecessors after.  Both kept edges into it are
guarded sides of that kid, so `+alias` drops them; the `Guard` of `Opt.KidCopy` names one side that every kept path
passes, not a cut of sides.  Executed repair (`scratch-2026-12-08/track-o50j/J.lean`, report `track-O50j.md`): the
COPY guard as an EDGE exclusion of `Opt.ExN`.  Track O50k: that repair is `Opt.ExN`'s third clause (`Opt.GuardEdge`,
flag `ge`; `+alias` drops such an edge, `Opt.exN_gone`), and `RobustKids` uses it (`ExN bl true true true`).  For
it `MidKeeps` is OPEN, executed: `witJG2`, `witJoinedGuard` and O50d's witnesses kept
(`checks/Ska/KidJoinedGuardWitness.lean`), O50j's 2,924 witness maps and 13,415 random maps (0 LOST), and (track
O50l, one process per step, `scratch-2026-12-09/track-o50l/J.lean`) the corpus's 73 of 73 middle steps: 0 LOST (13
kept, 55 without a bad block, 5 outside the premise: clause `trimBr` fails raw).  Track O50l: the `Src` transport
`Opt.mid_src` is proved from two named simulation premises (`Opt.MidSrcByp`, `Opt.MidSrcCopy`), with the JOINED
residual `Opt.MidJoined` as an alternative of its conclusion.  Track O50n: `Opt.MidTestSide` is proved
(`Opt.midTestSide_of`, `lemmas/Ska/OptKidMidSide.lean`) from `mid_src`'s premises and named open cases (the residual
at the decided block, the joined test, the COPY kid guarded at a relay, the guard core's `Opt.MidCorePass` and
`Opt.MidCoreRes`); the guard core's knowledge after goes over by `mid_src` (`Opt.midCoreAfter_of`); `Opt.MidSrcCopy`
follows from the narrower `Opt.MidCopyRes` (`Opt.midSrcCopy_of`).  Track O50o: `Opt.MidJoinedTest` follows from the
guard case at `P` and the narrower `Opt.MidJoinedRest` (`Opt.midJoinedTest_of`; `Opt.MidJoined` records the lost fact);
the core's join is no relay (`Opt.not_sskByp_tested`), so `Opt.MidCorePass` asks the kid only; the chain-end lemma for
`Opt.MidSrcByp` is proved (`Opt.sskChain_dom`, `Opt.sskChain_end_pred`).  Track O50p: the residual's guard case at
the decided block follows from the STRUCTURAL FACT `Opt.MidGuardDom` (the lost register is the tested one, the guard's
join dominates the block), so `Opt.MidJoinedRest` asks the relay kid only; `Opt.MidSrcByp`'s first clause holds at a
relay side whose chain end is no relay and whose relays are unreachable after (`Opt.mid_relay_side`, with the JOINED
case at the chain end, `Opt.sskChain_into`), and asks the rest only.  `Opt.MidCorePass`'s clause `¬ SskByp K` was
false on O50j's witness steps (a guard core in use with an empty `%hop` kid): it is a hypothesis now, and the relay
kid is the open `Opt.MidGuardRelay`.  Track O50q: `Opt.mid_guardEdge` goes to the kid's chain end (`q` its one kept
predecessor after, `Opt.mid_chainEnd_only`), so `Opt.MidGuardRelay` asks only its remainder (the end a relay, a
relay of the chain reachable after at a map without `NoLti` or the arity, or `q`'s test joined at the end); the
relays a test jump's rewrite passes are unreachable after under `NoLti` and the arity (`Opt.clean_unreach`), which
narrows `Opt.MidSrcByp`'s first clause the same way.  Track O50r: the map before also has the arity of its jumps
(`ArityOK`, `StInv`'s field: every pass of the structural loop keeps `StInv`, so `rawLevelOneReads_of_pass` gives it at
every middle step); with it and `NoLti` (`TotInv`'s) the reachable chain relays are gone from `Opt.MidGuardRelay` and
`Opt.MidSrcByp` (their users `Opt.midGuardTest_of`, `Opt.mid_src` take both); `Opt.MidSrcByp`'s first clause is gone
by the STRUCTURAL FACT `Opt.MidRelayStop` (a relay at which the rewrite of a test side stops dominates no other block;
executed on the registered corpus, `Opt.mid_relay_side`); `Opt.MidCorePass` asks its joined clause at the end of every
kid's chain, so `Opt.MidGuardRelay` asks a relay end only (tested: 0 of 387 relay-kid guard cores on O50j's steps).
Track O50s: `Opt.MidRelayStop` is stated over KEPT domination at the levels (its old form is the level `0`), and
`Opt.MidGuardRelay` is proved from it (`Opt.midGuardRelay_of`); the level induction of the key step is closed
(`Opt.midKey_ExU_of`: `MidKey` over the unions from the named premises).  Track O50t: `Opt.MidRelayStop` is proved
from `Opt.RelayLive` (`Opt.midRelayStop_of`: the join a relay with arguments feeds has another live entry at every
level; a fact of the middle step's input, kept by `+remove-hops` and `+remove-empty-middle` on every synthetic step
but not by `+remove-useless-branching`), and `Opt.MidCorePass` from `Opt.MidCoreSeg` by path splicing
(`Opt.midCorePass_of`).  Left (the map, reports `track-O50s.md`, `track-O50t.md`): the kid transport at a DIRECT, COPY
or bypassable kid, the test sides without arguments (`TwoNA`, `StInv`'s), `Opt.RelayLive`, `Opt.MidSrcByp`,
`Opt.MidCopyRes`, `Opt.MidJoinedRest`, `Opt.MidGuardDom`, `Opt.MidTwinTest`, `Opt.MidRelayTest`, `Opt.MidCoreSeg`,
`Opt.MidCoreRes`, then the worlds (`KidAtR`) and the step from `MidKey` to `RobustKids` after. -/
def MidKeeps (Map : Type → Type) [HoonMap Map] [MapKeys Map] (fuel : Nat) (Q : Map Blob → Prop) : Prop :=
  ∀ (bl bl' : Map Blob) (ch : Bool), TotInv bl → ArityOK bl → Q bl → removeEmptyMiddle fuel bl = some (ch, bl') → Q bl'

/-- **`PassKeeps` for `RobustKids` with `StInv` from `+remove-empty-middle` alone** (track O50b; track O50r: with the
structural loop's invariant `StInv`, kept by both passes, `rub_inv_step`, `mid_inv_step`, whose arity `MidKeeps`
asks). -/
theorem passKeeps_robust {fuel N : Nat} (hM : MidKeeps Map fuel (RobustKids N)) :
    PassKeeps Map fuel (fun bl => RobustKids N bl ∧ ∃ ρ L, StInv ρ L bl) RubSafe := by
  intro bl bl' ch hJ ⟨hK, ρ, L, hI⟩ h
  rcases h with ⟨hS, h⟩ | h
  · exact ⟨rubKeeps_robust hJ hS h hK, ρ, L, (rub_inv_step hI h).1⟩
  · exact ⟨hM bl bl' ch hJ hI.arity hK h, ρ, L, (mid_inv_step hI h).1⟩

/-- **`RawLevelOneReads` from `+remove-empty-middle` keeping `RobustKids`** (track O50; O50b:
`+remove-useless-branching` on a `RubSafe` map is proved, `rubKeeps_robust`): `+remove-hops` keeps them
(`Opt.kidAtR_hops`), and on the loop's output they give `ReadsKept` (`readsKept_of_kidAtR`). -/
theorem rawLevelOneReads_of_pass {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {P : Passes Map} (hD : ∀ fuel, DriverHyp fuel P TotInv TopoInvR (fun _ _ => True))
    (hM : ∀ fuel N, MidKeeps Map fuel (RobustKids N)) : RawLevelOneReads Map pick := by
  intro N bl hJ ⟨ρ, L, hI⟩ hK hRub fuel topo r ht h
  have tR0 := (hD fuel).topo _ _ hJ ht
  obtain ⟨-, Jl, tRl⟩ := structLoop_keeps (hD fuel) (fun _ _ => trivial) fuel bl topo _ r hJ tR0 h
  exact readsKept_of_kidAtR hpick Jl tRl (structLoop_inv (hD fuel)
    (fun _ _ _ _ _ hJ hT hQ hh => ⟨kidAtR_hops hJ hT.1 hh hQ.1, hQ.2.elim fun ρ h => h.elim fun L hI =>
      ⟨ρ, L, (hops_inv_step hI hT.1 hh).1⟩⟩)
    (passKeeps_robust (hM fuel N)) fuel bl topo _ r hJ tR0
    ⟨fun B hR hB => ⟨2, hK B hR hB⟩, ρ, L, hI⟩ (fun m hm => hRub fuel topo m ht hm) h).1

#check @PassKeepsKid
#check @PassKeeps
#check @RubIn
#check @RubSafe
#check @RubLoop
#check @RobustKids
#check @structLoop_inv
#check @readsKept_of_kidAtR
#check @rawLevelOneReads_of_pass
#check @rub_bad
#check @mid_bad
#check @rubKeeps_robust
#check @MidKeeps
#check @passKeeps_robust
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
#print axioms structLoop_inv
#print axioms readsKept_of_kidAtR
#print axioms rawLevelOneReads_of_pass
#print axioms rubKeeps_robust
#print axioms passKeeps_robust
#print axioms Opt.kidAtR_rub
#print axioms Opt.rub_ksim
#print axioms Opt.kidAtR_hops
#print axioms Opt.KSim.kidAtR
#print axioms Opt.KSim.src

end Compiler
end Formalization
