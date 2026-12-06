import lemmas.Compiler.OptLinkTotalAvail
import lemmas.Ska.OptGated

/-!
# `ReadsIn` at the blocks the first walk of `+alias` keeps (tracks O8, O10, O12)

`ReadsIn` fails on 20 of the 1,076 raw straights of the registered corpus (`checks/Ska/RawInvRegCheck`):
a block with no op passes a register nothing defines, behind the re-test of a `%6` whose crashing
side is a `%bom` with a label.  `+optimize` returns on them because `+alias` folds the re-test first
and never walks the block.  No STATIC set of dead blocks on the raw straight works (track O10:
`FoldSound` is false at `FoldDead`), so the set is the one `+alias` itself drops, on its own input:

* **`ReadsKept pick N r`**: `ReadsIn N` at the blocks the walk of `+alias` keeps (`KeptBy`,
  `OptLinkTotalWalk.lean`) on `r = (topo, rev, blocks)`;
* **`ReadsLoop pick N bl`**: `ReadsKept` on every output of the structural loop of `+optimize-once`
  run on `bl` (`+bb-topo`, then `structLoop` at the same fuel: the input of the first `+alias`).
  This is the third premise of `Compiler.optTotal_of_inv` (`PokeLinkOpt.lean`);
* **`firstKeep_kept`**: `ReadsLoop` owes nothing: it is `FirstKeep` (`OptLinkTotalN.lean`) for passes
  whose `+alias` is the model (`aliasRetN_of` and `alias_readsIn` at `K` = the kept blocks);
* **`readsLoop_of_fold`**: `ReadsIn` outside a set `Dead` that owes `FoldSound` (the structural passes
  keep it, the walk keeps none of its blocks) gives `ReadsLoop`; plain `ReadsIn` is the instance at
  `Dead` empty (`foldSound_none`).  Executed: `ReadsLoop` holds on all 1,076, and the walk drops
  every bad block (`checks/Ska/RawInvRegFold.lean`, track O12).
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

/-- **`ReadsIn N` at the blocks the walk of `+alias` keeps** on `r = (topo, rev, blocks)`: the
premise of the first `+alias` (`K` of `aliasRetN_of` and `alias_readsIn` at the kept blocks). -/
def ReadsKept (pick : List Nat → Nat) (N : Nat) (r : List Nat × Map (List Nat) × Map Blob) : Prop :=
  ReadsInK N r.2.2 (KeptBy pick N r.2.2 r.1 r.2.1)

/-- **`ReadsKept` on the output of the structural loop of `+optimize-once`** run on `bl` (the order of
`+bb-topo` at some fuel, then `structLoop` at that fuel, as `Opt.optimizeOnce` runs them). -/
def ReadsLoop (pick : List Nat → Nat) (N : Nat) (bl : Map Blob) : Prop :=
  ∀ fuel topo r, bbTopo fuel bl = some topo → structLoop fuel fuel bl topo (revCfg bl topo) = some r →
    ReadsKept pick N r

/-- **`ReadsLoop` owes nothing**: it is what the first round owes, for passes whose `+alias` is the
model (any `pick` that picks a member): `+alias` returns on blocks with `ReadsIn` at the blocks its
walk keeps, and its output has `ReadsIn N`. -/
theorem firstKeep_kept {pick : List Nat → Nat} (hpick : ∀ l : List Nat, l ≠ [] → pick l ∈ l)
    {P : Passes Map} (ha : P.alias = aliasM pick) {N : Nat} {Br : Map Blob → Prop} (ρ : Nat → Nat)
    (L : List Nat) : FirstKeep P ρ L N (fun bl => DInvR bl Br) (ReadsLoop pick N) (ReadsKept pick N) where
  loop := fun fuel _ topo r _ _ hR ht h => hR fuel topo r ht h
  alias := fun bl topo rev hI hJ hR hT => by
    obtain ⟨⟨f, bl'⟩, e⟩ := Option.isSome_iff_exists.1
      (aliasRetN_of pick hpick ρ L N bl topo rev hI hJ hR (fun _ h => h) hT)
    obtain ⟨I', l', s'⟩ := aliasM_step hI hT e
    obtain ⟨gF, hw, he⟩ := Option.map_eq_some_iff.mp e
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨_, _, by rw [ha]; exact e, I', alias_readsIn hpick (dInvR_dInvS hJ) hT hR (fun _ h => h) hw, l', s'⟩

/-- **`FoldSound` gives `ReadsLoop`**: the structural loop keeps `StInv` and `ReadsIn N` outside `Dead`
(the fields `hops`, `rub`, `middle`), and the walk keeps no block of `Dead` on its output (`walk`).
Plain `ReadsIn` is the instance at `Dead` empty (`foldSound_none`). -/
theorem readsLoop_of_fold {P : Passes Map} {pick : List Nat → Nat} {N : Nat} {J : Map Blob → Prop}
    {Dead : Map Blob → Nat → Prop} (hD : ∀ fuel, DriverHyp fuel P J TopoInvR (fun _ _ => True))
    (F : FoldSound pick N J Dead) {ρ : Nat → Nat} {L : List Nat} {bl : Map Blob} (hI : StInv ρ L bl)
    (hJ : J bl) (hR : ReadsOut N Dead bl) : ReadsLoop pick N bl := by
  intro fuel topo r ht h
  have tR0 := (hD fuel).topo _ _ hJ ht
  obtain ⟨-, Jl, tRl⟩ := structLoop_keeps (hD fuel) (fun _ _ => trivial) fuel bl topo _ r hJ tR0 h
  obtain ⟨Il, Rl⟩ := structLoop_reads (hD fuel) (R := fun b => StInv ρ L b ∧ ReadsOut N Dead b)
    (fun _ _ _ _ _ _ hJ hT hR h => ⟨(hops_inv_step hR.1 hT.1 h).1, F.hops _ _ _ _ _ _ hJ hT hR.2 h⟩)
    (fun _ _ _ hJ hR h => ⟨(rub_inv_step hR.1 h).1, F.rub _ _ _ hJ hR.2 h⟩)
    (fun _ _ _ _ hJ hR h => ⟨(mid_inv_step hR.1 h).1, F.middle _ _ _ _ hJ hR.2 h⟩)
    fuel bl topo _ r hJ tR0 ⟨hI, hR⟩ h
  have hK := F.walk ρ L _ _ _ Il Jl tRl Rl
  exact fun o b i x ho hk hb hx => Rl o b i x ho (hK o hk) hb hx

/-! ## Track O17: `ReadsLoop` from the author's gating rule

The target is `GatedReadsLoop`: `Opt.Gated` (`lemmas/Ska/OptGated.lean`) with `StInv` and `TotInv`
gives `ReadsLoop`, so `Compiler.optTotal_of_gated` (`PokeLinkOpt.lean`) asks a STATIC property of the
raw straight.  `gatedReadsLoop_of` reduces it to two MODEL statements, each EXECUTED (not proved):
* `GatedLoopKeeps`: the structural loop keeps `Gated` (on all 1,076 raw straights,
  `checks/Ska/RawInvRegGated.lean`);
* `GatedWalkLive`: on the loop's output, the walk of `+alias` keeps only fold-live blocks (on the 19
  straights with a bad read after the loop, 591 left out, and at the 483 compiles of
  `checks/Ska/TotInvGenCheck.lean`).

**Track O20: `GatedReadsLoop` and `GatedWalkLive` are FALSE** (executed witnesses `witTwo`, `witMix`,
`checks/Ska/OptGatedWitness.lean`: the raw invariant but `ReadsIn`, `Gated`, the structural loop keeps
them `Gated`, the walk keeps a fold-dead block with a bad read, the model's and the pill's `+optimize`
crash, `tools/hoon/gatedtwo.hoon`).  The fold is path-insensitive: `Gated` lets the cases of a
may-undefined parameter be contradicted at the read by DIFFERENT literals, which the meet of `+alias`
turns into loobeans (`witTwo`), and a may-undefined register passed on to a join weakens the join's
parameter in `+alias` but not in the fold (`witMix`, one common literal).  `gatedReadsLoop_of` stays a
true implication; its hypothesis `GatedWalkLive` is false.  `GatedLoopKeeps` is not refuted. -/

/-- **The target** (track O17): `Gated` with `StInv` and `TotInv` gives `ReadsLoop`.  FALSE (track O20:
`witTwo`, `witMix` of `checks/Ska/OptGatedWitness.lean`). -/
def GatedReadsLoop (Map : Type → Type) [HoonMap Map] [MapKeys Map] (pick : List Nat → Nat) : Prop :=
  ∀ (ρ : Nat → Nat) (L : List Nat) (N : Nat) (bl : Map Blob), StInv ρ L bl → Opt.TotInv bl → Opt.Gated N bl →
    ReadsLoop pick N bl

/-- **MODEL statement 1** (NOT proved, executed): every output of the structural loop of a straight
with `StInv`, `TotInv` and `Gated` is `Gated`. -/
def GatedLoopKeeps (Map : Type → Type) [HoonMap Map] [MapKeys Map] : Prop :=
  ∀ (ρ : Nat → Nat) (L : List Nat) (N : Nat) (bl : Map Blob), StInv ρ L bl → Opt.TotInv bl → Opt.Gated N bl →
    ∀ fuel topo r, bbTopo fuel bl = some topo → structLoop fuel fuel bl topo (revCfg bl topo) = some r →
      Opt.Gated N r.2.2

/-- **MODEL statement 2** (executed on the corpus, FALSE in general, track O20: `witTwo`, `witMix`): on
an output of the structural loop of a straight with `StInv`, `TotInv` and `Gated`, every reachable block
the walk of `+alias` keeps is fold-live. -/
def GatedWalkLive (Map : Type → Type) [HoonMap Map] [MapKeys Map] (pick : List Nat → Nat) : Prop :=
  ∀ (ρ : Nat → Nat) (L : List Nat) (N : Nat) (bl : Map Blob), StInv ρ L bl → Opt.TotInv bl → Opt.Gated N bl →
    ∀ fuel topo r, bbTopo fuel bl = some topo → structLoop fuel fuel bl topo (revCfg bl topo) = some r →
      ∀ o, Opt.Reach r.2.2 o → KeptBy pick N r.2.2 r.1 r.2.1 o → Opt.FoldLive r.2.2 o

/-- **The reduction**: the two model statements give the target (`Gated` of the loop's output names
only defined registers at its fold-live blocks: `Opt.gated_reads`). -/
theorem gatedReadsLoop_of {pick : List Nat → Nat} (h1 : GatedLoopKeeps Map) (h2 : GatedWalkLive Map pick) :
    GatedReadsLoop Map pick := by
  intro ρ L N bl hI hJ hG fuel topo r ht h o b i x ho hk hb hx
  exact Opt.gated_reads (h1 ρ L N bl hI hJ hG fuel topo r ht h) (h2 ρ L N bl hI hJ hG fuel topo r ht h o ho hk) hb hx

end Compiler
end Formalization
