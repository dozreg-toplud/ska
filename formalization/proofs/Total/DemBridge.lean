import proofs.Total.RunFacts
import proofs.Total.SccArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile on demand as a relation, and the bridge to `demandScc`

THE STATEMENTS.  `demandRun` / `demandScc` are the model of the poke; what the Hoon's walk does (`+callee-need`
compiles a callee ON DEMAND, `+callee-compiled`, Hoon 5403) is said as a relation `Dem` that `proofs/Link/Compile`
proves of the Nock run, and `Dem` ends in the cache of `demandScc`: `Bridge` is a theorem (`bridge`,
`DemBridgeProof.lean`; its parts: `PlanInv.lean`, `DrvMonoA.lean`, `DemInPlan.lean`).

* `Dem T S c so c'`: `+compile-scc-in` of the SCC `so` from the cache `c` ends in `c'`.  A hit returns at once.  A
  miss: bells `asks`, each with no straight in the cache of its moment, are compiled on demand one after the other
  (`DemL`), each is ASKED, and `c'` is the cache the model's `Drv.compileScc` of `so` leaves on the cache with all
  of them.  The order of `asks` is the order of the Hoon's first asks; the relation does not say where in the
  sweeps an ask falls.
  ASKED (the proof in `proofs/Link/Compile` supplies it at the asking node): the model's compile of `so` returns
  without the straight of `k` (`CacheLe`), has no straight of `k` and none of a member.  The upward-closed form is what the bridge reads ("asked, so wanted": the plan's cache is above), and it
  is what an induction over the Nock's walk gives: the walks in front of the asking node return the same under
  every larger cache (`WalkMono.lean`, `DrvMono.lean`), and the node returns nowhere without the need of `k`.
  NAMED (supplied in the same place): every bell compiled on demand is an ASK of the SCC (`asksOf T so`,
  `Plan.lean`): a bell of a direct call, or of a `%mean` without a constant, of the inlined nomm of a member, no hot
  jet and no member.  Without it the relation admits a derivation that no run makes: a CALLER `k` of the SCC taken
  as an ask; its compile on demand compiles the SCC inside it, the last compile is then a hit, and the clause
  "asked" is vacuous (no cache above the one behind the asks is without the members' straights).  With it an ask
  goes down in the rank (`AskRank.down`), so no compile on demand under an SCC reaches that SCC.
* `SameBut X`: while the SCC with the members `X` is compiled, the sweeps write the sure needs of the members into
  `sure.cache` (`Drv.sweepMember`), so the cache a compile on demand starts from is the clean one but for the sure
  needs at `X`; the compile on demand does not read them and hands them back.
* `Bridge`: (DEM-BRIDGE).  `Dem` of the SCC of `b`, from a cache `c0`, ends in a cache that reads as the cache of
  `demandScc` on the plan of `b` (`nary` and `sure` at every bell).  Hypotheses (each is a theorem at the instance,
  `BridgeInst.lean`): the table of classes `ClsS S` (a bell is in its class, `S` is constant on a class, the two
  orders of a class have the same members), the rank `AskRank T S rk` with `rk b ≤ N` (the depth of the plan), `WholeS
  S c0` (every class is wholly in the start cache or wholly out), `SureDom c0`; `demandScc` at ONE fuel.
* The bridge does not go through the list of the bells a member compile read; it goes through the asks of the class
  (`asksOf`), at which the congruences `Drv.memberDone_congA` / `Drv.memberSweep_congA` hold as equations
  (`DrvMonoA.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The two caches have the same straights, the same sure needs outside `X`, and the same table of shapes `rets`
(a compile on demand starts and ends at the table of the run, as every cache of `CacheLe`). -/
def SameBut (X : List Bell) (c d : Drv.Cache) : Prop :=
  (∀ b, Drv.get d.nary b = Drv.get c.nary b) ∧ (∀ b, b ∉ X → Drv.get d.sure b = Drv.get c.sure b) ∧
  d.rets = c.rets

/-- **The cache `c'` is above `c`** for the compiles of the bells `X`: every straight of `c` is in `c'`; the sure
needs agree at the bells with a straight in `c` and at the bells of `X`; the table of shapes `rets` is the same
(`member` reads its own entry and `+callee-rets` those of the callees: the driver does not write the table,
`Drv.compileScc_rets`, and all caches of one run of the model have the table of the start).  (Its laws are in
`DrvMono.lean`.) -/
def CacheLe (X : List Bell) (c c' : Drv.Cache) : Prop :=
  (∀ b s, Drv.get c.nary b = some s → Drv.get c'.nary b = some s) ∧
  (∀ b, (Drv.get c.nary b).isSome = true ∨ b ∈ X → Drv.get c'.sure b = Drv.get c.sure b) ∧
  c'.rets = c.rets

/-- Every class of `S` is wholly in `nary.cache` or wholly out of it. -/
def WholeS (S : Bell → List Bell × List Bell) (c : Drv.Cache) : Prop := ∀ k, Drv.Whole c (S k).1

/-- **The table of classes**: a bell is in its class, `S` is constant on a class, and the two orders of a class
have the same members. -/
structure ClsS (S : Bell → List Bell × List Bell) : Prop where
  self : ∀ b, b ∈ (S b).1
  same : ∀ k a, a ∈ (S k).1 → S a = S k
  ord : ∀ k, ∀ b ∈ (S k).2, b ∈ (S k).1
  mem : ∀ k, ∀ b ∈ (S k).1, b ∈ (S k).2

mutual
/-- **`+compile-scc-in` with the compile on demand**, from the cache `c` to the cache `c'`. -/
inductive Dem (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    Drv.Cache → List Bell × List Bell → Drv.Cache → Prop
  | hit {c : Drv.Cache} {so : List Bell × List Bell} :
      (so.1.all fun b => (Drv.get c.nary b).isSome) = true → Dem T S c so c
  | miss {c cn : Drv.Cache} {so : List Bell × List Bell} (asks : List Bell) (fuel : Nat) (log : List Drv.Ev)
      (r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev) :
      (so.1.all fun b => (Drv.get c.nary b).isSome) = false →
      DemL T S so.1 c asks cn →
      (∀ k ∈ asks, k ∈ asksOf T so) →
      (∀ k ∈ asks, ∀ (c2 : Drv.Cache) (log2 : List Drv.Ev), CacheLe so.1 (delKey cn k) c2 →
        Drv.get c2.nary k = Option.none → (∀ b ∈ so.1, Drv.get c2.nary b = Option.none) →
        Drv.compileScc T fuel so.1 so.2 c2 log2 = Option.none) →
      Drv.compileScc T fuel so.1 so.2 cn log = some r →
      Dem T S c so r.2.1
/-- The compiles on demand inside the compile of the SCC with the members `X`, in the order of the first asks. -/
inductive DemL (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    List Bell → Drv.Cache → List Bell → Drv.Cache → Prop
  | nil {X : List Bell} {c : Drv.Cache} : DemL T S X c [] c
  | cons {X : List Bell} {c d d' c1 cn : Drv.Cache} {k : Bell} {ks : List Bell} :
      Drv.get c.nary k = Option.none → k ∉ X → SameBut X c d → Dem T S d (S k) d' → SameBut X d' c1 →
      (∀ b ∈ X, Drv.get c1.sure b = Drv.get c.sure b) → DemL T S X c1 ks cn → DemL T S X c (k :: ks) cn
end

/-! ## The `sccs.cache` clause of the bridge (a theorem) -/

open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

end Formalization.SkaModel.Total
