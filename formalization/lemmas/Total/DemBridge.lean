import lemmas.Total.RunFacts
import lemmas.Total.SccArm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile on demand as a relation, and the bridge to `demandScc` (track TOT, run twenty-five)

STATEMENTS ONLY (nothing here is proved).  Ruling of the coordinator (2026-12-23): `demandRun` / `demandScc` stay
the model of the poke; what the Hoon's walk does (`+callee-need` compiles a callee ON DEMAND, `+callee-compiled`,
Hoon 4589) is said as a relation `Dem` that track PIL proves of the Nock run, and this track proves that `Dem` ends
in the cache of `demandScc`.

* `Dem T S c so c'`: `+compile-scc-in` of the SCC `so` from the cache `c` ends in `c'`.  A hit returns at once.  A
  miss: bells `asks`, each with no straight in the cache of its moment, are compiled on demand one after the other
  (`DemL`), each is ASKED, and `c'` is the cache the model's `Drv.compileScc` of `so` leaves on the cache with all
  of them.  The order of `asks` is the order of the Hoon's first asks; the relation does not say where in the
  sweeps an ask falls.
  ASKED (restated in run twenty-seven, ruled by the coordinator 2026-12-23; a premise that track PIL proves, and it
  got STRONGER): the model's compile of `so` returns under NO cache that is above the cache with all the asks
  without the straight of `k` (`CacheLe`), has no straight of `k` and none of a member.  The form before was the
  one cache `delKey cn k` (which the new form gives, with the log of the compile, when no member has a straight in
  it).  The upward-closed form is what the bridge reads ("asked, so wanted": the plan's cache is above), and it
  is what an induction over the Nock's walk gives: the walks in front of the asking node return the same under
  every larger cache (`WalkMono.lean`, `DrvMono.lean`), and the node returns nowhere without the need of `k`
  (`WalkAsk.lean`).
  NAMED (added in run twenty-eight, ruled provisionally by the coordinator 2026-12-23; ONE commit, a premise that
  track PIL proves at the asking node): every bell compiled on demand is an ASK of the SCC (`asksOf T so`,
  `Plan.lean`): a bell of a direct call, or of a `%mean` without a constant, of the inlined nomm of a member, no hot
  jet and no member.  Without it the relation admits a derivation that no run makes: a CALLER `k` of the SCC taken
  as an ask; its compile on demand compiles the SCC inside it, the last compile is then a hit, and the clause
  "asked" is vacuous (no cache above the one behind the asks is without the members' straights).  With it an ask
  goes down in the rank (`AskRank.down`), so no compile on demand under an SCC reaches that SCC.
* `SameBut X`: while the SCC with the members `X` is compiled, the sweeps write the sure needs of the members into
  `sure.cache` (`Drv.sweepMember`), so the cache a compile on demand starts from is the clean one but for the sure
  needs at `X`; the compile on demand does not read them and hands them back.
* `Bridge`: (DEM-BRIDGE).  `Dem` of the SCC of `b`, from a cache with the statics of the plan of `b`, ends in a
  cache that reads as the cache of `demandScc` on the plan (`nary` and `sure` at every bell).
* `ReadsDone`, `ReadsSweep`: (READS), the lemma under everything: a member compile that returns has a list of bells
  outside the SCC at which it read the cache; the cache has a straight at each; under any cache that reads alike at
  them (need and sure need) and has the sure needs of the members it returns the same; under a cache that reads
  alike at the others and has no straight at one of them it does not return.  NOT proved by anyone: FIN's
  `Drv.envCong` asks agreement at every called bell (`callB`), `SccCongA` at every bell of `needB`; a call with a
  cell key (Hoon 4003, 4452: `b-ned` is `this`, no `+callee-need`) and a dropped pure call are in `needB` and are
  not read.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The two caches have the same straights, and the same sure needs outside `X`. -/
def SameBut (X : List Bell) (c d : Drv.Cache) : Prop :=
  (∀ b, Drv.get d.nary b = Drv.get c.nary b) ∧ ∀ b, b ∉ X → Drv.get d.sure b = Drv.get c.sure b

/-- **The cache `c'` is above `c`** for the compiles of the bells `X`: every straight of `c` is in `c'`; the sure
needs agree at the bells with a straight in `c` and at the bells of `X`.  (Its laws are in `DrvMono.lean`.) -/
def CacheLe (X : List Bell) (c c' : Drv.Cache) : Prop :=
  (∀ b s, Drv.get c.nary b = some s → Drv.get c'.nary b = some s) ∧
  ∀ b, (Drv.get c.nary b).isSome = true ∨ b ∈ X → Drv.get c'.sure b = Drv.get c.sure b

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

/-- **(DEM-BRIDGE)**: the compile on demand of the SCC of `b` ends in the cache of `demandScc` on the plan of `b`.
The statics are those of FIN's folds at the plan (`ListStat`, `SccCov`, `ListPart`, `Whole`, `CacheOK`), `SureDom`
of the start cache, and a fuel past which the plan's run does not move. -/
def Bridge : Prop :=
  ∀ (T : Drv.Tab) (S : Bell → List Bell × List Bell) (N n : Nat) (b : Bell) (c0 c' cm : Drv.Cache)
    (log : List Drv.Ev),
    (∀ a, T.hot a = Option.none) → TabOK T → Drv.ListStat T (plan T S N b) c0 →
    (∀ so ∈ plan T S N b, Drv.SccCov T so) → Drv.ListPart (plan T S N b) →
    (∀ so ∈ plan T S N b, Drv.Whole c0 so.1) → Drv.CacheOK c0 → SureDom c0 →
    Dem T S c0 (S b) c' →
    (∀ j, demandScc T (n + j) (plan T S N b) (S b).1 c0 = some (cm, log)) →
    ∀ k, Drv.get c'.nary k = Drv.get cm.nary k ∧ Drv.get c'.sure k = Drv.get cm.sure k

/-- The caches read alike at the bells `bs` (need and sure need) and have the same sure needs at the members. -/
def ReadAlike (scc bs : List Bell) (c c2 : Drv.Cache) : Prop :=
  (∀ k ∈ bs, Drv.tabNeed c2 k = Drv.tabNeed c k ∧ Drv.get c2.sure k = Drv.get c.sure k) ∧
  ∀ k ∈ scc, Drv.get c2.sure k = Drv.get c.sure k

/-- **(READS) of the final compile of a member.** -/
def ReadsDone : Prop :=
  ∀ (T : Drv.Tab) (scc : List Bell) (keep : Bool) (b : Bell) (ml : Drv.Tbl NeedOrd) (c : Drv.Cache)
    (r : MemOut TM × Drv.Tbl NeedOrd × Drv.Cache),
    Drv.doneMember T scc keep b ml c = some r →
    ∃ bs : List Bell, (∀ k ∈ bs, k ∉ scc ∧ (Drv.get c.nary k).isSome = true) ∧
      (∀ c2, ReadAlike scc bs c c2 →
        (Drv.doneMember T scc keep b ml c2).map (fun x => (x.1, x.2.1)) = some (r.1, r.2.1)) ∧
      ∀ c2 k, k ∈ bs → Drv.get c2.nary k = Option.none → ReadAlike scc (bs.filter fun x => !decide (x = k)) c c2 →
        Drv.doneMember T scc keep b ml c2 = Option.none

/-- **(READS) of a sweep compile of a member.** -/
def ReadsSweep : Prop :=
  ∀ (T : Drv.Tab) (scc : List Bell) (must keep : Bool) (top : Drv.Tbl NeedOrd) (b : Bell) (ml : Drv.Tbl NeedOrd)
    (c : Drv.Cache) (r : SweepOut × Drv.Tbl NeedOrd × Drv.Cache),
    Drv.sweepMember T scc must keep top b ml c = some r →
    ∃ bs : List Bell, (∀ k ∈ bs, k ∉ scc ∧ (Drv.get c.nary k).isSome = true) ∧
      (∀ c2, ReadAlike scc bs c c2 →
        (Drv.sweepMember T scc must keep top b ml c2).map (fun x => (x.1, x.2.1)) = some (r.1, r.2.1)) ∧
      ∀ c2 k, k ∈ bs → Drv.get c2.nary k = Option.none → ReadAlike scc (bs.filter fun x => !decide (x = k)) c c2 →
        Drv.sweepMember T scc must keep top b ml c2 = Option.none

/-! ## The `sccs.cache` clause of the bridge (a theorem) -/

open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

/-- **(DEM-SCCS): within the compile of a root, `+scc-of` of a callee is a hit that hands `sccs.cache` back.**
The poke calls `+scc-of` of the root `b` first (`compileStepF`), which leaves the cache `q.2`.  A bell `k` that the
compile then asks on demand (`+callee-compiled`, Hoon 4594: `+scc-of` threading `sccs.cache.gen`) is reached from
`b` in the code table, so: `+scc-of k` at `q.2`, at any fuel, returns an entry `s` and the cache `q.2` unchanged;
`s` is the class of `k`; and its `~(tap in s)` is the SCC that the table of the driver reads for `k`
(`sccRead`, the branch of `sccX` at a bell outside the SCC handed), whose two orders are `ordX`.
From `sccArmF_keeps` (`SccsOK.closed`: the keys are closed under `calls`). -/
theorem sccOf_demand {M : Type → Type → Type} [Treap M] (fS : SccFuel M) {L : LongB M}
    {sccs : M Bell (M Bell Unit)} {b : Bell} {n : Nat} {q : M Bell Unit × M Bell (M Bell Unit)}
    (hS : SccsOK L.code sccs) (hin : CallsIn L.code) (hbc : ∃ e, Treap.get L.code b = some e)
    (h : sccArmF n b L sccs = some q) {k : Bell} (hk : CReach L.code b k) (m : Nat) :
    ∃ s, sccArmF m k L q.2 = some (s, q.2) ∧
      (∀ x, Treap.has s x = true ↔ CReach L.code k x ∧ CReach L.code x k) ∧
      sccRead fS L q.2 k = tapKeys s := by
  obtain ⟨hS', -, -, h4⟩ := sccArmF_keeps hS hin hbc h
  cases hg : Treap.get q.2 k with
  | none => exact absurd hg (h4 k hk)
  | some s =>
    refine ⟨s, sccArmF_hit hg m L, hS'.cls k s hg, ?_⟩
    unfold sccRead
    rw [sccArmF_hit hg]

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.sccOf_demand
