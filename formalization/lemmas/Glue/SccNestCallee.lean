import lemmas.Glue.SccFinalNested
import lemmas.Compiler.CompSccOfSweepNest
import lemmas.Compiler.CompSccOfSoftMem

/-!
# The callee tower at the loop's rest predicate `RNest` (track K29, LEDGER 10 row 17)

`RNest F st NARY MONO SC0 inl` (`Glue/SccFinalNested.lean`) is the tower's rest predicate `RKD` at
the kind `NestPairs` (`Compiler/CompSccOfDecDefs.lean`) with no bell in progress:

* `nestKindOf F st NARY MONO`: `mono` is `MONO`, a pair of `nary` is one of `NARY` or a `FinW`;
* `rNest_iff_rKD`: `RNest .. x ↔ RKD SC0 (nestKindOf ..) inl ∅ x`;
* **`sweepMissStep_rNest`**: the leaf `SweepMissStep` of `SweepLeftT.callee` (`LoopOwn.sweepMay`,
  `sweepMust`) at `RNest`, from `CCBelowD` at the kind `nestKindOf` (`sweepMissStep_of_below`);
* `memDoneCallS2_rNest`: the leaf `doneCall` at `RNest` from `MemDoneCallS2` at that `RKD`;
* `kindLeafAt_rNest`: the kind's own leaf `KindLeafAt` (what the height induction
  `calleeCompiled_heightsDS` takes per callee to give `CCBelowD` at this kind): every pair of the
  map a nested `+compile-scc-in` returns is a `FinW`.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF SccLoop

/-- **The kind of `RNest`**: `mono.cache` is `MONO`, every pair of `nary.cache` is a pair of `NARY`
or a `FinW`. -/
def nestKindOf (F : FinData) (st : PSt) (NARY MONO : Noun) : Compiler.NestPairs :=
  ⟨MONO, fun k v => Get NARY k v ∨ FinW F st k v⟩

/-- **`RNest` is the tower's rest predicate at the kind `nestKindOf`, no bell in progress.** -/
theorem rNest_iff_rKD {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm} (x : GenRest) :
    Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl (fun _ => False) x ↔ RNest F st NARY MONO SC0 inl x :=
  ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨Compiler.rKP_empty.2 h.1, h.2⟩⟩

/-- **The leaf `SweepMissStep` at `RNest` is a theorem from the tower's induction hypothesis**
(`CCBelowD` at the kind `nestKindOf`, at the height `h` of the SCC `S` whose sweep runs): for a
callee `b` of the domain below `h`, at the cache `CA1` of `+inlined` with the loop's `QK` and the
members' `sure` entries (`qK_inlKeep`), with no bell in progress outside `S`. -/
theorem sweepMissStep_rNest {F : FinData} {st : PSt} {NARY MONO SC0 CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {env : Comp.CallEnv} {ht : Noun → Nat} {D : Bell → Prop} {h : Nat}
    {P : Noun → Prop} {S : Noun} {x : GenRest} {ls : St Noun NeedOrd} {CA1 ctx : Noun} {b : Bell} {nb : NeedOrd}
    (hIH : CCBelowD env SC0 (nestKindOf F st NARY MONO) CODE JETS CALLS JH inl ht D h)
    (hP : ∀ k, ¬ P k) (hS : ∀ k ∈ tapList S, ht k = h) (hbell : ∀ k ∈ tapList S, ∃ b' : Bell, b'.toNoun = k)
    (hD : D b) (hlt : ht b.toNoun < h) (hctx : CtxK CODE JETS CALLS JH ctx) (hnb : env.need b = some nb)
    (hQ : QK env (RNest F st NARY MONO SC0 inl) P S x CA1) (hsh : SureHolds (tapList S) ls.sure CA1) :
    SweepMissStep ctx env (RNest F st NARY MONO SC0 inl) P S x CA1 b nb :=
  sweepMissStep_congr rNest_iff_rKD
    (sweepMissStep_of_below hIH ⟨fun k hp => (hP k hp).elim, fun k hf => hf.elim⟩ hS hbell hD hlt hctx hnb
      (qK_congr (fun y => (rNest_iff_rKD y).symm) hQ) hsh)

/-- **The leaf of the kind `nestKindOf` for one callee** (`KindLeafAt`): every pair of the map a
nested `+compile-scc-in` on the callee's SCC returns, at a rest with `RNest` and the bells in
progress missing, is a `FinW` (or a pair of `NARY`). -/
theorem kindLeafAt_rNest {F : FinData} {st : PSt} {NARY MONO SC0 CODE JETS CALLS JH : Noun}
    {inl : Noun → Option Nomm} {env : Comp.CallEnv} {b : Bell}
    (H : ∀ (S : Noun) (P Pf : Noun → Prop) (x : GenRest) (NR CR : Noun), getF mugF b.toNoun SC0 = some (C (A 0) S) →
      LoopRest env (Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl Pf) P S x NR CR → ∀ M T,
      nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
      ∀ k v, Get M k v → Get NARY k v ∨ FinW F st k v) :
    KindLeafAt (nestKindOf F st NARY MONO) env SC0 CODE JETS CALLS JH inl b :=
  kindLeafAt_pairs H

/-- **The leaf `doneCall` at `RNest` is `MemDoneCallS2` at the tower's rest predicate of the kind
`nestKindOf`** (`Compiler.memDoneCallS2_of_link`, `memDoneCallS2_of_softChain` conclude that one). -/
theorem memDoneCallS2_rNest {F : FinData} {st : PSt} {NARY MONO SC0 : Noun} {inl : Noun → Option Nomm}
    {r : RealCfg} {snd : Nomm → NeedOrd → Bool} {order : List Noun} {kids : Noun → List Noun}
    {outC : Noun → List Noun} {nout : Noun → NeedOrd} {env : Comp.CallEnv} {P : Noun → Prop}
    {S : Noun} {x : GenRest} {ls : St Noun NeedOrd} {keep : Bool} {DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE : Noun}
    (H : MemDoneCallS2 r snd order kids outC nout env (Compiler.RKD SC0 (nestKindOf F st NARY MONO) inl (fun _ => False))
      P S x ls keep DN KIDS ML0 CB SCC CODE LSR JH CACHE0 b ML CACHE) :
    MemDoneCallS2 r snd order kids outC nout env (RNest F st NARY MONO SC0 inl) P S x ls keep DN KIDS ML0 CB SCC CODE
      LSR JH CACHE0 b ML CACHE :=
  memDoneCallS2_congr rNest_iff_rKD H

end Glue
end SkaModel
end Formalization
