import lemmas.Link.Drv.MemRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The gate of `+run` at `mono` `&`, at the door of the trap of `+compile-unary` (track MONO, run one)

```hoon
++  compile-unary
  ..
  =^  n-ary-map=(map bell straight)  cache  (compile-scc-in +.args)
  =/  comp  (comp scc long-ska jets-hot n-ary-map ~ func)
  =|  gen=line-short
  =.  cache.gen  cache
  =^  nex=next  gen
    (~(run comp gen) & nomm:(~(got by code.long-ska) func) [%done ~] ~ ~)
```

The walk by subject (Hoon 3439) is `+run` at `mono` `&` on the code nomm of `func`, in the door of `comp` whose
`map-local` is the map that `+compile-scc-in` returned and whose `top` is empty.  No class is open while it runs:
the compiles on demand that it starts (`+callee-need` at Hoon 4004, through `+callee-compiled`) are seen from the
empty list of members.

* `RU`, `BU`, **`growLaws_U`**: the binders of the growing form (`Grow.lean`) for this walk, with their seven
  laws.  The order of the environments is `CacheLe []` on the caches that the driver's model reads; the asks are
  bells of `asksU` (direct calls of the code nomm, no hot jet, no member).
* **`runLawsM_U`**: the laws `RunLawsM` that the text takes hold at every predicate `P` (at `mono` `&` the walk
  reads the needs only, and `pure`, `ring`, `cod`, `konst` are the table's).
* **`HT2U`**: THE TEXT of the gate of `+run` at `mono` `&` at this door.  It is the twin of `HT2`
  (`Drv/MemRun.lean`) and section 5 of `S/drv/FOR-PIL-RUNTRAP.md` at this instance: the model is
  `liftS (runLCHR ..)` (what `runModel true` unfolds to, and so what `unaryDone` runs), the leaf `hcn` is the Nock
  of `+callee-need` at the door, and there is NO tie of `sure` and NO tie of `sof` (the model at `mono` `&` reads
  neither).  A DEFINITION: nothing proves it here.  Owner of the proof: the track of the trap of `+run` (PIL's
  line).  Refutation tries: `S/mono/REFUTE-HT2U.md`.

THE NOMM IS THE CODE NOMM OF `func`.  A first draft took every nomm with `SndD T.code 3 nm` (as `HT2` does).  That
draft is refuted by a hand-built value (`S/mono/REFUTE-HT2U.md`, try 1; the model's side EXECUTED,
`S/mono/Eval1.lean`): a `%mean` whose bell has no code.  The model's walk returns on it (it reads the crash of
`+mean-konst` as "no constant", `Drv.envOf .. .konst`), the Hoon crashes in `+eval-finalized` at
`(~(got by code) b)` (Hoon 4606, 1950; by reading).  `SndD` says nothing of the bell of a `%mean`.  At the code
nomm of a bell of the table the bell of every `%mean` has code (`scan_closed`), and `+mean-konst` returns on it
(`Total.konstOf_ret`), `+sound` returns (`sndD_unary`), and no callee is `%void` (`TabOK.less`).

THE LEAF IS TAKEN AT THE DIRECT CALLEES OF THE CODE NOMM ONLY (`k ∈ infoB nm`; second draft, 2026-12-24).  The
first draft took the leaf at every bell `k` to which the driving cache gives a need, as `HT2` does.  That leaf
cannot be paid at this door: the driving cache of the walk is the plan's cache, which holds straights of bells
that the walk never asks (the bell of a `%mean`, bells of other classes), and a compile on demand of such a bell
is no step of TOT's `DemU` (its clause (U3): every ask is a bell of `asksU`).  No cut of the driving cache to the
asks helps, since no theorem says that the model's walk returns under the cut (only `unaryDone_le`, upward).  At
`mono` `&` the Hoon calls `+callee-need` at one place, the direct call of a `%2` with no cell key (4004); the
`%mean` branch rewrites to a `%11` with no constant (4310) and takes `[%none ~]` with one (4314).  By reading.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-- **The cache grew from `c` to `c'` by the compiles on demand of the walk by subject of `func`**: TOT's chain
at no open class, every ask a bell of `asksU`. -/
def RU (T : Drv.Tab) (S : Bell → List Bell × List Bell) (func : Bell) (c : CacheX) (a : List Bell)
    (c' : CacheX) : Prop :=
  RDem T S [] (cacheOf c) a (cacheOf c') ∧ ∀ k ∈ a, k ∈ asksU T S func

/-- The caches excluded behind `c'`: no straight of an ask `k`, above a later cache without the straight of `k`. -/
def BU (a : List Bell) (c' : CacheX) (e2 : Drv.Cache) : Prop :=
  BGen [] (CacheLe []) id needN a (cacheOf c') e2

/-- **The laws of `Grow.lean` for the walk by subject.** -/
theorem growLaws_U (T : Drv.Tab) (S : Bell → List Bell × List Bell) (func : Bell) :
    GrowLaws (CacheLe []) (RU T S func) (cacheOf : CacheX → Drv.Cache) BU :=
  growLaws_cache (cacheOf : CacheX → Drv.Cache) T S [] (asksU T S func)

/-- **The laws that the text of the gate takes**, at every predicate `P`: the needs grow with the cache, and the
rest that the walk at `mono` `&` reads does not depend on the cache. -/
theorem runLawsM_U (T : Drv.Tab) (scc : List Bell) (ml : Drv.Tbl NeedOrd) (P : CacheX → Prop) (V : Drv.Cache) :
    RunLawsM (CacheLe []) P (cacheOf : CacheX → Drv.Cache) (fun C => Drv.envOf T scc ml [] C) V where
  le := fun e e' h => ⟨needOf_le h, rfl, rfl, rfl, rfl⟩
  drv := fun _ _ => ⟨rfl, rfl, rfl, rfl⟩

/-- **THE TEXT: the gate of `+run` at `mono` `&` at the door of the trap of `+compile-unary`** of `func` (owner:
the track of the trap of `+run`).  The door is `memDoorK GEN scN lsN (A 0) mlN bN`, `GEN = genSfNoun g
(cacheNoun c) ~`: `jets-hot` is empty (the top issues no `%jets` poke), `mlN` is the noun of the map that
`+compile-scc-in` returned, `ml` the needs of its straights, `V` the cache that drives the model's walk.
`runFol` is the formula of the gate of `+run:comp` on the pill; the sample is `[& nomm [%done ~] ~ ~]`. -/
def HT2U (T : Drv.Tab) (S : Bell → List Bell × List Bell) (func : Bell) (scN lsN mlN bN : Noun)
    (ml : Drv.Tbl NeedOrd) (V : Drv.Cache) : Prop :=
  ∀ (P : CacheX → Prop),
    RunLawsM (CacheLe []) P (cacheOf : CacheX → Drv.Cache) (fun C => Drv.envOf T (S func).1 ml [] C) V →
    -- the nomm is the code nomm of `func` (Hoon 3439), NOT any nomm: see the note above
    ∀ (nm : Nomm), T.code func = some nm →
    -- the leaf `hcn`: the Nock of `+callee-need` at the door, at a DIRECT CALLEE of the code nomm that the driving
    -- cache gives a need (at `mono` `&` the walk asks nowhere else: Hoon 4004; the `%mean` branch does not, 4310)
    (∀ (k : Bell) (g1 : GenSf TM) (c1 : CacheX) (nd : NeedOrd), k ∈ infoB nm → g1.g.drop = false → P c1 →
      (Drv.envOf T (S func).1 ml [] V).need k = some nd →
      ArmGrow (RU T S func) P (cacheOf : CacheX → Drv.Cache) BU
        (readM fun e => (Drv.envOf T (S func).1 ml [] e).need k) g1 c1 (nd, g1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.Cnd.fol1 (C k.toNoun
            (memDoorK (genSfNoun g1 (Frame.cacheNoun c1) (A 0)) scN lsN (A 0) mlN bN))) Gen.Cnd.fol1 =
            some (Tone.zero (C nd.toNoun (genSfNoun g1 (Frame.cacheNoun c') (A 0)))))) →
    ∀ (c : CacheX), P c → ∀ rs,
      liftS (runLCHR (S := LS) (Map := TM) (Drv.envOf T (S func).1 ml [] V) (sndOf T.code) true Option.none nm
        CGoalL.done []) (GenSf.ofGen gen0) = some rs →
      ArmGrow (RU T S func) P (cacheOf : CacheX → Drv.Cache) BU
        (fun C => liftS (runLCHR (S := LS) (Map := TM) (Drv.envOf T (S func).1 ml [] C) (sndOf T.code) true
          Option.none nm CGoalL.done [])) (GenSf.ofGen gen0) c rs
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C runFol (C (C (A 0) (C (Nomm.toNoun nm) (C (C (A 1701736292) (A 0)) (C (A 0) (A 0)))))
            (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN lsN (A 0) mlN bN))) runFol =
            some (Tone.zero (C (nextNoun rs.1) (genSfNoun rs.2 (Frame.cacheNoun c') (A 0)))))

/-- The model of the text is the walk of `unaryDone`: `runModel true` is `liftS (runLCHR ..)`. -/
theorem runModel_true_eq (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (nm : Nomm)
    (goal : CGoalL LS) (region : List Nat) :
    runModel true env snd sup nm goal region = liftS (runLCHR (S := LS) (Map := TM) env snd true sup nm goal region) :=
  rfl

end Formalization.Link

#print axioms Formalization.Link.growLaws_U
#print axioms Formalization.Link.runLawsM_U
#print axioms Formalization.Link.runModel_true_eq
