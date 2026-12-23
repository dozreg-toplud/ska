import lemmas.Total.DemBridge

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile BY SUBJECT with the compile on demand, and its bridge (track TOT, run twenty-eight)

THE STATEMENTS.  `BridgeU` is a THEOREM since run twenty-nine (`bridgeU_thm`, `BridgeU.lean`; the instance
`bridgeUX`, `BridgeInst.lean`).  The relation `DemU` was read against the Hoon by track PIL (2026-12-23: yes on all
five premises; (U3) is an inclusion: the walk drops a pure callee whose product is not used before the ask, Hoon
3984) and ruled by the coordinator as it stands; `DemU` of the Nock run is track PIL's to prove.  `Bridge` (`DemBridge.lean`, a theorem: `bridge_thm`) is about
`+compile-scc-in` alone, whose model in the poke is `demandScc`.  The compile by subject, `+compile-unary` (Hoon
3415..3445), has the model `demandRun` (`Demand.lean`): the plan `planU`, then `Drv.compileUnary`, and of the cache
what was wanted from the roots `scc ++ askedU ..`.  Here is the relation for it and the statement of its bridge.

By reading the Hoon (`desk/lib/nock-compilation.hoon` of the rn1 line, pill `2a47c536`), `+compile-unary` does two
things in a row:

1. `=^ n-ary-map cache (compile-scc-in +.args)` (3428): the SCC of `func` by arguments, WITH its compiles on
   demand.  This is `Dem T S c (S func) c1`, the relation of `DemBridge.lean`, unchanged.
2. `(~(run comp gen) & nomm:(~(got by code.long-ska) func) ..)` (3439) in the door `(comp scc long-ska jets-hot
   n-ary-map ~ func)` (3429: `map-local` is `n-ary-map`, `top` is empty), from `cache.gen = cache` (3433): the walk
   at mono `&` of the CODE nomm of `func` (nothing is inlined: the comment at 3434..3436).  Its only way into the
   cache is `+callee-need` (4574) at a `%2` (4004); a call with a cell key does not ask (4003); a `%mean` does not
   ask at mono `&`: with a constant the need is `[%none ~]` (4306, 4314), without one it is re-dispatched as a hint
   (4310).  `+callee-need` returns for a hot jet (4578) and for a member of the SCC (4579, from `map-local`), and
   goes to `+callee-compiled` (4589) otherwise: a straight in `nary.cache.gen` is read (4592), else the class of
   the callee is compiled ON DEMAND (`+scc-of` 4594, `+compile-scc-in` 4596).  The walk writes nothing else into
   the cache: `sure.cache` is written by the member sweeps of `+compile-scc-in` only, and the product is
   `cache.gen` as the walk leaves it (3443).

* `DemU T S c func s c'`: `+compile-unary` of `func` from the cache `c` gives the straight `s` and ends in `c'`.
* `BridgeU`: (DEM-BRIDGE-U).  `DemU` ends in the straight and the cache of `demandRun` on the plan by subject.

ROWS (EXECUTED 2026-12-23, native with the mug memo, the 20 streams of run twenty-three, every stream exit 0;
insert `T/t28/rows/PlanUIns.lean.txt` frozen before the run, logs `T/t28/native/U-*.log`).  They are on the MODEL's
side only (the plan by subject from the cache of real pokes, then `Drv.compileUnary`); the relation `DemU` itself is
NOT executed (it has no executable form: its asks are the Hoon's).  1442 compiles by subject (the SCC compiled
inside at 1169, in the cache of the plan already at 273), 1386 asks (`asksU ++ asksOf`, without repeats):
  - `planU there` (1442, 0 false): every ask, by subject or of the SCC, has a straight in the cache of `planU`.
  - `planU scc` (1442, 0 false): the SCC is in the cache behind the compile by subject.
  - `planU asked-split` (1386, 0 false): a bell is in `askedU` (the compile by subject fails without its straight,
    the SCC compiled inside) iff the compile of the SCC fails without it or the compile by subject fails without it
    WITH THE SCC IN THE CACHE.  This is the fact that lets the proof read `askedU` as "asked by (U1) or asked by
    (U4)".  Counts: asked by the SCC 663; asked by the walk only 498 (347 of them with the SCC compiled inside);
    not asked 225.
  - `planU walk-asks` (1386, 0 false): a bell at which the compile by subject with the SCC in the cache fails is
    in `asksU`.
  - CONTROL "every ask is asked": false at 225 of 1386, as it must be.

WHAT THE PROOF OF `BridgeU` REUSES (the plan of run twenty-eight; the proof is in `BridgeU.lean`):
  - (B1) for the part (U1): `dem_b1` with the context `B1Ctx` at a cache `U` that is the cache of `Drv.compileAll`
    on `planU` followed by the compile of the SCC inside `Drv.compileUnary` (`planInv_all`, `planInv_step`); the
    coverage `plan_cov` gives the class of every bell reached from an ask of `func` (`asksU` goes down in the rank:
    `AskRank.downU`), and the class of `func` is added by the last step.  For (U2): `demL_b1` at `X := []` (its
    hypothesis "the class has nothing in the cache" is empty there; its `x` has to become "the asks are in
    `asksU T S func`", a restatement of that one binder, not a new induction).
  - (B2) `wanted_char` UNCHANGED: it is parametric in the roots `R`; here `R := (S func).1 ++ askedU ..`, the list
    is `planU`, and `B2Ctx.roots` asks that every root has a straight in `c'`: for the members by `dem_keep`, for
    `askedU` by the row `planU asked-split` as a lemma, then `asked_has` (asked by the SCC) and `unaryDone_le`
    (`DrvMono.lean` 130: the walk at mono `&` returns the same under larger needs; asked by the walk).
    `B2Ctx.made1` gets a third source of straights: the classes of the asks of (U2), which are roots when asked.
  - "asked, so in `askedU`": `asked_of_node` for the asks of (U1); for the asks of (U2) the clause (U4) at the
    cache `delKey` of the cache behind `Drv.compileUnary`, with `compileUnary_le` (`DrvMono.lean` 476).
  - (B3) as in `bridge` (`BridgeB2.lean`): `SureDom`, and the sure needs change only where a straight is left.
  - The straight: `unaryDone_le` between the cache of the walk and the cache of the plan.
NEW for the proof: the lemma behind the row `planU asked-split` (the compile of the SCC under a cache without `k`
leaves a cache that reads as the cache with the SCC, without `k`: `compileScc_leA` and the hit branch).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`+compile-unary` with the compile on demand** (Hoon 3415): from the cache `c`, of the bell `func`, to the
straight by subject `s` and the cache `c'`. -/
inductive DemU (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    Drv.Cache → Bell → Straight TM → Drv.Cache → Prop
  | mk {c c1 cn : Drv.Cache} {func : Bell} (asks : List Bell) (fuel : Nat) (log : List Drv.Ev)
      (u : Straight TM × Drv.Cache × List Drv.Ev) :
      -- (U1) Hoon 3428: `(compile-scc-in +.args)`: the SCC of `func` by arguments, with its compiles on demand
      -- (the node of `Dem`: 3506, 3531 / 3551 / 3540, and `+callee-need` at 4004, 4315, 4453, 4547).  A hit when the
      -- cache has the SCC (3468..3471).
      Dem T S c (S func) c1 →
      -- (U2) Hoon 3439, the walk at mono `&`: the bells `asks`, each with no straight in the cache of its moment
      -- (4592), are compiled on demand one after the other (4594, 4596), in the order of the walk's first asks.
      -- `X := []`: no SCC is open while the walk runs, so no sure need is in flight (`SameBut []` is "the same
      -- cache"), and the last premise of `DemL.cons` is empty.
      DemL T S [] c1 asks cn →
      -- (U3) Hoon 4004 with 4003, 4578, 4579: a bell compiled on demand by the walk is the bell of a direct call
      -- (`%2`) of the code nomm of `func` (3439: `nomm:(~(got by code.long-ska) func)`, nothing inlined), no hot
      -- jet, no member of the SCC.  An inclusion: a call with a cell key (4003) is in `asksU` and does not ask.
      -- No `%mean` asks at mono `&` (4306 / 4314 with a constant, 4310 without).
      (∀ k ∈ asks, k ∈ asksU T S func) →
      -- (U4) ASKED, upward closed as in `Dem.miss`: the model's compile by subject returns under no cache that is
      -- above the cache with all the asks without the straight of `k` and has no straight of `k`.  Such a cache
      -- holds the SCC (`k` is no member), so the `Drv.compileScc` inside `Drv.compileUnary` is its hit branch
      -- (3468..3471) and the clause is about the walk alone: the node at 4004 returns nowhere without the need of `k`
      -- (4592 is its only source), and the walks in front of it return the same under every larger cache
      -- (at mono `&` the walk reads the needs only: `unaryDone_le`).
      (∀ k ∈ asks, ∀ (c2 : Drv.Cache) (log2 : List Drv.Ev), CacheLe [] (delKey cn k) c2 →
        Drv.get c2.nary k = Option.none →
        Drv.compileUnary T fuel (S func).1 (S func).2 func c2 log2 = Option.none) →
      -- (U5) the walk itself, Hoon 3439..3444, as the model's `Drv.compileUnary` on the cache with all the asks:
      -- that cache holds the SCC, so `Drv.compileScc` inside is the hit branch and hands the straights of the
      -- members (the `n-ary-map` of 3428 / 3429: the same map, the compiles on demand of (U2) keep the straights
      -- of the cache, `dem_keep`); `+kerf` and `+to-straight` (3442, 3444) are `unaryDone`.  The cache is the
      -- walk's (3443): `Drv.compileUnary` hands back the cache it was given when the SCC is a hit.
      Drv.compileUnary T fuel (S func).1 (S func).2 func cn log = some u →
      DemU T S c func u.1 u.2.1

/-- **(DEM-BRIDGE-U)**: `+compile-unary` of `func` with the compile on demand ends in the straight and the cache of
`demandRun` on the plan by subject of `func` (`planU`; candidates `asksU ++ asksOf`, as the instance `unaryRunX`
of `InstanceX.lean` calls it).  THEOREM `bridgeU_thm` (`BridgeU.lean`).  The hypotheses are those of `Bridge`, each a theorem at the instance
(`BridgeInst.lean`: `clsS_sccOrd`, `askRankX`, `rkOf_le`, `wholeS_sccOrd`). -/
def BridgeU : Prop :=
  ∀ (T : Drv.Tab) (S : Bell → List Bell × List Bell) (rk : Bell → Nat) (N n : Nat) (func : Bell)
    (c0 c' cm : Drv.Cache) (s sm : Straight TM) (log : List Drv.Ev),
    ClsS S → AskRank T S rk → rk func ≤ N → WholeS S c0 → SureDom c0 →
    DemU T S c0 func s c' →
    demandRun T n (planU T S N func) (asksU T S func ++ asksOf T (S func)) (S func).1 (S func).2 func c0 =
      some (sm, cm, log) →
    s = sm ∧ ∀ k, Drv.get c'.nary k = Drv.get cm.nary k ∧ Drv.get c'.sure k = Drv.get cm.sure k

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.DemU
#print axioms Formalization.SkaModel.Total.BridgeU
