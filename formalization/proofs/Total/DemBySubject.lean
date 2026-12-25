import proofs.Total.DemBridge

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The compile BY SUBJECT with the compile on demand, and its bridge

THE STATEMENTS.  `BridgeBySubject` is a theorem (`bridgeU`, `BridgeBySubject.lean`; the instance `bridgeUX`, `BridgeInst.lean`).
(U3) is an inclusion: the walk drops a pure callee whose product is not used before the ask (Hoon 4071); `DemU` of the
Nock run is proved in `proofs/Link/Mono/DemUWalk.lean`.  `Bridge` (`DemBridge.lean`; the theorem is `bridge`) is about
`+compile-scc-in` alone, whose model in the poke is `demandScc`.  The compile by subject, `+compile-unary` (Hoon
3502..3532), has the model `demandRun` (`Demand.lean`): the plan `planU`, then `Drv.compileUnary`, and of the cache
what was wanted from the roots `scc ++ askedU ..`.  Here is the relation for it and the statement of its bridge.

By reading the Hoon (`desk/lib/nock-compilation.hoon`), `+compile-unary` does two
things in a row:

1. `=^ n-ary-map cache (compile-scc-in +.args)` (3515): the SCC of `func` by arguments, WITH its compiles on
   demand.  This is `Dem T S c (S func) c1`, the relation of `DemBridge.lean`, unchanged.
2. `(~(run comp gen) & nomm:(~(got by code.long-ska) func) ..)` (3526) in the door `(comp scc long-ska jets-hot
   n-ary-map ~ func)` (3516: `map-local` is `n-ary-map`, `top` is empty), from `cache.gen = cache` (3520): the walk
   at mono `&` of the CODE nomm of `func` (nothing is inlined: the comment at 3521..3523).  Its only way into the
   cache is `+callee-need` (4661) at a `%2` (4091); a call with a cell key does not ask (4090); a `%mean` does not
   ask at mono `&`: with a constant the need is `[%none ~]` (4393, 4401), without one it is re-dispatched as a hint
   (4397).  `+callee-need` returns for a hot jet (4665) and for a member of the SCC (4666, from `map-local`), and
   goes to `+callee-compiled` (4676) otherwise: a straight in `nary.cache.gen` is read (4679), else the class of
   the callee is compiled ON DEMAND (`+scc-of` 4681, `+compile-scc-in` 4683).  The walk writes nothing else into
   the cache: `sure.cache` is written by the member sweeps of `+compile-scc-in` only, and the product is
   `cache.gen` as the walk leaves it (3530).

* `DemU T S c func s c'`: `+compile-unary` of `func` from the cache `c` gives the straight `s` and ends in `c'`.
* `BridgeBySubject`: (DEM-BRIDGE-U).  `DemU` ends in the straight and the cache of `demandRun` on the plan by subject.

WHAT THE PROOF OF `BridgeBySubject` REUSES (the proof is in `BridgeBySubject.lean`):
  - (B1) for the part (U1): `dem_in_plan` with the context `DemInPlanCtx` at a cache `U` that is the cache of `Drv.compileAll`
    on `planU` followed by the compile of the SCC inside `Drv.compileUnary` (`planInv_all`, `planInv_step`); the
    coverage `plan_cov` gives the class of every bell reached from an ask of `func` (`asksU` goes down in the rank:
    `AskRank.downU`), and the class of `func` is added by the last step.  For (U2): `demL_in_plan` at `X := []` (its
    hypothesis "the class has nothing in the cache" is empty there; its `x` has to become "the asks are in
    `asksU T S func`", a restatement of that one binder, not a new induction).
  - (B2) `wanted_char` UNCHANGED: it is parametric in the roots `R`; here `R := (S func).1 ++ askedU ..`, the list
    is `planU`, and `DemWalkCtx.roots` asks that every root has a straight in `c'`: for the members by `dem_keep`, for
    `askedU` by the fact that a bell is in `askedU` iff the compile of the SCC fails without it or the compile by
    subject fails without it with the SCC in the cache, then `asked_has` (asked by the SCC) and `unaryDone_le`
    (`DrvMono.lean`: the walk at mono `&` returns the same under larger needs; asked by the walk).
    `DemWalkCtx.made1` gets a third source of straights: the classes of the asks of (U2), which are roots when asked.
  - "asked, so in `askedU`": `asked_of_node` for the asks of (U1); for the asks of (U2) the clause (U4) at the
    cache `delKey` of the cache behind `Drv.compileUnary`, with `compileUnary_le` (`DrvMono.lean`).
  - (B3) as in `bridge` (`DemBridgeProof.lean`): `SureDom`, and the sure needs change only where a straight is left.
  - The straight: `unaryDone_le` between the cache of the walk and the cache of the plan.
Used besides: `compileScc_delKey` (`BridgeBySubject.lean`: the compile of the SCC under a cache without `k`
leaves a cache that reads as the cache with the SCC, without `k`: `compileScc_leA` and the hit branch).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **`+compile-unary` with the compile on demand** (Hoon 3502): from the cache `c`, of the bell `func`, to the
straight by subject `s` and the cache `c'`. -/
inductive DemU (T : Drv.Tab) (S : Bell → List Bell × List Bell) :
    Drv.Cache → Bell → Straight TM → Drv.Cache → Prop
  | mk {c c1 cn : Drv.Cache} {func : Bell} (asks : List Bell) (fuel : Nat) (log : List Drv.Ev)
      (u : Straight TM × Drv.Cache × List Drv.Ev) :
      -- (U1) Hoon 3515: `(compile-scc-in +.args)`: the SCC of `func` by arguments, with its compiles on demand
      -- (the node of `Dem`: 3593, 3618 / 3638 / 3627, and `+callee-need` at 4091, 4402, 4540, 4634).  A hit when the
      -- cache has the SCC (3555..3558).
      Dem T S c (S func) c1 →
      -- (U2) Hoon 3526, the walk at mono `&`: the bells `asks`, each with no straight in the cache of its moment
      -- (4679), are compiled on demand one after the other (4681, 4683), in the order of the walk's first asks.
      -- `X := []`: no SCC is open while the walk runs, so no sure need is in flight (`SameBut []` is "the same
      -- cache"), and the last premise of `DemL.cons` is empty.
      DemL T S [] c1 asks cn →
      -- (U3) Hoon 4091 with 4090, 4665, 4666: a bell compiled on demand by the walk is the bell of a direct call
      -- (`%2`) of the code nomm of `func` (3526: `nomm:(~(got by code.long-ska) func)`, nothing inlined), no hot
      -- jet, no member of the SCC.  An inclusion: a call with a cell key (4090) is in `asksU` and does not ask.
      -- No `%mean` asks at mono `&` (4393 / 4401 with a constant, 4397 without).
      (∀ k ∈ asks, k ∈ asksU T S func) →
      -- (U4) ASKED, upward closed as in `Dem.miss`: the model's compile by subject returns under no cache that is
      -- above the cache with all the asks without the straight of `k` and has no straight of `k`.  Such a cache
      -- holds the SCC (`k` is no member), so the `Drv.compileScc` inside `Drv.compileUnary` is its hit branch
      -- (3555..3558) and the clause is about the walk alone: the node at 4091 returns nowhere without the need of `k`
      -- (4679 is its only source), and the walks in front of it return the same under every larger cache
      -- (at mono `&` the walk reads the needs only: `unaryDone_le`).
      (∀ k ∈ asks, ∀ (c2 : Drv.Cache) (log2 : List Drv.Ev), CacheLe [] (delKey cn k) c2 →
        Drv.get c2.nary k = Option.none →
        Drv.compileUnary T fuel (S func).1 (S func).2 func c2 log2 = Option.none) →
      -- (U5) the walk itself, Hoon 3526..3531, as the model's `Drv.compileUnary` on the cache with all the asks:
      -- that cache holds the SCC, so `Drv.compileScc` inside is the hit branch and hands the straights of the
      -- members (the `n-ary-map` of 3515 / 3516: the same map, the compiles on demand of (U2) keep the straights
      -- of the cache, `dem_keep`); `+kerf` and `+to-straight` (3529, 3531) are `unaryDone`.  The cache is the
      -- walk's (3530): `Drv.compileUnary` hands back the cache it was given when the SCC is a hit.
      Drv.compileUnary T fuel (S func).1 (S func).2 func cn log = some u →
      DemU T S c func u.1 u.2.1

end Formalization.SkaModel.Total
