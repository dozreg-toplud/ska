import proofs.Link.Compile.MemRun
import proofs.Link.Molds.Lazy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The text of the gate of `+run-shape` at the door of `member`

`member` of `+compile-scc-in` outside `%done` (the `%may` roll and the sweeps, Hoon 4192 to 4202) walks the nomm with
`+run-shape:comp` (Hoon 5203), not with `+run`.  No link of that gate exists.  This file holds its TEXT, the
counterpart of `RunGateText` (`MemRun.lean`, the gate of `+run`): **`HRS`**, in the growing form, on the model `runShape`
under the driver's environment `Drv.senvOf`.  It is a DEFINITION, not a theorem: its owner proves it; the member steps
of a class with several members take it as a hypothesis.

What differs from `RunGateText`:

* the door has `top` (`memDoorT`; `memDoorK` is the door at `top` `~`): the `%may` roll hands `~`, a sweep hands the
  needs of the `%may` roll (Hoon 4381, 4413), and `+callee-need` reads it at a member with no shape yet (5399);
* the state: `+run-shape` reads and writes `id-gen` and `sofs` of `gen` and, through `+callee-need`, `cache.gen`;
  the rest of `gen` stays the bunt.  `rsGenN st cN` is the noun of `gen` at the model's state `st` and the cache
  noun `cN`; at the start (`rsSt0`) it is `memGen0 cN` (`rsGenN_start`);
* the sample is `[nomm [%done ~]]` (Hoon 4193) and the product `[laze gen]`;
* the tie of `sure` has the hypothesis that the callee is no jet, as `ShapeLaws.sure` has (Hoon 5269 to 5272: a
  hot jet reads `[%none ~]`, not `sure.cache`).

As in `RunGateText`, the nomm is the inlined body of a member whose bell is the door's (`T.inl b = some nm`,
`b ∈ (S x).1`, `bN = b.toNoun`).  The same narrowing is in `RunGateText`, where the text for every nomm is false (a `%mean`
whose bell has no code).

`rsFol` is the formula of the gate on the pill: the arm at axis 765690 of the door (Hoon 4193 on the pill's
formula of `member`: `9 765690`), a `~%` arm.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The door with `top` -/

/-- The payload of the door of `comp` in `member`, with `top`. -/
def memPayT (scN lsN jhN mlN topN bN : Noun) : Noun :=
  C compGate (C (C scN (C lsN (C jhN (C mlN (C topN bN))))) compileSccContext)

/-- The door of `comp` in `member`, with `top`. -/
def memDoorT (g scN lsN jhN mlN topN bN : Noun) : Noun := C memBat (C g (memPayT scN lsN jhN mlN topN bN))

/-! ## The arm of `+run-shape` -/

theorem door_rs_at (x : Noun) : slot? 765690 (C memBat x) = some (doorArm 503546) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans
    (doorArm_get 503546 (by unfold memBat; kernel_rfl))

theorem door_rs_fast : FastArm (doorArm 503546) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl

/-- The formula of the gate of `+run-shape:comp` on the pill. -/
def rsFol : Noun := fastBody (doorArm 503546)

/-! ## `gen` in the shape walk -/

/-- **`gen` at a state of `+run-shape`**: the bunt of `line-short` with `id-gen`, `sofs` of the model's state,
the shape `mi` of the member (`mine.gen`) and the cache noun `cN`. -/
def rsGenN (st : RSt LS) (cN : Noun) (mi : Rets) : Noun :=
  genSfNoun (GenSf.ofGen { (gen0 : Gen TM) with id := st.idg }) cN (C (HoonSet.toNoun st.sofs) mi.toNoun)

/-- At the start of the walk `gen` is the bunt with `cache.gen` set (Hoon 4163, 4164). -/
theorem rsGenN_start (cN : Noun) (mi : Rets) : rsGenN rsSt0 cN mi = memGen0 cN mi.toNoun := by
  rw [memGen0_eq]
  show genSfNoun _ cN (C (HoonSet.toNoun (HoonSet.empty : LS)) mi.toNoun) = _
  rw [HoonSet.toNoun_empty]
  rfl

/-! ## The text -/

/-- **The gate of `+run-shape` at the door of `member`** (proved at the instance of the poke by `Shape.hrs_drv` of
`proofs/Link/RunShape/RunShapeDrv.lean`, which imports this file): the counterpart of `RunGateText` on the model `runShape`,
on the walk of a member step of the class of `x` under the tables `ml` (`map-local`), `top`, `run` (the running sure
needs), driven by the cache `V`.  The door is `memDoorT GEN scN lsN jhN mlN topN bN = [memBat GEN compGate [scN lsN
jhN mlN topN bN] compileSccContext]`, `GEN = rsGenN st (cacheNoun c)`; `Gen.CalleeNeed.formula1` is the formula of the gate of `+callee-need`. -/
def HRS (T : Drv.Tab) (S : Bell → List Bell × List Bell) (R : RTbl) (x : Bell) (scN lsN jhN mlN topN bN : Noun)
    (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache) : Prop :=
  ∀ (P : CacheX → Prop) (mi : Rets),
    ShapeLaws (CacheLe (S x).1) P (viewX (coR R) S x) (fun C => (Drv.senvOf T (S x).1 ml top (over run C)).withMine mi) V →
    -- the leaf: the Nock of `+callee-need` at the door, where the model reads the need
    (∀ (b : Bell) (st1 : RSt LS) (c1 : CacheX) (nd : NeedOrd), P c1 →
      (Drv.senvOf T (S x).1 ml top (over run V)).need b = some nd →
      ArmGrow (RX (coR R) T S x) P (viewX (coR R) S x) (BX (coR R) S x)
        (readM fun e => (Drv.senvOf T (S x).1 ml top (over run e)).need b) st1 c1 (nd, st1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C b.toNoun
            (memDoorT (rsGenN st1 (Frame.cacheNoun c1) mi) scN lsN jhN mlN topN bN))) Gen.CalleeNeed.formula1 =
            some (Tone.zero (C nd.toNoun (rsGenN st1 (Frame.cacheNoun c') mi))))) →
    -- the tie of `sure`: behind the read of the need of a callee that is no jet
    (∀ (c1 : CacheX) (b : Bell) (nd : NeedOrd), P c1 →
      (Drv.senvOf T (S x).1 ml top (over run (viewX (coR R) S x c1))).need b = some nd →
      (Drv.senvOf T (S x).1 ml top (over run V)).need b = some nd →
      (Drv.senvOf T (S x).1 ml top (over run V)).jet b = false →
      calleeSureX c1 b = (Drv.senvOf T (S x).1 ml top (over run V)).sure b) →
    ∀ (nm : Nomm) (b : Bell), b ∈ (S x).1 → bN = b.toNoun → T.inl b = some nm → SndD T.code 3 nm →
      -- the tie of `rets` (`+callee-rets`), as in `RunGateText`
      (∀ k ∈ nommCallees nm, ∀ c1 : CacheX, P c1 → ∀ rt, Drv.get V.rets k = some rt →
        Treap.get c1.rest.rets k = some rt) →
      ∀ (c : CacheX), P c → ∀ rs,
      runShape (S := LS) ((Drv.senvOf T (S x).1 ml top (over run V)).withMine mi) nm GoalS.done rsSt0 = some rs →
      ArmGrow (RX (coR R) T S x) P (viewX (coR R) S x) (BX (coR R) S x)
        (fun C => runShape (S := LS) ((Drv.senvOf T (S x).1 ml top (over run C)).withMine mi) nm GoalS.done)
        rsSt0 c rs
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C rsFol (C (C (Nomm.toNoun nm) (C (A 1701736292) (A 0)))
            (memDoorT (rsGenN rsSt0 (Frame.cacheNoun c) mi) scN lsN jhN mlN topN bN))) rsFol =
            some (Tone.zero (C (lazeNoun rs.1) (rsGenN rs.2 (Frame.cacheNoun c') mi))))

end Formalization.Link
