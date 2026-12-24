import lemmas.Link.Drv.MemRun
import lemmas.Link.Mold.Lazy

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The text of the gate of `+run-shape` at the door of `member` (track DRV, run eight)

`member` of `+compile-scc-in` outside `%done` (the `%may` roll and the sweeps, Hoon 3539 to 3549) walks the nomm
with `+run-shape:comp` (Hoon 4397), not with `+run`.  No link of that gate exists.  This file holds its TEXT, the
twin of `HT2` (`MemRun.lean`, the gate of `+run`): **`HRS`**, in the growing form, on the model `runShape` under the
driver's environment `Drv.senvOf`.  It is a DEFINITION, not a theorem: its owner proves it; the member steps of a
class with several members take it as a hypothesis.

What differs from `HT2`:

* the door has `top` (`memDoorT`; `memDoorK` is the door at `top` `~`): the `%may` roll hands `~`, a sweep hands the
  needs of the `%may` roll (Hoon 3719, 3744), and `+callee-need` reads it at a member with no shape yet (4585);
* the state: `+run-shape` reads and writes `id-gen` and `sofs` of `gen` and, through `+callee-need`, `cache.gen`;
  the rest of `gen` stays the bunt.  `rsGenN st cN` is the noun of `gen` at the model's state `st` and the cache
  noun `cN`; at the start (`rsSt0`) it is `memGen0 cN` (`rsGenN_start`);
* the sample is `[nomm [%done ~] ~]` (Hoon 3540) and the product `[laze gen]`;
* the tie of `sure` has the hypothesis that the callee is no jet, as `ShapeLaws.sure` has (Hoon 4455 to 4458: a
  hot jet reads `[%none ~]`, not `sure.cache`).

As in `HT2`, the nomm is the inlined body of a member whose bell is the door's (`T.inl b = some nm`,
`b ∈ (S x).1`, `bN = b.toNoun`; NARROWED in run eight, 2026-12-24, with `HT2`).  The value that refutes the old
`HT2` (a `%mean` whose bell has no code) does not refute the old `HRS`: the model `runShape` fails there as the
Hoon does (`konS`; executed, `S/drv/r8/EvalRS.lean`).  The narrowing is kept on both texts so that no text asks
its owner for a walk over a nomm that is no member's body.

`rsFol` is the formula of the gate on the pill: the arm at axis 1531386 of the door (Hoon 3540 on the pill's
formula of `member`: `9 1531386`), a `~%` arm.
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
  C compGate (C (C scN (C lsN (C jhN (C mlN (C topN bN))))) drvK)

/-- The door of `comp` in `member`, with `top`. -/
def memDoorT (g scN lsN jhN mlN topN bN : Noun) : Noun := C memBat (C g (memPayT scN lsN jhN mlN topN bN))

/-- The door of the final pass is the door at `top` `~`. -/
theorem memDoorT_nil (g scN lsN jhN mlN bN : Noun) :
    memDoorT g scN lsN jhN mlN (A 0) bN = memDoorK g scN lsN jhN mlN bN := rfl

/-! ## The arm of `+run-shape` -/

theorem door_rs_at (x : Noun) : slot? 1531386 (C memBat x) = some (doorArm 1007098) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans
    (doorArm_get 1007098 (by unfold memBat; kernel_rfl))

theorem door_rs_fast : FastArm (doorArm 1007098) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl

/-- The formula of the gate of `+run-shape:comp` on the pill. -/
def rsFol : Noun := fastBody (doorArm 1007098)

/-! ## `gen` in the shape walk -/

/-- **`gen` at a state of `+run-shape`**: the bunt of `line-short` with `id-gen`, `sofs` of the model's state and
the cache noun `cN`. -/
def rsGenN (st : RSt LS) (cN : Noun) : Noun :=
  genSfNoun (GenSf.ofGen { (gen0 : Gen TM) with id := st.idg }) cN (HoonSet.toNoun st.sofs)

/-- At the start of the walk `gen` is the bunt with `cache.gen` set (Hoon 3511, 3512). -/
theorem rsGenN_start (cN : Noun) : rsGenN rsSt0 cN = memGen0 cN := by
  rw [memGen0_eq]
  show genSfNoun _ cN (HoonSet.toNoun (HoonSet.empty : LS)) = _
  rw [HoonSet.toNoun_empty]
  rfl

/-! ## The text -/

/-- **(TEXT; proved at the instance of the poke by helper k30, `Shape.hrs_drv` of
`lemmas/Link/Shape/RunShapeDrv.lean`, which imports this file) The gate of `+run-shape` at the door of `member`**:
the twin of `HT2` on the model `runShape`, on the walk of a member step of the class of `x` under the tables `ml`
(`map-local`), `top`, `run` (the running sure needs), driven by the cache `V`.  The door is `memDoorT GEN scN lsN
jhN mlN topN bN = [memBat GEN compGate [scN lsN jhN mlN topN bN] drvK]`, `GEN = rsGenN st (cacheNoun c)`;
`Gen.Cnd.fol1` is the formula of the gate of `+callee-need`. -/
def HRS (T : Drv.Tab) (S : Bell → List Bell × List Bell) (x : Bell) (scN lsN jhN mlN topN bN : Noun)
    (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache) : Prop :=
  ∀ (P : CacheX → Prop),
    ShapeLaws (CacheLe (S x).1) P (viewX cacheOf S x) (fun C => Drv.senvOf T (S x).1 ml top (over run C)) V →
    -- the leaf: the Nock of `+callee-need` at the door, where the model reads the need
    (∀ (b : Bell) (st1 : RSt LS) (c1 : CacheX) (nd : NeedOrd), P c1 →
      (Drv.senvOf T (S x).1 ml top (over run V)).need b = some nd →
      ArmGrow (RX cacheOf T S x) P (viewX cacheOf S x) (BX cacheOf S x)
        (readM fun e => (Drv.senvOf T (S x).1 ml top (over run e)).need b) st1 c1 (nd, st1)
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.Cnd.fol1 (C b.toNoun
            (memDoorT (rsGenN st1 (Frame.cacheNoun c1)) scN lsN jhN mlN topN bN))) Gen.Cnd.fol1 =
            some (Tone.zero (C nd.toNoun (rsGenN st1 (Frame.cacheNoun c')))))) →
    -- the tie of `sure`: behind the read of the need of a callee that is no jet
    (∀ (c1 : CacheX) (b : Bell) (nd : NeedOrd), P c1 →
      (Drv.senvOf T (S x).1 ml top (over run (viewX cacheOf S x c1))).need b = some nd →
      (Drv.senvOf T (S x).1 ml top (over run V)).need b = some nd →
      (Drv.senvOf T (S x).1 ml top (over run V)).jet b = false →
      calleeSureX c1 b = (Drv.senvOf T (S x).1 ml top (over run V)).sure b) →
    ∀ (nm : Nomm) (b : Bell), b ∈ (S x).1 → bN = b.toNoun → T.inl b = some nm → SndD T.code 3 nm →
      ∀ (c : CacheX), P c → ∀ rs,
      runShape (S := LS) (Drv.senvOf T (S x).1 ml top (over run V)) Option.none nm GoalS.done rsSt0 = some rs →
      ArmGrow (RX cacheOf T S x) P (viewX cacheOf S x) (BX cacheOf S x)
        (fun C => runShape (S := LS) (Drv.senvOf T (S x).1 ml top (over run C)) Option.none nm GoalS.done)
        rsSt0 c rs
        (fun c' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C rsFol (C (C (Nomm.toNoun nm) (C (C (A 1701736292) (A 0)) (A 0)))
            (memDoorT (rsGenN rsSt0 (Frame.cacheNoun c)) scN lsN jhN mlN topN bN))) rsFol =
            some (Tone.zero (C (lazeNoun rs.1) (rsGenN rs.2 (Frame.cacheNoun c')))))

end Formalization.Link

#print axioms Formalization.Link.memDoorT_nil
#print axioms Formalization.Link.door_rs_at
#print axioms Formalization.Link.door_rs_fast
#print axioms Formalization.Link.rsGenN_start
