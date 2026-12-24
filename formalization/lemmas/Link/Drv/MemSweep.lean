import lemmas.Link.Drv.MemShape
import lemmas.Link.Drv.ShapeGate
import lemmas.Link.Gen.Shp.L2
import lemmas.Link.Gen.Regs.L2

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `member` in a sweep, opened into the model's `memberSweep` (track DRV, run eight, 2026-12-24)

`memSweep_run` (`MemShape.lean`) takes the Nock of each callee of `member` outside `%done` as a hypothesis in plain
`nock`.  Here the callees whose arm has a closed row pay theirs at the pill's core `drvK`, as `MemRows.lean` does
for `%done`: `+laze-may` and `+laze-collapse` (table `Inter`), `+bake-need-ord` (`Fits`), `+sure-of` (`Inter`,
`sur_run`), `+meet-sure` (`Shp`), `+msg-need-ord-kept` (`Regs`).  For each: the arm is at its axis of `drvK`, it
builds a gate, its formula IS the formula of the table (kernel), and the context fits what the bell knows
(`den_fit`).

`memSweep_open` then reads ONE equation of the model,
`memberSweep senv b nm must keep was prev topB = some o` (`lemmas/Run/Model/Ska/MemberSweep.lean`), and the walk's
product `(l, st)`: the gate `member` on `[b mode keep map-local top cache]` returns
`[o.chg (put map-local b [o.need 0 ~]) cache(sureSet c2 b o.sur)]`.

Of the Nock there is left, as hypotheses in plain `nock`: `hi`, the product of `+inlined` (T1, paid by `t1_drv`),
and `hr`, the product of the gate of `+run-shape` at the door with `top` (the Nock side of `HRS`,
`ShapeGate.lean`; a theorem at the instance of the poke: `Shape.hrs_drv`, `lemmas/Link/Shape/RunShapeDrv.lean`, helper k30). -/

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

/-! ## The five arms on the core of `+compile-scc-in`'s gate -/

theorem drvK_lmay : slot? 195325 drvK = some armtab.«s6/laze-may».arm := by kernel_rfl
theorem drvK_lcol : slot? 179126 drvK = some armtab.«s6/laze-collapse».arm := by kernel_rfl
theorem drvK_bno : slot? 22396 drvK = some armtab.«s6/bake-need-ord».arm := by kernel_rfl
theorem drvK_msu : slot? 5596 drvK = some armtab.«s6/meet-sure».arm := by kernel_rfl
theorem drvK_mok : slot? 358254 drvK = some armtab.«s6/msg-need-ord-kept».arm := by kernel_rfl

theorem lmayArm_fast : FastArm armtab.«s6/laze-may».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem lcolArm_fast : FastArm armtab.«s6/laze-collapse».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem bnoArm_fast : FastArm armtab.«s6/bake-need-ord».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem msuArm_plain : PlainArm armtab.«s6/meet-sure».arm := by unfold PlainArm plainBunt plainBody; kernel_rfl
theorem mokArm_plain : PlainArm armtab.«s6/msg-need-ord-kept».arm := by
  unfold PlainArm plainBunt plainBody; kernel_rfl

noncomputable section SweepCalls

/-- The formula of the gate of `+laze-may`. -/
def lmayFol : Noun := fastBody armtab.«s6/laze-may».arm
/-- The formula of the gate of `+laze-collapse`. -/
def lcolFol : Noun := fastBody armtab.«s6/laze-collapse».arm
/-- The formula of the gate of `+bake-need-ord`. -/
def bnoFol : Noun := fastBody armtab.«s6/bake-need-ord».arm
/-- The formula of the gate of `+meet-sure`. -/
def msuFol : Noun := plainBody armtab.«s6/meet-sure».arm
/-- The formula of the gate of `+msg-need-ord-kept`. -/
def mokFol : Noun := plainBody armtab.«s6/msg-need-ord-kept».arm

end SweepCalls

theorem lmayFol_eq : lmayFol = Gen.Inter.fol37 := by unfold lmayFol fastBody; kernel_rfl
theorem lcolFol_eq : lcolFol = Gen.Inter.fol34 := by unfold lcolFol fastBody; kernel_rfl
theorem bnoFol_eq : bnoFol = Gen.Fits.fol2 := by unfold bnoFol fastBody; kernel_rfl
theorem msuFol_eq : msuFol = Gen.Shp.fol0 := by unfold msuFol plainBody; kernel_rfl
theorem mokFol_eq : mokFol = Gen.Regs.fol5 := by unfold mokFol plainBody; kernel_rfl

theorem lmay_den : den Gen.Inter.st Gen.Inter.laze_may_ctxK drvK := by unfold drvK; den_fit
theorem lcol_den : den Gen.Inter.st Gen.Inter.laze_collapse_ctxK drvK := by unfold drvK; den_fit
theorem bno_den : den Gen.Fits.st Gen.Fits.bake_need_ord_ctxK drvK := by unfold drvK; den_fit
theorem msu_den : den Gen.Shp.st Gen.Shp.meet_sure_ctxK drvK := by unfold drvK; den_fit
theorem mok_den : den Gen.Regs.st Gen.Regs.msg_need_ord_kept_ctxK drvK := by unfold drvK; den_fit

/-! ## The five callees in plain `nock` -/

/-- **`+laze-may` on the pill.** -/
theorem lmay_run (laz : Laze LS) (less : Cape) (r : NeedOrd) (h : lazeMay laz less = some r) :
    nock (C lmayFol (C (C (lazeNoun laz) less.toNoun) drvK)) lmayFol = some r.toNoun := by
  rw [lmayFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/laze-may».l2 rpLib lmay_den laz less drvK_l2 drvK_l1 r h (A 0) [])

/-- **`+laze-collapse` on the pill.** -/
theorem lcol_run (laz : Laze LS) (less : Cape) (r : NeedOrd) (h : lazeCollapseT laz less = some r) :
    nock (C lcolFol (C (C (lazeNoun laz) less.toNoun) drvK)) lcolFol = some r.toNoun := by
  rw [lcolFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/laze-collapse».l2 rpLib lcol_den laz less drvK_l2 drvK_l1 r h (A 0) [])

/-- **`+bake-need-ord` on the pill.** -/
theorem bno_run (ned : NeedOrd) (know : Sock) (r : NeedOrd) (h : bakeNeedOrd ned know = some r) :
    nock (C bnoFol (C (C ned.toNoun know.toNoun) drvK)) bnoFol = some r.toNoun := by
  rw [bnoFol_eq]
  exact nock_of_minkR (Gen.Fits.«s6/bake-need-ord».l2 rpLib bno_den ned know r h (A 0) [])

/-- **`+meet-sure` on the pill.** -/
theorem msu_run (a w : NeedOrd) :
    nock (C msuFol (C (C a.toNoun w.toNoun) drvK)) msuFol = some (meetSure a w).toNoun := by
  rw [msuFol_eq]
  exact nock_of_minkR (Gen.Shp.«s6/meet-sure».l2 rpLib msu_den a w (A 0) [])

/-- **`+msg-need-ord-kept` on the pill.** -/
theorem mok_run (new old : NeedOrd) (less : Cape) (r : NeedOrd) (h : msgOrdKept new old less = some r) :
    nock (C mokFol (C (C new.toNoun (C old.toNoun less.toNoun)) drvK)) mokFol = some r.toNoun := by
  rw [mokFol_eq]
  exact nock_of_minkR (Gen.Regs.«s6/msg-need-ord-kept».l2 rpLib mok_den new old less drvK_l1 r h (A 0) [])

/-! ## The gate `member` in a sweep, from the model's equation -/

/-- **`member` outside `%done` from the model's `memberSweep`.**  `mN` is `map-local`, `topF` is `top`, `c2` the
cache that `+run-shape` leaves, `was` its entry of `sure.cache` at `b`. -/
theorem memSweep_open (senv : ShapeEnv) (b : Bell) (nm : Nomm) (must keep : Bool) (was : Option NeedOrd)
    (o : SweepOut) (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd)
    (ho : memberSweep senv b nm must keep was ((Treap.get mN b).map (·.need))
      ((Treap.get topF b).getD NeedOrd.none) = some o)
    (cN : Noun) (c2 : CacheX) (hwas : Treap.get c2.rest.sure b = was)
    (dn kd F scN lsN jhN crest0 : Noun) {c1N : Noun} (l : Laze LS) (st : RSt LS)
    (hrunM : runShape (S := LS) senv Option.none nm GoalS.done rsSt0 = some (l, st))
    (hi : nock (C inlFol (C (C b.toNoun (C lsN (C jhN cN))) drvK)) inlFol = some (C (Nomm.toNoun nm) c1N))
    (hr : nock (C rsFol (C (C (Nomm.toNoun nm) (C (C (A 1701736292) (A 0)) (A 0)))
        (memDoorT (memGen0 c1N) scN lsN jhN (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun))) rsFol =
      some (C (lazeNoun l) (rsGenN st (Frame.cacheNoun c2)))) :
    nock (C csiMemBody (C (C b.toNoun (C (modeN must) (C (flag keep) (C (mapN mN)
        (C (FinMap.toNoun NeedOrd.toNoun topF) cN)))))
        (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) drvK))) csiMemBody =
      some (C (flag o.chg) (C (mapN (Treap.put mN b (holdS o.need))) (Frame.cacheNoun (sureSet c2 b o.sur)))) := by
  unfold memberSweep at ho
  cases hless : b.less with
  | void => rw [hless] at ho; cases ho
  | mk cape dat =>
    rw [hless] at ho
    simp only at ho
    obtain ⟨r, hres, hfin⟩ := Option.bind_eq_some_iff.mp ho
    unfold sweepRes at hres
    simp only [hrunM, Option.bind_some] at hres
    obtain ⟨col, hcol, hres⟩ := Option.bind_eq_some_iff.mp hres
    obtain ⟨shape, hbak, hres⟩ := Option.bind_eq_some_iff.mp hres
    obtain ⟨sur, hsur, rfl⟩ := Option.map_eq_some_iff.mp hres
    have hless' : b.less = Sock.mk cape dat := hless
    have hbN := bell_toNoun hless'
    rw [hbN] at hi hr
    have hcolN : nock (C (fastBody (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm))
        (C (C (lazeNoun l) cape.toNoun) drvK))
        (fastBody (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm)) = some col.toNoun := by
      cases must with
      | true => exact lcol_run l cape col hcol
      | false => exact lmay_run l cape col hcol
    have hcolA : slot? (colAx must) drvK =
        some (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm) := by
      cases must with
      | true => exact drvK_lcol
      | false => exact drvK_lmay
    have hcolF : FastArm (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm) := by
      cases must with
      | true => exact lcolArm_fast
      | false => exact lmayArm_fast
    have key := fun (np : NeedOrd)
        (hk3 : ∀ s, Treap.get mN b = some s →
          nock (C mokFol (C (C shape.toNoun (C s.need.toNoun cape.toNoun)) drvK)) mokFol = some np.toNoun)
        (hnp : Treap.get mN b = none → np = shape) =>
      memSweep_run drvK_l2 must b cape dat hless' keep mN topF cN c2 col shape sur np dn kd F scN lsN jhN crest0
        (pay := memPayT scN lsN jhN (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) (C (C cape.toNoun dat) b.fol))
        drvK_comp (plainArm_nock compArm_plain drvK) (compGate_run _ drvK)
        drvK_inl (fastArm_nock inlArm_fast drvK) hi
        door_rs_at (fun _ => fastArm_nock door_rs_fast _) hr
        hcolA (fastArm_nock hcolF drvK) hcolN
        drvK_bno (fastArm_nock bnoArm_fast drvK) (bno_run col (Sock.mk cape dat) shape hbak)
        drvK_sur (plainArm_nock surArm_plain drvK) (sur_run l.sure cape sur hsur)
        drvK_msu (plainArm_nock msuArm_plain drvK) (fun w => msu_run sur w)
        drvK_mok (plainArm_nock mokArm_plain drvK) hk3 hnp
    rw [hwas] at key
    cases hp : Treap.get mN b with
    | none =>
      rw [hp] at hfin
      simp only [Option.map_none, Option.some.injEq] at hfin
      subst hfin
      have k := key shape (fun s hs => by rw [hp] at hs; cases hs) (fun _ => rfl)
      rw [hp] at k
      exact k
    | some s =>
      rw [hp] at hfin
      simp only [Option.map_some] at hfin
      obtain ⟨np, hnpE, rfl⟩ := Option.map_eq_some_iff.mp hfin
      have k := key np (fun s' hs => by
        rw [hp] at hs
        cases hs
        exact mok_run shape s.need cape np hnpE) (fun h => by rw [hp] at h; cases h)
      rw [hp] at k
      exact k

end Formalization.Link

#print axioms Formalization.Link.lmay_run
#print axioms Formalization.Link.lcol_run
#print axioms Formalization.Link.bno_run
#print axioms Formalization.Link.msu_run
#print axioms Formalization.Link.mok_run
#print axioms Formalization.Link.memSweep_open
