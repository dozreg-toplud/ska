import proofs.Link.Compile.MemShape
import proofs.Link.Compile.ShapeGate
import proofs.generated.Link.MeetSure.SecondFact
import proofs.generated.Link.NeedOrdRegs.SecondFact

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `member` in a sweep, opened into the model's `memberSweep`

`memSweep_run` (`MemShape.lean`) takes the Nock of each callee of `member` outside `%done` as a hypothesis in plain
`nock`.  Here the callees whose arm has a closed row pay theirs at the pill's core `compileSccContext`, as `MemRows.lean` does
for `%done`: `+laze-may` and `+laze-collapse` (table `Inter`), `+bake-need-ord` (`NeedFits`), `+sure-of` (`Inter`,
`sur_run`), `+meet-sure` (`MeetSure`), `+msg-need-ord-kept` (`NeedOrdRegs`).  For each: the arm is at its axis of `compileSccContext`, it
builds a gate, its formula IS the formula of the table (kernel), and the context fits what the bell knows
(`prove_fits`).

`memSweep_open` then reads ONE equation of the model,
`memberSweep senv b nm hel fre must keep was prev topB = some o` (`proofs/Model/Ska/MemberSweep.lean`), and the walk's
product `(l, st)`: the gate `member` on `[b mode keep map-local top cache]` returns
`[o.chg (put map-local b [o.need 0 ~]) cache(sureSet c2 b o.sur)]`.

Of the Nock there is left, as hypotheses in plain `nock`: `hi`, the product of `+inlined` (T1, proved by `inlinedText_drv`),
and `hr`, the product of the gate of `+run-shape` at the door with `top` (the Nock side of `HRS`, `ShapeGate.lean`; a
theorem at the instance of the poke: `Shape.hrs_drv`, `proofs/Link/RunShape/RunShapeDrv.lean`). -/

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

/-! ## The six arms on the core of `+compile-scc-in`'s gate -/

theorem compileSccContext_lmay : slot? 781309 compileSccContext = some armtab.«s6/laze-may».arm := by kernel_rfl
theorem compileSccContext_lcol : slot? 22492 compileSccContext = some armtab.«s6/laze-collapse».arm := by kernel_rfl
theorem compileSccContext_bno : slot? 89982 compileSccContext = some armtab.«s6/bake-need-ord».arm := by kernel_rfl
theorem compileSccContext_msu : slot? 89980 compileSccContext = some armtab.«s6/meet-sure».arm := by kernel_rfl
theorem compileSccContext_mok : slot? 22486 compileSccContext = some armtab.«s6/msg-need-ord-kept».arm := by kernel_rfl
/-- The arm `+held-out`, at its axis in the core. -/
def hoArm : Noun := (slot? 6102 compileSccContext).getD (A 0)
theorem compileSccContext_ho : slot? 6102 compileSccContext = some hoArm := by kernel_rfl

theorem lmayArm_fast : FastArm armtab.«s6/laze-may».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem lcolArm_fast : FastArm armtab.«s6/laze-collapse».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem bnoArm_fast : FastArm armtab.«s6/bake-need-ord».arm := by unfold FastArm fastBunt fastBody; kernel_rfl
theorem msuArm_plain : PlainArm armtab.«s6/meet-sure».arm := by unfold PlainArm plainBunt plainBody; kernel_rfl
theorem mokArm_plain : PlainArm armtab.«s6/msg-need-ord-kept».arm := by
  unfold PlainArm plainBunt plainBody; kernel_rfl
theorem hoArm_plain : PlainArm hoArm := by unfold PlainArm plainBunt plainBody; kernel_rfl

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
/-- The formula of the gate of `+held-out`. -/
def hoFol : Noun := plainBody hoArm

end SweepCalls

theorem lmayFol_eq : lmayFol = Gen.Inter.formula39 := by unfold lmayFol fastBody; kernel_rfl
theorem lcolFol_eq : lcolFol = Gen.Inter.formula36 := by unfold lcolFol fastBody; kernel_rfl
theorem bnoFol_eq : bnoFol = Gen.NeedFits.formula2 := by unfold bnoFol fastBody; kernel_rfl
theorem msuFol_eq : msuFol = Gen.MeetSure.formula0 := by unfold msuFol plainBody; kernel_rfl
theorem mokFol_eq : mokFol = Gen.NeedOrdRegs.formula5 := by unfold mokFol plainBody; kernel_rfl
theorem hoFol_eq : hoFol = Gen.Inter.formula30 := by unfold hoFol plainBody; kernel_rfl

theorem lmay_fits : fits Gen.Inter.store Gen.Inter.laze_may_context compileSccContext := by unfold compileSccContext; prove_fits
theorem lcol_fits : fits Gen.Inter.store Gen.Inter.laze_collapse_context compileSccContext := by unfold compileSccContext; prove_fits
theorem bno_fits : fits Gen.NeedFits.store Gen.NeedFits.bake_need_ord_context compileSccContext := by unfold compileSccContext; prove_fits
theorem msu_fits : fits Gen.MeetSure.store Gen.MeetSure.meet_sure_context compileSccContext := by unfold compileSccContext; prove_fits
theorem mok_fits : fits Gen.NeedOrdRegs.store Gen.NeedOrdRegs.msg_need_ord_kept_context compileSccContext := by unfold compileSccContext; prove_fits
theorem ho_fits : fits Gen.Inter.store Gen.Inter.held_out_context compileSccContext := by unfold compileSccContext; prove_fits

/-! ## The six callees in plain `nock` -/

/-- **`+laze-may` on the pill.** -/
theorem lmay_run (laz : Laze LS) (less fre : Cape) (r : NeedOrd) (h : lazeMayH laz less fre = some r) :
    nock (C lmayFol (C (C (lazeNoun laz) (C less.toNoun fre.toNoun)) compileSccContext)) lmayFol = some r.toNoun := by
  rw [lmayFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/laze-may».link rpLib lmay_fits laz less fre compileSccContext_layer2 compileSccContext_layer1 r h (A 0) [])

/-- **`+laze-collapse` on the pill.** -/
theorem lcol_run (laz : Laze LS) (less : Lore) (fre : Cape) (r : NeedOrd) (h : lazeCollapseH laz less fre = some r) :
    nock (C lcolFol (C (C (lazeNoun laz) (C less.toNoun fre.toNoun)) compileSccContext)) lcolFol = some r.toNoun := by
  rw [lcolFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/laze-collapse».link rpLib lcol_fits laz less fre compileSccContext_layer2 compileSccContext_layer1 r h (A 0) [])

/-- **`+bake-need-ord` on the pill.** -/
theorem bno_run (ned : NeedOrd) (know : Sock) (r : NeedOrd) (h : bakeNeedOrd ned know = some r) :
    nock (C bnoFol (C (C ned.toNoun know.toNoun) compileSccContext)) bnoFol = some r.toNoun := by
  rw [bnoFol_eq]
  exact nock_of_minkR (Gen.NeedFits.«s6/bake-need-ord».link rpLib bno_fits ned know r h (A 0) [])

/-- **`+meet-sure` on the pill.** -/
theorem msu_run (a w : NeedOrd) :
    nock (C msuFol (C (C a.toNoun w.toNoun) compileSccContext)) msuFol = some (meetSure a w).toNoun := by
  rw [msuFol_eq]
  exact nock_of_minkR (Gen.MeetSure.«s6/meet-sure».link rpLib msu_fits a w (A 0) [])

/-- **`+msg-need-ord-kept` on the pill.** -/
theorem mok_run (new old : NeedOrd) (less : Lore) (r : NeedOrd) (h : msgOrdKept new old less = some r) :
    nock (C mokFol (C (C new.toNoun (C old.toNoun less.toNoun)) compileSccContext)) mokFol = some r.toNoun := by
  rw [mokFol_eq]
  exact nock_of_minkR (Gen.NeedOrdRegs.«s6/msg-need-ord-kept».link rpLib mok_fits new old less compileSccContext_layer1 r h (A 0) [])

/-- **`+held-out` on the pill.** -/
theorem ho_run (ned : NeedOrd) (fre : Cape) (r : NeedOrd) (h : heldOut ned fre = some r) :
    nock (C hoFol (C (C ned.toNoun fre.toNoun) compileSccContext)) hoFol = some r.toNoun := by
  rw [hoFol_eq]
  exact nock_of_minkR (Gen.Inter.«s6/held-out».link rpLib ho_fits ned fre r h (A 0) [])

/-! ## The gate `member` in a sweep, from the model's equation -/

/-- **`member` outside `%done` from the model's `memberSweep`.**  `mN` is `map-local`, `topF` is `top`, `c2` the
cache that `+run-shape` leaves, `was` its entry of `sure.cache` at `b`. -/
theorem memSweep_open (senv : ShapeEnv) (b : Bell) (nm : Nomm) (hel fre : Cape) (must keep : Bool) (was : Option NeedOrd)
    (o : SweepOut) (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd)
    (ho : memberSweep senv b nm hel fre must keep was ((Treap.get mN b).map (·.need))
      ((Treap.get topF b).getD NeedOrd.none) = some o)
    (cN : Noun) (c2 : CacheX) (hwas : Treap.get c2.rest.sure b = was)
    (dn kd F scN lsN jhN crest0 : Noun) {c1N : Noun}
    (hheld : HeldRead lsN b.toNoun (hel, fre)) (hrets : RetsRead c1N b.toNoun senv.mine) (l : Laze LS) (st : RSt LS)
    (hrunM : runShape (S := LS) senv nm GoalS.done rsSt0 = some (l, st))
    (hi : nock (C inlFol (C (C b.toNoun (C lsN (C jhN cN))) compileSccContext)) inlFol = some (C (Nomm.toNoun nm) c1N))
    (hr : nock (C rsFol (C (C (Nomm.toNoun nm) (C (A 1701736292) (A 0)))
        (memDoorT (memGen0 c1N senv.mine.toNoun) scN lsN jhN (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun))) rsFol =
      some (C (lazeNoun l) (rsGenN st (Frame.cacheNoun c2) senv.mine))) :
    nock (C csiMemBody (C (C b.toNoun (C (modeN must) (C (flag keep) (C (mapN mN)
        (C (FinMap.toNoun NeedOrd.toNoun topF) cN)))))
        (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) compileSccContext))) csiMemBody =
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
    rw [hbN] at hi hr hheld hrets
    obtain ⟨heldN, hls, hhg⟩ := hheld
    obtain ⟨retsN, hrs, hmn⟩ := hrets
    have hcolN : nock (C (fastBody (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm))
        (C (C (lazeNoun l) (C (colLe must cape.toNoun hel.toNoun) fre.toNoun)) compileSccContext))
        (fastBody (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm)) = some col.toNoun := by
      cases must with
      | true => exact lcol_run l ⟨cape, hel⟩ fre col hcol
      | false => exact lmay_run l cape fre col hcol
    have hcolA : slot? (colAx must) compileSccContext =
        some (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm) := by
      cases must with
      | true => exact compileSccContext_lcol
      | false => exact compileSccContext_lmay
    have hcolF : FastArm (if must then armtab.«s6/laze-collapse».arm else armtab.«s6/laze-may».arm) := by
      cases must with
      | true => exact lcolArm_fast
      | false => exact lmayArm_fast
    have key := fun (np : NeedOrd)
        (hk3 : ∀ s, Treap.get mN b = some s → ∃ kpN,
          nock (C mokFol (C (C shape.toNoun (C s.need.toNoun (C cape.toNoun hel.toNoun))) compileSccContext)) mokFol =
            some kpN ∧
          nock (C hoFol (C (C kpN fre.toNoun) compileSccContext)) hoFol = some np.toNoun)
        (hnp : Treap.get mN b = none → np = shape) =>
      memSweep_run compileSccContext_layer2 must b cape dat hless' keep mN topF cN c2 col shape sur np dn kd F scN lsN jhN crest0
        (pay := memPayT scN lsN jhN (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) (C (C cape.toNoun dat) b.fol))
        hls hhg hrs hmn compileSccContext_comp (plainArm_nock compArm_plain compileSccContext) (compGate_run _ compileSccContext)
        compileSccContext_inl (fastArm_nock inlArm_fast compileSccContext) hi
        door_rs_at (fun _ => fastArm_nock door_rs_fast _) hr
        hcolA (fastArm_nock hcolF compileSccContext) hcolN
        compileSccContext_bno (fastArm_nock bnoArm_fast compileSccContext) (bno_run col (Sock.mk cape dat) shape hbak)
        compileSccContext_sur (plainArm_nock surArm_plain compileSccContext) (sur_run l.sure cape sur hsur)
        compileSccContext_msu (plainArm_nock msuArm_plain compileSccContext) (fun w => msu_run sur w)
        compileSccContext_mok (plainArm_nock mokArm_plain compileSccContext)
        compileSccContext_ho (plainArm_nock hoArm_plain compileSccContext) hk3 hnp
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
      obtain ⟨kp, hkp, hheO⟩ := Option.bind_eq_some_iff.mp hnpE
      have k := key np (fun s' hs => by
        rw [hp] at hs
        cases hs
        exact ⟨kp.toNoun, mok_run shape s.need ⟨cape, hel⟩ kp hkp, ho_run kp fre np hheO⟩) (fun h => by rw [hp] at h; cases h)
      rw [hp] at k
      exact k

end Formalization.Link
