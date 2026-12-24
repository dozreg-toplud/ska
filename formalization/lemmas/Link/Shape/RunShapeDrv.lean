import lemmas.Link.Shape.Door
import lemmas.Link.Shape.PureCongr
import lemmas.Link.Drv.ShapeGate
import lemmas.Link.Drv.BodyPill
import lemmas.Total.KonstRet
import lemmas.Total.DrvStatic
import lemmas.Total.TabStable

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `HRS` paid: the gate of `+run-shape` at the door of `member` (helper k30, 2026-12-24)

`hrs_drv` is track DRV's text `HRS` (`lemmas/Link/Drv/ShapeGate.lean`) at the instance of the poke, from the
hypotheses of `bodyLink_drv` alone (`InvB`, `FlagsOK`): the walk `walk_all` (`RunShape.lean`) at the pill's core (`Door.lean`).

* `door_ok`: what the bells of the arm and of its callees know of the door holds at the pill's core (`den_fit`), and
  the parts of the payload stand at their axes.
* `codeTab_nomm`, `codeTab_pure`: the code table of the pill against the driver's table.  The flags agree where a bell
  has code; the direct callees of the nomm have code (`SndD`), so `runShape_pure` moves the run over.
* `konst_ret`: where the driver's `+mean-konst` returns, the pill's does (`efGo_retI`): the `total` flags, which the
  model drops, are read only at callees that have flags.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 100000

namespace Formalization.Link.Shape

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

/-! ## The code table -/

theorem codeTab_nomm (fl : FinMap Bell (Bool × Bool)) (code : FinMap Bell (VarEntry FinMap)) :
    (codeTabOf fl code).nomm = realOf code := by
  funext b
  show ((code.1 b).map fun e => (e.nomm, (fl.1 b).getD (false, false))).map Prod.fst = (code.1 b).map (·.nomm)
  rw [Option.map_map]; rfl

theorem codeTab_flags {fl : FinMap Bell (Bool × Bool)} {code : FinMap Bell (VarEntry FinMap)} (hf : FlagsOK code fl)
    {b : Bell} {m : Nomm} (hm : realOf code b = some m) : ∃ p, (codeTabOf fl code).flags b = some p ∧
      Treap.get fl b = some p := by
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm
  obtain ⟨p, hp⟩ := hf b e he
  refine ⟨p, ?_, hp⟩
  have he' : code.1 b = some e := he
  have hp' : fl.1 b = some p := hp
  show ((code.1 b).map fun e => (e.nomm, (fl.1 b).getD (false, false))).map (·.2) = some p
  rw [he', hp']; rfl

/-- **Where the driver's `+mean-konst` returns, the pill's does**, with the same product. -/
theorem konst_ret {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} (hB : InvB lib L)
    (hfl : FlagsOK L.code j.flags) {T : Drv.Tab} (hc : T.code = realOf L.code) (hg : T.flag = flagX j)
    (b : Bell) (k : Bool) (h : Drv.konS T b = some k) :
    ∃ v, meanKonstC (codeTabOf j.flags L.code) b = some v ∧ v.isSome = k := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hv' : PokeF.meanKonstF (realOf L.code) (flagX j) b = some v := by rw [← hc, ← hg]; exact hv
  obtain ⟨m, hm, hm2⟩ := Option.bind_eq_some_iff.mp hv'
  have hcl : ∀ c ∈ callB m, ∃ m', realOf L.code c = some m' := fun c hi =>
    scan_closed hB b m hm c hi
  obtain ⟨r, hr⟩ := efGo_retI (codeTabOf j.flags L.code).flags m b.less (scan_a10 hB b m hm) fun c hi => by
    obtain ⟨m', hm'⟩ := hcl c (infoB_sub_callB m c hi)
    obtain ⟨p, hp, -⟩ := codeTab_flags hfl hm'
    exact ⟨p, hp⟩
  have hC : meanKonstC (codeTabOf j.flags L.code) b = some (if r.2.1 then known r.1 else Option.none) := by
    unfold meanKonstC efFin
    rw [codeTab_nomm, hm]
    simp only [Option.bind_some, hr, Option.map_some]
  refine ⟨_, hC, ?_⟩
  have h2 := meanKonstC_meanKonstF _ _ _ hC
  have h3 : PokeF.meanKonstF (codeTabOf j.flags L.code).nomm (codeTabOf j.flags L.code).pure b =
      PokeF.meanKonstF (realOf L.code) (flagX j) b := by
    unfold PokeF.meanKonstF
    rw [codeTab_nomm, hm]
    simp only [Option.bind_some]
    congr 1
    refine efGo_congrB _ _ m b.less fun c hi => ?_
    obtain ⟨m', hm'⟩ := hcl c hi
    obtain ⟨p, hp, hp2⟩ := codeTab_flags hfl hm'
    show ((codeTabOf j.flags L.code).pure c).map _ = (flagX j c).map _
    have e1 : (codeTabOf j.flags L.code).pure c = some p.1 := by
      have : (codeTabOf j.flags L.code).pure c = ((codeTabOf j.flags L.code).flags c).map (·.1) := by
        simp only [CodeTab.pure, CodeTab.flags, Option.map_map]; rfl
      rw [this, hp]; rfl
    have e2 : flagX j c = some p.1 := by unfold flagX; rw [hp2]; rfl
    rw [e1, e2]
  rw [h3, hv'] at h2
  exact congrArg Option.isSome (Option.some.inj h2).symm

/-! ## `HRS` -/

theorem rsGenN_sh (s : RSt LS) (cN : Noun) :
    rsGenN s cN = genShNoun (gen0 : Gen TM) (HoonMap.empty : TMk SoftCall) (HoonMap.empty : TMk SoftPart) cN s := rfl

theorem door_sh (s : RSt LS) (c : CacheX) (scN lsN jhN mlN topN bN : Noun) :
    memDoorT (rsGenN s (Frame.cacheNoun c)) scN lsN jhN mlN topN bN =
      doorS memBat (memPayT scN lsN jhN mlN topN bN) (gen0 : Gen TM) (HoonMap.empty : TMk SoftCall)
        (HoonMap.empty : TMk SoftPart) s c := by
  unfold doorS memDoorT; rw [rsGenN_sh]

theorem goal_sh (nm : Nomm) : C nm.toNoun (C (C (A 1701736292) (A 0)) (A 0)) =
    C nm.toNoun (C (goalSNoun GoalS.done) (unitNoun Nomm.toNoun Option.none)) := rfl

attribute [local irreducible] memBat memPayT drvK ana rsFol Gen.RunShape.fol68 Gen.RunShape.fol66 Gen.Cnd.fol1

theorem hrs_of {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} (pend : Noun) (hB : InvB lib L)
    (hfl : FlagsOK L.code j.flags) {T : Drv.Tab} (hcode : T.code = realOf L.code) (hflag : T.flag = flagX j)
    (hhot : ∀ b, T.hot b = Option.none) (S : Bell → List Bell × List Bell) (x : Bell) (scN callsN mlN topN bN : Noun)
    (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    HRS T S x scN (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN topN bN
      ml top run V := by
  intro P hW hleaf htie nm _ _ _ _ hsnd c hP rs h
  have hjet : ∀ b, (T.hot b).isSome = false := fun b => by rw [hhot]; rfl
  have hpure : ∀ b ∈ infoB nm, T.flag b = (codeTabOf j.flags L.code).pure b := by
    intro b hb
    obtain ⟨m, hm, -⟩ := hsnd.2 b hb
    rw [hcode] at hm
    obtain ⟨p, hp, hp2⟩ := codeTab_flags hfl hm
    have e1 : (codeTabOf j.flags L.code).pure b = ((codeTabOf j.flags L.code).flags b).map (·.1) := by
      simp only [CodeTab.pure, CodeTab.flags, Option.map_map]; rfl
    rw [e1, hp, hflag]; unfold flagX; rw [hp2]
  let nd : Drv.Cache → Bell → Option NeedOrd := fun e => (Drv.senvOf T (S x).1 ml top (over run e)).need
  let su : Drv.Cache → Bell → NeedOrd := fun e => (Drv.senvOf T (S x).1 ml top (over run e)).sure
  have henv : ∀ e, { Drv.senvOf T (S x).1 ml top (over run e) with pure := (codeTabOf j.flags L.code).pure } =
      envS (codeTabOf j.flags L.code) (Drv.konS T) (nd e) (su e) := by
    intro e
    have hj : (fun b => (T.hot b).isSome) = fun _ => false := funext hjet
    show ShapeEnv.mk _ _ (fun b => (T.hot b).isSome) _ T.code _ = ShapeEnv.mk _ _ _ _ _ _
    rw [hj, hcode, codeTab_nomm]; rfl
  have key : ∀ e, runShape (S := LS) (Drv.senvOf T (S x).1 ml top (over run e)) Option.none nm GoalS.done =
      runShape (envS (codeTabOf j.flags L.code) (Drv.konS T) (nd e) (su e)) Option.none nm GoalS.done := by
    intro e
    rw [← henv e]
    exact (runShape_pure _ _ nm hpure Option.none GoalS.done).symm
  have W : ShapeLaws (CacheLe (S x).1) P (viewX cacheOf S x)
      (fun e => envS (codeTabOf j.flags L.code) (Drv.konS T) (nd e) (su e)) V :=
    { le := fun e e' hl =>
        { need := (hW.le e e' hl).need
          sure := fun b n h1 _ => (hW.le e e' hl).sure b n h1 (hjet b)
          jet := rfl, pure := rfl, cod := rfl, konst := rfl }
      drv := fun c hP =>
        { jet := rfl, pure := rfl, cod := rfl, konst := rfl
          sure := fun b n h1 h2 _ => (hW.drv c hP).sure b n h1 h2 (hjet b) } }
  have G : GrowLaws (CacheLe (S x).1) (RX (κ := CacheX) cacheOf T S x) (viewX cacheOf S x) (BX cacheOf S x) :=
    growLaws_cache (viewX (κ := CacheX) cacheOf S x) T S (S x).1 (asksOf T (S x))
  have D := door_ok L j pend scN callsN mlN topN bN
  have hk := konst_ret hB hfl hcode hflag
  have hw := walk_all D G W (lib := rpLib)
    (fun b s c ned hP hn => by
      have h1 := hleaf b s c ned hP hn
      simp only [cndFol1_eq, door_sh, rsGenN_sh] at h1
      exact h1)
    (fun c b ned hP h1 h2 => htie c b ned hP h1 h2 (hjet b))
    hk nm Option.none GoalS.done rsSt0 c rs hP (by rw [← key V]; exact h)
  have hf : (fun C => runShape (S := LS) (Drv.senvOf T (S x).1 ml top (over run C)) Option.none nm GoalS.done) =
      fun e => runShape (envS (codeTabOf j.flags L.code) (Drv.konS T) (nd e) (su e)) Option.none nm GoalS.done :=
    funext key
  rw [hf]
  simp only [rsFol_eq, goal_sh, door_sh, rsGenN_sh]
  exact hw

/-- **`HRS` at the instance of the poke**, under `InvB` and `FlagsOK` (two of the hypotheses of `bodyLink_drv`). -/
theorem hrs_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : FinMap Bell (FinMap Bell Unit)} {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm}
    (hB : InvB lib L) (hfl : FlagsOK L.code j.flags) (x : Bell) (sc : FinMap Bell Unit) (b : Bell)
    (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd) (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    HRS (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc) x (FinMap.setNoun sc)
      (C (Frame.codeNoun j.flags L.code) (C (Frame.jetsNoun j pend) (callsNoun L))) (A 0) (mapN mN)
      (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun ml top run V :=
  hrs_of pend hB hfl rfl rfl (fun _ => rfl) _ x _ _ _ _ _ ml top run V

end Formalization.Link.Shape

#print axioms Formalization.Link.Shape.hrs_drv
