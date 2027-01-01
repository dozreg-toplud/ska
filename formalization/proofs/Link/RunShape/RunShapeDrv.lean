import proofs.Link.RunShape.Door
import proofs.Link.RunShape.PureCongr
import proofs.Link.Compile.ShapeGate
import proofs.Link.Compile.BodyPill
import proofs.Total.KonstRet
import proofs.Total.DrvStatic
import proofs.Total.TabStable

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `HRS` proved: the gate of `+run-shape` at the door of `member`

`hrs_drv` is the text `HRS` (`proofs/Link/Compile/ShapeGate.lean`) at the instance of the poke, from the hypotheses of
`bodyLink_drv` alone (`InvB`): the walk `walk_all` (`RunShape.lean`) at the pill's core (`Door.lean`).

* `door_ok`: what the bells of the arm and of its callees know of the door holds at the pill's core (`prove_fits`), and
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

theorem codeTab_nomm (code : FinMap Bell (VarEntry FinMap)) : (codeTabOf code).nomm = realOf code := by
  funext b
  show ((code.1 b).map fun e => (e.nomm, e.flags)).map Prod.fst = (code.1 b).map (·.nomm)
  rw [Option.map_map]; rfl

/-- A bell with code has the flags of its entry in the table that the trap of `+run` reads. -/
theorem codeTab_flags {code : FinMap Bell (VarEntry FinMap)}
    {b : Bell} {m : Nomm} (hm : realOf code b = some m) : ∃ p, (codeTabOf code).flags b = some p ∧
      flagsOf code b = some p := by
  obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hm
  have he' : code.1 b = some e := he
  refine ⟨e.flags, ?_, ?_⟩
  · show ((code.1 b).map fun e => (e.nomm, e.flags)).map (·.2) = some e.flags
    rw [he']; rfl
  · show (code.1 b).map (·.flags) = some e.flags
    rw [he']; rfl

/-- **Where the driver's `+mean-konst` returns, the pill's does**, with the same product. -/
theorem konst_ret {lib : Lib} {L : LongB FinMap} (hB : InvB lib L) {T : Drv.Tab} (hc : T.code = realOf L.code) (hg : T.flag = flagX L)
    (b : Bell) (k : Bool) (h : Drv.konS T b = some k) :
    ∃ v, meanKonstC (codeTabOf L.code) b = some v ∧ v.isSome = k := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  have hv' : PokeF.meanKonstF (realOf L.code) (flagX L) b = some v := by rw [← hc, ← hg]; exact hv
  obtain ⟨m, hm, hm2⟩ := Option.bind_eq_some_iff.mp hv'
  have hcl : ∀ c ∈ callB m, ∃ m', realOf L.code c = some m' := fun c hi =>
    scan_closed hB b m hm c hi
  obtain ⟨r, hr⟩ := efGo_retI (codeTabOf L.code).flags m b.less (scan_wf hB b m hm)
      (scan_a10 hB b m hm) fun c hi => by
    obtain ⟨m', hm'⟩ := hcl c (infoB_sub_callB m c hi)
    obtain ⟨p, hp, -⟩ := codeTab_flags hm'
    exact ⟨p, hp⟩
  have hC : meanKonstC (codeTabOf L.code) b = some (if r.2.1 then known r.1 else Option.none) := by
    unfold meanKonstC efFin
    rw [codeTab_nomm, hm]
    simp only [Option.bind_some, hr, Option.map_some]
  refine ⟨_, hC, ?_⟩
  have h2 := meanKonstC_meanKonstF _ _ _ hC
  have h3 : PokeF.meanKonstF (codeTabOf L.code).nomm (codeTabOf L.code).pure b =
      PokeF.meanKonstF (realOf L.code) (flagX L) b := by
    unfold PokeF.meanKonstF
    rw [codeTab_nomm, hm]
    simp only [Option.bind_some]
    congr 1
    refine efGo_congrB _ _ m b.less fun c hi => ?_
    obtain ⟨m', hm'⟩ := hcl c hi
    obtain ⟨p, hp, hp2⟩ := codeTab_flags hm'
    show ((codeTabOf L.code).pure c).map _ = (flagX L c).map _
    have e1 : (codeTabOf L.code).pure c = some p.1 := by
      have : (codeTabOf L.code).pure c = ((codeTabOf L.code).flags c).map (·.1) := by
        simp only [CodeTab.pure, CodeTab.flags, Option.map_map]; rfl
      rw [this, hp]; rfl
    have e2 : flagX L c = some p.1 := by unfold flagX; rw [hp2]; rfl
    rw [e1, e2]
  rw [h3, hv'] at h2
  exact congrArg Option.isSome (Option.some.inj h2).symm

/-! ## `HRS` -/

theorem rsGenN_sh (s : RSt LS) (cN : Noun) (mi : Rets) :
    rsGenN s cN mi = genShNoun (gen0 : Gen TM) (HoonMap.empty : TMk SoftCall) (HoonMap.empty : TMk SoftPart) cN mi.toNoun s := rfl

attribute [local irreducible] memBat memPayT compileSccContext ana rsFol Gen.RunShape.formula70 Gen.RunShape.formula68 Gen.CalleeNeed.formula1

theorem hrs_of {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} (pend : Noun) (hB : InvB lib L) {T : Drv.Tab} (hcode : T.code = realOf L.code) (hflag : T.flag = flagX L)
    (hhot : ∀ b, T.hot b = Option.none) (S : Bell → List Bell × List Bell) (Rt : RTbl) (x : Bell) (scN callsN mlN topN bN : Noun)
    (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    HRS T S Rt x scN (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) callsN)) (A 0) mlN topN bN
      ml top run V := by
  intro P mi hW hleaf htie nm _ _ _ _ hsnd hcrets c hP rs h
  have hjet : ∀ b, (T.hot b).isSome = false := fun b => by rw [hhot]; rfl
  have hpure : ∀ b ∈ infoB nm, T.flag b = (codeTabOf L.code).pure b := by
    intro b hb
    obtain ⟨m, hm, -⟩ := hsnd.2 b hb
    rw [hcode] at hm
    obtain ⟨p, hp, hp2⟩ := codeTab_flags hm
    have e1 : (codeTabOf L.code).pure b = ((codeTabOf L.code).flags b).map (·.1) := by
      simp only [CodeTab.pure, CodeTab.flags, Option.map_map]; rfl
    rw [e1, hp, hflag]; unfold flagX; rw [hp2]
  let nd : Drv.Cache → Bell → Option NeedOrd := fun e => (Drv.senvOf T (S x).1 ml top (over run e)).need
  let su : Drv.Cache → Bell → NeedOrd := fun e => (Drv.senvOf T (S x).1 ml top (over run e)).sure
  -- the shapes of the direct callees, and nothing at any other bell
  let rt : Bell → Option Rets := fun b => if b ∈ nommCallees nm then Drv.get V.rets b else Option.none
  have hj : (fun b => (T.hot b).isSome) = fun _ => false := funext hjet
  have key : ∀ e, (Drv.senvOf T (S x).1 ml top (over run e)).rets = Drv.get V.rets →
      runShape (S := LS) ((Drv.senvOf T (S x).1 ml top (over run e)).withMine mi) nm GoalS.done =
        runShape (envS (codeTabOf L.code) (Drv.konS T) rt mi (nd e) (su e)) nm GoalS.done := by
    intro e he
    have h1 := runShape_pure (S := LS) ((Drv.senvOf T (S x).1 ml top (over run e)).withMine mi) (codeTabOf L.code).pure nm
      hpure GoalS.done
    have h2 := runShape_callees (S := LS)
      { (Drv.senvOf T (S x).1 ml top (over run e)).withMine mi with pure := (codeTabOf L.code).pure } rt nm
      (fun b hb => by
        show (Drv.senvOf T (S x).1 ml top (over run e)).rets b = rt b
        rw [he]
        exact (ite_eq_left hb).symm) GoalS.done
    refine (h2.trans h1).symm.trans (congrArg (fun env => runShape (S := LS) env nm GoalS.done) ?_)
    show ShapeEnv.mk _ _ (fun b => (T.hot b).isSome) _ T.code _ _ _ = ShapeEnv.mk _ _ _ _ _ _ _ _
    rw [hj, hcode, codeTab_nomm]; rfl
  have W : ShapeLaws (CacheLe (S x).1) P (viewX (coR Rt) S x)
      (fun e => envS (codeTabOf L.code) (Drv.konS T) rt mi (nd e) (su e)) V :=
    { le := fun e e' hl =>
        { need := (hW.le e e' hl).need
          sure := fun b n h1 _ => (hW.le e e' hl).sure b n h1 (hjet b)
          jet := rfl, pure := rfl, cod := rfl, konst := rfl, rets := rfl, mine := rfl }
      drv := fun c hP =>
        { jet := rfl, pure := rfl, cod := rfl, konst := rfl, rets := rfl, mine := rfl
          sure := fun b n h1 h2 _ => (hW.drv c hP).sure b n h1 h2 (hjet b) } }
  have G : GrowLaws (CacheLe (S x).1) (RX (coR Rt) T S x) (viewX (coR Rt) S x) (BX (coR Rt) S x) :=
    growLaws_X (coR Rt) T S x
  have D := door_ok L j pend scN callsN mlN topN bN mi
  have hk := konst_ret hB hcode hflag
  have hw := walk_all D G W (lib := rpLib)
    (fun b s c ned hP hn => by
      have h1 := hleaf b s c ned hP hn
      simp only [cndFol1_eq, rsGenN_sh] at h1
      exact h1)
    (fun c b ned hP h1 h2 => htie c b ned hP h1 h2 (hjet b))
    hk
    (fun c hP k v hv => by
      by_cases hb : k ∈ nommCallees nm
      · exact hcrets k hb c hP v ((ite_eq_left hb).symm.trans hv)
      · cases (ite_eq_right hb).symm.trans hv)
    nm GoalS.done rsSt0 c rs hP (by rw [← key V rfl]; exact h)
  -- the model under the environment of a later cache: the table of shapes is the one of the start
  obtain ⟨c', as, hR, hP', ⟨hE, hN⟩, hr⟩ := hw
  refine ⟨c', as, hR, hP', ⟨(congrFun (key _ (hW.drv c' hP').rets) rsSt0).trans hE, fun e2 he => ?_⟩, ?_⟩
  · exact (congrFun (key e2 (hW.rets hP (G.leB _ _ _ _ hR he))) rsSt0).trans (hN e2 he)
  · simp only [rsFol_eq, rsGenN_sh]
    exact hr

/-- **`HRS` at the instance of the poke**, under `InvB` (one of the hypotheses of `bodyLink_drv`). -/
theorem hrs_drv {lib : Lib} {L : LongB FinMap} {j : JX FinMap Total.Regs} {pend : Noun}
    {sccs0 : FinMap Bell (FinMap Bell Unit)} (Rt : RTbl) {scc : FinMap Bell Unit} {inl : FinMap Bell Nomm}
    (hB : InvB lib L) (x : Bell) (sc : FinMap Bell Unit) (b : Bell)
    (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd) (ml top run : Drv.Tbl NeedOrd) (V : Drv.Cache) :
    HRS (tabX sccFuelX L j sccs0 scc inl) (ordX sccFuelX L j sccs0 scc) Rt x (FinMap.setNoun sc)
      (C (Frame.codeNoun L.code) (C (Frame.jetsNoun j pend) (C (callsNoun L) (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
      (FinMap.toNoun NeedOrd.toNoun topF) b.toNoun ml top run V :=
  hrs_of pend hB rfl rfl (fun _ => rfl) _ Rt x _ _ _ _ _ ml top run V

end Formalization.Link.Shape
