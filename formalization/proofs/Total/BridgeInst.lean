import proofs.Total.DemBridgeProof
import proofs.Total.BridgeBySubject
import proofs.Total.PokeGlue

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The hypotheses of (DEM-BRIDGE) at the instance

`Bridge` (`DemBridge.lean`; the theorem is `bridge`, `DemBridgeProof.lean`) takes the table of classes `ClsS S`, the rank `AskRank T S rk`
with `rk b ≤ N`, `WholeS S c0` and `SureDom c0`.  At the instance (the table `tabX` and the classes `ordX` read off
the state of the poke, the cache `cacheX .. scc c` that the arms hand to the driver, the
depth "number of bells of the code table") each is a theorem:

* `clsS_sccOrd` (`PlanInv.lean`): `ClsS`, from `SccIs`.
* `askRankX` (THEOREM): `AskRank (tabX ..) (ordX ..) (rkOf L.code)`, from `InvB`, (CALLS-COVER), `CallsIn`,
  `SccsOK`, `InlInv` (`askRank_scan`); `rkOf_le`: the rank is below the depth.
* `wholeS_sccOrd` (THEOREM): `WholeS`, from `WholeX` of the state (`InvXW.whole`, `StartWhole.lean`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **`WholeS` at the instance**, from `WholeX`. -/
theorem wholeS_sccOrd {code : M Bell (VarEntry M)} {scc : Bell → List Bell} (hs : SccIs code scc) (T : Drv.Tab)
    {nary : M Bell (Straight TM)} (sure : Drv.Tbl NeedOrd) {rets : Drv.Tbl Rets} (hw : WholeX code nary) :
    WholeS (sccOrd T scc) ⟨Treap.tap nary, sure, rets⟩ := by
  intro k a ha hsa x hx
  have ha' : a ∈ scc k := ha
  have hx' : x ∈ scc k := hx
  show (Drv.get (Treap.tap nary) x).isSome = true
  have hsa' : (Drv.get (Treap.tap nary) a).isSome = true := hsa
  rw [get_tap] at hsa' ⊢
  obtain ⟨a1, a2⟩ := (hs.1 k a).mp ha'
  obtain ⟨x1, x2⟩ := (hs.1 k x).mp hx'
  exact hw a x (a2.trans x1) (x2.trans a1) hsa'

/-- **The rank at the instance.** -/
theorem askRankX {lib : Lib} {L : LongB M} {j : JX M R} {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit}
    {func : Bell} {inl : M Bell Nomm} (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    (hS : SccsOK L.code sccs) (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j inl) :
    AskRank (tabX sccFuelX L j sccs scc inl) (ordX sccFuelX L j sccs scc) (rkOf L.code) := by
  rw [tabX_eq hinl (sccX_sccT sccFuelX_ok hS hin hscc)]
  have hs : SccIs L.code (sccX sccFuelX L sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  have e : tabX0 sccFuelX L j sccs scc =
      withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX sccFuelX L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  unfold ordX tab0X
  rw [e]
  exact askRank_scan hI hcov hs _ _

/-- **(DEM-BRIDGE-U) at the instance**: `+compile-unary` of `b` with the compile on demand, from the cache that the
arms hand to the driver (`cacheX`: the caches of the poke with the table of shapes `retsX`), ends in the straight and the
cache of `demandRun` on the plan by subject of `b` at the depth "number of bells of the code table" (`unaryRunX` of
`InstanceX.lean` is this `demandRun` at `b := func`, where the class `(ordX .. func).1` is `tapKeys scc`). -/
theorem bridgeUX {lib : Lib} {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {func b : Bell} {n : Nat} {c' cm : Drv.Cache} {s sm : Straight TM} {log : List Drv.Ev} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hD : DemU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
      (cacheX sccFuelX L j scc c) b s c')
    (hm : demandRun (tabX sccFuelX L j c.sccs scc c.rest.inl) n
      (planU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (Treap.tap L.code).length b)
      (asksU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) b ++
        asksOf (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc b))
      (ordX sccFuelX L j c.sccs scc b).1 (ordX sccFuelX L j c.sccs scc b).2 b (cacheX sccFuelX L j scc c) =
        some (sm, cm, log)) :
    s = sm ∧ ∀ k, Drv.get c'.nary k = Drv.get cm.nary k ∧ Drv.get c'.sure k = Drv.get cm.sure k := by
  have hs : SccIs L.code (sccX sccFuelX L c.sccs scc) := sccX_is sccFuelX_ok hS hin hscc
  exact bridgeU (c0 := cacheX sccFuelX L j scc c) (clsS_sccOrd hs _) (askRankX hI hcov hin hS hscc hinl)
    (rkOf_le L.code b) (wholeS_sccOrd hs _ _ hw) hd hD hm

/-- **(DEM-BRIDGE-U) on the driver of the poke's model**: for `func` a member of the set `scc` it is called with,
`+compile-unary` of `func` with the compile on demand ends in the straight and the cache of `unaryRunX`
(`InstanceX.lean`: the driver inside the branch `unaryArmX` of the poke's model). -/
theorem bridgeUX_run {lib : Lib} {L : LongB M} {j : JX M R} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {func : Bell} {n : Nat} {c' cm : Drv.Cache} {s sm : Straight TM} {log : List Drv.Ev} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hfm : func ∈ tapKeys scc)
    (hD : DemU (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
      (cacheX sccFuelX L j scc c) func s c')
    (hm : unaryRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c) n =
      some (sm, cm, log)) :
    s = sm ∧ ∀ k, Drv.get c'.nary k = Drv.get cm.nary k ∧ Drv.get c'.sure k = Drv.get cm.sure k := by
  have ef : (ordX sccFuelX L j c.sccs scc func).1 = tapKeys scc := by
    show sccX sccFuelX L c.sccs scc func = tapKeys scc
    simp [sccX, hfm]
  unfold unaryRunX at hm
  refine bridgeUX hI hcov hin hS hscc hinl hw hd hD (n := n) (log := log) ?_
  rw [ef]
  exact hm

end Formalization.SkaModel.Total
