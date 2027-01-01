import proofs.generated.Link.CompileScc.SecondFact
import proofs.Link.Compile.NockSide

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock side of the closing induction at table `CompileScc`

`NockSide.lean` takes the statements of the scripts' theorems as parameters.  Here they are the theorems of table
`CompileScc` (`proofs/generated/Link/CompileScc/SecondFact.lean`), with the formulas named by the table's store at the arm's row
(`store.env «ARM».row.f`: no position in the table is written here):

* `soLink_drv`: `SOLink` is `«s6/scc-of@hit».link`;
* `ccLink_drv`: `CCLink` is `«s6/comp/$/callee-compiled».link`;
* `inHit_drv`: `INHit` from `«s6/compile-scc-in@hit».link` and `sccInHitX_some` (the model returns at a hit, with the
  map of the members' straights);
* **`closingX_drv`**: `closingX_nock` with the three discharged.  The ONE hypothesis left on the Nock's side is
  `BodyLink` (the passes of a class above the door); the context of the outer core `outC` enters as two plain
  facts (`fits` of the contexts of `+scc-of` and `+compile-scc-in`) and the slot of layer two.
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
open Gen.CompileScc

/-- **`+scc-of` at a hit**: the script's theorem as `SOLink`. -/
theorem soLink_drv (lib : Lib) : SOLink lib (store.env «s6/scc-of/$».row.f) (fits store scc_of_hit_context) := by
  rw [scc_of_hit_formula]
  intro ctx hD sccs calls b hl2 r he gul tr
  exact «s6/scc-of@hit».link lib hD sccs calls b hl2 r he gul tr

/-- **`+callee-compiled`**: the script's theorem as `CCLink`. -/
theorem ccLink_drv (lib : Lib) :
    CCLink lib (store.env «s6/comp/$/callee-compiled/$».row.f) (store.env «s6/scc-of/$».row.f)
      (store.env «s6/compile-scc-in/$».row.f) (fits store callee_compiled_context) := by
  rw [callee_compiled_formula, scc_of_hit_formula, compile_scc_in_hit_formula]
  intro bat pay fr' g c hD sc m cT callsN outC lsN jhN b hrun hl2 hcalls hout hls hjh R hR0 hRt P hso hin
  exact «s6/comp/$/callee-compiled».link lib g c hD sc m cT callsN outC lsN jhN b hrun hl2 hcalls hout hls hjh
    R hR0 hRt P hso hin

/-- **`+compile-scc-in` at a class wholly in `nary.cache`** (Hoon 4116 to 4118): `INHit` is a theorem. -/
theorem inHit_drv (lib : Lib) {outC : Noun} (hD : fits store compile_scc_in_hit_context outC)
    (hl2 : slot? 65535 outC = some layer2) (lsN jhN : Noun) :
    INHit lib (store.env «s6/compile-scc-in/$».row.f) lsN jhN outC := by
  rw [compile_scc_in_hit_formula]
  intro sc c hall
  obtain ⟨m, hm, hmo⟩ := sccInHitX_some sc c.nary hall
  refine ⟨m, hmo, fun gul tr => ?_⟩
  unfold Frame.cacheNoun
  exact «s6/compile-scc-in@hit».link lib hD sc lsN jhN _ c.nary hl2 m hm gul tr

/-- **The closing induction on the driver of the poke's model, at table `CompileScc`**: `closingX_nock` with the links of
`+callee-compiled`, of `+scc-of` at a hit and of `+compile-scc-in` at a hit discharged.  On the Nock's side only
`BodyLink` is left. -/
theorem closingX_drv {R : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func : Bell} {n : Nat} {cm : Drv.Cache} {log : List Drv.Ev} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hfm : func ∈ tapKeys scc)
    (hm : sccRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheX sccFuelX L j scc c) n = some (cm, log))
    (hkey : Treap.get c.sccs func = some scc)
    {Q : CacheX → CacheX → Prop} (hQ : ∀ c, Q c c) {J : KX (kcX L j scc c) → Prop} (hJ : J ⟨c, rfl⟩)
    {callsN outC lsN jhN : Noun}
    (hDso : fits store scc_of_hit_context outC) (hDin : fits store compile_scc_in_hit_context outC)
    (hl2o : slot? 65535 outC = some layer2)
    (HBody : ∀ U, DemInPlanCtx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheX sccFuelX L j scc c) U func → CacheLe [] (cacheX sccFuelX L j scc c) U →
      BodyLink (coX (kcX L j scc c)) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheX sccFuelX L j scc c) U
        func J (NSccX Q lib (store.env «s6/compile-scc-in/$».row.f) lsN jhN outC (kcX L j scc c))
        (NLeafX Q lib (store.env «s6/comp/$/callee-compiled/$».row.f) (fits store callee_compiled_context) callsN outC lsN jhN
          (kcX L j scc c))) :
    ∃ (c' : CacheX) (m : FinMap Bell (Straight TM)), c'.sccs = c.sccs ∧ SccMapOf m scc c'.nary ∧
      Reads (coR (cacheX sccFuelX L j scc c).rets c') cm ∧ Q c c' ∧
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C (store.env «s6/compile-scc-in/$».row.f)
          (C (C (FinMap.setNoun scc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) (store.env «s6/compile-scc-in/$».row.f) =
          some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'))) :=
  closingX_nock hI hcov hin hS hscc hinl hw hd hfm hm hkey hQ hJ (ccLink_drv lib) (soLink_drv lib) hDso hl2o
    (inHit_drv lib hDin hl2o lsN jhN) HBody

end Formalization.Link
