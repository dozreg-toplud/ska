import lemmas.Link.Gen.Drv.L2
import lemmas.Link.Drv.NockSide

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock side of the closing induction at table `Drv` (track DRV, run three)

`NockSide.lean` takes the statements of the scripts' theorems as parameters.  Here they are the theorems of table
`Drv` (`lemmas/Link/Gen/Drv/L2.lean`), with the formulas named by the table's store at the arm's row
(`st.env «ARM».row.f`: no position in the table is written here):

* `soLink_drv`: `SOLink` is `«s6/scc-of@hit».l2`;
* `ccLink_drv`: `CCLink` is `«s6/comp/$/callee-compiled».l2`;
* `inHit_drv`: `INHit` from `«s6/compile-scc-in@hit».l2` and `sccInHitX_some` (the model returns at a hit, with the
  map of the members' straights);
* **`closingX_drv`**: `closingX_nock` with the three discharged.  The ONE hypothesis left on the Nock's side is
  `BodyLink` (the passes of a class above the door); the context of the outer core `outC` enters as two plain
  facts (`den` of the contexts of `+scc-of` and `+compile-scc-in`) and the slot of layer two.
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
open Gen.Drv

/-- **`+scc-of` at a hit**: the script's theorem as `SOLink`. -/
theorem soLink_drv (lib : Lib) : SOLink lib (st.env «s6/scc-of/$».row.f) (den st scc_of_hit_ctxK) := by
  rw [scc_of_hit_fol]
  intro ctx hD sccs calls b hl2 r he gul tr
  exact «s6/scc-of@hit».l2 lib hD sccs calls b hl2 r he gul tr

/-- **`+callee-compiled`**: the script's theorem as `CCLink`. -/
theorem ccLink_drv (lib : Lib) :
    CCLink lib (st.env «s6/comp/$/callee-compiled/$».row.f) (st.env «s6/scc-of/$».row.f)
      (st.env «s6/compile-scc-in/$».row.f) (den st callee_compiled_ctxK) := by
  rw [callee_compiled_fol, scc_of_hit_fol, compile_scc_in_hit_fol]
  intro bat pay fr' g c hD sc m cT callsN outC lsN jhN b hrun hl2 hcalls hout hls hjh R hR0 hRt P hso hin
  exact «s6/comp/$/callee-compiled».l2 lib g c hD sc m cT callsN outC lsN jhN b hrun hl2 hcalls hout hls hjh
    R hR0 hRt P hso hin

/-- **`+compile-scc-in` at a class wholly in `nary.cache`** (Hoon 3468 to 3470): `INHit` is a theorem. -/
theorem inHit_drv (lib : Lib) {outC : Noun} (hD : den st compile_scc_in_hit_ctxK outC)
    (hl2 : slot? 65535 outC = some layer2) (lsN jhN : Noun) :
    INHit lib (st.env «s6/compile-scc-in/$».row.f) lsN jhN outC := by
  rw [compile_scc_in_hit_fol]
  intro sc c hall
  obtain ⟨m, hm, hmo⟩ := sccInHitX_some sc c.nary hall
  refine ⟨m, hmo, fun gul tr => ?_⟩
  unfold Frame.cacheNoun
  exact «s6/compile-scc-in@hit».l2 lib hD sc lsN jhN _ c.nary hl2 m hm gul tr

/-- **The closing induction on the driver of the poke's model, at table `Drv`**: `closingX_nock` with the links of
`+callee-compiled`, of `+scc-of` at a hit and of `+compile-scc-in` at a hit discharged.  On the Nock's side only
`BodyLink` is left. -/
theorem closingX_drv {R : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func : Bell} {n : Nat} {cm : Drv.Cache} {log : List Drv.Ev} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hfm : func ∈ tapKeys scc)
    (hm : sccRunX sccFuelX L j c.sccs scc c.rest.inl func (cacheOf c) n = some (cm, log))
    (hkey : Treap.get c.sccs func = some scc)
    {Q : CacheX → CacheX → Prop} (hQ : ∀ c, Q c c) {J : KX c.sccs → Prop} (hJ : J ⟨c, rfl⟩)
    {callsN outC lsN jhN : Noun}
    (hDso : den st scc_of_hit_ctxK outC) (hDin : den st compile_scc_in_hit_ctxK outC)
    (hl2o : slot? 65535 outC = some layer2)
    (HBody : ∀ U, B1Ctx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheOf c) U func → CacheLe [] (cacheOf c) U →
      BodyLink (coX c.sccs) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheOf c) U
        func J (NSccX Q lib (st.env «s6/compile-scc-in/$».row.f) lsN jhN outC c.sccs)
        (NLeafX Q lib (st.env «s6/comp/$/callee-compiled/$».row.f) (den st callee_compiled_ctxK) callsN outC lsN jhN
          c.sccs)) :
    ∃ (c' : CacheX) (m : FinMap Bell (Straight TM)), c'.sccs = c.sccs ∧ SccMapOf m scc c'.nary ∧
      Reads (cacheOf c') cm ∧ Q c c' ∧
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C (st.env «s6/compile-scc-in/$».row.f)
          (C (C (FinMap.setNoun scc) (C lsN (C jhN (Frame.cacheNoun c)))) outC)) (st.env «s6/compile-scc-in/$».row.f) =
          some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun c'))) :=
  closingX_nock hI hcov hin hS hscc hinl hw hd hfm hm hkey hQ hJ (ccLink_drv lib) (soLink_drv lib) hDso hl2o
    (inHit_drv lib hDin hl2o lsN jhN) HBody

end Formalization.Link

#print axioms Formalization.Link.soLink_drv
#print axioms Formalization.Link.ccLink_drv
#print axioms Formalization.Link.inHit_drv
#print axioms Formalization.Link.closingX_drv
