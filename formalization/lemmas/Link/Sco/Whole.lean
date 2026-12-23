import lemmas.Link.Sco.MissCtx
import lemmas.Link.Gen.Drv.L2
import lemmas.Link.Drv.CompileScc

/-!
# The link of the WHOLE arm `+scc-of` (hit or miss) against the model `sccArmF` (helper SCO)

Hoon `+scc-of`, lines 3264 to 3288 of `desk/lib/nock-compilation.hoon`.  The statement the driver needs at the root
(`S/drv/FOR-SCCOF.md` section 2), on the formula `fso = st.env «s6/scc-of/$».row.f` of the row `s6/scc-of/$` of
table `Drv` and a context `ctx` known by the row's `den` and with the pill's `ana` at axis `15` (the core of
`+tarjan`, a constant part of the pill at a slot of the context, as the `hl2` facts of the tables):

* the hit (`Treap.get sccs b = some s`): the generated `«s6/scc-of@hit».l2` (`lemmas/Link/Gen/Drv/L2.lean`), with
  its `hl2` from `h15` (`scoL2_of15`);
* the miss: `sccOf_miss_ctx` (`MissCtx.lean`), on `fso`, which is the battery `sccBat` of the relocated proofs
  (`sccBat_fol`, by the kernel).

Side hypotheses of section 2 the proof does not use, dropped: `SccsOK L.code sccs` and
`∃ e, Treap.get L.code b = some e` (the read-back of the miss needs only (CALLS-IN)).  The theorem holds at every
fuel (`sccOf_link_n`); `sccOf_link` is the statement at `sccFuelX`.  `sccOf_link_drvK` is the same at the
driver's constant context `drvK` (`lemmas/Link/Drv/CompileScc.lean`), where `h15` is a kernel fact; `sccCore_drvK`:
`drvK` is the pill's own context of `+scc-of`, `sccCore`.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon Formalization.SkaModel Formalization.SkaModel.Comp Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Tarjan Formalization.SkaModel.Total Gen.Drv

/-- The formula of the row `s6/scc-of/$` is the battery of the relocated proofs. -/
theorem sccBat_fol : sccBat = st.env «s6/scc-of/$».row.f := by
  rw [scc_of_hit_fol]
  kernel_rfl

/-- The driver's context of `+scc-of` is the pill's (`slot? 7` of the library). -/
theorem sccCore_drvK : sccCore = drvK := by kernel_rfl

/-- The core of `+tarjan` at axis `15` of the driver's context. -/
theorem drvK_ana : slot? 15 drvK = some ana := by kernel_rfl

/-- **The whole `+scc-of`, at every fuel.** -/
theorem sccOf_link_n (lib : Lib) {ctx : Noun} (hD : den st scc_of_hit_ctxK ctx) (h15 : slot? 15 ctx = some ana)
    (n : Nat) (b : Bell) (L : LongB FinMap) (sccs : FinMap Bell (FinMap Bell Unit))
    (r : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (hin : CallsIn L.code)
    (hr : sccArmF n b L sccs = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C (st.env «s6/scc-of/$».row.f)
        (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) ctx)) (st.env «s6/scc-of/$».row.f) =
      some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) := by
  cases hg : Treap.get sccs b with
  | some s =>
    have e : r = (s, sccs) := by
      unfold sccArmF at hr
      simp only [hg, Option.some.injEq] at hr
      exact hr.symm
    subst e
    rw [scc_of_hit_fol]
    exact «s6/scc-of@hit».l2 lib hD sccs (callsNoun L) b (scoL2_of15 h15) s (by unfold sccOfHitX; exact hg) gul tr
  | none =>
    rw [← sccBat_fol]
    exact sccOf_miss_ctx lib h15 b L sccs n r hin hg hr gul tr

/-- **The link of the whole `+scc-of`** (section 2 of `FOR-SCCOF.md`): on the formula of the row `s6/scc-of/$`,
the nouns of the state and a context known by the row's `den` with `ana` at axis `15`, whenever the model
`sccArmF` at the fuel `sccFuelX` returns `r`, `+mink` returns the noun of `r`. -/
theorem sccOf_link (lib : Lib) {ctx : Noun} (hD : den st scc_of_hit_ctxK ctx) (h15 : slot? 15 ctx = some ana) :
    ∀ (b : Bell) (L : LongB FinMap) (sccs : FinMap Bell (FinMap Bell Unit)) r,
      CallsIn L.code → sccArmF (sccFuelX b L sccs) b L sccs = some r →
      ∀ gul tr, minkR lib gul tr (C (st.env «s6/scc-of/$».row.f)
          (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) ctx)) (st.env «s6/scc-of/$».row.f) =
        some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) :=
  fun b L sccs r hin hr gul tr => sccOf_link_n lib hD h15 _ b L sccs r hin hr gul tr

/-- **The link of the whole `+scc-of` at the driver's context `drvK`**: `h15` paid by the kernel. -/
theorem sccOf_link_drvK (lib : Lib) (hD : den st scc_of_hit_ctxK drvK) :
    ∀ (b : Bell) (L : LongB FinMap) (sccs : FinMap Bell (FinMap Bell Unit)) r,
      CallsIn L.code → sccArmF (sccFuelX b L sccs) b L sccs = some r →
      ∀ gul tr, minkR lib gul tr (C (st.env «s6/scc-of/$».row.f)
          (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) drvK)) (st.env «s6/scc-of/$».row.f) =
        some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) :=
  sccOf_link lib hD drvK_ana

#print axioms sccOf_link
#print axioms sccOf_link_drvK
#print axioms sccCore_drvK

end Link
end Formalization
