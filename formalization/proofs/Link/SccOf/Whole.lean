import proofs.Link.SccOf.MissCtx
import proofs.generated.Link.CompileScc.SecondFact
import proofs.Link.Compile.CompileScc

/-!
# The link of the WHOLE arm `+scc-of` (hit or miss) against the model `sccArmF`

Hoon `+scc-of`, lines 3351 to 3375 of `desk/lib/nock-compilation.hoon`.  The statement the driver needs at the root,
on the formula `fso = store.env «s6/scc-of/$».row.f` of the row `s6/scc-of/$` of table `CompileScc` and a context `ctx` known by
the row's `fits` and with the pill's `ana` at axis `15` (the core of `+tarjan`, a constant part of the pill at a slot
of the context, as the `hl2` facts of the tables):

* the hit (`Treap.get sccs b = some s`): the generated `«s6/scc-of@hit».link` (`proofs/generated/Link/CompileScc/SecondFact.lean`), with
  its `hl2` from `h15` (`scoL2_of15`);
* the miss: `sccOf_miss_ctx` (`MissCtx.lean`), on `fso`, which is the battery `sccBat` of the relocated proofs
  (`sccBat_fol`, by the kernel).

Side hypotheses of section 2 the proof does not use, dropped: `SccsOK L.code sccs` and
`∃ e, Treap.get L.code b = some e` (the read-back of the miss needs only (CALLS-IN)).  The theorem holds at every
fuel (`sccOf_link_n`); `sccOf_link` is the statement at `sccFuelX`.  `sccOf_link_compileSccContext` is the same at the
driver's constant context `compileSccContext` (`proofs/Link/Compile/CompileScc.lean`), where `h15` is a kernel fact (`compileSccContext_ana`).
-/

namespace Formalization
namespace Link

open Nock Pill Hoon Formalization.SkaModel Formalization.SkaModel.Comp Compiler
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Tarjan Formalization.SkaModel.Total Gen.CompileScc

/-- The formula of the row `s6/scc-of/$` is the battery of the proofs of `proofs/Link/SccOf`. -/
theorem sccBat_fol : sccBat = store.env «s6/scc-of/$».row.f := by
  rw [scc_of_hit_formula]
  kernel_rfl

/-- The core of `+tarjan` at axis `15` of the driver's context. -/
theorem compileSccContext_ana : slot? 15 compileSccContext = some ana := by kernel_rfl

/-- **The whole `+scc-of`, at every fuel.** -/
theorem sccOf_link_n (lib : Lib) {ctx : Noun} (hD : fits store scc_of_hit_context ctx) (h15 : slot? 15 ctx = some ana)
    (n : Nat) (b : Bell) (L : LongB FinMap) (sccs : FinMap Bell (FinMap Bell Unit))
    (r : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)) (hin : CallsIn L.code)
    (hr : sccArmF n b L sccs = some r) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C (store.env «s6/scc-of/$».row.f)
        (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) ctx)) (store.env «s6/scc-of/$».row.f) =
      some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) := by
  cases hg : Treap.get sccs b with
  | some s =>
    have e : r = (s, sccs) := by
      unfold sccArmF at hr
      simp only [hg, Option.some.injEq] at hr
      exact hr.symm
    subst e
    rw [scc_of_hit_formula]
    exact «s6/scc-of@hit».link lib hD sccs (callsNoun L) b (scoL2_of15 h15) s (by unfold sccOfHitX; exact hg) gul tr
  | none =>
    rw [← sccBat_fol]
    exact sccOf_miss_ctx lib h15 b L sccs n r hin hg hr gul tr

/-- **The link of the whole `+scc-of`**: on the formula of the row `s6/scc-of/$`, the nouns of the state and a context
known by the row's `fits` with `ana` at axis `15`, whenever the model `sccArmF` at the fuel `sccFuelX` returns `r`,
`+mink` returns the noun of `r`. -/
theorem sccOf_link (lib : Lib) {ctx : Noun} (hD : fits store scc_of_hit_context ctx) (h15 : slot? 15 ctx = some ana) :
    ∀ (b : Bell) (L : LongB FinMap) (sccs : FinMap Bell (FinMap Bell Unit)) r,
      CallsIn L.code → sccArmF (sccFuelX b L sccs) b L sccs = some r →
      ∀ gul tr, minkR lib gul tr (C (store.env «s6/scc-of/$».row.f)
          (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) ctx)) (store.env «s6/scc-of/$».row.f) =
        some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) :=
  fun b L sccs r hin hr gul tr => sccOf_link_n lib hD h15 _ b L sccs r hin hr gul tr

/-- **The link of the whole `+scc-of` at the driver's context `compileSccContext`**: `h15` proved by the kernel. -/
theorem sccOf_link_compileSccContext (lib : Lib) (hD : fits store scc_of_hit_context compileSccContext) :
    ∀ (b : Bell) (L : LongB FinMap) (sccs : FinMap Bell (FinMap Bell Unit)) r,
      CallsIn L.code → sccArmF (sccFuelX b L sccs) b L sccs = some r →
      ∀ gul tr, minkR lib gul tr (C (store.env «s6/scc-of/$».row.f)
          (C (C b.toNoun (C (callsNoun L) (FinMap.toNoun FinMap.setNoun sccs))) compileSccContext)) (store.env «s6/scc-of/$».row.f) =
        some (Tone.zero (C (FinMap.setNoun r.1) (FinMap.toNoun FinMap.setNoun r.2))) :=
  sccOf_link lib hD compileSccContext_ana

end Link
end Formalization
