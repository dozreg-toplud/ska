import lemmas.Glue.MonoReads
import lemmas.Glue.EntryPoisFam

/-!
# `MonoEntry` from the named run facts (track H16, 2026-12-09)

`MonoEntry FM` (`Glue/MonoLeaves.lean`) asks `EntryFacts` of every whole-subject straight `finishLUCH env snd nm`
of the class.  Its four parts are theorems from facts of the hinted no-ring run:

* `TrimBr` and `ReadsIn` from `RunBrH` and `LiveUndefH` (track HT1, `bracketReads_of`, with `UnaryEnd`'s `LUEnd`);
* the poison certificate at the members with a `%6` from `PoisEnd`, which is `poisEnd_of_kerf` of `PoisCtxKerf`,
  a theorem from `PoisRunEnd` (track H15, `poisCtxKerf_of_end`); off `%6` from `NoPoison` (`guardH_of`);
* `CelAnn` from `TopKerfA false`, a theorem on every nomm (track H8, `topKerfA_lch_false`), through `guardH_of`.

**`MonoEntryRun FM`** names the three run facts at the class: `PoisRunEnd` at the members with a `%6`, `RunBrH`
and `LiveUndefH` at the members, all at the run `runLCH env.noRing snd true ~`.  **`monoEntry_of_run`**:
`MonoEntry` from `NoRingRead`, `UnaryEnd` and `MonoEntryRun` (`monoEntry_of` at `nn = false`, where the `%6` arm
premise `SixNextA` is vacuous).  **`classLeaves15_of_end`** (moved here from `Glue/MonoLeaves.lean`, its `hE`
restated): `ClassLeavesH` at `FM15`, `FN15` asks `MonoEntryRun` at `Frag0B` and the hinted class instead of
`MonoEntry`; the rest of its premises are unchanged.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy Raw Ana Bake PokeM Compiler Pill Hoon AnnotSF

/-- **The run facts of `MonoEntry`** (named premises, kind S and M, OPEN, EXECUTED): at the hinted no-ring run
`runLCH env.noRing snd true ~` of every member, the poison family at the end of the top run (`PoisRunEnd`, track
H15, `checks/Glue/MonoLeavesPoisEndCheck.lean`; asked at the members with a `%6` only), the bracket of the trace
hints from the top `+kerf` block (`RunBrH`) and the undefined live registers (`LiveUndefH`) (track HT1,
`checks/Glue/MonoTrimCheck.lean`). -/
structure MonoEntryRun (FM : MonoClassH) : Prop where
  pois : ∀ snd env, PoisRunEnd CSet (TreapMap mugF) (Comp.runLCH env.noRing snd true Option.none)
    fun nm => (∃ N bl, FM snd env N bl nm) ∧ sixCount nm ≠ 0
  br : ∀ snd env N bl nm, FM snd env N bl nm → RunBrH CSet (TreapMap mugF) env.noRing snd nm
  live : ∀ snd env N bl nm, FM snd env N bl nm → LiveUndefH CSet (TreapMap mugF) env.noRing snd nm

/-- **`MonoEntry` from the named run facts** (track H16): `monoEntry_of` at `nn = false` (the `%6` arm premise is
vacuous there), its `PoisEnd` from `PoisRunEnd` (`poisCtxKerf_of_end` at the ring-free environment `env.noRing`,
then `poisEnd_of_kerf`), its bracket and reads part from `RunBrH`, `LiveUndefH` and `UnaryEnd`'s `LUEnd`
(`bracketReads_of`). -/
theorem monoEntry_of_run {FM : MonoClassH} (hR : NoRingRead FM) (hU : UnaryEnd (ClassUD FM))
    (hE : MonoEntryRun FM) : MonoEntry FM :=
  monoEntry_of (nn := false) hR (fun h => absurd h Bool.false_ne_true)
    (fun _ snd env => poisEnd_of_kerf (poisCtxKerf_of_end env.noRing (fun _ => rfl) snd (hE.pois snd env)))
    (bracketReads_of hR hU hE.br hE.live)

/-! ## The class leaves of `FM15` -/

/-- **`ClassLeavesH` at `FM15`, `FN15` from the end of the whole-subject run**: `UnaryEnd` at
`FM15` (`Raw.LUEnd` and the straight's kids), the global `MidKeeps`, `NoRingRead` at the hinted class
(a THEOREM at `HintClsB`, `HintClsBX`), the run facts `MonoEntryRun` at `Frag0B` and the hinted class (`MonoEntry`
by `monoEntry_of_run`, since track H16), the guard on `PlainDM` (`guardMonoC_plainDM`, a THEOREM since track H3),
and the n-ary `totalPlainN`.  `kdm` is `Raw.kdmMonoSpec`. -/
theorem classLeaves15_of_end {lib : Lib} {HC : SndT → Lib → MonoClass}
    (hRaw : ∀ snd, RawMonoH CSet (TreapMap mugF) lib snd (HC snd lib))
    (hM : ∀ fuel N, MidKeeps (TreapMap mugF) fuel (RobustKids N))
    (hDI : Raw.UnaryDIOpen CSet (TreapMap mugF)) (hU : UnaryEnd (ClassUD (FM15 CSet lib HC)))
    (hRH : NoRingRead fun snd => HC snd lib)
    (hE : MonoEntryRun fun snd => orM Frag0B (HC snd lib))
    (hN : OptTotalNary CSet (PlainCallsN CSet lib)) :
    ClassLeavesH CSet lib (FM15 CSet lib HC) (FN15 CSet lib) :=
  have hE : MonoEntry fun snd => orM Frag0B (HC snd lib) :=
    monoEntry_of_run (noRingRead_frag0B.or hRH) (hU.cls fun _ _ _ _ _ hf => Or.inr hf) hE
  classLeaves15_of hRaw
    { totalPlainM := totalPlainM_of lib hM hDI (hU.cls fun _ _ _ _ nm hf =>
        Or.inl ⟨Or.inr (Or.inl hf), plainD_noHint nm (Raw.plainN_plainD nm hf.2)⟩)
      totalPlainN := hN
      kdm := Raw.kdmMonoSpec
      guard := guardMonoC_plainDM
      totalPlainDM := totalPlainDM_of lib hM hDI (hU.cls fun _ _ _ _ nm hf =>
        Or.inl ⟨Or.inr (Or.inr hf), plainD_noHint nm hf.2.1⟩)
      hint := hintLeaves_of_end hM hDI (hU.cls fun _ _ _ _ _ hf => Or.inr (Or.inr hf)) hRH
        (fun snd env N bl nm c hf hs => hE snd env N bl nm c (Or.inr hf) hs)
      frag0 := hintLeaves_of_end hM hDI (hU.cls fun _ _ _ _ _ hf => Or.inr (Or.inl hf)) noRingRead_frag0B
        (fun snd env N bl nm c hf hs => hE snd env N bl nm c (Or.inl hf) hs) }

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.MonoEntryRun
open Formalization SkaModel Glue in
#check @Glue.monoEntry_of_run
open Formalization SkaModel Glue in
#check @Glue.classLeaves15_of_end
open Formalization SkaModel Glue in
#print axioms Glue.monoEntry_of_run
open Formalization SkaModel Glue in
#print axioms Glue.classLeaves15_of_end
