import lemmas.Glue.Top17
import lemmas.Glue.AgreeReach
import lemmas.Glue.SndFrameOf
import lemmas.Glue.TabFrame
import lemmas.Glue.SoftAgree
import lemmas.Glue.NaryRest
import lemmas.Glue.OptRingUse
import lemmas.Glue.NeedsAllocOf

/-!
# The top with its links discharged (track K60, 2026-12-05)

`full17_top` (`Glue/Top17.lean`) takes `hT : FinTabOK T F FM FN (TabReach ArP)`, whose fields `env`,
`fin` and `cache` say what the pill's `+compile-unary` and `+compile-scc` return against a model
(kind LINK), and whose field `means` is a state fact of `PGood6`.  Tracks K57 to K59 made the three
links theorems at the table model `T := tabOf`, from a record of totality statements, model facts
and one choice (`RestAll`, `FinRest`), BESIDE the top.  This file ASSEMBLES them, and proves nothing
new about the compiler:

* `RunOr17`: the states where the field `fix` is asked here (a state of `I17`, or the
  state of a `UnaryRun` pair);
* `dFix_of_fix` (in `Glue/Instance17.lean` since track L3): `DFix (DOf T) F I` from the statement
  of the field `fix` at a state predicate `I` of `PGood6` states (`dFix_DOf` is its instance at `I17`);
* `optPill_of_inFrag`: `FinTabOK.optPill` from the field `inFrag` and `hK`.

Track T8 (2026-12-07): the record `LinkedLeft`, `finTabOK_of_left` and **`full17_linked`** moved to
`Glue/Linked17Fin.lean`, stated at `F := finT`: there the record's model facts `oneF`, `loop.envIs`,
`loop.fdata` are theorems of `Glue/LeftModel.lean`, which imports this file.

Track V2 (2026-12-06): the field `frame` of `LinkedLeft` (`FinTabOK.frame`) is gone: `hT.frame` is
`framePoke_of_good` at the theorem `frameGood17` (`Glue/TabFrame.lean`), built after the reach.

Track V3 (2026-12-06): the fields `softStable` and `softJets` of `LinkedLeft` are gone: `hT.softStable`
and `hT.softJets` are `softR_poke_moves` and `softR_jets_moves` (`Glue/Instance17.lean`, at every
form of the soft model since V3, the pessimized ones too: `Comp.finPes_rings`), from `StableDR` (V2's
frame, `stableDR_of_frame`), `sndFrame17` (V1), `ringBlind_DOf` and the hypothesis `hO` of the top.

Track V4 (2026-12-06): the field `agree` of `LinkedLeft` (`SoftAgree`) is gone: it holds at every
`D` and `I`, the two straights equal (`softAgree_all`, `Glue/SoftAgree.lean`: where the ring
reference's run answers, the soft run answers the same with an empty `soft.gen`).

Track W28 (2026-12-07): the field `naryReturns` of `LinkedLeft` is gone: `hT.naryReturns` is
`naryReturns_of_rest` (track T1b, `Glue/NaryRest.lean`) from `hD` and the field `rest`.
The field `ans` of `FinRest` (asked in `rest` and `finRest`) is gone: `leaves_of_rest` reads
`finRestAns` (track T1, `Glue/OneAnsTab.lean`), whose W26 item is `Compiler.doneItems_of_run`.
The field `run` of `LoopLeft` (`DoneRunTotal`, asked in `FinRest.loop`) is gone: `nestOwn_of_m2`
proves it by `doneRunTotal_of_items` (no item left) from its own facts.

`full17_top`, `FinTabOK`, `Glue/Top17.lean` are unchanged.
-/

set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon AnnotSF FinMap Tarjan SccLoop

/-- **The baking half of `+ska-poke` at a reached state, with no hypothesis** (the `hS` of the
reach theorems at the top): `spRestReach_of_leaves` at `route17` on `spLeavesReach17_of`
(`BakeLinkAt` is a theorem, `Glue/BakeLeaf.lean`) and P17's `anaRegsGood_of_fast`. -/
theorem spRestReach17 : SpRestReach ArP :=
  spRestReach_of_leaves route17 (spLeavesReach17_of (anaRegsGood_of_fast envP rfl regFast_keeps_ok))

/-- **Where `fix` is asked by `full17_linked`**: at a state of `I17` (where `FinTabOK`
asks it), or at the state of a `UnaryRun` pair that is `PGood6` with `jets-hot = ~` (where the
field `cache` needs them: the state after `+scc-of`, or the mid state of a `%full`, whose table no
state of `I17` has yet; track K58, section 3). -/
def RunOr17 (st : PSt) : Prop :=
  I17 st ∨ ∃ b, UnaryRun ArP st b ∧ PGood6 OptTotal st ∧ st.hot = A 0

theorem runOr17_good {st : PSt} (h : RunOr17 st) : PGood6 OptTotal st := by
  rcases h with h | ⟨_, _, h, _⟩
  · exact h.2.good8.good7.good6
  · exact h

/-- **The field `fix` of `LinkedLeft` until track L8** (MODEL FACT, `FinTabOK.fix`, at `RunOr17` in
the place of `I17`): the final pass's data `F` is the table's, where the final pass reads it.  Track L3 (2026-12-07, a NARROWING): `Comp.FinOn`, so
the test `sof` is compared with the table's only at the arguments the soft run passes (`SofOn` at
`sofArgs ~ nm`), the rest of the environment as `EnvOn` asks, the ring at `b` when pessimized (the
clause that stood beside).  It compared `sof` at every argument (`EnvOn` against
`envOf .. (tabOf.sof ..)`), which with `FinRest.sofIs` and `loop.fdata` fails on the corpus
(`fix_gate_sof`; witness `checks/Glue/LeftModelSofCheck.lean`).
Track L8 (2026-12-08, a NARROWING of the top): no longer a field: at the intended data `F := finT` it is
the theorem `fixOK_finT` (`Glue/LeftModel.lean`: `fix_finT` with L1 from the invariants of the code
table, `finalStillT_tab`), and `finTabOK_of_left` takes it as `hfix`. -/
def FixOK (F : FinData) : Prop :=
  ∀ (st : PSt) b env nm ord pes, RunOr17 st → TabReach ArP st.long → F st b env nm ord pes →
    inlP st.long st.jets st.hot b = some nm ∧ tabOf.ord st.long st.hot b = ord ∧
    tabOf.pes st.long st.hot b = pes ∧
    Comp.FinOn env (envOf (codeNoun flagsOf st.long.code) (coleP st.jets) (tabOf.need st.long st.hot)
      (tabOf.sure st.long st.hot) (tabOf.sof st.long st.hot b)) nm b pes ∧
    ∀ c ∈ Comp.trapBells nm, Compiler.Reach st.long.code b c

/-- **`FinTabOK.optPill` is a THEOREM from the field `inFrag` and `hK`'s totality fields** (track T7;
the field `optPill` of `LinkedLeft` is gone since 2026-12-07): on every form of the no-ring reference at a reached table the pill's
`+optimize` returns the noun of `ArP.optimize` of it. -/
theorem optPill_of_inFrag {FM : MonoClassH} {FN : NaryClass} (hK : ClassLeavesH CSet libP FM FN)
    (hF : InFragOnH CSet ArP libP (noRingD (DOf tabOf)) snP (refN ArP (refS (DOf tabOf))) FM FN
      fun long jets hot => TrOf (Rd17 ArP) long jets hot ∧ TabReach ArP long) :
    ∀ long jets hot b m s, TabReach ArP long → InvB libP long → TrOf (Rd17 ArP) long jets hot →
      ref0 (DOf tabOf) long jets hot b m = some s →
      nock (C optBody (C s.toNoun optC)) optBody = some (ArP.optimize s).toNoun := by
  intro long jets hot b m s hX hI ht hs
  have hT := (refTotal_on (refSideMOnH_refDH hF) hK.totalMono hK.totalNary) long jets hot b m s hI ⟨ht, hX⟩ hs
  rw [← optP_eq]
  exact optP_optimizeP (optAnswers_of_total hT.2)

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.spRestReach17
open Formalization SkaModel Glue in
#check @Glue.RunOr17
open Formalization SkaModel Glue in
#check @Glue.dFix_of_fix
open Formalization SkaModel Glue in
#print axioms Glue.dFix_of_fix
open Formalization SkaModel Glue in
#print axioms Glue.full17_top
open Formalization SkaModel Glue in
#check @Glue.full17_top
open Formalization SkaModel Glue in
#print axioms Glue.optPill_of_inFrag
