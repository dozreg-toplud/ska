import lemmas.Link.Mono.Top
import lemmas.Link.Mono.RunOfGate
import lemmas.Link.Drv.PartsOfGate

/-! # The top from the two gates of `+run` (track PIL, run fourteen, 2026-12-24)

**`fullTop_of_gates : RunGateStmt D fRun fCn → RunGateStmtM DM fRunM fCnM → (four equalities of formulas) → (the
two `den` facts at the doors) → Ska.Full`**: the top `fullTopI : NaryPartsAtL → MonoRunL → Ska.Full`
(`lemmas/Link/Mono/Top.lean`) with its two hypotheses paid by `naryPartsAtL_of_gate`
(`lemmas/Link/Drv/PartsOfGate.lean`) and `monoRunL_of_gate` (`lemmas/Link/Mono/RunOfGate.lean`, track RUM).

Every hypothesis is in the form the generated table of the trap of `+run` gives it (the table is outside the local
audit set, so nothing of it is imported here):

* `H`, `HM`: the gate of `+run` at `mono` `|` and at `mono` `&`, the generated theorems of the entries
  `'s6/comp/$/run/$'` and `'s6/comp/$/run/$@M'`, at `D := den st CTX` of the table and at the table's own formulas;
* `hfR`, `hfC`, `hfRM`, `hfCM`: the table's formulas are the formula of the gate of `+run:comp` on the pill
  (`runFol`) and the formula of the gate of `+callee-need` of the committed table `Cnd` (`kernel_rfl` over the
  table);
* `hD`, `hDM`: the `den` of each gate's context at the door of `comp` with the first `gen` (`den_fit` over the
  table; the gate's bell knows the `gen` of the door as a constant, so the fact is asked at `gen0` only).

**`fullTop_at_gates`**: the same with the formulas fixed at `runFol` and `Gen.Cnd.fol1` (the form of
`monoRunL_of_gate`).

So what is left for `lemmas/Link/Heavy/` is ONE application of one of the two.  Nothing is proved here beyond the
composition. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Pill
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.SkaModel.Top
open Formalization.Link.Gate

/-- **`Ska.Full` from the two gates of `+run`**, the equalities of the table's formulas and the `den` of each
gate's context at its door. -/
theorem fullTop_of_gates {D DM : Noun → Prop} {fRun fCn fRunM fCnM : Noun}
    (H : RunGateStmt D fRun fCn) (HM : RunGateStmtM DM fRunM fCnM)
    (hfR : runFol = fRun) (hfC : Gen.Cnd.fol1 = fCn) (hfRM : runFol = fRunM) (hfCM : Gen.Cnd.fol1 = fCnM)
    (hD : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN))
    (hDM : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      DM (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN)) :
    Ska.Full := by
  subst hfRM hfCM
  exact fullTopI (naryPartsAtL_of_gate H hfR hfC hD) (monoRunL_of_gate HM hDM)

/-- **`Ska.Full` from the two gates of `+run` stated at the pill's formulas** (`runFol`, `Gen.Cnd.fol1`). -/
theorem fullTop_at_gates {D DM : Noun → Prop}
    (H : RunGateStmt D runFol Gen.Cnd.fol1) (HM : RunGateStmtM DM runFol Gen.Cnd.fol1)
    (hD : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      D (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN))
    (hDM : ∀ (s : SX) (scN pend mlN bN : Noun) (c : CacheX),
      DM (memDoorK (genSfNoun (GenSf.ofGen gen0) (Frame.cacheNoun c) (A 0)) scN (lsX s pend) (A 0) mlN bN)) :
    Ska.Full :=
  fullTop_of_gates H HM rfl rfl rfl rfl hD hDM

end Formalization.Link

#print axioms Formalization.Link.fullTop_of_gates
#print axioms Formalization.Link.fullTop_at_gates
