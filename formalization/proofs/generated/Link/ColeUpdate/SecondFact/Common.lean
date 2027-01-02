import proofs.generated.Link.ColeUpdate.FirstFact
import proofs.Link.Support.SecondFactBase
import proofs.Link.Support.Molds
import proofs.Link.Support.MoldsGen
import proofs.Link.Support.StdLib
import proofs.Link.Support.SecondFactFold
import proofs.Link.Library.All
import proofs.Link.Support.ModelAux
import proofs.Model.Ska.CompTop
import proofs.Model.Ska.ShapeCollapse
import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CoerceSoft
import proofs.Model.Ska.CoerceLazy
import proofs.Link.Analysis.Axes
import proofs.Link.Hoon.Layer1
import proofs.Sound.Analysis.Sock
import proofs.Link.Support.OnceFolT
import proofs.Link.Analysis.Cole
import proofs.Link.Library.SockOpen
import proofs.Link.Analysis.ColeGate
import proofs.Link.Analysis.Ana
import proofs.Link.Analysis.PokeLinkCole
import proofs.Link.Analysis.ColeUpd
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Bell
import proofs.Link.Molds.Graph
import proofs.Link.State.Molds
import proofs.Link.Hoon.TreapKey

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s8/cole-match/$/^0/$/^0/$/^0/$ s8/cole-match/$/^0/$/^0/$ s8/cole-match/$/^0/$ s8/cole-match/$ s8/cole-put/$ s8/ska-cole-update/$/^0/$ s8/ska-cole-update/$ s8/ska-cole-restore/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.ColeUpdate
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row9_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row9/».row.k x) :
    minkR lib gul t x formula9 = nommG lib gul t x «row9/».nomm :=
  (show store.env «row9/».row.f = formula9 from bell9_formula) ▸ «row9/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x386))) = formula0 := rfl
theorem formula1_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) x392)))))) = formula1 := rfl
theorem formula2_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 246)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 6) Pill.nhbb97952808a1) (C (A 6) x393)))))))) = formula2 := rfl
theorem formula3_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) x394)))) = formula3 := rfl
theorem formula9_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 32767)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 238))) (C (A 0) (A 2)))))))) Pill.comp.h0a2180086881)) x394)) = formula9 := rfl
theorem formula4_fold : x395 = formula4 := rfl
theorem formula5_fold : (C (A 8) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 7738703080063069043))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 131071)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 7999))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)))) (C (A 8) x396))) = formula5 := rfl
theorem formula6_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) x398))) = formula6 := rfl
theorem formula7_fold : (C (A 7) (C (C (A 10) (C (C (A 799) (C (A 1) (C (A 0) (A 0)))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 798) (C (A 1) (A 0))) (C (A 0) (A 1)))) (C (A 8) x318))))) = formula7 := rfl
theorem formula3_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula9)) = formula3 := rfl

end Gen.ColeUpdate
end Link
end Formalization
