import proofs.generated.Link.Forms.FirstFact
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
import proofs.Link.Compile.Forms
import proofs.Model.Ska.Rets
import proofs.Sound.Rets.FormFacts
import proofs.Link.Compile.Callee
import proofs.Link.Compile.RetsSccLib
import proofs.Link.Molds.Nomm
import proofs.Link.Hoon.TreapKey
import proofs.Link.Molds.Bell
import proofs.Link.State.Molds

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/form-meet/$ s6/form-slot/$ s6/form-edit/$ s6/form-cap/$ s6/form-rets/$ s6/rets-form/$ s6/rets-size/$ s6/rets-trim/$ s6/form-know/$ s6/form-test/$ s6/form-of/$/^0/$ s6/form-of/$ s6/nomm-callees/$/^0/$ s6/nomm-callees/$ s6/scc-of/$@hit s6/rets-scc/$/^1/$ s6/rets-scc/$/^2/$ s6/rets-scc/$/^3/$/^1/$ s6/rets-scc/$/^3/$/^0/$ s6/rets-scc/$/^3/$ s6/rets-scc/$/^0/$/^0/$ s6/rets-scc/$/^0/$ s6/rets-scc/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Forms
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem formula0_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 6) x524))))))) = formula0 := rfl
theorem formula1_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 13)))) (C (C (A 1) (A 7368564)) (C (A 6) x526))))))) = formula1 := rfl
theorem formula2_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 0) (A 26)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 97)) (C (A 0) (A 27)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 27))))))) (C (C (A 1) (A 7368564)) (C (A 8) x528))))))) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C Pill.nhc636118663aa (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 107)) (C (A 0) (A 24)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (A 1) (A 6647407)) (C (A 8) (C Pill.nhe0b5ec08b45a (C (A 8) x529)))))))))))) = formula3 := rfl
theorem formula4_fold : (C (A 6) x530) = formula4 := rfl
theorem formula5_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 6647407)) Pill.nhdd3d393253e3))) = formula5 := rfl
theorem formula6_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f))) = formula6 := rfl
theorem formula7_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x532)))) = formula7 := rfl
theorem formula8_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7368564)) (C (A 0) (A 26)))) (C (C (A 1) (A 7368564)) (C (A 6) x537)))) = formula8 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 6) x538) (C (C (C (A 8) (C (C (A 9) (C (A 89940) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (C (A 0) (A 29)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 13))) (C (C (A 0) (A 13)) (C (A 0) (A 13)))))) = formula9 := rfl
theorem formula10_fold : (C (A 6) x541) = formula10 := rfl
theorem formula11_fold : (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 6) x541)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))) = formula11 := rfl
theorem formula12_fold : (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542))))))))) = formula12 := rfl
theorem formula13_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) (C (A 6) (C Pill.nhe5558cbc3f39 (C Pill.nh94cf20715145 (C (A 6) (C Pill.nh0131720f9ff1 (C (C (A 0) (A 6)) (C (A 6) (C Pill.nhaf48f8ce9108 (C (C (A 0) (A 6)) x542)))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 262143)))) Pill.nh54e99c6896a2)) Pill.comp.h9ec1dc9ce37c)) (C (A 6) (C Pill.comp.hea6e60cb1a1d (C (C (A 8) x546) (C (C (A 0) (A 5)) (C (A 0) (A 59)))))))) = formula14 := rfl
theorem formula45_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 14)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 4194303)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) Pill.comp.h9ec1dc9ce37c)) x126))))) = formula45 := rfl
theorem formula46_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 8) (C Pill.nhda92f6e5656d (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) x498)))) (C (A 0) (A 2)))))))) (C (A 0) (A 31)))))))) = formula46 := rfl
theorem formula47_fold : (C (A 8) (C (C (A 8) (C Pill.nh00482bf2b034 (C (A 6) (C (C (A 8) (C x207 Pill.comp.hfccb6ab58cc1)) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) Pill.comp.hbc3df32630ef)) = formula47 := rfl
theorem formula15_fold : (C (A 6) (C (C (A 6) x547) (C (C (A 0) (A 13)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x548)))))) = formula15 := rfl
theorem formula22_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C Pill.nhba470cdef286 (C (A 6) (C x549 (C (C (A 0) (A 119)) (C (A 7) Pill.nh64f701e5c1e2)))))))) = formula22 := rfl
theorem formula16_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x556))) = formula16 := rfl
theorem formula24_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x552))) = formula24 := rfl
theorem formula17_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 92) (C (A 0) (A 2097151)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) x557) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2))))) = formula17 := rfl
theorem formula18_fold : (C (A 6) (C Pill.nh194d7371d45e (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 1) (A 6647407)))) (C (A 1) (A 0))))) = formula18 := rfl
theorem formula19_fold : (C (A 6) x561) = formula19 := rfl
theorem formula20_fold : (C (C (A 0) (A 6)) (C (A 8) x563)) = formula20 := rfl
theorem formula21_fold : (C (A 8) x567) = formula21 := rfl
theorem formula11_fold_nested : (C (A 7) (C (C (A 8) (C (C (A 1) formula10) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 2)))) = formula11 := rfl
theorem formula13_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula12) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula13 := rfl

end Gen.Forms
end Link
end Formalization
