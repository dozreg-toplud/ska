import proofs.generated.Link.SoftEmit.FirstFact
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
import proofs.Model.Ska.SccLoopSoftTry
import proofs.Link.Run.SoftCut
import proofs.Link.Run.SoftInto
import proofs.Link.Support.SecondFactTest
import proofs.Link.Run.SoftEmit
import proofs.Link.Restated.SoftCutGate
import proofs.Link.Restated.Bits
import proofs.Link.Restated.Enc
import proofs.Model.Ska.CompModel
import proofs.Link.Support.OnceNeedHasNone
import proofs.Link.Molds.PoleList
import proofs.Model.Ska.CompDirectM
import proofs.Link.Run.ForkNeed
import proofs.Link.Run.SoftWalk
import proofs.Link.Run.SoftWalkRe
import proofs.Model.Ska.SccLoopSoftFin
import proofs.Model.Ska.Opt
import proofs.Link.Molds.Op
import proofs.Link.Run.SoftFree
import proofs.Link.Run.RetsArm
import proofs.Model.Ska.CompRets
import proofs.Link.Run.SoftEmitArm
import proofs.Link.Molds.SoftCall
import proofs.Link.Run.SoftEmitGate
import proofs.Link.Molds.Sock
import proofs.Link.Molds.Soft
import proofs.Link.Molds.Jmp
import proofs.Link.Library.LookSet
import proofs.Link.Molds.Bell

/-
What the second-fact files of this table share: the imports, the options, and for each formula that an arm reads the equation
`formulaN_fold`, which folds the text of the formula into its name.  Written by the link script proofs/generated/tools/linkgen/secondfact.py
from the gate headers of the Hoon, the spec entries (linkgen/spec*.txt) and the first facts of the table (`FirstFact.lean`); do not edit.
Arms: s6/sure-at/$ s6/comp/$/soft-cut/$/^0/$ s6/comp/$/soft-cut/$ s6/gep/$ s6/need-to-ordered/$ s6/comp/$/need-has-none/$ s6/comp/$/flatten-need/$ s6/comp/$/emir/$ s6/comp/$/emit/$ s6/comp/$/need-ord-alloc-regs/$ s6/comp/$/mono-try-call/$/^0/$ s6/comp/$/mono-try-call/$ s6/comp/$/soft-try/$ s6/comp/$/soft-cons/$/^0/$ s6/comp/$/soft-cons/$ s6/comp/$/soft-walk-emit/$ s6/comp/$/soft-walks/$/^0/$ s6/comp/$/soft-walks/$ s6/comp/$/soft-axes/$/^0/$ s6/comp/$/soft-axes/$ s6/comp/$/soft-fits/$/^0/$/^0/$ s6/comp/$/soft-fits/$/^0/$ s6/comp/$/soft-fits/$ s7/jmp-regs/$ s7/get-regs/$ s6/comp/$/soft-free/$/^0/$/^0/$ s6/comp/$/soft-free/$/^0/$ s6/comp/$/soft-free/$ s6/rets-size/$ s6/comp/$/rets-regs/$/^0/$ s6/comp/$/rets-regs/$ s6/comp/$/rtls/$/^0/$ s6/comp/$/rtls/$ s6/comp/$/conv/$ s6/comp/$/soft-back/$ s6/comp/$/soft-emit/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^0/$ s6/comp/$/soft-emit/$/^4/$/^1/$ s6/comp/$/soft-emit/$/^4/$ s6/comp/$/soft-emit/$/^6/$ s6/comp/$/soft-emit/$/^7/$ s6/comp/$/soft-emit/$/^8/$ s6/comp/$/soft-emit/$.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.SoftEmit
open Nock SkaModel SkaModel.Comp Compiler

/-- The set type of the look sets: the instance `LS`. -/
abbrev S : Type := LS

theorem row43_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «row43/».row.k x) :
    minkR lib gul t x formula43 = nommG lib gul t x «row43/».nomm :=
  (show store.env «row43/».row.f = formula43 from bell43_formula) ▸ «row43/».runs_nomm lib gul t hx

theorem formula0_fold : (C (A 6) x705) = formula0 := rfl
theorem formula1_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 996)))) (C (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (A 0) (A 1006)) (C (A 0) (A 1007))))) (C (A 0) (A 254))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 996)))) x709))))))) = formula1 := rfl
theorem formula2_fold : (C (A 8) x711) = formula2 := rfl
theorem formula3_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) x715)) = formula3 := rfl
theorem formula4_fold : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x717))))) = formula4 := rfl
theorem formula43_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) x717))) = formula43 := rfl
theorem formula5_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) x718)))) = formula5 := rfl
theorem formula6_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C (C (C (A 0) (A 13)) (C (A 1) (A 0))) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) x721)))))))))) = formula6 := rfl
theorem formula7_fold : Pill.comp.emir.battery = formula7 := rfl
theorem formula8_fold : Pill.comp.emit.battery = formula8 := rfl
theorem formula9_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 1701736302) (A 0))) (C (A 0) (A 30))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1936287860)) (C (A 0) (A 12)))) (C Pill.comp.h519e5586835b (C (A 6) x729))))))) = formula9 := rfl
theorem formula10_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 510))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 504)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x741))))))) = formula10 := rfl
theorem formula11_fold : (C (A 8) (C (C (A 0) (A 54)) (C (A 8) (C (C (A 0) (A 119)) (C (A 8) (C (C (A 0) (A 122)) (C (A 8) (C x742 (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) = formula11 := rfl
theorem formula12_fold : (C (A 8) Pill.comp.hd82a2c215bb8) = formula12 := rfl
theorem formula13_fold : (C (A 8) x753) = formula13 := rfl
theorem formula14_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) x753)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula14 := rfl
theorem formula15_fold : (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 24540) (C (A 0) (A 7)))) Pill.comp.he9351d9f7bcd)) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 100)))) (C x754 (C (A 6) x761)))) (C (C (A 0) (A 13)) (C (A 0) (A 30)))))) = formula15 := rfl
theorem formula16_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (C (A 0) (A 29)) (C (A 0) (A 62))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x762)))))) = formula16 := rfl
theorem formula17_fold : (C (A 7) x763) = formula17 := rfl
theorem formula18_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 124)))) (C (C (A 11) (C (C (A 1851876717) (C (A 1) (A 2057427070488563480409969549402476))) (C (A 0) (A 0)))) (C (A 6) x766)))) = formula18 := rfl
theorem formula19_fold : x767 = formula19 := rfl
theorem formula20_fold : (C (A 8) x769) = formula20 := rfl
theorem formula21_fold : (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x769)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x772)))) = formula21 := rfl
theorem formula22_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) x769)) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x772))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula22 := rfl
theorem formula23_fold : (C (A 8) (C (C (A 9) (C (A 25030634) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 97710) (C (A 0) (A 131071)))))))) (C (A 0) (A 2)))))))) = formula23 := rfl
theorem formula24_fold : (C (A 6) x786) = formula24 := rfl
theorem formula25_fold : (C (A 8) (C (C (A 9) (C (A 195550) (C (A 0) (A 268435455)))) (C (A 9) (C (A 2) (C (A 10) x787))))) = formula25 := rfl
theorem formula26_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x793)))) = formula26 := rfl
theorem formula27_fold : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) x793))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula27 := rfl
theorem formula28_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) Pill.nha70461879b8f))) = formula28 := rfl
theorem formula29_fold : x795 = formula29 := rfl
theorem formula30_fold : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) x795) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula30 := rfl
theorem formula31_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 7107698)) (C (C (A 0) (A 6)) (C (A 0) (A 60)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1)))))))))))) = formula31 := rfl
theorem formula32_fold : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) x796))) = formula32 := rfl
theorem formula33_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 12)) (C (A 0) (A 54)))) (C (A 1) (A 0))) (C (A 0) (A 30))) (C (A 0) (A 0))))) (C (A 8) x801)))) = formula33 := rfl
theorem formula34_fold : (C (A 8) (C (C (A 0) (A 63487)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) x808)))) = formula34 := rfl
theorem formula35_fold : (C (A 6) x812) = formula35 := rfl
theorem formula36_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) x814)) = formula36 := rfl
theorem formula37_fold : (C (A 6) x817) = formula37 := rfl
theorem formula38_fold : (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.hf4ad0ec4c7b4))) = formula38 := rfl
theorem formula39_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (C (C (A 1) (A 7761773)) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) Pill.comp.hb7de75ab941a) (C (A 0) (A 0)))))))) = formula39 := rfl
theorem formula40_fold : (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 262143)))) Pill.comp.h33e37faac32a)) = formula40 := rfl
theorem formula41_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 4194302))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) x818)))))) = formula41 := rfl
theorem formula42_fold : (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 114687)))) (C (C (A 0) (A 30)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 382844) (C (A 0) (A 7)))) Pill.comp.h739c3c2c8e79)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) Pill.comp.h0be532520238)))))))) = formula42 := rfl
theorem formula4_fold_nested : (C (A 11) (C (C (A 1869440365) (C (A 1) (A 0))) formula43)) = formula4 := rfl
theorem formula14_fold_nested : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) formula13) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula14 := rfl
theorem formula21_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) formula20) (C (A 0) (A 1))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 7889260)) (C (A 0) (A 248)))) x772)))) = formula21 := rfl
theorem formula22_fold_nested : (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) formula21) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) = formula22 := rfl
theorem formula27_fold_nested : (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (C (A 0) (A 28)) (C (A 1) (A 0))) (C (A 8) (C (C (A 1) formula26) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula27 := rfl
theorem formula30_fold_nested : (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 5620) (C (A 0) (A 127)))) Pill.comp.hc5808a113229)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) formula29) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))) = formula30 := rfl

end Gen.SoftEmit
end Link
end Formalization
