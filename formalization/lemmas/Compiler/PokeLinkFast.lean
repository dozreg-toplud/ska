import lemmas.Compiler.PokeLinkOtherModel
import lemmas.Compiler.PokeLinkTailJets
import lemmas.Compiler.ListMold
import lemmas.Compiler.OvumMold
import lemmas.Hoon.RollUni

/-!
# The `%fast` branch of the pill's `+poke` linked to `fastPokeP` (track P, README Gaps 23)

The cut (`tools/gen/fastcut.py`, by Hoon path): the branch `fsB` of `s2/poke/$` into its
pushes, `+ska-cole-restore` and `+dif-ju`, and the mold `ovum` on a `%fast` with the molds
it slams (`list`, `path`, `knot`, `sock`, `cape`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM FinMap

-- BEGIN gen fastcut
/-- the battery of the gate `+poke`, 1022 cells. -/
def fsPoke : Noun := armtab.«s2/poke/$».arm
/-- the arm `+ska-cole-restore`, 63 cells. -/
def crsArm : Noun := armtab.«s8/ska-cole-restore».arm
/-- the arm `+dif-ju`: the wet gate on `a`, 188 cells. -/
def djArm : Noun := armtab.«s8/dif-ju».arm
/-- the arm `ovum` of the validating core: the mold, 258 cells. -/
def omArm : Noun := armtab.«s4/ovum».arm
/-- the arm `+path` of layer 2: the mold, 44 cells. -/
def pathArm : Noun := armtab.«s15/path».arm
/-- the arm `+knot` of layer 2: the mold, 27 cells. -/
def knotArm : Noun := armtab.«s15/knot».arm
/-- the arm `+sock`: the mold, 47 cells. -/
def sockArm : Noun := armtab.«s11/sock».arm
/-- the arm `+cape`: the mold, 68 cells. -/
def capeArm : Noun := armtab.«s11/cape».arm
/-- the `%fast` branch, 288 cells: axis `510` of `fsPoke`. -/
def fsB : Noun := (slot? 510 fsPoke).getD (A 0)
/-- `=/ old core.jets.long-ska.state`, 1 cells: axis `6` of `fsB`. -/
def fsOld : Noun := (slot? 6 fsB).getD (A 0)
/-- `=/ reg ?:(reset.ovo *regs [root core batt arms ~]:jets..)`, 21 cells: axis `30` of `fsB`. -/
def fsReg : Noun := (slot? 30 fsB).getD (A 0)
/-- the branch past `reg`, 262 cells: axis `31` of `fsB`. -/
def fsT : Noun := (slot? 31 fsB).getD (A 0)
/-- the `+roll` of `p.ovo` with the gate of `+register-template`, 61 cells: axis `53` of `fsT`. -/
def fsRoll : Noun := (slot? 53 fsT).getD (A 0)
/-- the branch past the roll, 195 cells: axis `7` of `fsT`. -/
def fsU : Noun := (slot? 7 fsT).getD (A 0)
/-- the edit of `root core batt arms` of the jets from `reg`, 17 cells: axis `53` of `fsU`. -/
def fsEdit : Noun := (slot? 53 fsU).getD (A 0)
/-- `=/ cole call.cole.jets.long-ska.state`, 1 cells: axis `30` of `fsU`. -/
def fsCole : Noun := (slot? 30 fsU).getD (A 0)
/-- the branch past `cole`, 169 cells: axis `31` of `fsU`. -/
def fsV : Noun := (slot? 31 fsU).getD (A 0)
/-- `=. long-ska.state ?: reset.ovo ..`, 80 cells: axis `53` of `fsV`. -/
def fsLon : Noun := (slot? 53 fsV).getD (A 0)
/-- the four `=?` and `[~ ..poke]`, 83 cells: axis `7` of `fsV`. -/
def fsTail : Noun := (slot? 7 fsV).getD (A 0)
/-- the step gate, 48 cells: axis `507` of `fsRoll`. -/
def fsGate : Noun := (slot? 507 fsRoll).getD (A 0)
/-- the bunt of its sample, 19 cells: axis `30` of `fsGate`. -/
def fsBunt : Noun := (slot? 30 fsGate).getD (A 0)
/-- its battery: `(register-template pax tem ~ reg)`, 21 cells: axis `125` of `fsGate`. -/
def fsStep : Noun := (slot? 125 fsGate).getD (A 0)
/-- `(ska-cole-restore long-ska.state ~(key by jets-hot.state))`, 28 cells: axis `14` of `fsLon`. -/
def fsRest : Noun := (slot? 14 fsLon).getD (A 0)
/-- `long-ska.state(pend.jets ..)`, 48 cells: axis `15` of `fsLon`. -/
def fsElse : Noun := (slot? 15 fsLon).getD (A 0)
/-- `((uni-ju pend.jets..) ((dif-ju core.reg) old))`, 44 cells: axis `13` of `fsElse`. -/
def fsPend : Noun := (slot? 13 fsElse).getD (A 0)
/-- `(uni-ju pend.jets..)`, 12 cells: axis `6` of `fsPend`. -/
def fsUj : Noun := (slot? 6 fsPend).getD (A 0)
/-- `((dif-ju core.reg) old)`, 21 cells: axis `1015` of `fsPend`. -/
def fsDif : Noun := (slot? 1015 fsPend).getD (A 0)
/-- `!=(cole call.cole.jets.long-ska.state)`, 9 cells: axis `214` of `fsTail`. -/
def fsTest : Noun := (slot? 214 fsTail).getD (A 0)
/-- the battery of `+ska-cole-restore`, 45 cells: axis `29` of `crsArm`. -/
def crsBat : Noun := (slot? 29 crsArm).getD (A 0)
/-- the battery of the gate on `a`: the wet gate on `b`, 182 cells: axis `29` of `djArm`. -/
def djBatA : Noun := (slot? 29 djArm).getD (A 0)
/-- the battery of the gate on `b`, 176 cells: axis `29` of `djBatA`. -/
def djBatB : Noun := (slot? 29 djBatA).getD (A 0)
/-- the battery of the mold `ovum`, 250 cells: axis `29` of `omArm`. -/
def omBat : Noun := (slot? 29 omArm).getD (A 0)
/-- its `%full` branch, 15 cells: axis `54` of `omBat`. -/
def omFull : Noun := (slot? 54 omBat).getD (A 0)
/-- its `%jets` branch, 60 cells: axis `446` of `omBat`. -/
def omJets : Noun := (slot? 446 omBat).getD (A 0)
/-- its `%dire` branch, 43 cells: axis `3582` of `omBat`. -/
def omDire : Noun := (slot? 3582 omBat).getD (A 0)
/-- its `%fast` branch, 102 cells: axis `3583` of `omBat`. -/
def omFast : Noun := (slot? 3583 omBat).getD (A 0)
/-- the mold `?` on `reset`, 17 cells: axis `6` of `omFast`. -/
def omReset : Noun := (slot? 6 omFast).getD (A 0)
/-- the battery of the item mold `[pax=path =sock]`, 40 cells: axis `1015677` of `omFast`. -/
def omPair : Noun := (slot? 1015677 omFast).getD (A 0)
/-- the battery of the mold `path`, 38 cells: axis `29` of `pathArm`. -/
def pathBat : Noun := (slot? 29 pathArm).getD (A 0)
/-- the battery of the mold `knot`, 21 cells: axis `29` of `knotArm`. -/
def knotBat : Noun := (slot? 29 knotArm).getD (A 0)
/-- the battery of the mold `sock`, 40 cells: axis `29` of `sockArm`. -/
def sockBat : Noun := (slot? 29 sockArm).getD (A 0)
/-- the battery of the mold `cape`, 62 cells: axis `29` of `capeArm`. -/
def capeBat : Noun := (slot? 29 capeArm).getD (A 0)

theorem crsArm_eq : crsArm = (C (A 8) (C (C (A 1) (C (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (A 0))) (C (C (A 1) crsBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem djArm_eq : djArm = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) djBatA) (C (A 0) (A 1))))) := by kernel_rfl
theorem omArm_eq : omArm = (C (A 8) (C (C (A 1) (C (A 0x74736166) (C (A 0) (A 0)))) (C (C (A 1) omBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem pathArm_eq : pathArm = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) pathBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem knotArm_eq : knotArm = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) knotBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem sockArm_eq : sockArm = (C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) sockBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem capeArm_eq : capeArm = (C (A 8) (C (C (A 1) (A 1)) (C (C (A 1) capeBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem fsB_eq : fsB = (C (A 8) (C fsOld (C (A 8) (C fsReg fsT)))) := by kernel_rfl
theorem fsOld_eq : fsOld = (C (A 0) (A 4050)) := by kernel_rfl
theorem fsReg_eq : fsReg = (C (A 6) (C (C (A 0) (A 26)) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (C (A 7) (C (C (A 0) (A 2036)) (C (C (A 0) (A 2)) (C (C (A 0) (A 6)) (C (C (A 0) (A 14)) (C (C (A 0) (A 30)) (C (A 1) (A 0))))))))))) := by kernel_rfl
theorem fsT_eq : fsT = (C (A 7) (C (C (A 10) (C (C (A 2) fsRoll) (C (A 0) (A 1)))) fsU)) := by kernel_rfl
theorem fsRoll_eq : fsRoll = (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 123)) fsGate)) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fsU_eq : fsU = (C (A 7) (C (C (A 10) (C (C (A 4084) fsEdit) (C (A 0) (A 1)))) (C (A 8) (C fsCole fsV)))) := by kernel_rfl
theorem fsEdit_eq : fsEdit = (C (A 10) (C (C (A 30) (C (A 0) (A 46))) (C (A 10) (C (C (A 14) (C (A 0) (A 22))) (C (A 10) (C (C (A 6) (C (A 0) (A 10))) (C (A 10) (C (C (A 2) (C (A 0) (A 4))) (C (A 0) (A 4084)))))))))) := by kernel_rfl
theorem fsCole_eq : fsCole = (C (A 0) (A 0x3fd3e)) := by kernel_rfl
theorem fsV_eq : fsV = (C (A 7) (C (C (A 10) (C (C (A 4090) fsLon) (C (A 0) (A 1)))) fsTail)) := by kernel_rfl
theorem fsLon_eq : fsLon = (C (A 6) (C (C (A 0) (A 122)) (C fsRest fsElse))) := by kernel_rfl
theorem fsTail_eq : fsTail = (C (A 7) (C (C (A 10) (C (C (A 0x3fee) (C (A 6) (C fsTest (C (C (A 1) (A 0)) (C (A 0) (A 0x3fee)))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 0x7fde) (C (A 6) (C fsTest (C (C (A 1) (A 0)) (C (A 0) (A 0x7fde)))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 0x1ff7e) (C (A 6) (C fsTest (C (C (A 1) (A 0)) (C (A 0) (A 0x1ff7e)))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 0x1ff7f) (C (A 6) (C fsTest (C (C (A 1) (A 0)) (C (A 0) (A 0x1ff7f)))))) (C (A 0) (A 1)))) (C (C (A 1) (A 0)) (C (A 0) (A 127))))))))))) := by kernel_rfl
theorem fsGate_eq : fsGate = (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C fsBunt (C (C (A 1) fsStep) (C (A 0) (A 1))))))) := by kernel_rfl
theorem fsBunt_eq : fsBunt = (C (C (C (A 7) (C (C (A 9) (C (A 0x2fbe) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (C (A 0) (A 2))) := by kernel_rfl
theorem fsStep_eq : fsStep = (C (A 8) (C (C (A 9) (C (A 5503) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 57)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 29)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fsRest_eq : fsRest = (C (A 8) (C (C (A 9) (C (A 174) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8186)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 188) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3ff6))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fsElse_eq : fsElse = (C (A 10) (C (C (A 94) fsPend) (C (A 0) (A 4090)))) := by kernel_rfl
theorem fsPend_eq : fsPend = (C (A 8) (C fsUj (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) fsDif))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fsUj_eq : fsUj = (C (A 8) (C (C (A 9) (C (A 1404) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7fe9e))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fsDif_eq : fsDif = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 766) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fsTest_eq : fsTest = (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 0x7fd3e)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) := by kernel_rfl
theorem crsBat_eq : crsBat = (C (A 7) (C (C (A 10) (C (C (A 799) (C (A 1) (C (A 0) (A 0)))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 798) (C (A 1) (A 0))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 2746) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 188) (C (A 10) (C (C (A 6) (C (A 0) (A 230))) (C (A 0) (A 2)))))))))) (C (A 0) (A 29))))) (C (A 0) (A 2)))))))))))) := by kernel_rfl
theorem djBatA_eq : djBatA = (C (A 8) (C (C (A 0) (A 6)) (C (C (A 1) djBatB) (C (A 0) (A 1))))) := by kernel_rfl
theorem djBatB_eq : djBatB = (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 687) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 341) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 0) (A 8)) (C (A 0) (A 0))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 0) (A 9)) (C (A 0) (A 0)))))) (C (A 0) (A 6))) (C (C (A 1) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 254))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 175) (C (A 10) (C (C (A 6) (C (A 0) (A 121))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 61)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 125))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 248)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))))))))) (C (A 0) (A 1)))))))) (C (A 0) (A 2))))))))))))))) := by kernel_rfl
theorem omBat_eq : omBat = (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6c6c7566)) (C (A 0) (A 12)))) (C omFull (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x7374656a)) (C (A 0) (A 12)))) (C omJets (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x65726964)) (C (A 0) (A 12)))) (C omDire omFast))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem omFull_eq : omFull = (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x6c6c7566)))) (C (C (A 1) (A 0x6c6c7566)) (C (A 0) (A 0))))) (C (C (A 0) (A 26)) (C (C (A 0) (A 54)) (C (A 0) (A 55))))) := by kernel_rfl
theorem omJets_eq : omJets = (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x7374656a)))) (C (C (A 1) (A 0x7374656a)) (C (A 0) (A 0))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 383) (C (A 0) (A 127)))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 343) (C (A 0) (A 15)))))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) := by kernel_rfl
theorem omDire_eq : omDire = (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x65726964)))) (C (C (A 1) (A 0x65726964)) (C (A 0) (A 0))))) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 382) (C (A 0) (A 127)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 27)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 27)))) (C (C (A 1) (A 1)) (C (A 0) (A 0)))))))))) := by kernel_rfl
theorem omFast_eq : omFast = (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 1) (A 0x74736166)))) (C (C (A 1) (A 0x74736166)) (C (A 0) (A 0))))) (C omReset (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 1) (A 0)))) (C (C (A 1) omPair) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem omReset_eq : omReset = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 0) (A 0)))))))) := by kernel_rfl
theorem omPair_eq : omPair = (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 0x2fbe) (C (A 0) (A 0x3ffff)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 11) (C (A 0) (A 511)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem pathBat_eq : pathBat = (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 3)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 0xbefd) (C (A 0) (A 1))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem knotBat_eq : knotBat = (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (A 0) (A 0))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem sockBat_eq : sockBat = (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 0) (A 13))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 1) (A 0x64696f76)))) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem capeBat_eq : capeBat = (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 10) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (A 1) (A 1)) (C (A 0) (A 0))))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl

/-- the core of the molds `sock` and `cape`: axis `511` of `corLib`. -/
def vS11 : Noun := (slot? 511 corLib).getD (A 0)

theorem corLib_vS11 : slot? 511 corLib = some vS11 := by kernel_rfl
theorem corLib_layer1 : slot? 524287 corLib = some layer1 := by kernel_rfl
theorem ana_crsArm : slot? armtab.«s8/ska-cole-restore».cax ana = some crsArm := by kernel_rfl
theorem ana_djArm : slot? armtab.«s8/dif-ju».cax ana = some djArm := by kernel_rfl
theorem vcore_omArm : slot? armtab.«s4/ovum».cax vcore = some omArm := by kernel_rfl
theorem layer2_pathArm : slot? armtab.«s15/path».cax layer2 = some pathArm := by kernel_rfl
theorem layer2_knotArm : slot? armtab.«s15/knot».cax layer2 = some knotArm := by kernel_rfl
theorem vS11_sockArm : slot? armtab.«s11/sock».cax vS11 = some sockArm := by kernel_rfl
theorem vS11_capeArm : slot? armtab.«s11/cape».cax vS11 = some capeArm := by kernel_rfl
theorem bFast_fsB : bFast = fsB := by kernel_rfl
-- END gen fastcut

/-! ## The mold `ovum` on a `%fast` -/

section Molds
open Classical

/-- `f` is the mold of `Q`: the identity where `Q` holds, a crash elsewhere. -/
def MoldOf (Q : Noun → Prop) (f : Noun → Option Noun) : Prop := ∀ n, f n = if Q n then some n else none

/-- **The list mold over the mold of `Q` is the mold of `ListOf Q`.** -/
theorem listOf_mold {Q : Noun → Prop} {f : Noun → Option Noun} (hf : MoldOf Q f) :
    MoldOf (ListOf Q) fun n => (nounList? n).bind fun l => (l.mapM f).map (listNoun id) := by
  intro n
  induction n with
  | atom a =>
    by_cases h : a = 0
    · subst h; simp [nounList?, listNoun, ListOf]
    · simp [nounList?, ListOf, h]
  | cell h t _ ih =>
    simp only [nounList?, ListOf]
    cases e : nounList? t with
    | none =>
      simp only [e, Option.bind_none] at ih
      have ht : ¬ ListOf Q t := fun ht => by simp [ht] at ih
      simp [ht]
    | some l =>
      simp only [e, Option.bind_some] at ih
      simp only [Option.map_some, Option.bind_some, List.mapM_cons, hf h]
      by_cases hq : Q h
      · cases em : l.mapM f with
        | none =>
          rw [em] at ih
          have ht : ¬ ListOf Q t := fun ht => by simp [ht] at ih
          simp [hq, ht]
        | some l' =>
          rw [em] at ih
          by_cases ht : ListOf Q t
          · simp only [ht, if_true, Option.map_some, Option.some.injEq] at ih
            simp [hq, ht, listNoun, ih]
          · simp [ht] at ih
      · simp [hq]

/-- The mold `knot`: an atom. -/
theorem knotBat_run (n c : Noun) : nock (C knotBat (C n c)) knotBat = if AtomN n then some n else none := by
  conv => lhs; arg 2; rw [knotBat_eq]
  cases n <;> simp [nock_exec, AtomN]

/-- **The mold `path`**: a list of atoms. -/
theorem pathBat_run (n : Noun) : nock (C pathBat (C n layer2)) pathBat = if PathN n then some n else none := by
  have hm := mold_run knotBat (A 0) layer2 _ (fun h => knotBat_run h layer2) n
  have hl : ((nounList? n).bind fun l => (l.mapM fun h => if AtomN h then some h else none).map (listNoun id)) =
      if PathN n then some n else none :=
    listOf_mold (Q := AtomN) (f := fun h => if AtomN h then some h else none) (fun _ => rfl) n
  rw [hl] at hm
  conv => lhs; arg 2; rw [pathBat_eq]
  simp [nock_exec, layer2_layer1, layer1_list, list_arm_run, builder_run, layer2_knotArm, knotArm_eq, hm]

/-- **The mold `cape`**: `&`, `|`, or a cell of two capes. -/
theorem capeBat_run : ∀ n, nock (C capeBat (C n vS11)) capeBat = if CapeN n then some n else none
  | Noun.atom a => by
    conv => lhs; arg 2; rw [capeBat_eq]
    rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with rfl | rfl | ha
    · simp [nock_exec, CapeN]
    · simp [nock_exec, CapeN]
    · have h1 : ¬ (1 = a) := by omega
      have h0 : ¬ (0 = a) := by omega
      have h1' : ¬ (a = 1) := by omega
      have h0' : ¬ (a = 0) := by omega
      simp [nock_exec, CapeN, h0, h1, h0', h1']
  | Noun.cell h t => by
    have ih1 := capeBat_run h
    have ih2 := capeBat_run t
    conv => lhs; arg 2; rw [capeBat_eq]
    simp only [nock_exec, vS11_capeArm, capeArm_eq, Option.bind_some, ih1, ih2, CapeN]
    by_cases e1 : CapeN h <;> by_cases e2 : CapeN t <;> simp [e1, e2, nock_exec]

/-- **The mold `sock`**: `%void`, or a cape and any data. -/
theorem sockBat_run (n : Noun) : nock (C sockBat (C n vS11)) sockBat = if SockN n then some n else none := by
  conv => lhs; arg 2; rw [sockBat_eq]
  cases n with
  | atom a =>
    by_cases h : a = Tag.void
    · subst h; simp [nock_exec, SockN, Tag.void]
    · have h' : ¬ (a = 0x64696f76) := h
      have h'' : ¬ (0x64696f76 = a) := fun e => h e.symm
      simp [nock_exec, SockN, h, h', h'']
  | cell c d =>
    have hc := capeBat_run c
    simp only [nock_exec, vS11_capeArm, capeArm_eq, Option.bind_some, hc, SockN]
    by_cases e : CapeN c <;> simp [e, nock_exec]

/-- **The item mold `[pax=path =sock]`.** -/
theorem omPair_run (n : Noun) : nock (C omPair (C n corLib)) omPair = if FastItemN n then some n else none := by
  conv => lhs; arg 2; rw [omPair_eq]
  cases n with
  | atom a => simp [nock_exec, FastItemN]
  | cell x y =>
    have hp := pathBat_run x
    have hs := sockBat_run y
    simp only [nock_exec, corLib_hoon, layer2_pathArm, pathArm_eq, corLib_vS11, vS11_sockArm, sockArm_eq,
      Option.bind_some, hp, hs, FastItemN]
    by_cases e1 : PathN x <;> by_cases e2 : SockN y <;> simp [e1, e2, nock_exec]

/-- **The mold `ovum` on a `%fast` with a flag**: the ovum itself where `p` is a
`FastListN`, a crash elsewhere. -/
theorem omBat_fast (r : Bool) (p : Noun) :
    nock (C ovumBat (C (C (A Tag.fast) (C (flag r) p)) vcore)) ovumBat =
      if FastListN p then some (C (A Tag.fast) (C (flag r) p)) else none := by
  have hm := mold_run omPair (C (A 0) (C (A 1) (A 0))) corLib _ (fun h => omPair_run h) p
  have hl : ((nounList? p).bind fun l => (l.mapM fun h => if FastItemN h then some h else none).map (listNoun id)) =
      if FastListN p then some p else none :=
    listOf_mold (Q := FastItemN) (f := fun h => if FastItemN h then some h else none) (fun _ => rfl) p
  rw [hl] at hm
  have hb : ovumBat = omBat := by kernel_rfl
  rw [← corLib_vcore, hb]
  conv => lhs; arg 2; rw [omBat_eq]
  simp only [omFast_eq, omReset_eq]
  cases r <;> simp [nock_exec, flag, Tag.fast, Tag.full, Tag.jets, Tag.dire, corLib_layer1, layer1_list, list_arm_run,
    builder_run, hm] <;> split <;> simp [nock_exec]

end Molds

/-! ## The branch on the core written out -/

/-- The core with the state `[%0 lon hot cache]` over the library. -/
def fcr (b2 b6 lon hN cc : Noun) : Noun := C b2 (C b6 (C (C (A 0) (C lon (C hN cc))) corLib))

/-- The subject of the branch: the validated ovum, the battery, the ovum, the core. -/
def fsS (ovo ib b2 b6 lon hN cc : Noun) : Noun := C ovo (C ib (C ovo (fcr b2 b6 lon hN cc)))

/-- **`old` and `reg`**: the branch is `fsT` on `[reg old subject]`. -/
theorem fsB_run (rs : Bool) (p ib b2 b6 r1 r2 r3 r4 j5 lr hN cc : Noun) :
    nock (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 (C (C r1 (C r2 (C r3 (C r4 j5)))) lr) hN cc) fsB =
      nock (C (if rs then regsBunt else C r1 (C r2 (C r3 (C r4 (A 0)))))
        (C r2 (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 (C (C r1 (C r2 (C r3 (C r4 j5)))) lr) hN cc))) fsT := by
  rw [fsB_eq]
  cases rs <;> simp [nock_exec, fsOld_eq, fsReg_eq, fsS, fcr, flag, regsBunt]

/-- The step of the roll on an item: `+register-template pax tem ~` on `[pax tem]`, a crash
on an atom. -/
noncomputable def fastStepO (x acc : Noun) : Option Noun :=
  match x with
  | Noun.cell pax tem => registerTemplateP pax tem (A 0) acc
  | Noun.atom _ => none

theorem fastRollO_foldlM : ∀ (l : List Noun) (reg : Noun),
    fastRollO reg l = l.foldlM (fun acc x => fastStepO x acc) reg
  | [], _ => rfl
  | x :: t, reg => by
    cases x with
    | atom a => simp [fastRollO, fastStepO]
    | cell pax tem =>
      rw [List.foldlM_cons]
      show (registerTemplateP pax tem (A 0) reg).bind (fun r => fastRollO r t) =
        (registerTemplateP pax tem (A 0) reg) >>= fun b => List.foldlM (fun acc x => fastStepO x acc) b t
      cases registerTemplateP pax tem (A 0) reg with
      | none => rfl
      | some r => exact fastRollO_foldlM t r

/-- **Two slams of the gate that an arm builds from the same core evaluate alike** (the
pill's `[8 [9 k 0 x] 9 2 10 [6 F] 0 2]` and a read-back call of the same arm). -/
theorem slam_eval {s t F G : Noun} (k x y : Nat) (hx : slot? x s = slot? y t)
    (hF : ∀ g, nock (C g s) F = nock (C g t) G) :
    nock s (C (A 8) (C (C (A 9) (C (A k) (C (A 0) (A x)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) F) (C (A 0) (A 2)))))))) =
      nock t (C (A 8) (C (C (A 9) (C (A k) (C (A 0) (A y)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) G) (C (A 0) (A 2)))))))) := by
  simp only [nock_exec, hx, hF]

set_option maxHeartbeats 2000000 in
/-- **The step gate of the roll is `fastStepO`**: its call `[9 cax ..]` into `ana` and the
read-back `registerTemplateP` evaluate alike. -/
theorem fsStep_run (x acc S2 : Noun) (hA : slot? 0x3fff S2 = some ana) :
    nock (C fsStep (C (C x acc) S2)) fsStep = fastStepO x acc := by
  conv => lhs; arg 2; rw [fsStep_eq]
  cases x with
  | atom a => simp [nock_exec, fastStepO]
  | cell pax tem =>
    unfold fastStepO registerTemplateP gateSlamCall
    exact slam_eval _ _ _ (by simp [nock_exec, hA]) (fun g => by simp [nock_exec])

/-- The bunt of the step gate's sample: `[[~ [| ~]] reg]`. -/
theorem fsBunt_run (S2 reg : Noun) (hL : slot? 0x3ffffff S2 = some layer2) (hS : slot? 0x1ffff S2 = some vS11)
    (h2 : slot? 2 S2 = some reg) : nock S2 fsBunt = some (C (C (A 0) (C (A 1) (A 0))) reg) := by
  have hp : nock (C pathBat (C (A 0) layer2)) pathBat = some (A 0) := by
    rw [pathBat_run]; simp [PathN, ListOf]
  have hs : nock (C sockBat (C (C (A 1) (A 0)) vS11)) sockBat = some (C (A 1) (A 0)) := by
    rw [sockBat_run]; simp [SockN, CapeN]
  rw [fsBunt_eq]
  simp [nock_exec, hL, hS, h2, layer2_pathArm, pathArm_eq, vS11_sockArm, sockArm_eq, hp, hs]

set_option maxHeartbeats 2000000 in
/-- **The roll** of the list `p` with the step gate, from `reg`: `fastRollO`. -/
theorem fsRoll_run (S2 reg : Noun) (l : List Noun) (hA : slot? 0x3fff S2 = some ana)
    (hL : slot? 0x3ffffff S2 = some layer2) (hS : slot? 0x1ffff S2 = some vS11) (h2 : slot? 2 S2 = some reg)
    (hp : slot? 59 S2 = some (listN l)) :
    nock S2 fsRoll = fastRollO reg l := by
  have hb := fsBunt_run S2 reg hL hS h2
  have hr := roll_gate_M layer2 fsStep (C (A 0) (C (A 1) (A 0))) reg S2 fastStepO l
    (fun x _ acc => fsStep_run x acc S2 hA)
  rw [fsRoll_eq, fastRollO_foldlM]
  simp [nock_exec, hL, roll.arm_at, roll_arm, fsGate_eq, hb, hr, hp]

/-- **The roll on the subject of the branch**: `fsU` on the rolled `reg`. -/
theorem fsT_run (rs : Bool) (p ib b2 b6 lon hN cc reg r2 : Noun) (l : List Noun) (hp : p = listN l) :
    nock (C reg (C r2 (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 lon hN cc))) fsT =
      (fastRollO reg l).bind fun reg' =>
        nock (C reg' (C r2 (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 lon hN cc))) fsU := by
  have hR := fsRoll_run (C reg (C r2 (fsS (C (A Tag.fast) (C (flag rs) p)) ib b2 b6 lon hN cc))) reg l
    (by simp [fsS, fcr, nock_exec]) (by simp [fsS, fcr, nock_exec])
    (by simp [fsS, fcr, nock_exec, vS11]) (by simp [nock_exec]) (by simp [fsS, hp, nock_exec])
  rw [fsT_eq]
  simp only [nock_exec, hR]
  cases fastRollO reg l <;> simp [nock_exec]

/-- **The edit of the jets from `reg` and the push of `cole`.** -/
theorem fsU_run (ovo ib b2 b6 lr hN cc r2 r1 r2' r3 r4 pd ca bk ro co ba ar nw : Noun) :
    nock (C (C ro (C co (C ba (C ar nw)))) (C r2 (fsS ovo ib b2 b6
      (C (C r1 (C r2' (C r3 (C r4 (C pd (C ca bk)))))) lr) hN cc))) fsU =
      nock (C ca (C (C ro (C co (C ba (C ar nw)))) (C r2 (fsS ovo ib b2 b6
        (C (C ro (C co (C ba (C ar (C pd (C ca bk)))))) lr) hN cc)))) fsV := by
  rw [fsU_eq]
  simp [nock_exec, fsEdit_eq, fsCole_eq, fsS, fcr]

/-- **The new `long-ska` written back**: `fsTail` on the core with it. -/
theorem fsV_run (ca reg r2 ovo ib b2 b6 lon hN cc : Noun) :
    nock (C ca (C reg (C r2 (fsS ovo ib b2 b6 lon hN cc)))) fsV =
      (nock (C ca (C reg (C r2 (fsS ovo ib b2 b6 lon hN cc)))) fsLon).bind fun lon' =>
        nock (C ca (C reg (C r2 (fsS ovo ib b2 b6 lon' hN cc)))) fsTail := by
  rw [fsV_eq]
  simp only [nock_exec]
  cases nock (C ca (C reg (C r2 (fsS ovo ib b2 b6 lon hN cc)))) fsLon <;> simp [nock_exec, fsS, fcr]

/-- The cache after the four `=?`: kept when `call` did not change, else `nary mono inl
sure` emptied. -/
def fsCache (ca ca' : Noun) (cc : Noun) : Noun :=
  match cc with
  | Noun.cell _ (Noun.cell _ (Noun.cell sc (Noun.cell _ _))) =>
    if ca = ca' then cc else C (A 0) (C (A 0) (C sc (C (A 0) (A 0))))
  | _ => cc

/-- **The four `=?` and `[~ ..poke]`.** -/
theorem fsTail_run (ca0 reg r2 ovo ib b2 b6 ro co ba ar pd ca bk lr hN na mo sc il su : Noun) :
    nock (C ca0 (C reg (C r2 (fsS ovo ib b2 b6 (C (C ro (C co (C ba (C ar (C pd (C ca bk)))))) lr) hN
      (C na (C mo (C sc (C il su)))))))) fsTail =
      some (C (A 0) (fcr b2 b6 (C (C ro (C co (C ba (C ar (C pd (C ca bk)))))) lr) hN
        (fsCache ca0 ca (C na (C mo (C sc (C il su))))))) := by
  rw [fsTail_eq]
  by_cases h : ca0 = ca
  · subst h; simp [nock_exec, fsTest_eq, fsS, fcr, fsCache, eqCode]
  · simp [nock_exec, fsTest_eq, fsS, fcr, fsCache, eqCode, h]

end Compiler
end Formalization
