import proofs.Link.Analysis.SkaCallgraph

/-!
# The cut of the pill's `+register-fast` (`proofs/generated/tools/gen/rfcut.py`)

```hoon
++  register-fast
  |=  [clue=sock prod=sock reg=regs]
  ^-  [miss=? =regs]
  =/  gen  [miss=| reg]
  ?:  |(?=(%void clue) ?=(%void prod))  gen
  ?.  (all:ca cape.clue)  (print)  gen                         rfAllClue, rfPrLostClue
  =/  clue=*  data.clue
  ?.  ?=([name=$@(@tas [@tas @]) dad=^ *] clue)  (print)  gen   rfClueT, rfPrBadClue
  =/  label=term  ?@(name.clue name.clue (cat 3 -.name.clue (scot %ud +.name.clue)))
                                                               rfLabel
  ?.  ((sane %tas) label)  (print)  gen                        rfSane, rfPrInsane
  ?~  parent=(fast-parent dad.clue)  (print)  gen              rfParent, rfPrParent
  ?~  u.parent  (the root registration)                        rfRoot
  (the child registration)                                     rfChild
    ..  |-  (past-loop)                                        rfL1
          |-  (sock-loop)                                      rfL2
```

The battery of the gate (`rfBat`, `rfBat_pill`: it is `register_fast.battery`) is cut into
its tests and calls; each of the twelve prints `%-  (print-ska n |.(..))  gen` is a part
written as `psF X n t g` (`proofs/Link/Analysis/SkaCallgraph.lean`), so `ps_run` runs it: it returns what
`g` returns and never runs the trap `t` (kept whole: it quotes types).  The two loops are the
traps `rfL1` (`past-loop`, on the list `past`) and `rfL2` (`sock-loop`, on the list `socks`).
-/

namespace Formalization
namespace Compiler

open Nock Pill

-- BEGIN gen rfcut
/-- the arm `+register-fast`: its gate, 1058554 cells. -/
def rfArm : Noun := armtab.«s8/register-fast».arm
/-- the arm `fast-parent`: its gate, 190 cells. -/
def fpArm : Noun := armtab.«s8/fast-parent».arm
/-- the arm `safe`: its gate, 347 cells. -/
def sfeArm : Noun := armtab.«s8/safe».arm
/-- the arm `sane` of layer 4: its gate on `a=@ta`, 699 cells. -/
def snaArm : Noun := armtab.«s13/sane».arm
/-- the arm `scot` of layer 4: its gate, 34 cells. -/
def scotArm : Noun := armtab.«s13/scot».arm
/-- the battery of the gate, 1058530 cells: axis `109` of `rfArm`. -/
def rfBat : Noun := (slot? 109 rfArm).getD (A 0)
/-- `(all:ca cape.clue)`, 17 cells: axis `254` of `rfBat`. -/
def rfAllClue : Noun := (slot? 254 rfBat).getD (A 0)
/-- `?=([name=$@(@tas [@tas @]) dad=^ *] clue)`, 53 cells: axis `8174` of `rfBat`. -/
def rfClueT : Noun := (slot? 8174 rfBat).getD (A 0)
/-- the label: `name.clue`, or `(cat 3 -.name.clue (scot %ud +.name.clue))`, 49 cells: axis `65402` of `rfBat`. -/
def rfLabel : Noun := (slot? 65402 rfBat).getD (A 0)
/-- `((sane %tas) label)`, 24 cells: axis `261614` of `rfBat`. -/
def rfSane : Noun := (slot? 261614 rfBat).getD (A 0)
/-- `(fast-parent dad.clue)`, 12 cells: axis `2092922` of `rfBat`. -/
def rfParent : Noun := (slot? 2092922 rfBat).getD (A 0)
/-- the root registration, 117606 cells: axis `133947134` of `rfBat`. -/
def rfRoot : Noun := (slot? 133947134 rfBat).getD (A 0)
/-- the child registration, 705613 cells: axis `133947135` of `rfBat`. -/
def rfChild : Noun := (slot? 133947135 rfBat).getD (A 0)
/-- the print `fast-bad-clue-parent`, 117520 cells: axis `16743390` of `rfBat`. -/
def rfPrParent : Noun := (slot? 16743390 rfBat).getD (A 0)
/-- the print `fast-insane-label`, 117520 cells: axis `523231` of `rfBat`. -/
def rfPrInsane : Noun := (slot? 523231 rfBat).getD (A 0)
/-- the print `fast-bad-clue`, 30 cells: axis `16351` of `rfBat`. -/
def rfPrBadClue : Noun := (slot? 16351 rfBat).getD (A 0)
/-- the print `fast-lost-clue`, 30 cells: axis `511` of `rfBat`. -/
def rfPrLostClue : Noun := (slot? 511 rfBat).getD (A 0)
/-- `(all:ca cape.prod)`, 17 cells: axis `6` of `rfRoot`. -/
def rfAllProd : Noun := (slot? 6 rfRoot).getD (A 0)
/-- `(register-template ~[label] prod clue +.gen)`, 23 cells: axis `237` of `rfRoot`. -/
def rfRtRoot : Noun := (slot? 237 rfRoot).getD (A 0)
/-- the print `fast-atom-root`, 117520 cells: axis `119` of `rfRoot`. -/
def rfPrAtomRoot : Noun := (slot? 119 rfRoot).getD (A 0)
/-- the print `fast-lost-root`, 30 cells: axis `15` of `rfRoot`. -/
def rfPrLostRoot : Noun := (slot? 15 rfRoot).getD (A 0)
/-- `&((gth axis 1) =(3 (cap axis)))`, 41 cells: axis `30` of `rfChild`. -/
def rfAxT : Noun := (slot? 30 rfChild).getD (A 0)
/-- `(pull:so prod 2)`, 22 cells: axis `250` of `rfChild`. -/
def rfBattF : Noun := (slot? 250 rfChild).getD (A 0)
/-- `&(?=(^ batt) (all:ca cape.batt))`, 28 cells: axis `1006` of `rfChild`. -/
def rfBattT : Noun := (slot? 1006 rfChild).getD (A 0)
/-- `(pull:so prod axis)`, 19 cells: axis `64474` of `rfChild`. -/
def rfFore : Noun := (slot? 64474 rfChild).getD (A 0)
/-- `past`: `+tap:in` of the parents found in `root` and `batt`, 189 cells: axis `2063226` of `rfChild`. -/
def rfPast : Noun := (slot? 2063226 rfChild).getD (A 0)
/-- the battery of `past-loop`, 352710 cells: axis `16505821` of `rfChild`. -/
def rfL1 : Noun := (slot? 16505821 rfChild).getD (A 0)
/-- the print `fast-atom-batt`, 117526 cells: axis `16119` of `rfChild`. -/
def rfPrAtomBatt : Noun := (slot? 16119 rfChild).getD (A 0)
/-- the print `fast-lost-batt`, 117520 cells: axis `2015` of `rfChild`. -/
def rfPrLostBatt : Noun := (slot? 2015 rfChild).getD (A 0)
/-- the print `fast-weird-axis`, 117526 cells: axis `63` of `rfChild`. -/
def rfPrWeird : Noun := (slot? 63 rfChild).getD (A 0)
/-- `?.  (~(has by root.gen) data.fore)  ~  ?.  (all:ca cape.fore)  ~  (~(get ju root.gen) data.fore)`, 67 cells: axis `2080247` of `rfPast`. -/
def rfPastA : Noun := (slot? 2080247 rfPast).getD (A 0)
/-- the parents in `batt.gen`: `(~(get ju batt.gen) data.batt-fore)` of `(pull:so fore 2)`, 83 cells: axis `520183` of `rfPast`. -/
def rfPastB : Noun := (slot? 520183 rfPast).getD (A 0)
/-- the print `missed-parent`, on `gen(miss &)`, 117527 cells: axis `62` of `rfL1`. -/
def rfPrMissParent : Noun := (slot? 62 rfL1).getD (A 0)
/-- `socks`: `+tap:in` of the socks of `core` at the parent path, 35 cells: axis `1022` of `rfL1`. -/
def rfSocks : Noun := (slot? 1022 rfL1).getD (A 0)
/-- the battery of `sock-loop`, 235125 cells: axis `8189` of `rfL1`. -/
def rfL2 : Noun := (slot? 8189 rfL1).getD (A 0)
/-- the print `missed-path`, on `past-loop(past t.past)`, 117529 cells: axis `62` of `rfL2`. -/
def rfPrMissPath : Noun := (slot? 62 rfL2).getD (A 0)
/-- `(huge:so i.socks fore)`, 19 cells: axis `254` of `rfL2`. -/
def rfHuge : Noun := (slot? 254 rfL2).getD (A 0)
/-- `(darn:so [[& |] data.batt ~] axis i.socks)`, 29 cells: axis `2042` of `rfL2`. -/
def rfDarn : Noun := (slot? 2042 rfL2).getD (A 0)
/-- the print `matched`, on `[miss.gen (register-template pax template clue +.gen)]`, 117526 cells: axis `2043` of `rfL2`. -/
def rfPrMatched : Noun := (slot? 2043 rfL2).getD (A 0)
/-- the trap of `rfPrLostClue`, 1 cells: axis `28605` of `rfPrLostClue`. -/
def rfTrLostClue : Noun := (slot? 28605 rfPrLostClue).getD (A 0)
/-- the trap of `rfPrBadClue`, 1 cells: axis `28605` of `rfPrBadClue`. -/
def rfTrBadClue : Noun := (slot? 28605 rfPrBadClue).getD (A 0)
/-- the trap of `rfPrInsane`, 117491 cells: axis `28605` of `rfPrInsane`. -/
def rfTrInsane : Noun := (slot? 28605 rfPrInsane).getD (A 0)
/-- the trap of `rfPrParent`, 117491 cells: axis `28605` of `rfPrParent`. -/
def rfTrParent : Noun := (slot? 28605 rfPrParent).getD (A 0)
/-- the trap of `rfPrLostRoot`, 1 cells: axis `28605` of `rfPrLostRoot`. -/
def rfTrLostRoot : Noun := (slot? 28605 rfPrLostRoot).getD (A 0)
/-- the trap of `rfPrAtomRoot`, 117491 cells: axis `28605` of `rfPrAtomRoot`. -/
def rfTrAtomRoot : Noun := (slot? 28605 rfPrAtomRoot).getD (A 0)
/-- the trap of `rfPrWeird`, 117497 cells: axis `28605` of `rfPrWeird`. -/
def rfTrWeird : Noun := (slot? 28605 rfPrWeird).getD (A 0)
/-- the trap of `rfPrLostBatt`, 117491 cells: axis `28605` of `rfPrLostBatt`. -/
def rfTrLostBatt : Noun := (slot? 28605 rfPrLostBatt).getD (A 0)
/-- the trap of `rfPrAtomBatt`, 117497 cells: axis `28605` of `rfPrAtomBatt`. -/
def rfTrAtomBatt : Noun := (slot? 28605 rfPrAtomBatt).getD (A 0)
/-- the trap of `rfPrMissParent`, 117491 cells: axis `28605` of `rfPrMissParent`. -/
def rfTrMissParent : Noun := (slot? 28605 rfPrMissParent).getD (A 0)
/-- the trap of `rfPrMissPath`, 117491 cells: axis `28605` of `rfPrMissPath`. -/
def rfTrMissPath : Noun := (slot? 28605 rfPrMissPath).getD (A 0)
/-- the trap of `rfPrMatched`, 117475 cells: axis `28605` of `rfPrMatched`. -/
def rfTrMatched : Noun := (slot? 28605 rfPrMatched).getD (A 0)
/-- `(register-template pax template clue +.gen)` in `rfPrMatched`, 18 cells. -/
def rfRtChild : Noun := (C (A 8) (C (C (A 9) (C (A 0x2aeb) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 62)) (C (C (A 0) (A 6)) (C (C (A 0) (A 0x3ffe)) (C (A 0) (A 0xfffd)))))) (C (A 0) (A 2))))))))
/-- the battery of `fast-parent`, 183 cells: axis `29` of `fpArm`. -/
def fpBat : Noun := (slot? 29 fpArm).getD (A 0)
/-- the battery of `safe`, 340 cells: axis `29` of `sfeArm`. -/
def sfeBat : Noun := (slot? 29 sfeArm).getD (A 0)
/-- the battery of the gate `sane` on `a`, 693 cells: axis `29` of `snaArm`. -/
def snaBat : Noun := (slot? 29 snaArm).getD (A 0)
/-- the battery of the gate on `b=@`, 687 cells: axis `29` of `snaBat`. -/
def snaIn : Noun := (slot? 29 snaBat).getD (A 0)
/-- `(end 3 a)`, 17 cells: axis `27` of `snaIn`. -/
def snaEnd : Noun := (slot? 27 snaIn).getD (A 0)
/-- `(met 3 b)`, 17 cells: axis `117` of `snaIn`. -/
def snaMet : Noun := (slot? 117 snaIn).getD (A 0)
/-- the battery of the loop of `%tas`, 203 cells: axis `3829` of `snaIn`. -/
def snaTas : Noun := (slot? 3829 snaIn).getD (A 0)
/-- the battery of the loop of `%ta`, 183 cells: axis `30709` of `snaIn`. -/
def snaTa : Noun := (slot? 30709 snaIn).getD (A 0)
/-- the battery of the loop of other bases, 224 cells: axis `30717` of `snaIn`. -/
def snaUtf : Noun := (slot? 30717 snaIn).getD (A 0)
/-- the battery of `scot` of layer 4, 17 cells: axis `109` of `scotArm`. -/
def scotBat : Noun := (slot? 109 scotArm).getD (A 0)

theorem rfArm_eq : rfArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (C (C (A 1) rfBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x747361662d7265747369676572) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem fpArm_eq : fpArm = (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) fpBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem sfeArm_eq : sfeArm = (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) sfeBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem snaArm_eq : snaArm = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) snaBat) (C (A 0) (A 1))))) := by kernel_rfl
theorem scotArm_eq : scotArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) scotBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x746f6373) (C (C (A 0) (A 7)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem rfBat_eq : rfBat = (C (A 8) (C (C (C (A 1) (A 1)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 28)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 58)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 0) (A 2)) (C (A 6) (C rfAllClue (C (C (A 8) (C (C (A 0) (A 57)) (C (A 6) (C rfClueT (C (C (A 8) (C rfLabel (C (A 6) (C rfSane (C (C (A 8) (C rfParent (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C rfPrParent (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C rfRoot rfChild)))))))) rfPrInsane))))) rfPrBadClue))))) rfPrLostClue)))))))) := by kernel_rfl
theorem rfAllClue_eq : rfAllClue = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 63)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 120))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfClueT_eq : rfClueT = (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 8))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 9))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 1) (A 1)) (C (A 1) (A 0)))))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 3) (C (A 0) (A 10))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) := by kernel_rfl
theorem rfLabel_eq : rfLabel = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 4)) (C (A 8) (C (C (A 9) (C (A 166) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (C (A 0) (A 24)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 186) (C (A 0) (A 0x7fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x6475)))) (C (A 0) (A 25)))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2))))))))))) := by kernel_rfl
theorem rfSane_eq : rfSane = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0x277e) (C (A 0) (A 0xffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0x736174))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfParent_eq : rfParent = (C (A 8) (C (C (A 9) (C (A 3050) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfRoot_eq : rfRoot = (C (A 6) (C rfAllProd (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1013))) (C (C (A 3) (C (A 0) (A 2026))) (C (A 1) (A 1))))) (C (C (C (A 0) (A 60)) rfRtRoot) rfPrAtomRoot))) rfPrLostRoot))) := by kernel_rfl
theorem rfChild_eq : rfChild = (C (A 8) (C (C (A 0) (A 11)) (C (A 6) (C rfAxT (C (C (A 8) (C rfBattF (C (A 6) (C rfBattT (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 8) (C rfFore (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 8) (C rfPast (C (A 8) (C (C (A 1) rfL1) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (A 0) (A 0))))))) rfPrAtomBatt))) rfPrLostBatt))))) rfPrWeird))))) := by kernel_rfl
theorem rfAllProd_eq : rfAllProd = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 511)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2036))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfRtRoot_eq : rfRtRoot = (C (A 8) (C (C (A 9) (C (A 0x2aeb) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 6)) (C (A 1) (A 0))))) (C (C (A 0) (A 1018)) (C (C (A 0) (A 30)) (C (A 0) (A 125)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfAxT_eq : rfAxT = (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) := by kernel_rfl
theorem rfBattF_eq : rfBattF = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 1023)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2042)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfBattT_eq : rfBattT = (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 2047)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) := by kernel_rfl
theorem rfFore_eq : rfFore = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4090)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfPast_eq : rfPast = (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) rfPastA))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) rfPastB))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfL1_eq : rfL1 = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C rfPrMissParent (C (A 8) (C (C (C (A 0) (A 254)) (C (A 0) (A 12))) (C (A 8) (C rfSocks (C (A 8) (C (C (A 1) rfL2) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))) := by kernel_rfl
theorem rfPastA_eq : rfPastA = (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 2042))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 4095)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 2042))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))) (C (A 1) (A 0))))) (C (A 1) (A 0))))) := by kernel_rfl
theorem rfPastB_eq : rfPastB = (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 4095)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 8191)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3fee))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))) (C (A 1) (A 0))))) (C (A 1) (A 0))))))) := by kernel_rfl
theorem rfSocks_eq : rfSocks = (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ff6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfL2_eq : rfL2 = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C rfPrMissPath (C (A 6) (C rfHuge (C (C (A 8) (C rfDarn rfPrMatched)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 1)))))))))))))) := by kernel_rfl
theorem rfHuge_eq : rfHuge = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 46) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 254)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfDarn_eq : rfDarn = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (C (A 0) (A 1))) (C (C (A 0) (A 509)) (C (A 1) (A 0)))))) (C (C (A 0) (A 1022)) (C (A 0) (A 28))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem fpBat_eq : fpBat = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 0) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 3) (C (A 0) (A 27))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 27))) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 52))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 3) (C (A 0) (A 53))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 3) (C (A 0) (A 27))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 2810) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 117))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 27))) (C (A 0) (A 1))))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 1) (A 0))) (C (A 1) (A 0)))))))))))))))) := by kernel_rfl
theorem sfeBat_eq : sfeBat = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 3) (C (A 0) (A 13))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 61))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 0) (A 26)) (C (A 0) (A 10))) (C (C (A 0) (A 27)) (C (A 0) (A 11))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 6)) (C (A 0) (A 13)))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 3) (C (A 0) (A 27))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6b6e7568)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x646e6168)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6e61656d)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x65736f6c)) (C (A 0) (A 26)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x746f7073)) (C (A 0) (A 26)))))))))))))))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 11)) (C (C (A 0) (A 58)) (C (C (A 0) (A 10)) (C (A 0) (A 59))))) (C (A 0) (A 11))))))))) (C (A 1) (A 0))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 52))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 3) (C (A 0) (A 53))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 3) (C (A 0) (A 27))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6b6e7568)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x646e6168)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6e61656d)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x65736f6c)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0x746f7073)) (C (A 0) (A 52)))))))))))))))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 117))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 123))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 1) (A 11)) (C (C (C (A 0) (A 244)) (C (A 0) (A 26))) (C (C (A 0) (A 10)) (C (A 0) (A 123))))) (C (A 0) (A 11)))))))))))))) (C (A 1) (A 0))))) (C (A 11) (C (C (A 0x73736f74) (C (A 1) (A 0))) (C (A 1) (A 0)))))))))))))))))) := by kernel_rfl
theorem snaBat_eq : snaBat = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) snaIn) (C (A 0) (A 1))))) := by kernel_rfl
theorem snaIn_eq : snaIn = (C (A 6) (C (C (A 5) (C (C (A 1) (A 116)) snaEnd)) (C (C (A 8) (C (C (C (A 1) (A 0)) snaMet) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x736174)) (C (A 0) (A 62)))) (C (C (A 8) (C (C (A 1) snaTas) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x6174)) (C (A 0) (A 62)))) (C (C (A 8) (C (C (A 1) snaTa) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 1) snaUtf) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))) (C (A 1) (A 0))))) := by kernel_rfl
theorem snaEnd_eq : snaEnd = (C (A 8) (C (C (A 9) (C (A 0x29d7) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (A 0) (A 62)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem snaMet_eq : snaMet = (C (A 8) (C (C (A 9) (C (A 0x29d6) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem snaTas_eq : snaTas = (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 668) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 1) (A 1))))) (C (A 0) (A 62))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 97)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 122)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 45)) (C (A 0) (A 2)))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 29)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 48)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 57)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 4) (C (A 0) (A 28)))) (C (A 0) (A 3)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))))) := by kernel_rfl
theorem snaTa_eq : snaTa = (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 668) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 1) (A 1))))) (C (A 0) (A 62))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 97)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 122)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 48)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 57)))))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 45)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 126)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 95)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 46)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 4) (C (A 0) (A 28)))) (C (A 0) (A 3)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))))))) := by kernel_rfl
theorem snaUtf_eq : snaUtf = (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 668) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (A 1) (A 1))))) (C (A 0) (A 62))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 2399) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 32)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 10)) (C (A 0) (A 2)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 0x4eee) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 2)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 0) (A 6)) (C (A 0) (A 14)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 38) (C (A 0) (A 0x3fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 668) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 3)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 0x3fff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 508)))) (C (A 0) (A 2)))))))) (C (A 1) (A 1))))) (C (A 0) (A 1022))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 128)))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 6)))) (C (A 0) (A 1)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 6) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))) (C (A 0) (A 7)))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))))))))))))) := by kernel_rfl
theorem scotBat_eq : scotBat = (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 10) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem rfPrLostClue_eq : rfPrLostClue = psF 2046 3 rfTrLostClue (C (A 0) (A 6)) := by kernel_rfl
theorem rfPrBadClue_eq : rfPrBadClue = psF 4094 3 rfTrBadClue (C (A 0) (A 14)) := by kernel_rfl
theorem rfPrInsane_eq : rfPrInsane = psF 8190 3 rfTrInsane (C (A 0) (A 30)) := by kernel_rfl
theorem rfPrParent_eq : rfPrParent = psF 16382 3 rfTrParent (C (A 0) (A 62)) := by kernel_rfl
theorem rfPrLostRoot_eq : rfPrLostRoot = psF 16382 3 rfTrLostRoot (C (A 0) (A 62)) := by kernel_rfl
theorem rfPrAtomRoot_eq : rfPrAtomRoot = psF 16382 3 rfTrAtomRoot (C (A 0) (A 62)) := by kernel_rfl
theorem rfPrWeird_eq : rfPrWeird = psF 32766 3 rfTrWeird (C (A 0) (A 126)) := by kernel_rfl
theorem rfPrLostBatt_eq : rfPrLostBatt = psF 65534 3 rfTrLostBatt (C (A 0) (A 254)) := by kernel_rfl
theorem rfPrAtomBatt_eq : rfPrAtomBatt = psF 65534 3 rfTrAtomBatt (C (A 0) (A 254)) := by kernel_rfl
theorem rfPrMissParent_eq : rfPrMissParent = psF 524286 2 rfTrMissParent (C (A 7) (C (C (A 0) (A 3)) (C (A 10) (C (C (A 2) (C (A 1) (A 0))) (C (A 0) (A 1022)))))) := by kernel_rfl
theorem rfPrMissPath_eq : rfPrMissPath = psF 4194302 2 rfTrMissPath (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 125))) (C (A 0) (A 15)))))))) := by kernel_rfl
theorem rfPrMatched_eq : rfPrMatched = psF 8388606 1 rfTrMatched (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 0x7ffc)) rfRtChild))) := by kernel_rfl
theorem rfBat_pill : rfBat = register_fast.battery := by kernel_rfl
theorem ana_fpArm : slot? armtab.«s8/fast-parent».cax ana = some fpArm := by kernel_rfl
theorem ana_sfeArm : slot? armtab.«s8/safe».cax ana = some sfeArm := by kernel_rfl
theorem sane_at : slot? armtab.«s13/sane».cax layer4 = some snaArm := by kernel_rfl
theorem scot_at : slot? armtab.«s13/scot».cax layer4 = some scotArm := by kernel_rfl
theorem ana_layer4 : slot? 2047 ana = some layer4 := by kernel_rfl
-- END gen rfcut

end Compiler
end Formalization
