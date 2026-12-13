import lemmas.Compiler.CompSccLoopSoftTryPes
import lemmas.Compiler.CompSccLoopSoftTryCons
import lemmas.Compiler.CompRunDirectMonoB
import lemmas.Compiler.CompSccIn
import lemmas.Compiler.CompStraightN
import lemmas.Ska.CoerceSoft

/-! # `+coerce-soft` in the pill (LEDGER 10 `scc`, track I7)

`+coerce-soft` (`s6/comp/$/coerce-soft`, line 6706 of `desk/lib/nock-compilation.hoon`): the end of
`finish` in `member` of `+compile-scc-in` when the final pass pessimizes.  The arm is cut by Hoon
path (`tools/gen/coercesoft.py`, the definitions between the markers) and linked to the model
`coerceSoftM` of `Ska/CoerceSoft.lean`:

* `cos_none`, `cos_this`, `cos_pair`, `cos_both`, **`cos_walk`**: the trap of the walk over
  `need-pessimized` and `ned.nex` is `coerceSoftW` (`CosAt`), by recursion on the pessimized need;
  the two recursions and the `?<` of a cell and of `%both` are `cosGo` (`cos_pgo`, `cos_bgo`);
* `cos_loop`: the trap of the tries, one `+mono-try-call` (`mtc_gate`) per entry of `req`;
* **`cos_gate`**: the gate on `[need-pessimized [%next [[ned ~] ~ ~] [~ o]]]` in the door of the
  bell `b` (at axis `223` of the door's context: the sample of `comp`) whose entry in `call.cole`
  is `rin` (`ColeIs`): `coerceSoftM b rin`.  Both sides of `?:  |(?=(~ req) dropping)`, both ends
  of the block `fail` (`%jsp`, and `%jsf` with the ring), `+soft-cons` by `tc_gate`.

Checked against the compiler before the link (`Ska/SccLoopPessCheck.lean`): the arm alone on six
calls, two with a ring (`%jsf`), and at `mode.gen = %drop`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

-- BEGIN gen coercesoft
/-- the arm `+coerce-soft`, 757 cells. -/
def cosArm : Noun := armtab.«s6/comp/$/coerce-soft».arm
/-- the bunt of the sample `[need-pessimized nex]`, 9 cells: axis `53` of `cosArm`. -/
def cosBunt : Noun := (slot? 53 cosArm).getD (A 0)
/-- the battery of the gate `+coerce-soft`, 732 cells: axis `109` of `cosArm`. -/
def cosBat : Noun := (slot? 109 cosArm).getD (A 0)
/-- the trap of the walk over `need-pessimized` and `ned.nex`, 440 cells: axis `4061` of `cosBat`. -/
def cosTrap : Noun := (slot? 4061 cosBat).getD (A 0)
/-- after the walk: the `=^`, then `?:  |(?=(~ req) dropping)`, 275 cells: axis `127` of `cosBat`. -/
def cosR0 : Noun := (slot? 127 cosBat).getD (A 0)
/-- the case `%none`, 14 cells: axis `14` of `cosTrap`. -/
def cosNone : Noun := (slot? 14 cosTrap).getD (A 0)
/-- the case `%this`, 54 cells: axis `126` of `cosTrap`. -/
def cosThis : Noun := (slot? 126 cosTrap).getD (A 0)
/-- the case of a cell, 122 cells: axis `1022` of `cosTrap`. -/
def cosPair : Noun := (slot? 1022 cosTrap).getD (A 0)
/-- the case `%both`, 224 cells: axis `4095` of `cosTrap`. -/
def cosBoth : Noun := (slot? 4095 cosTrap).getD (A 0)
/-- `=/  [h t]`: `ned.nex` twice when `%none`, a crash on an atom head, else `ned.nex`, 22 cells: axis `6` of `cosPair`. -/
def cosPHt : Noun := (slot? 6 cosPair).getD (A 0)
/-- the walk of the head, 18 cells: axis `126` of `cosPair`. -/
def cosPRecH : Noun := (slot? 126 cosPair).getD (A 0)
/-- after the head, 75 cells: axis `127` of `cosPair`. -/
def cosPR1 : Noun := (slot? 127 cosPair).getD (A 0)
/-- the walk of the tail, 18 cells: axis `510` of `cosPR1`. -/
def cosPRecT : Noun := (slot? 510 cosPR1).getD (A 0)
/-- after the tail, 40 cells: axis `511` of `cosPR1`. -/
def cosPR2 : Noun := (slot? 511 cosPR1).getD (A 0)
/-- the `?<` and the product `[[[hed tel] req] gen]`, 28 cells: axis `31` of `cosPR2`. -/
def cosPFin : Noun := (slot? 31 cosPR2).getD (A 0)
/-- `=^  [r h t]  gen`: by the case of `ned.nex`, 105 cells: axis `30` of `cosBoth`. -/
def cosBHd : Noun := (slot? 30 cosBoth).getD (A 0)
/-- after it, 114 cells: axis `31` of `cosBoth`. -/
def cosBR0 : Noun := (slot? 31 cosBoth).getD (A 0)
/-- the walk of the head, 18 cells: axis `510` of `cosBR0`. -/
def cosBRecH : Noun := (slot? 510 cosBR0).getD (A 0)
/-- after the head, 79 cells: axis `511` of `cosBR0`. -/
def cosBR1 : Noun := (slot? 511 cosBR0).getD (A 0)
/-- the walk of the tail, 18 cells: axis `510` of `cosBR1`. -/
def cosBRecT : Noun := (slot? 510 cosBR1).getD (A 0)
/-- after the tail, 44 cells: axis `511` of `cosBR1`. -/
def cosBR2 : Noun := (slot? 511 cosBR1).getD (A 0)
/-- the `?<` and the product `[[[%both r hed tel] req] gen]`, 32 cells: axis `31` of `cosBR2`. -/
def cosBFin : Noun := (slot? 31 cosBR2).getD (A 0)
/-- `|(?=(~ req) dropping)`, 16 cells: axis `126` of `cosR0`. -/
def cosRTest : Noun := (slot? 126 cosR0).getD (A 0)
/-- `[[%next [[ned ~] ~ ~] [~ then.nex]] gen]`, 14 cells: axis `254` of `cosR0`. -/
def cosRNil : Noun := (slot? 254 cosR0).getD (A 0)
/-- the tries: `rin`, `+soft-cons`, the block `fail`, the tries, the product, 230 cells: axis `255` of `cosR0`. -/
def cosR1 : Noun := (slot? 255 cosR0).getD (A 0)
/-- `(~(get by call.cole.jets.long-ska) b)`, 21 cells: axis `6` of `cosR1`. -/
def cosRin : Noun := (slot? 6 cosR1).getD (A 0)
/-- `(soft-cons ned ~ less.b)`, 22 cells: axis `126` of `cosR1`. -/
def cosCons : Noun := (slot? 126 cosR1).getD (A 0)
/-- after `+soft-cons`, 180 cells: axis `127` of `cosR1`. -/
def cosR2 : Noun := (slot? 127 cosR1).getD (A 0)
/-- `(emit ~ kon ?~(rin [%jsp b rub] [%jsf b rub u.rin]))`, 43 cells: axis `510` of `cosR2`. -/
def cosEmit : Noun := (slot? 510 cosR2).getD (A 0)
/-- after the block `fail`, 120 cells: axis `511` of `cosR2`. -/
def cosR3 : Noun := (slot? 511 cosR2).getD (A 0)
/-- the tries: `req`, `nxt`, the trap, 77 cells: axis `510` of `cosR3`. -/
def cosLoop : Noun := (slot? 510 cosR3).getD (A 0)
/-- the product, 26 cells: axis `511` of `cosR3`. -/
def cosR4 : Noun := (slot? 511 cosR3).getD (A 0)
/-- the trap of the tries, 62 cells: axis `1021` of `cosLoop`. -/
def cosLTrap : Noun := (slot? 1021 cosLoop).getD (A 0)
/-- `(mono-try-call ned.i.req nxt [r.i.req fail])`, 24 cells: axis `254` of `cosLTrap`. -/
def cosMtc : Noun := (slot? 254 cosLTrap).getD (A 0)
/-- the `=^`, then the next try, 23 cells: axis `255` of `cosLTrap`. -/
def cosLRec : Noun := (slot? 255 cosLTrap).getD (A 0)

theorem cosArm_eq : cosArm = (C (A 7) (C (C (A 8) (C (C (A 1) cosBunt) (C (C (A 1) cosBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x74666f732d656372656f632d706d6f63) (C (C (A 0) (A 0x7ffff)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem cosBunt_eq : cosBunt = (C (C (A 0x656e6f6e) (A 0)) (C (A 0x7478656e) (C (C (C (C (A 0x656e6f6e) (A 0)) (A 0)) (C (A 0) (A 0))) (C (A 0) (A 0))))) := by kernel_rfl
theorem cosBat_eq : cosBat = (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) cosTrap) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) cosR0)))))) := by kernel_rfl
theorem cosTrap_eq : cosTrap = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 120)))) (C cosNone (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 120)))) (C cosThis (C (A 6) (C (C (A 3) (C (A 0) (A 120))) (C cosPair (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 120))))) cosBoth))))))))))) := by kernel_rfl
theorem cosR0_eq : cosR0 = (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C cosRTest (C cosRNil cosR1))))))) := by kernel_rfl
theorem cosNone_eq : cosNone = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 1968)))) (C (C (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 0) (A 0))))) := by kernel_rfl
theorem cosThis_eq : cosThis = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 1968)))) (C (C (C (C (A 0) (A 984)) (C (A 0) (A 6))) (C (A 0) (A 126))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 31)))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 0x73696874)) (C (A 0) (A 2))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 4016)))) (C (C (A 0) (A 14)) (C (C (C (A 0) (A 2)) (C (A 0) (A 2008))) (C (A 0) (A 14))))))) (C (A 0) (A 254)))))))))))))) := by kernel_rfl
theorem cosPair_eq : cosPair = (C (A 8) (C cosPHt (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosPRecH cosPR1)))))) := by kernel_rfl
theorem cosBoth_eq : cosBoth = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosBHd cosBR0)))) := by kernel_rfl
theorem cosPHt_eq : cosPHt = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 1968)))) (C (C (C (A 0) (A 984)) (C (A 0) (A 984))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1968))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 0)) (C (A 0) (A 984)))))))) := by kernel_rfl
theorem cosPRecH_eq : cosPRecH = (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 984) (C (A 0) (A 4))) (C (A 10) (C (C (A 60) (C (A 0) (A 248))) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 3)))))))))))) := by kernel_rfl
theorem cosPR1_eq : cosPR1 = (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosPRecT cosPR2)))))))) := by kernel_rfl
theorem cosPRecT_eq : cosPRecT = (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 984) (C (A 0) (A 13))) (C (A 10) (C (C (A 60) (C (A 0) (A 505))) (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 7)))))))))))) := by kernel_rfl
theorem cosPR2_eq : cosPR2 = (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cosPFin)))) := by kernel_rfl
theorem cosPFin_eq : cosPFin = (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 8)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 0)) (C (C (C (C (A 0) (A 12)) (C (A 0) (A 4))) (C (A 0) (A 5))) (C (A 0) (A 1022)))))) := by kernel_rfl
theorem cosBHd_eq : cosBHd = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 1968)))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 31)))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 2)) (C (C (A 0) (A 2008)) (C (A 0) (A 2008)))) (C (A 0) (A 254))))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 1968)))) (C (C (C (C (A 0) (A 1969)) (C (A 7) (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (C (A 0) (A 1)) (C (A 0) (A 1)))))) (C (A 0) (A 126))) (C (A 6) (C (C (A 3) (C (A 0) (A 1968))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 0x55ffff) (C (A 0) (A 31)))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 2)) (C (A 0) (A 2008))) (C (A 0) (A 254))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 1968))))) (C (C (C (A 0) (A 3938)) (C (C (A 0) (A 7878)) (C (A 0) (A 7879)))) (C (A 0) (A 126)))))))))))))))) := by kernel_rfl
theorem cosBR0_eq : cosBR0 = (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosBRecH cosBR1)))))))) := by kernel_rfl
theorem cosBRecH_eq : cosBRecH = (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 984) (C (A 0) (A 10))) (C (A 10) (C (C (A 60) (C (A 0) (A 498))) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 3)))))))))))) := by kernel_rfl
theorem cosBR1_eq : cosBR1 = (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosBRecT cosBR2)))))))) := by kernel_rfl
theorem cosBRecT_eq : cosBRecT = (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 984) (C (A 0) (A 27))) (C (A 10) (C (C (A 60) (C (A 0) (A 1011))) (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 7)))))))))))) := by kernel_rfl
theorem cosBR2_eq : cosBR2 = (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) cosBFin)))) := by kernel_rfl
theorem cosBFin_eq : cosBFin = (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 8)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 0)) (C (C (C (C (A 1) (A 0x68746f62)) (C (C (A 0) (A 28)) (C (C (A 0) (A 12)) (C (A 0) (A 4))))) (C (A 0) (A 5))) (C (A 0) (A 1022)))))) := by kernel_rfl
theorem cosRTest_eq : cosRTest = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 9) (C (A 1398) (C (A 0) (A 31)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) := by kernel_rfl
theorem cosRNil_eq : cosRNil = (C (C (C (A 1) (A 0x7478656e)) (C (C (C (C (A 0) (A 4)) (C (A 1) (A 0))) (C (A 1) (C (A 0) (A 0)))) (C (C (A 1) (A 0)) (C (A 0) (A 495))))) (C (A 0) (A 126))) := by kernel_rfl
theorem cosR1_eq : cosR1 = (C (A 8) (C cosRin (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosCons cosR2)))))) := by kernel_rfl
theorem cosRin_eq : cosRin = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 0xffabe))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7fdf))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem cosCons_eq : cosCons = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 0x1ffbe))))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem cosR2_eq : cosR2 = (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosEmit cosR3)))))))) := by kernel_rfl
theorem cosEmit_eq : cosEmit = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x5554) (C (A 0) (A 127)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 0) (A 12)) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (C (A 1) (A 0x70736a)) (C (C (A 0) (A 0xffdf)) (C (A 0) (A 5)))) (C (C (A 1) (A 0x66736a)) (C (C (A 0) (A 0xffdf)) (C (C (A 0) (A 5)) (C (A 0) (A 13))))))))))))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem cosR3_eq : cosR3 = (C (A 7) (C (C (A 10) (C (C (A 1022) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosLoop cosR4)))))))) := by kernel_rfl
theorem cosLoop_eq : cosLoop = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 0) (A 61)) (C (A 8) (C (C (A 0) (A 8175)) (C (A 8) (C (C (A 1) cosLTrap) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))) := by kernel_rfl
theorem cosR4_eq : cosR4 = (C (A 7) (C (C (A 10) (C (C (A 2046) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 1) (A 0x7478656e)) (C (C (C (C (A 0) (A 124)) (C (A 1) (A 0))) (C (A 1) (C (A 0) (A 0)))) (C (C (A 1) (A 0)) (C (A 0) (A 2))))) (C (A 0) (A 2046))))))) := by kernel_rfl
theorem cosLTrap_eq : cosLTrap = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 8190))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosMtc cosLRec))))))) := by kernel_rfl
theorem cosMtc_eq : cosMtc = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 0x555f7f) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 56)) (C (A 0) (A 30)))))))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem cosLRec_eq : cosLRec = (C (A 7) (C (C (A 10) (C (C (A 0x3ffe) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 61))) (C (A 10) (C (C (A 6) (C (A 0) (A 2))) (C (A 0) (A 3)))))))))))) := by kernel_rfl
theorem cos_at : slot? armtab.«s6/comp/$/coerce-soft».bax comp.door = some cosArm := by kernel_rfl
theorem cos_at' (y : Noun) : slot? armtab.«s6/comp/$/coerce-soft».cax (C comp.door y) = some cosArm := by kernel_rfl
-- END gen coercesoft

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {ctx : Noun} (x : GenRest)

/-! ## The model, in the shape of the arm -/

/-- The two recursions and the `?<` of a cell (`mk := Need.pair`) or of `%both`
(`mk := Need.both r`) in the walk of `+coerce-soft`. -/
def cosGo (p q : NeedOrd) (mk : Need → Need → Need) (h t : Need) (req : List (Nat × Need)) :
    CM (TreapMap mugF) (Need × List (Nat × Need)) := do
  let (hed, req1) ← coerceSoftW p h req
  let (tel, req2) ← coerceSoftW q t req1
  if hed = Need.none ∧ tel = Need.none then crashM else pure (mk hed tel, req2)

theorem coerceSoftW_pair_pair (p q : NeedOrd) (h t : Need) (req : List (Nat × Need)) :
    coerceSoftW (Map := TreapMap mugF) (NeedOrd.pair p q) (Need.pair h t) req = cosGo p q Need.pair h t req := by
  first | rfl | (simp only [coerceSoftW, cosGo]; done) | (simp only [coerceSoftW, cosGo]; rfl)

theorem coerceSoftW_pair_none (p q : NeedOrd) (req : List (Nat × Need)) :
    coerceSoftW (Map := TreapMap mugF) (NeedOrd.pair p q) Need.none req
      = cosGo p q Need.pair Need.none Need.none req := by
  first | rfl | (simp only [coerceSoftW, cosGo]; done) | (simp only [coerceSoftW, cosGo]; rfl)

/-- `=^  [r h t]  gen` of the case `%both`. -/
def cosBHdM : Need → CM (TreapMap mugF) (Nat × Need × Need)
  | Need.none => do let r ← re; pure (r, Need.none, Need.none)
  | Need.this r => pure (r, Need.none, Need.none)
  | Need.pair h t => do let r ← re; pure (r, h, t)
  | Need.both r h t => pure (r, h, t)

theorem coerceSoftW_both (p q : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen (TreapMap mugF)) :
    coerceSoftW (Map := TreapMap mugF) (NeedOrd.both p q) ned req g
      = (cosBHdM ned g).bind fun r => cosGo p q (Need.both r.1.1) r.1.2.1 r.1.2.2 req r.2 := by
  cases ned <;>
    first
    | rfl
    | (simp only [coerceSoftW, cosBHdM, cosGo, bind, StateT.bind, re, pure, StateT.pure, Option.bind_some]; done)
    | (simp only [coerceSoftW, cosBHdM, cosGo, bind, StateT.bind, re, pure, StateT.pure, Option.bind_some]; rfl)

/-- `+coerce-soft` with the tries' fold over projections. -/
theorem coerceSoftM_def (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) :
    coerceSoftM (Map := TreapMap mugF) b rin np ned o = (do
      let (nd, req) ← coerceSoftW np ned []
      let g ← get
      if req = [] ∨ g.drop = true then pure (nd, o) else do
      let (kon, rub) ← softConsM [] nd 1 b.less
      let fail ← emit ⟨[], kon, jumpOpR b rin (some rub) []⟩
      let first ← req.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 fail) o
      pure (nd, first)) := rfl

/-! ## The walk -/

/-- `req` as a noun. -/
abbrev cosReqN (req : List (Nat × Need)) : Noun := listNoun (fun p : Nat × Need => C (A p.1) p.2.toNoun) req

/-- The core of the walk's trap: `[trap [req [bat [[need-pessimized nex] door]]]]`, `nex` being
`[%next [[ned W1] W2] TH]`. -/
abbrev cosWS (np : NeedOrd) (ned : Need) (W1 W2 TH : Noun) (req : List (Nat × Need)) (g : Gen (TreapMap mugF))
    (x : GenRest) (ctx : Noun) : Noun :=
  C cosTrap (C (cosReqN req) (C cosBat (C (C np.toNoun (C (A 0x7478656e) (C (C (C ned.toNoun W1) W2) TH)))
    (compCore g x ctx))))

/-- The statement of the walk at one pessimized need. -/
def CosAt (ctx : Noun) (x : GenRest) (W1 W2 TH : Noun) (np : NeedOrd) : Prop :=
  ∀ (ned : Need) (req : List (Nat × Need)) (g : Gen (TreapMap mugF)),
    nock (cosWS np ned W1 W2 TH req g x ctx) cosTrap
      = (coerceSoftW np ned req g).map fun p => C (C p.1.1.toNoun (cosReqN p.1.2)) (genNoun p.2 x)

/-- `[7 [0 1] 8 b c]`. -/
theorem cos_7018 (s b c : Noun) :
    nock s (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C b c)))) = (nock s b).bind fun v => nock (C v s) c := by
  rw [nock_op7, nock_op0, slot?_one]
  simp only [Option.bind_some]
  rw [nock_op8]

/-- **`%none`**: `ned.nex` is `%none`, or a crash. -/
theorem cos_none (W1 W2 TH : Noun) : CosAt ctx x W1 W2 TH NeedOrd.none := by
  intro ned req g
  conv => { lhs; arg 2; rw [cosTrap_eq] }
  simp only [cosWS, compCore]
  generalize comp.door = Dr
  generalize cosBat = BT
  generalize cosTrap = TR
  cases ned with
  | none =>
    simp [nock_exec, cosNone_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, coerceSoftW, pure, StateT.pure]
  | this r =>
    simp [nock_exec, cosNone_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, coerceSoftW, crashM]
  | pair h t =>
    obtain ⟨a, b, hh⟩ := cd_need_cell h
    simp [nock_exec, cosNone_eq, NeedOrd.toNoun, Need.toNoun, hh, eqCode, Tag.none, coerceSoftW, crashM]
  | both r h t =>
    simp [nock_exec, cosNone_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.both, coerceSoftW, crashM]

/-- **`%this`**: the register of `ned.nex`, or a fresh one, with a try when `ned.nex` reads parts. -/
theorem cos_this (W1 W2 TH : Noun) : CosAt ctx x W1 W2 TH NeedOrd.this := by
  intro ned req g
  have hD := comp_re_at
  have hre := comp_re' ctx x g
  simp only [genNoun] at hre
  conv => { lhs; arg 2; rw [cosTrap_eq] }
  simp only [cosWS, compCore]
  generalize comp.door = Dr at hD hre ⊢
  generalize cosBat = BT
  generalize cosTrap = TR
  cases ned with
  | none =>
    simp [nock_exec, cosThis_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, hD, hre, genNoun,
      coerceSoftW, bind, StateT.bind, re, pure, StateT.pure, listNoun]
  | this r =>
    simp [nock_exec, cosThis_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, hD, hre, genNoun,
      coerceSoftW, bind, StateT.bind, re, pure, StateT.pure, listNoun]
  | pair h t =>
    obtain ⟨a, b, hh⟩ := cd_need_cell h
    simp [nock_exec, cosThis_eq, NeedOrd.toNoun, Need.toNoun, hh, eqCode, Tag.none, Tag.this, hD, hre, genNoun,
      coerceSoftW, bind, StateT.bind, re, pure, StateT.pure, listNoun]
  | both r h t =>
    simp [nock_exec, cosThis_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, Tag.both, hD, hre,
      genNoun, coerceSoftW, bind, StateT.bind, re, pure, StateT.pure, listNoun]

/-- **A cell, after `=/  [h t]`**: the two walks and the `?<` are `cosGo .. Need.pair`. -/
theorem cos_pgo (W1 W2 TH : Noun) (p q : NeedOrd) (ihp : CosAt ctx x W1 W2 TH p) (ihq : CosAt ctx x W1 W2 TH q)
    (ned h t : Need) (req : List (Nat × Need)) (g : Gen (TreapMap mugF)) :
    nock (C (C h.toNoun t.toNoun) (cosWS (NeedOrd.pair p q) ned W1 W2 TH req g x ctx))
        (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C cosPRecH cosPR1))))
      = (cosGo p q Need.pair h t req g).map fun r => C (C r.1.1.toNoun (cosReqN r.1.2)) (genNoun r.2 x) := by
  simp only [CosAt, cosWS, compCore] at ihp ihq ⊢
  generalize comp.door = Dr at ihp ihq ⊢
  generalize cosBat = BT at ihp ihq ⊢
  generalize cosTrap = TR at ihp ihq ⊢
  have i1 := ihp h req g
  cases e1 : coerceSoftW p h req g with
  | none =>
    rw [e1] at i1
    simp [nock_exec, cosPRecH_eq, NeedOrd.toNoun, i1, cosGo, bind, StateT.bind, e1]
  | some r1 =>
    obtain ⟨⟨hed, req1⟩, g1⟩ := r1
    rw [e1] at i1
    have i2 := ihq t req1 g1
    obtain ⟨y1, z1, hh, eh⟩ := noar_hd hed
    simp only [Option.map_some, hh] at i1
    cases e2 : coerceSoftW q t req1 g1 with
    | none =>
      rw [e2] at i2
      simp [nock_exec, cosPRecH_eq, cosPR1_eq, cosPRecT_eq, NeedOrd.toNoun, i1, i2, cosGo, bind, StateT.bind, e1, e2]
    | some r2 =>
      obtain ⟨⟨tel, req2⟩, g2⟩ := r2
      rw [e2] at i2
      obtain ⟨y2, z2, ht, et⟩ := noar_hd tel
      simp only [Option.map_some, ht] at i2
      have k1 : hed = Need.none → y1 = A Tag.none ∧ z1 = A 0 := by
        intro e; subst e; simp [Need.toNoun] at hh; exact ⟨hh.1.symm, hh.2.symm⟩
      have k2 : tel = Need.none → y2 = A Tag.none ∧ z2 = A 0 := by
        intro e; subst e; simp [Need.toNoun] at ht; exact ⟨ht.1.symm, ht.2.symm⟩
      by_cases a1 : hed = Need.none <;> by_cases a2 : tel = Need.none <;>
      simp [nock_exec, cosPRecH_eq, cosPR1_eq, cosPRecT_eq, cosPR2_eq, cosPFin_eq, NeedOrd.toNoun, eqCode, i1, i2,
        cosGo, bind, StateT.bind, e1, e2, eh, et, a1, a2, crashM, pure, StateT.pure, Need.toNoun, hh, ht] <;>
      first | exact k1 a1 | exact k2 a2 | skip

/-- **A cell**. -/
theorem cos_pair (W1 W2 TH : Noun) (p q : NeedOrd) (ihp : CosAt ctx x W1 W2 TH p) (ihq : CosAt ctx x W1 W2 TH q) :
    CosAt ctx x W1 W2 TH (NeedOrd.pair p q) := by
  intro ned req g
  obtain ⟨a, b, hp⟩ := nord_cell p
  have e : nock (cosWS (NeedOrd.pair p q) ned W1 W2 TH req g x ctx) cosTrap
      = nock (cosWS (NeedOrd.pair p q) ned W1 W2 TH req g x ctx) cosPair := by
    conv => { lhs; arg 2; rw [cosTrap_eq] }
    simp only [cosWS, compCore]
    generalize comp.door = Dr
    generalize cosBat = BT
    generalize cosTrap = TR
    simp [nock_exec, NeedOrd.toNoun, hp, eqCode]
  rw [e, cosPair_eq, nock_op8]
  have go := cos_pgo x W1 W2 TH p q ihp ihq ned
  cases ned with
  | none =>
    have h1 : nock (cosWS (NeedOrd.pair p q) Need.none W1 W2 TH req g x ctx) cosPHt
        = some (C Need.none.toNoun Need.none.toNoun) := by
      simp only [cosWS, compCore]
      generalize comp.door = Dr
      generalize cosBat = BT
      generalize cosTrap = TR
      simp [nock_exec, cosPHt_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none]
    rw [h1]
    simp only [Option.bind_some]
    rw [go Need.none Need.none req g, coerceSoftW_pair_none]
  | pair h t =>
    have h1 : nock (cosWS (NeedOrd.pair p q) (Need.pair h t) W1 W2 TH req g x ctx) cosPHt
        = some (C h.toNoun t.toNoun) := by
      obtain ⟨a', b', hh⟩ := cd_need_cell h
      simp only [cosWS, compCore]
      generalize comp.door = Dr
      generalize cosBat = BT
      generalize cosTrap = TR
      simp [nock_exec, cosPHt_eq, NeedOrd.toNoun, Need.toNoun, hh, eqCode, Tag.none]
    rw [h1]
    simp only [Option.bind_some]
    rw [go h t req g, coerceSoftW_pair_pair]
  | this r =>
    have h1 : nock (cosWS (NeedOrd.pair p q) (Need.this r) W1 W2 TH req g x ctx) cosPHt = Option.none := by
      simp only [cosWS, compCore]
      generalize comp.door = Dr
      generalize cosBat = BT
      generalize cosTrap = TR
      simp [nock_exec, cosPHt_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this]
    rw [h1]
    simp [coerceSoftW, crashM]
  | both r h t =>
    have h1 : nock (cosWS (NeedOrd.pair p q) (Need.both r h t) W1 W2 TH req g x ctx) cosPHt = Option.none := by
      simp only [cosWS, compCore]
      generalize comp.door = Dr
      generalize cosBat = BT
      generalize cosTrap = TR
      simp [nock_exec, cosPHt_eq, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.both]
    rw [h1]
    simp [coerceSoftW, crashM]

/-- **`%both`, after `=^  [r h t]  gen`**: the two walks and the `?<` are `cosGo .. (Need.both r)`. -/
theorem cos_bgo (W1 W2 TH : Noun) (p q : NeedOrd) (ihp : CosAt ctx x W1 W2 TH p) (ihq : CosAt ctx x W1 W2 TH q)
    (ned : Need) (r : Nat) (h t : Need) (req : List (Nat × Need)) (g0 g : Gen (TreapMap mugF)) :
    nock (C (C (C (A r) (C h.toNoun t.toNoun)) (genNoun g x)) (cosWS (NeedOrd.both p q) ned W1 W2 TH req g0 x ctx))
        cosBR0
      = (cosGo p q (Need.both r) h t req g).map fun r => C (C r.1.1.toNoun (cosReqN r.1.2)) (genNoun r.2 x) := by
  simp only [CosAt, cosWS, compCore] at ihp ihq ⊢
  generalize comp.door = Dr at ihp ihq ⊢
  generalize cosBat = BT at ihp ihq ⊢
  generalize cosTrap = TR at ihp ihq ⊢
  conv => { lhs; arg 2; rw [cosBR0_eq] }
  have i1 := ihp h req g
  cases e1 : coerceSoftW p h req g with
  | none =>
    rw [e1] at i1
    simp [nock_exec, cosBRecH_eq, NeedOrd.toNoun, i1, cosGo, bind, StateT.bind, e1]
  | some r1 =>
    obtain ⟨⟨hed, req1⟩, g1⟩ := r1
    rw [e1] at i1
    have i2 := ihq t req1 g1
    obtain ⟨y1, z1, hh, eh⟩ := noar_hd hed
    simp only [Option.map_some, hh] at i1
    cases e2 : coerceSoftW q t req1 g1 with
    | none =>
      rw [e2] at i2
      simp [nock_exec, cosBRecH_eq, cosBR1_eq, cosBRecT_eq, NeedOrd.toNoun, i1, i2, cosGo, bind, StateT.bind, e1, e2]
    | some r2 =>
      obtain ⟨⟨tel, req2⟩, g2⟩ := r2
      rw [e2] at i2
      obtain ⟨y2, z2, ht, et⟩ := noar_hd tel
      simp only [Option.map_some, ht] at i2
      have k1 : hed = Need.none → y1 = A Tag.none ∧ z1 = A 0 := by
        intro e; subst e; simp [Need.toNoun] at hh; exact ⟨hh.1.symm, hh.2.symm⟩
      have k2 : tel = Need.none → y2 = A Tag.none ∧ z2 = A 0 := by
        intro e; subst e; simp [Need.toNoun] at ht; exact ⟨ht.1.symm, ht.2.symm⟩
      by_cases a1 : hed = Need.none <;> by_cases a2 : tel = Need.none <;>
      simp [nock_exec, cosBRecH_eq, cosBR1_eq, cosBRecT_eq, cosBR2_eq, cosBFin_eq, NeedOrd.toNoun, eqCode, i1, i2,
        cosGo, bind, StateT.bind, e1, e2, eh, et, a1, a2, crashM, pure, StateT.pure, Need.toNoun, hh, ht,
        Tag.none, Tag.both] <;>
      first | exact k1 a1 | exact k2 a2 | skip

/-- **`=^  [r h t]  gen`** of the case `%both`. -/
theorem cos_bhd (W1 W2 TH : Noun) (p q : NeedOrd) (ned : Need) (req : List (Nat × Need)) (g : Gen (TreapMap mugF)) :
    nock (cosWS (NeedOrd.both p q) ned W1 W2 TH req g x ctx) cosBHd
      = (cosBHdM ned g).map fun r => C (C (A r.1.1) (C r.1.2.1.toNoun r.1.2.2.toNoun)) (genNoun r.2 x) := by
  have hD := comp_re_at
  have hre := comp_re' ctx x g
  simp only [genNoun] at hre
  conv => { lhs; arg 2; rw [cosBHd_eq] }
  simp only [cosWS, compCore]
  generalize comp.door = Dr at hD hre ⊢
  generalize cosBat = BT
  generalize cosTrap = TR
  cases ned with
  | none =>
    simp [nock_exec, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, Tag.both, hD, hre, genNoun, cosBHdM,
      bind, StateT.bind, re, pure, StateT.pure]
  | this r =>
    simp [nock_exec, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, Tag.both, hD, hre, genNoun, cosBHdM,
      bind, StateT.bind, re, pure, StateT.pure]
  | pair h t =>
    obtain ⟨a, b, hh⟩ := cd_need_cell h
    simp [nock_exec, NeedOrd.toNoun, Need.toNoun, hh, eqCode, Tag.none, Tag.this, Tag.both, hD, hre, genNoun,
      cosBHdM, bind, StateT.bind, re, pure, StateT.pure]
  | both r h t =>
    simp [nock_exec, NeedOrd.toNoun, Need.toNoun, eqCode, Tag.none, Tag.this, Tag.both, hD, hre, genNoun, cosBHdM,
      bind, StateT.bind, re, pure, StateT.pure]

/-- **`%both`**. -/
theorem cos_both (W1 W2 TH : Noun) (p q : NeedOrd) (ihp : CosAt ctx x W1 W2 TH p) (ihq : CosAt ctx x W1 W2 TH q) :
    CosAt ctx x W1 W2 TH (NeedOrd.both p q) := by
  intro ned req g
  have e : nock (cosWS (NeedOrd.both p q) ned W1 W2 TH req g x ctx) cosTrap
      = nock (cosWS (NeedOrd.both p q) ned W1 W2 TH req g x ctx) cosBoth := by
    conv => { lhs; arg 2; rw [cosTrap_eq] }
    simp only [cosWS, compCore]
    generalize comp.door = Dr
    generalize cosBat = BT
    generalize cosTrap = TR
    simp [nock_exec, NeedOrd.toNoun, eqCode, Tag.none, Tag.this, Tag.both]
  rw [e, cosBoth_eq, cos_7018, cos_bhd x W1 W2 TH p q ned req g, coerceSoftW_both]
  cases e0 : cosBHdM ned g with
  | none => rfl
  | some r0 =>
    obtain ⟨⟨r, h, t⟩, g1⟩ := r0
    simp only [Option.map_some, Option.bind_some]
    exact cos_bgo x W1 W2 TH p q ihp ihq ned r h t req g g1

/-- **The walk of `+coerce-soft` is `coerceSoftW`.** -/
theorem cos_walk (W1 W2 TH : Noun) : ∀ np : NeedOrd, CosAt ctx x W1 W2 TH np
  | NeedOrd.none => cos_none x W1 W2 TH
  | NeedOrd.this => cos_this x W1 W2 TH
  | NeedOrd.pair p q => cos_pair x W1 W2 TH p q (cos_walk W1 W2 TH p) (cos_walk W1 W2 TH q)
  | NeedOrd.both p q => cos_both x W1 W2 TH p q (cos_walk W1 W2 TH p) (cos_walk W1 W2 TH q)

/-! ## The tries -/

/-- The subject after the walk: `[[ned req] [req0 [bat [sample door]]]]`. -/
abbrev cosS2 (NR R0 SAM : Noun) (g : Gen (TreapMap mugF)) (x : GenRest) (ctx : Noun) : Noun :=
  C NR (C R0 (C cosBat (C SAM (compCore g x ctx))))

/-- **The entry of the bell in `call.cole`** (axis `6846` of the door's context, as in K's `RinAt`)
is `rin`: `~`, or `[~ ring]`. -/
def ColeIs (ctx : Noun) (b : Bell) (rin : Option Noun) : Prop :=
  ∃ cole, slot? 6846 ctx = some cole ∧ getF mugF b.toNoun cole = some (unitNoun id rin)

/-- `(~(get by call.cole.jets.long-ska) b)`. -/
theorem cos_rin (hc : CompIn ctx) (b : Bell) (rin : Option Noun) (hb : slot? 223 ctx = some b.toNoun)
    (hco : ColeIs ctx b rin) (NR R0 SAM : Noun) (g : Gen (TreapMap mugF)) :
    nock (cosS2 NR R0 SAM g x ctx) cosRin = some (unitNoun id rin) := by
  obtain ⟨cole, hcole, hget⟩ := hco
  have hgc : SomeIn layer2 ∧ GorIn mugF layer2 := ⟨someIn_layer2, gorIn_morIn_layer2.1⟩
  have hg := get_gate layer2 hgc b.toNoun cole _ hget
  conv => { lhs; arg 2; rw [cosRin_eq] }
  simp only [cosS2, compCore]
  generalize comp.door = Dr
  generalize cosBat = BT
  simp [nock_exec, hc, hb, hcole, by_arm, by.arm_at, by.get.arm_at, get_arm, hg]

/-- `(soft-cons ned ~ less.b)`. -/
theorem cos_cons (hc : CompIn ctx) (hl : slot? 255 ctx = some lib) (b : Bell) (hb : slot? 223 ctx = some b.toNoun)
    (RIN : Noun) (nd : Need) (RQ R0 SAM : Noun) (g : Gen (TreapMap mugF)) :
    nock (C RIN (cosS2 (C nd.toNoun RQ) R0 SAM g x ctx)) cosCons
      = (softConsM [] nd 1 b.less g).map fun p => C (tpKR p.1.1 p.1.2) (genNoun p.2 x) := by
  have hless : slot? 446 ctx = some b.less.toNoun := slot?_left (k := 223) hb
  have hD := tc_at
  have hG := tc_gate x hc hl axsRel_nil nd b.less g
  conv => { lhs; arg 2; rw [cosCons_eq] }
  simp only [cosS2, compCore] at hG ⊢
  generalize comp.door = Dr at hD hG ⊢
  generalize cosBat = BT
  simp [nock_exec, hD, tc_arm, hless, hG]

/-- `(emit ~ kon ?~(rin [%jsp b rub] [%jsf b rub u.rin]))`: the model's `jumpOpR`. -/
theorem cos_emit (hc : CompIn ctx) (b : Bell) (rin : Option Noun) (hb : slot? 223 ctx = some b.toNoun)
    (hrin : RinOk rin) (kon : List Pole) (rub : Nat) (NR R0 SAM : Noun) (g : Gen (TreapMap mugF)) :
    nock (C (tpKR kon rub) (C (unitNoun id rin) (cosS2 NR R0 SAM g x ctx))) cosEmit
      = (emit ⟨[], kon, jumpOpR b rin (some rub) []⟩ g).map fun p => C (A p.1) (genNoun p.2 x) := by
  have hD := comp_emit_at
  have hE := comp_emit x hc g ⟨[], kon, jumpOpR b rin (some rub) []⟩
  conv => { lhs; arg 2; rw [cosEmit_eq] }
  cases rin with
  | none =>
    simp only [jumpOpR, Blob.toNoun, Termin.toNoun, listNoun, List.foldr, Tag.jsp] at hE ⊢
    simp only [cosS2, tpKR, unitNoun, compCore] at hE ⊢
    generalize comp.door = Dr at hD hE ⊢
    generalize cosBat = BT
    generalize listNoun Pole.toNoun kon = KN at hE ⊢
    simp [nock_exec, hD, comp_emit_arm, hb, hE]
  | some u =>
    have hu' : (ringOfNoun u).toNoun = u := hrin
    simp only [jumpOpR, Blob.toNoun, Termin.toNoun, listNoun, List.foldr, Tag.jsf, hu'] at hE ⊢
    simp only [cosS2, tpKR, unitNoun, id, compCore] at hE ⊢
    generalize comp.door = Dr at hD hE ⊢
    generalize cosBat = BT
    generalize listNoun Pole.toNoun kon = KN at hE ⊢
    simp [nock_exec, hD, comp_emit_arm, hb, hE]

/-- The core of the trap of the tries: `[trap [nxt [req [fail [[kon rub] [rin ..]]]]]]`. -/
abbrev cosLS (l : List (Nat × Need)) (nxt fail : Nat) (KR RIN NR R0 SAM : Noun) (g : Gen (TreapMap mugF))
    (x : GenRest) (ctx : Noun) : Noun :=
  C cosLTrap (C (A nxt) (C (cosReqN l) (C (A fail) (C KR (C RIN (cosS2 NR R0 SAM g x ctx))))))

/-- **The trap of the tries**: one `+mono-try-call` per entry of `req`, the block of one the `nxt`
of the next; the product `[first gen]`. -/
theorem cos_loop (hc : CompIn ctx) (fail : Nat) (KR RIN NR R0 SAM : Noun) :
    ∀ (l : List (Nat × Need)) (nxt : Nat) (g : Gen (TreapMap mugF)),
    nock (cosLS l nxt fail KR RIN NR R0 SAM g x ctx) cosLTrap
      = ((l.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 fail) nxt : CM (TreapMap mugF) Nat) g).map
          fun p => C (A p.1) (genNoun p.2 x) := by
  intro l
  induction l with
  | nil =>
    intro nxt g
    conv => { lhs; arg 2; rw [cosLTrap_eq] }
    simp [nock_exec, listNoun, cosLS, cosS2, compCore, List.foldlM, pure, StateT.pure]
  | cons t l ih =>
    intro nxt g
    obtain ⟨r, n⟩ := t
    have hD := mtc_at
    have hm := mtc_gate x hc n nxt r fail g
    conv => { lhs; arg 2; rw [cosLTrap_eq] }
    cases em : monoTryCall (Map := TreapMap mugF) n nxt r fail g with
    | none =>
      rw [em] at hm
      simp only [Option.map_none] at hm
      simp only [cosLS, cosS2, cosReqN, listNoun, compCore] at hm ⊢
      generalize comp.door = Dr at hD hm ⊢
      generalize cosBat = BT
      generalize cosLTrap = LT
      simp [nock_exec, cosMtc_eq, hD, mtc_arm, hm, List.foldlM, bind, StateT.bind, em]
    | some p =>
      obtain ⟨n', g'⟩ := p
      rw [em] at hm
      simp only [Option.map_some] at hm
      have hi := ih n' g'
      simp only [cosLS, cosS2, cosReqN, listNoun, compCore] at hm hi ⊢
      generalize comp.door = Dr at hD hm hi ⊢
      generalize cosBat = BT at hi ⊢
      generalize cosLTrap = LT at hi ⊢
      simp [nock_exec, cosMtc_eq, cosLRec_eq, hD, mtc_arm, hm, hi, List.foldlM, bind, StateT.bind, em]

/-- **The push of the tries**: `req`, `nxt = then.nex`, the trap. -/
theorem cos_loopP (hc : CompIn ctx) (fail : Nat) (KR RIN ND : Noun) (req : List (Nat × Need)) (R0 NP NED : Noun)
    (o : Nat) (g : Gen (TreapMap mugF)) :
    nock (C (A fail) (C KR (C RIN (cosS2 (C ND (cosReqN req)) R0 (C NP (tsSampleN (A o) NED)) g x ctx)))) cosLoop
      = ((req.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 fail) o : CM (TreapMap mugF) Nat) g).map
          fun p => C (A p.1) (genNoun p.2 x) := by
  have hl := cos_loop x hc fail KR RIN (C ND (cosReqN req)) R0 (C NP (tsSampleN (A o) NED)) req o g
  conv => { lhs; arg 2; rw [cosLoop_eq] }
  simp only [cosLS, cosS2, tsSampleN] at hl ⊢
  simp only [nock_exec, slot?_one, Option.bind_some]
  exact hl

/-- **No try** (`req` is `~`, or `dropping`): `[[%next [[ned ~] ~ ~] [~ then.nex]] gen]`. -/
theorem cos_r0_nil (nd : Need) (req : List (Nat × Need)) (g g1 : Gen (TreapMap mugF)) (R0 NP NED : Noun) (o : Nat)
    (h : req = [] ∨ g1.drop = true) :
    nock (C (C (C nd.toNoun (cosReqN req)) (genNoun g1 x))
        (C R0 (C cosBat (C (C NP (tsSampleN (A o) NED)) (compCore g x ctx))))) cosR0
      = some (C (tsSampleN (A o) nd.toNoun) (genNoun g1 x)) := by
  have hD := comp_drop_at
  conv => { lhs; arg 2; rw [cosR0_eq] }
  simp only [tsSampleN, compCore]
  generalize comp.door = Dr at hD ⊢
  generalize cosBat = BT
  cases req with
  | nil => simp [nock_exec, cosRTest_eq, cosRNil_eq, listNoun, eqCode]
  | cons rq rs =>
    have hd : g1.drop = true := by
      rcases h with h | h
      · cases h
      · exact h
    simp [nock_exec, cosRTest_eq, cosRNil_eq, listNoun, eqCode, hD, dropArm, comp_h110, eqCode_atom, cgModeNoun, hd,
      genNoun]

/-- **Some try, not `dropping`**: on to `rin`. -/
theorem cos_r0_go (nd : Need) (rq : Nat × Need) (rs : List (Nat × Need)) (g g1 : Gen (TreapMap mugF)) (R0 SAM : Noun)
    (hd : g1.drop = false) :
    nock (C (C (C nd.toNoun (cosReqN (rq :: rs))) (genNoun g1 x)) (C R0 (C cosBat (C SAM (compCore g x ctx))))) cosR0
      = nock (cosS2 (C nd.toNoun (cosReqN (rq :: rs))) R0 SAM g1 x ctx) cosR1 := by
  have hD := comp_drop_at
  conv => { lhs; arg 2; rw [cosR0_eq] }
  simp only [cosS2, compCore]
  generalize comp.door = Dr at hD ⊢
  generalize cosBat = BT
  simp [nock_exec, cosRTest_eq, listNoun, eqCode, hD, dropArm, comp_h110, eqCode_atom, cgModeNoun, hd, genNoun]

/-- The `=^` of `+soft-cons`, then the push of `fail`. -/
theorem cos_r2 (KR RIN NR R0 SAM : Noun) (g g' : Gen (TreapMap mugF)) :
    nock (C (C KR (genNoun g' x)) (C RIN (cosS2 NR R0 SAM g x ctx))) cosR2
      = (nock (C KR (C RIN (cosS2 NR R0 SAM g' x ctx))) cosEmit).bind fun v =>
          nock (C v (C KR (C RIN (cosS2 NR R0 SAM g' x ctx)))) cosR3 := by
  conv => { lhs; arg 2; rw [cosR2_eq] }
  simp only [cosS2, compCore]
  simp only [nock_exec, slot?_one, Option.bind_some]

/-- The `=^` of `fail`, then the push of the tries. -/
theorem cos_r3 (F KR RIN NR R0 SAM : Noun) (g g' : Gen (TreapMap mugF)) :
    nock (C (C F (genNoun g' x)) (C KR (C RIN (cosS2 NR R0 SAM g x ctx)))) cosR3
      = (nock (C F (C KR (C RIN (cosS2 NR R0 SAM g' x ctx)))) cosLoop).bind fun v =>
          nock (C v (C F (C KR (C RIN (cosS2 NR R0 SAM g' x ctx))))) cosR4 := by
  conv => { lhs; arg 2; rw [cosR3_eq] }
  simp only [cosS2, compCore]
  simp only [nock_exec, slot?_one, Option.bind_some]

/-- The `=^` of `first`, and the product `[[%next [[ned ~] ~ ~] [~ first]] gen]`. -/
theorem cos_r4 (first : Nat) (F KR RIN : Noun) (nd : Need) (RQ R0 SAM : Noun) (g g' : Gen (TreapMap mugF)) :
    nock (C (C (A first) (genNoun g' x)) (C F (C KR (C RIN (cosS2 (C nd.toNoun RQ) R0 SAM g x ctx))))) cosR4
      = some (C (tsSampleN (A first) nd.toNoun) (genNoun g' x)) := by
  conv => { lhs; arg 2; rw [cosR4_eq] }
  simp only [cosS2, compCore, tsSampleN]
  simp only [nock_exec, slot?_one, Option.bind_some]

/-- **The tries of `+coerce-soft`**, from `rin` on: `+soft-cons` from the entry registers, the
block `fail` into the subject version of the bell, one try per entry of `req`. -/
theorem cos_tries (hc : CompIn ctx) (hl : slot? 255 ctx = some lib) (b : Bell) (rin : Option Noun)
    (hb : slot? 223 ctx = some b.toNoun) (hco : ColeIs ctx b rin) (hrin : RinOk rin)
    (nd : Need) (req : List (Nat × Need)) (R0 NP NED : Noun) (o : Nat) (g : Gen (TreapMap mugF)) :
    nock (cosS2 (C nd.toNoun (cosReqN req)) R0 (C NP (tsSampleN (A o) NED)) g x ctx) cosR1
      = (softConsM [] nd 1 b.less g).bind fun r1 =>
          (emit ⟨[], r1.1.1, jumpOpR b rin (some r1.1.2) []⟩ r1.2).bind fun r2 =>
            ((req.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 r2.1) o : CM (TreapMap mugF) Nat)
              r2.2).map fun r3 => C (tsSampleN (A r3.1) nd.toNoun) (genNoun r3.2 x) := by
  rw [cosR1_eq, nock_op8, cos_rin x hc b rin hb hco]
  simp only [Option.bind_some]
  rw [cos_7018, cos_cons x hc hl b hb]
  cases e1 : softConsM [] nd 1 b.less g with
  | none => rfl
  | some r1 =>
    obtain ⟨⟨kon, rub⟩, g2⟩ := r1
    simp only [Option.map_some, Option.bind_some]
    rw [cos_r2, cos_emit x hc b rin hb hrin kon rub]
    cases e2 : emit ⟨[], kon, jumpOpR b rin (some rub) []⟩ g2 with
    | none => rfl
    | some r2 =>
      obtain ⟨fail, g3⟩ := r2
      simp only [Option.map_some, Option.bind_some]
      rw [cos_r3, cos_loopP x hc fail]
      cases e3 : (req.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 fail) o :
          CM (TreapMap mugF) Nat) g3 with
      | none => rfl
      | some r3 =>
        obtain ⟨first, g4⟩ := r3
        simp only [Option.map_some, Option.bind_some]
        rw [cos_r4]

/-- `+coerce-soft`, the walk, then the test and the tries, in the shape of the arm. -/
theorem coerceSoftM_tail (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat)
    (g : Gen (TreapMap mugF)) :
    (coerceSoftM b rin np ned o g).map (fun p => C (tsSampleN (A p.1.2) p.1.1.toNoun) (genNoun p.2 x))
      = (coerceSoftW np ned [] g).bind fun r0 =>
          if r0.1.2 = [] ∨ r0.2.drop = true then some (C (tsSampleN (A o) r0.1.1.toNoun) (genNoun r0.2 x)) else
          (softConsM [] r0.1.1 1 b.less r0.2).bind fun r1 =>
            (emit ⟨[], r1.1.1, jumpOpR b rin (some r1.1.2) []⟩ r1.2).bind fun r2 =>
              ((r0.1.2.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 r2.1) o :
                CM (TreapMap mugF) Nat) r2.2).map fun r3 => C (tsSampleN (A r3.1) r0.1.1.toNoun) (genNoun r3.2 x) := by
  rw [coerceSoftM_def]
  simp only [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure]
  cases e0 : coerceSoftW np ned [] g with
  | none => rfl
  | some r0 =>
    obtain ⟨⟨nd, req⟩, g1⟩ := r0
    simp only [Option.bind_some]
    by_cases hq : req = [] ∨ g1.drop = true
    · simp [hq, pure, StateT.pure]
    · simp only [hq, if_false]
      cases e1 : softConsM [] nd 1 b.less g1 with
      | none => simp [StateT.bind, e1]
      | some r1 =>
        obtain ⟨⟨kon, rub⟩, g2⟩ := r1
        cases e2 : emit ⟨[], kon, jumpOpR b rin (some rub) []⟩ g2 with
        | none => simp [StateT.bind, e1, e2]
        | some r2 =>
          obtain ⟨fail, g3⟩ := r2
          cases e3 : (req.foldlM (fun nxt (p : Nat × Need) => monoTryCall p.2 nxt p.1 fail) o :
              CM (TreapMap mugF) Nat) g3 with
          | none => simp [StateT.bind, e1, e2, e3]
          | some r3 => simp [StateT.bind, StateT.pure, e1, e2, e3]

/-- **The gate `+coerce-soft`** on `[need-pessimized [%next [[ned ~] ~ ~] [~ o]]]`, in the door of
the bell `b` whose entry in `call.cole` is `rin`: `coerceSoftM b rin`, on both `drop` flags, with or
without tries, the fall by `%jsp` or (a ring) by `%jsf`. -/
theorem cos_gate (hc : CompIn ctx) (hl : slot? 255 ctx = some lib) (b : Bell) (rin : Option Noun)
    (hb : slot? 223 ctx = some b.toNoun) (hco : ColeIs ctx b rin) (hrin : RinOk rin)
    (np : NeedOrd) (ned : Need) (o : Nat) (g : Gen (TreapMap mugF)) :
    nock (C cosBat (C (C np.toNoun (tsSampleN (A o) ned.toNoun)) (compCore g x ctx))) cosBat
      = (coerceSoftM b rin np ned o g).map fun p => C (tsSampleN (A p.1.2) p.1.1.toNoun) (genNoun p.2 x) := by
  have hbat : nock (C cosBat (C (C np.toNoun (tsSampleN (A o) ned.toNoun)) (compCore g x ctx))) cosBat
      = (nock (cosWS np ned (A 0) (C (A 0) (A 0)) (C (A 0) (A o)) [] g x ctx) cosTrap).bind fun P =>
          nock (C P (C (A 0) (C cosBat (C (C np.toNoun (tsSampleN (A o) ned.toNoun)) (compCore g x ctx))))) cosR0 := by
    conv => { lhs; arg 2; rw [cosBat_eq] }
    simp only [cosWS, cosReqN, listNoun, tsSampleN]
    simp only [nock_exec, slot?_one, Option.bind_some]
  have hw := cos_walk (ctx := ctx) x (A 0) (C (A 0) (A 0)) (C (A 0) (A o)) np ned [] g
  rw [hbat, hw, coerceSoftM_tail]
  cases e0 : coerceSoftW np ned [] g with
  | none => rfl
  | some r0 =>
    obtain ⟨⟨nd, req⟩, g1⟩ := r0
    simp only [Option.map_some, Option.bind_some]
    by_cases hq : req = [] ∨ g1.drop = true
    · rw [if_pos hq]
      exact cos_r0_nil x nd req g g1 (A 0) np.toNoun ned.toNoun o hq
    · rw [if_neg hq]
      have hne : req ≠ [] := fun h => hq (Or.inl h)
      have hd : g1.drop = false := by
        cases h : g1.drop with
        | false => rfl
        | true => exact absurd (Or.inr h) hq
      obtain ⟨rq, rs, rfl⟩ := List.exists_cons_of_ne_nil hne
      rw [cos_r0_go x nd rq rs g g1 (A 0) _ hd]
      exact cos_tries x hc hl b rin hb hco hrin nd (rq :: rs) (A 0) np.toNoun ned.toNoun o g1

/-- The arm builds the gate on the door. -/
theorem cos_arm (d : Noun) : nock d cosArm = some (C cosBat (C cosBunt d)) := by
  rw [cosArm_eq]
  simp [nock_exec]

end Compiler
end Formalization
