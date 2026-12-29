import proofs.Link.Workers.Compiled
import proofs.Link.Library.Arith
import proofs.Sound.Workers.Plan

/-! The six local planning arms in the exact s6 context, with the
formulas split out for symbolic evaluation. -/
namespace Formalization.Link.Workers.Input
set_option maxRecDepth 8192
open Nock Pill Hoon SkaModel Compiler Gate

noncomputable def ctx := (slot? 3 optimizeContext).getD (A 0)

theorem l1 : slot? 131071 ctx = some layer1 := by
  unfold ctx optimizeContext
  kernel_rfl

theorem l2 : slot? 65535 ctx = some layer2 := by
  unfold ctx optimizeContext
  kernel_rfl

def useVBody : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 118))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))) (C (A 0) (A 13))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 25)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0) (A 1)))))))) (C (A 0) (A 1)))))))))

noncomputable def useVArm := (slot? 44798 ctx).getD (A 0)
noncomputable def useV := plainBody useVArm

theorem useV_body : useV = useVBody := by
  unfold useV plainBody useVArm ctx optimizeContext
  kernel_rfl

theorem useV_at : slot? 44798 ctx = some useVArm := by
  unfold useVArm ctx optimizeContext
  kernel_rfl

theorem useV_gate : nock ctx useVArm = some (C useV (C (plainBunt useVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt useVArm ctx optimizeContext
  kernel_rfl

def openVBody : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (C (A 1) (C (A 0) (A 0))) (C (A 0) (A 26))) (C (A 7) (C (C (A 10) (C (C (A 52) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 116))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 107) (C (A 6) (C (C (A 0) (A 27)) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 262143)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 235))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 0) (A 107)))))) (C (A 0) (A 1)))) (C (C (C (A 8) (C (C (A 9) (C (A 8) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 28)))) (C (A 0) (A 2)))))))) (C (A 4) (C (A 8) (C (C (A 9) (C (A 8) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 28)))) (C (A 0) (A 2)))))))))) (C (A 0) (A 26)))))))))) (C (C (A 0) (A 12)) (C (A 0) (A 26))))))

noncomputable def openVArm := (slot? 6100 ctx).getD (A 0)
noncomputable def openV := plainBody openVArm

theorem openV_body : openV = openVBody := by
  unfold openV plainBody openVArm ctx optimizeContext
  kernel_rfl

theorem openV_at : slot? 6100 ctx = some openVArm := by
  unfold openVArm ctx optimizeContext
  kernel_rfl

theorem openV_gate : nock ctx openVArm = some (C openV (C (plainBunt openVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt openVArm ctx optimizeContext
  kernel_rfl

def joinVBody : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (C (A 0) (A 12)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 52))) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 117))) (C (A 10) (C (C (A 12) (C (A 0) (A 57))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 6)) (C (A 0) (A 2))) (C (A 0) (A 123))))))))))))))))))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 59)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))))))))

noncomputable def joinVArm := (slot? 5471 ctx).getD (A 0)
noncomputable def joinV := plainBody joinVArm

theorem joinV_body : joinV = joinVBody := by
  unfold joinV plainBody joinVArm ctx optimizeContext
  kernel_rfl

theorem joinV_at : slot? 5471 ctx = some joinVArm := by
  unfold joinVArm ctx optimizeContext
  kernel_rfl

theorem joinV_gate : nock ctx joinVArm = some (C joinV (C (plainBunt joinVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt joinVArm ctx optimizeContext
  kernel_rfl

def editVBody : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (C (A 0) (A 54)) (C (A 0) (A 55))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 6100) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 119)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 119) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 122))) (C (A 0) (A 2)))))))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 122))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 12) (C (A 0) (A 4))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 247) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 2)) (C (A 0) (A 13))) (C (A 0) (A 247))))))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 1048575)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 122))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 12) (C (A 0) (A 5))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 247) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 12)) (C (A 0) (A 2))) (C (A 0) (A 247)))))))))))))))))))))))))

noncomputable def editVArm := (slot? 195246 ctx).getD (A 0)
noncomputable def editV := plainBody editVArm

theorem editV_body : editV = editVBody := by
  unfold editV plainBody editVArm ctx optimizeContext
  kernel_rfl

theorem editV_at : slot? 195246 ctx = some editVArm := by
  unfold editVArm ctx optimizeContext
  kernel_rfl

theorem editV_gate : nock ctx editVArm = some (C editV (C (plainBunt editVArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt editVArm ctx optimizeContext
  kernel_rfl

def slotBody : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 6)))) (C (C (C (A 0) (A 122)) (C (A 0) (A 123))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 6100) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 250)) (C (C (A 0) (A 251)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 251) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 122) (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))))) (C (C (A 0) (A 4)) (C (A 0) (A 5)))))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 9) (C (A 47) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2))))))))) (C (A 0) (A 3)))))))))))))))))))

def useNBody : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 3) (C (A 0) (A 24))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 24))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 57))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 0) (A 6)) (C (A 0) (A 2))) (C (A 0) (A 123))))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 0) (A 25)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 59))) (C (A 8) (C (C (A 1) slotBody) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 27))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 25))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 123)))) (C (A 0) (A 2))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 4)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 25))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 123)))) (C (A 0) (A 2))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 230))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 251)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 5)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 115))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 251)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 12)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 115))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 251)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 6)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 230))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 487))) (C (A 0) (A 7)))))))) (C (A 7) (C (C (A 10) (C (C (A 251) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 5471) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 30)) (C (A 0) (A 507)))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))))))))))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 7)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 26) (C (A 0) (A 2))) (C (A 10) (C (C (A 12) (C (A 0) (A 115))) (C (A 0) (A 3)))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 10)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 101))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 115))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 123) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 9) (C (A 195246) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 996)) (C (C (A 0) (A 14)) (C (A 0) (A 251)))))) (C (A 0) (A 2)))))))))))))))))))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 50))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 102))) (C (A 0) (A 1)))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 101))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 27) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 123)))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 12) (C (A 0) (A 230))) (C (A 0) (A 3))))))))))))))))))) (C (A 11) (C (C (A 1936945012) (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 1851876717)) (C (A 0) (A 24)))) (C (A 1) (A 1)))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 12) (C (A 0) (A 50))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 59) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 27) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 122)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 123)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 10) (C (C (A 12) (C (A 0) (A 462))) (C (A 0) (A 3))))))))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def useNArm := (slot? 20 ctx).getD (A 0)
noncomputable def useN := plainBody useNArm

theorem useN_body : useN = useNBody := by
  unfold useN plainBody useNArm ctx optimizeContext
  kernel_rfl

theorem useN_at : slot? 20 ctx = some useNArm := by
  unfold useNArm ctx optimizeContext
  kernel_rfl

theorem useN_gate : nock ctx useNArm = some (C useN (C (plainBunt useNArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt useNArm ctx optimizeContext
  kernel_rfl

def planBody : Noun :=
  (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 14)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 502))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 503))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 502))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 4194303)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 250))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1936287860) (A 0))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 8) (C (A 0) (A 8388607)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 2)))) (C (A 0) (A 30)))) (C (A 0) (A 2)))))))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 0) (A 2))) (C (A 10) (C (C (A 6) (C (A 4) (C (A 0) (A 2)))) (C (A 0) (A 3)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) (C (A 4) (C (A 0) (A 2)))) (C (A 10) (C (C (A 6) (C (A 0) (A 2))) (C (A 0) (A 3)))))))))))))) (C (A 1) (C (A 1936287860) (A 0))))))

def planNBody : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (C (A 0) (A 0))))))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 5) (C (A 8) (C (C (A 9) (C (A 44798) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) planBody) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))))))

noncomputable def planNArm := (slot? 11195 ctx).getD (A 0)
noncomputable def planN := plainBody planNArm

theorem planN_body : planN = planNBody := by
  unfold planN plainBody planNArm ctx optimizeContext
  kernel_rfl

theorem planN_at : slot? 11195 ctx = some planNArm := by
  unfold planNArm ctx optimizeContext
  kernel_rfl

theorem planN_gate : nock ctx planNArm = some (C planN (C (plainBunt planNArm) ctx)) := by
  apply plainArm_nock
  unfold PlainArm plainBody plainBunt planNArm ctx optimizeContext
  kernel_rfl

end Formalization.Link.Workers.Input
