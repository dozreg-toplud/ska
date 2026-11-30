import lemmas.Compiler.CompCoerceLazy

/-!
# `+bake-need` when nothing is baked

`+bake-need` (arm `384468` of `K`, `%bake-need`, its gate body `bnBody`)
walks the need with the sock `k` that the bell knows of the part it is the
need of (`hed:so`, `tel:so` down the walk).  At each node it bakes the whole
part (`[%none ~]` and the leaves with their known values, the trap `bnAll`)
when `k` is a cell whose cape is wholly known (`all:ca`) and whose data has
the structure the need asks (`+need-fits`, arm `4` of `K`).  Otherwise
`%none` and `%this` are kept, a cell is rebuilt by `+cons-need`, and a
`%both` keeps its register: `[%both r x]` when `x = (cons-need h t)` is a
cell of needs, `[%this r]` when both halves were baked away.

`bn_gate`: on a need with no `[[%none ~] [%none ~]]` cell and no `%both`
with two `%none` halves (`NeedNorm`, which every need of
`+need-ord-alloc-regs` has, `needNorm_noar`), and a sock that is `%void` or
not wholly known at every node of the need (`NoBake`), the gate returns
`[ned ~]`: nothing is baked.  `NoBake` is a sufficient condition: it keeps
the test of each node from reaching `+need-fits`, which is not linked.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## The side conditions -/

/-! ## The nouns -/

def bnAll : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 1016)))) (C (C (A 0) (A 62)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 1016)))) (C (C (C (C (A 0) (A 1017)) (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 0) (A 3))))) (C (A 0) (A 62))) (C (A 6) (C (C (A 3) (C (A 0) (A 1016))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 508) (C (A 0) (A 1017))) (C (A 10) (C (C (A 62) (C (A 9) (C (A 2) (C (A 10) (C (C (A 508) (C (A 0) (A 1016))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 8191)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))))))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 8191)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 1016))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (C (C (A 0) (A 2034)) (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 1500) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 0) (A 3))))) (C (A 0) (A 62)))) (C (A 0) (A 1)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 508) (C (A 0) (A 4071))) (C (A 10) (C (C (A 62) (C (A 9) (C (A 2) (C (A 10) (C (C (A 508) (C (A 0) (A 4070))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 8191)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1))))))))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 8191)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))))))))))))))))))

def bnTest : Noun :=
  (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 2047)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

def bnYes : Noun :=
  (C (C (A 1) (C (A 0x656e6f6e) (A 0))) (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 1) bnAll) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

def bnRec : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 248)))) (C (C (C (A 0) (A 124)) (C (A 0) (A 14))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 248)))) (C (C (C (A 0) (A 124)) (C (A 0) (A 14))) (C (A 6) (C (C (A 3) (C (A 0) (A 248))) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 124) (C (A 0) (A 248))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 10) (C (C (A 30) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 124) (C (A 0) (A 505))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 4095)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2))))))))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 0) (A 62))))))))))))))))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 248))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 124) (C (A 0) (A 998))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 175) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))))))))) (C (A 7) (C (C (A 10) (C (C (A 30) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 124) (C (A 0) (A 2023))) (C (A 10) (C (C (A 6) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 4095)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2))))))))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (C (A 1) (A 0x73696874)) (C (A 0) (A 4082))) (C (A 0) (A 126))) (C (C (C (A 1) (A 0x68746f62)) (C (C (A 0) (A 4082)) (C (A 0) (A 2)))) (C (A 0) (A 126)))))))))))))))))))))))))))))))))))

def bnLoop : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C bnTest (C bnYes bnRec)))))

def bnBody : Noun :=
  (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 0) (A 29)) (C (A 8) (C (C (A 1) bnLoop) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))))

theorem bn_at : slot? 384468 compK = some (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 0x656e6f6e) (A 0)) (C (A 1) (A 0))))
    (C (C (A 1) bnBody) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6465656e2d656b6162)
    (C (C (A 0) (A 0x7fff)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl

/-- The library core `lib` in `K`. -/
theorem compK_lib : slot? 63 compK = some lib := by
  have h := ana_lib7
  simp [compK, compTypes, nock_exec, h]

/-! ## The loop -/

theorem bn_unfold (S : Noun) : nock S bnLoop = nock S (C (A 6) (C bnTest (C bnYes bnRec))) := by
  unfold bnLoop
  generalize C (A 6) (C bnTest (C bnYes bnRec)) = F
  simp [nock_exec]

/-- The arm builds its gate on `K`. -/
theorem bn_arm (d : Noun) : nock d (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 0x656e6f6e) (A 0)) (C (A 1) (A 0))))
    (C (C (A 1) bnBody) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6465656e2d656b6162)
    (C (C (A 0) (A 0x7fff)) (A 0))))) (C (A 0) (A 1))))))
      = some (C bnBody (C (C (C (A 0x656e6f6e) (A 0)) (C (A 1) (A 0))) d)) := by
  generalize bnBody = B; simp [nock_exec]
