import lemmas.Compiler.CompSccOne

/-!
# The gate `member` when `map-local` holds the bell

On the final pass, when `map-local` already has a straight `u` of `b`
(`s-previous` is `[~ u]`, the branch `memOld` of `member`, lines 3589 to
3603 of `nock-compilation.hoon`):

```hoon
=/  need-pessimized  (msg-need-ord need-new need.u.s-previous cape.less.b)
:+  |(moved !=(need-pessimized need.u.s-previous))
  %+  ~(put by map-local)  b
  ?:  =(need-pessimized need-new)  (finish ~)
  (finish `need-pessimized)
cache
```

Linked here for the case of a fixed point reached, where the shape of `u`
is `need-new`: `+msg-need-ord` (arm `20` of `K`, its nouns cut by
`tools/gen/msgneed.py`) of two equal shapes is that shape by its first
branch (`msg_eq`), so `need-pessimized` is `need-new`, `chg` is `moved`, and
`finish ~` is called, whose straight `finishLF` gives (`mem_prod_old`,
`mem_gate_old`).  The other case (`finish` of a pessimized shape, through
`+coerce-soft`, which has no model) is not linked.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## `+msg-need-ord` -/

/-- The branches of `+msg-need-ord` after `?:  =(a b)  a`. -/
def msgRest : Noun :=
  (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 0x73696874) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 27))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 0x73696874) (A 0))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))))))) (C (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x656e6f6e)) (C (A 0) (A 24)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (A 0) (A 12)) (C (A 0) (A 26))) (C (C (A 0) (A 26)) (C (A 0) (A 12)))))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 10)))) (C (C (A 0) (A 22)) (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 0) (A 10)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 26)))) (C (C (A 0) (A 55)) (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 0) (A 27)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 15)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0x656e6f6e) (A 0))))) (C (C (A 0) (A 14)) (C (A 0) (A 1014))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 31)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0x656e6f6e) (A 0))))) (C (C (A 0) (A 14)) (C (A 0) (A 2039))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x73696874)) (C (A 0) (A 248)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 250)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (A 1) (A 0x68746f62)) (C (C (A 0) (A 6)) (C (A 0) (A 2)))) (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 6)) (C (A 0) (A 2)))))) (C (A 0) (A 2))))))))))) (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 75) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 1396) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 0x5dd6) (C (A 0) (A 511)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 0x5dd6) (C (A 0) (A 511)))))))) (C (A 0) (A 2)))))))) (C (C (A 1) (C (A 0x73696874) (A 0))) (C (A 0) (A 2))))))))))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 24)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 52)))) (C (C (C (A 1) (A 0x68746f62)) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) (C (C (A 0) (A 234)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (C (A 0) (A 235)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))) (C (C (A 1) (A 0x68746f62)) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 114)) (C (C (A 0) (A 116)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 115)) (C (C (A 0) (A 117)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2))))))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x68746f62)) (C (A 0) (A 52)))) (C (C (C (A 1) (A 0x68746f62)) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 234)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (C (A 0) (A 235)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))) (C (A 8) (C (C (A 9) (C (A 350) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (C (A 0) (A 116)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (C (A 0) (A 117)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 20) (C (A 0) (A 255)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))))))))))))))))))))

/-- The gate body of `+msg-need-ord`. -/
def msgBody : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) msgRest)))))

/-- Its sample bunt. -/
def msgBunt : Noun :=
  (C (C (A 0x656e6f6e) (A 0)) (C (C (A 0x656e6f6e) (A 0)) (A 1)))

/-- Its `%fast` hint. -/
def msgHint : Noun :=
  (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x64726f2d6465656e2d67736d) (C (C (A 0) (A 0x7fff)) (A 0))))) (C (A 0) (A 1))))

/-- The arm `+msg-need-ord`. -/
def msgArm : Noun := C (A 7) (C (C (A 8) (C (C (A 1) msgBunt) (C (C (A 1) msgBody) (C (A 0) (A 1))))) msgHint)

/-- `+msg-need-ord` is arm `20` of `K`. -/
theorem msg_at : slot? 20 compK = some msgArm := by kernel_rfl

theorem msg_arm (d : Noun) : nock d msgArm = some (C msgBody (C msgBunt d)) := by
  unfold msgArm msgHint; generalize msgBody = B; generalize msgBunt = U; simp [nock_exec]

/-- **`+msg-need-ord` of two equal shapes** is that shape. -/
theorem msg_eq (X LESS K : Noun) : nock (C msgBody (C (C X (C X LESS)) K)) msgBody = some X := by
  conv => { lhs; arg 2; unfold msgBody }
  generalize msgRest = R
  simp [nock_exec, eqCode_self]

/-! ## The product -/

end Compiler
end Formalization
