import proofs.Link.Analysis.EvArms
import proofs.Link.Analysis.FamArms
import proofs.generated.Pill.Arm.In
import proofs.Link.Hoon.TreapSet

/-!
# The try of a call by `+ev`, in the case `[%2 p=^ q=*]` of `fol-loop`

The case first runs `+eval:ev` where the call may be tried, counts the try, pins what the run read and makes its
registrations (`Ana.evStep`), and then folds the call (`Ana.foldOut`) or goes on as it did without the evaluator.  The
battery of the trap is cut into the parts of this, `op2New` to `op2Call`, and each part has a theorem here, over `nockW c`
with any `c` that is `nock` off `FFar`.  `FolLoopCall.lean` puts them together.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

set_option linter.unusedSimpArgs false

/-! ## The parts of the battery -/

/-- The part of the `%2` case for `fol-new`. -/
def op2New : Noun :=
  (C (A 0) (A 41))

/-- The part of the `%2` case for `try`. -/
def op2Try : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2145386494)))) (C (C (A 1) (A 1)) (C (A 1) (A
  0))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4290772990)))) (C (C (A 1) (A 1)) (C (A
  1) (A 0))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 148) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 2) (C (A 10)
  (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A
  8589934591)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 16769022))) (C (A 0) (A 2)))))))) (C (A 9) (C
  (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 524284)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (C (A 0) (C (A 0)
  (A 0))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 15)))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 1375) (C (A 0)
  (A 2097151)))))))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 62)) (C (C (A 1) (A 0))
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 232)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 1) (A
  1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A
  1)))))

/-- The part of the `%2` case for `kok`. -/
def op2Kok : Noun :=
  (C (A 8) (C (C (A 9) (C (A 1532) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A
  501)) (C (A 0) (A 32766)))) (C (A 0) (A 2))))))))

/-- The part of the `%2` case for `ran`: the run of `+ev`. -/
def op2Ran : Noun :=
  (C (A 6) (C (C (A 0) (A 6)) (C (C (C (A 1) (A 0)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 380) (C (A 0) (A
  8388607)))) (C (A 9) (C (A 2811) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1012)) (C (C (A 0) (A 2147221502)) (C (C (A
  0) (A 4294443006)) (C (C (A 0) (A 8588886014)) (C (C (A 0) (A 1013)) (C (A 0) (A 6)))))))) (C (A 0) (A 2)))))))) (C
  (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 14)) (C (C (A 0) (A 8587837438)) (C
  (A 8) (C (C (A 8) (C (C (A 9) (C (A 4) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0)
  (A 1013)) (C (A 0) (A 501)))) (C (A 0) (A 2)))))))) (C (A 3) (C (A 0) (A 2)))))))))) (C (A 0) (A 2))))))))) (C (A
  1) (A 0)))))

/-- The part of the `%2` case for the decrement of `bud`. -/
def op2Bud : Noun :=
  (C (A 10) (C (C (A 34355544062) (C (A 6) (C (C (A 0) (A 14)) (C (C (A 8) (C (C (A 9) (C (A 2398) (C (A 0) (A
  137438953471)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 68715282430))) (C (A 0) (A 2)))))))) (C (A 0)
  (A 34355544062)))))) (C (A 0) (A 1))))

/-- The part of the `%2` case for the count of the tries. -/
def op2Tries : Noun :=
  (C (A 10) (C (C (A 70360154243070) (C (A 6) (C (C (A 0) (A 14)) (C (C (A 4) (C (A 0) (A 70360154243070))) (C (A 0)
  (A 70360154243070)))))) (C (A 0) (A 1))))

/-- The part of the `%2` case for the count of the waste. -/
def op2Waste : Noun :=
  (C (A 10) (C (C (A 140720308486143) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 5) (C (C
  (A 1) (A 0)) (C (A 0) (A 4)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A
  10)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A
  137438953471)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 281457796841471)) (C (A 0) (A 27)))) (C (A
  0) (A 2)))))))) (C (A 0) (A 140720308486143)))))) (C (A 0) (A 1))))

/-- The part of the `%2` case for `red`. -/
def op2Red : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 4)))) (C
  (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 10)))) (C (A 1) (A 1))))) (C (A 1)
  (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 5)) (C (C (A 0) (A 14)) (C (A 0) (A
  30)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A
  4)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 5))) (C (C (A 5) (C (C (A 1) (A 112)) (C (A 0) (A 10)))) (C (A 1) (A
  1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 5)) (C (C (A 0) (A 62))
  (C (A 0) (A 126)))))) (C (A 11) (C (C (A 1936945012) (C (A 1) (A 0))) (C (A 1) (A 0))))))))))

/-- The part of the `%2` case for the pins and the registrations of a run. -/
def op2Pin : Noun :=
  (C (A 10) (C (C (A 16382) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 7) (C (C (A 10) (C (C (A 32764) (C (A 8)
  (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 134217727)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A
  2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65532)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 87) (C (A 0)
  (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (A 0) (A 4085)))) (C (A 0) (A
  2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 4294705150) (C (A 8) (C (C (A
  8) (C (C (A 9) (C (A 3128703) (C (A 0) (A 137438953471)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A
  27))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) fol_loop.fas) (C (A 9) (C (A 2) (C (A 0) (A 1))))))))) (C (A 0) (A
  1)))) (C (A 0) (A 16382)))))) (C (A 0) (A 16382)))))) (C (A 0) (A 1))))

/-- The part of the `%2` case for `part`. -/
def op2Part : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C
  (C (A 6) (C (C (A 3) (C (A 0) (A 13))) (C (C (A 5) (C (C (A 1) (A 112)) (C (A 0) (A 26)))) (C (A 1) (A 1))))) (C (A
  1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (C (A 0) (A 110)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A
  86) (C (A 0) (A 134217727)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C
  (A 0) (A 478)) (C (A 0) (A 4085)))) (C (A 0) (A 2)))))))))) (C (A 1) (A 0)))))

/-- The part of the `%2` case for `pval`. -/
def op2Pval : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 14))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 28)))) (C
  (C (A 6) (C (C (A 3) (C (A 0) (A 29))) (C (C (A 5) (C (C (A 1) (A 112)) (C (A 0) (A 58)))) (C (A 1) (A 1))))) (C (A
  1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (A 1) (A 0)) (C (A 0) (A 118))) (C (A 1) (A 0)))))

/-- The part of the `%2` case for the count of the parts. -/
def op2Parts : Noun :=
  (C (A 10) (C (C (A 1125882726973438) (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 4) (C (A 0) (A
  1125882726973438))) (C (A 0) (A 1125882726973438)))))) (C (A 0) (A 1))))

/-- The test of the `%2` case for a fold. -/
def op2FoldTest : Noun :=
  (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 6) (C
  (C (A 3) (C (A 0) (A 13))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 26)))) (C (A 1) (A 1))))) (C (A 1) (A 1)))))
  (C (A 1) (A 1)))))

/-- The product of a fold. -/
def op2Fold : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 32764) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 134217727)))) (C (A 9)
  (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65532)) (C (A 7) (C (C (A 0)
  (A 3)) (C (A 8) (C (C (A 9) (C (A 87) (C (A 0) (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7)
  (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 2037)))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0)
  (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 35182224605182) (C (A 4) (C (A 0) (A 35182224605182)))) (C (A 0) (A 1))))
  (C (A 7) (C (C (A 10) (C (C (A 70364449210366) (C (A 8) (C (C (A 9) (C (A 36) (C (A 0) (A 274877906943)))) (C (A 9)
  (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 140733193388030)) (C (A 0) (A 479)))) (C (A 0) (A 2))))))))) (C (A 0)
  (A 1)))) (C (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 21878) (C (A 0) (A 33554431)))) (C (A 9) (C (A 2) (C
  (A 10) (C (C (A 6) (C (A 0) (A 1020))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 21878) (C (A
  0) (A 33554431)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))) (C (C (A 1) (A
  0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 54))) (C (C (C (C (A 1) (A 0)) (C (A
  0) (A 54))) (C (A 1) (A 0))) (C (A 1) (A 0)))) (C (C (C (A 1) (A 7)) (C (C (C (A 0) (A 508)) (C (A 0) (A 252))) (C
  (C (A 1) (A 1)) (C (A 0) (A 54))))) (C (C (C (C (A 1) (A 0)) (C (A 0) (A 54))) (C (A 1) (A 0))) (C (A 1) (A
  1))))))) (C (A 0) (A 16382)))))))))

/-- The `%2` case once the try of `+ev` is done: the inline branch and the trap of a direct call. -/
def op2Call : Noun :=
  (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 16382)))) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A
  4094)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 3055) (C (A 0) (A
  134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A
  8) (C (C (A 9) (C (A 49148) (C (A 0) (A 134217727)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2044)))
  (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A
  1))))) (C (C (A 7) (C (C (A 10) (C (C (A 131068) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A
  536870911)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A
  262140)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 87) (C (A 0) (A 536870911)))) (C (A 9) (C (A 2) (C
  (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 8181)))) (C (A 0) (A 2))))))))))))
  (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A
  9) (C (A 2) (C (A 10) (C (C (A 510) (C (A 0) (A 254))) (C (A 10) (C (C (A 254) (C (A 0) (A 4090))) (C (A 0) (A
  1023)))))))))) (C (A 7) (C (C (A 10) (C (C (A 131070) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A
  4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 7)) (C (C (A 0) (A 4092)) (C (A 0) (A 4)))) (C (C (A 6) (C (C (A 6) (C (C
  (A 3) (C (A 0) (A 14))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 10)) (C (A 0) (A 29))))) (C (A 1) (A
  1)))) (C (A 0) (A 131070))))))))))))) (C (A 7) (C (C (A 8) (C (C (A 1) fol_loop.direct) (C (A 11) (C (C (A
  1953718630) (C (A 1) (C (A 630197261683187328571663712969225527296355323614998066065262) (C (C (A 0) (A
  137438953471)) (A 0))))) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))

/-- The part of the `%2` case after the pins. -/
def op2After : Noun :=
  C (A 6) (C op2FoldTest (C op2Fold (C (A 8) (C op2Part (C (A 8) (C op2Pval (C (A 7) (C op2Parts (op2Call)))))))))

/-- The `%2` case of a call with a known formula. -/
def op2Direct : Noun :=
  C (A 8) (C op2New (C (A 8) (C op2Try (C (A 8) (C op2Kok (C (A 8) (C op2Ran (C (A 7) (C op2Bud (C (A 7) (C op2Tries (C (A 7) (C op2Waste (C (A 8) (C op2Red (C (A 7) (C op2Pin (op2After))))))))))))))))))

/-- A branch of the trap that the `%2` case does not take. -/
noncomputable def folCons : Noun := (slot? 254 fol_loop.battery).getD (A 0)

/-- A branch of the trap that the `%2` case does not take. -/
noncomputable def folOp0 : Noun := (slot? 2046 fol_loop.battery).getD (A 0)

/-- A branch of the trap that the `%2` case does not take. -/
noncomputable def folOp1 : Noun := (slot? 16382 fol_loop.battery).getD (A 0)

/-- A branch of the trap that the `%2` case does not take. -/
noncomputable def folRest : Noun := (slot? 131071 fol_loop.battery).getD (A 0)

/-- The battery of the trap with the parts of the `%2` case. -/
noncomputable def folHead : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 510))) (C (C
  (A 3) (C (A 0) (A 1020))) (C (A 1) (A 1))))) (C folCons (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 510))) (C (C
  (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 1020)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1021))) (C (C (A 1)
  (A 1)) (C (A 1) (A 0))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C folOp0 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0)
  (A 510))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 1020)))) (C (A 1) (A 1))))) (C folOp1 (C (A 6) (C (C (A 6) (C
  (C (A 3) (C (A 0) (A 510))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 1020)))) (C (C (A 6) (C (C (A 3)
  (C (A 0) (A 1021))) (C (C (A 3) (C (A 0) (A 2042))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C
  (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 510) (C (A 0)
  (A 2042))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C
  (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C
  (A 2) (C (A 10) (C (C (A 510) (C (A 0) (A 4091))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A
  0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C
  (A 1) (A 1684631414)) (C (A 0) (A 52)))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1684631414)) (C (A
  0) (A 20)))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (C (C (C (A 1) (A 2)) (C (C (A 0) (A 12)) (C (C (A 0)
  (A 4)) (C (A 1) (A 0))))) (C (A 1) (C (C (A 1684631414) (A 0)) (A 1)))) (C (A 0) (A 510))) (C (A 6) (C (C (A 6) (C
  (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 40)))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 41))) (C (C (A 6) (C (C (A 6) (C
  (C (A 0) (A 62)) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C
  (A 1) (A 1))))) (C op2Direct (C (A 7) (C (C (A 10) (C (C (A 2042) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A
  0) (A 4194303)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A
  4090)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 87) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C (A
  10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 53)))) (C (A 0) (A 2)))))))))))) (C (A
  0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 4086) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42)
  (C (A 0) (A 4194303)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0)
  (A 8182)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 87) (C (A 0) (A 4194303)))) (C (A 9) (C (A 2) (C
  (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 53)))) (C (A 0) (A 2)))))))))))) (C
  (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (C (C (C (A 1) (A 2)) (C (C (A 0) (A 12)) (C (C (A 0) (A 4)) (C (A 1) (A
  0))))) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 1) (C (C (A 1) (A 0)) (A 0))))) (C (A 1) (A 1)))) (C (A 0) (A
  510))))))))))))))))))))))))))))) folRest))))))))))))))))

theorem folHead_eq : fol_loop.battery = folHead := by kernel_rfl

variable {R : Type}

/-- The subject of the case from `fol-new` on: `[fol-new f s]` on the subject of the trap. -/
noncomputable def callSubj (regsNoun : R → Noun) (rest fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)
    (fn nf ns : Noun) (gen : GenS FinMap R) : Noun :=
  C fn (C nf (C ns (folSubj regsNoun rest fol sub seat mk bc df gen)))

/-- The noun of a product `s` of `fol-loop`, in parts. -/
def prodN (nm : Noun) (c : Cape) (d src fl : Noun) : Noun := C nm (C (C (C c.toNoun d) src) fl)

/-- `try`: whether the Hoon tries a call on a subject with the cape `sc`. -/
noncomputable def tryB (cx : RunCtx) (df : Bool) (sc : Cape) (gen : GenS FinMap R) : Bool :=
  decide (df = false ∧ sc ≠ Cape.no ∧ gen.st.eva ≠ 0 ∧ gen.st.bud ≠ 0 ∧
    (Treap.gut gen.st.kith cx.id Kith.bunt).dep ≤ evDeep)

variable (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f) (regsNoun : R → Noun)
  (cx : RunCtx) (rest : Noun) (hana : slot? 1023 rest = some ana)
  (fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)

set_option maxHeartbeats 1000000 in
include hcf hana in
theorem op2_try (hid : slot? 124 rest = some (identNoun cx.id)) (fn nf m1 sd src1 fl1 : Noun) (sc : Cape)
    (gen : GenS FinMap R) :
    nockW c (callSubj regsNoun rest fol sub seat mk bc df fn nf (prodN m1 sc sd src1 fl1) gen) op2Try
      = some (flag (tryB cx df sc gen)) := by
  have hl1 := rest_layer1 hana
  have hl2 := rest_layer2 hana
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  have hkith : nock (C by.gut.battery (C (C (identNoun cx.id) (Kith.bunt : Kith FinMap).toNoun)
      (C by.battery (C (Treap.toNoun Kith.toNoun kith) layer2)))) by.gut.battery
      = some (Treap.gut kith cx.id Kith.bunt).toNoun :=
    gut_finMap layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ Kith.toNoun kith cx.id Kith.bunt
  have hlte := lte_gate layer1 arith_layer1.2.2.2.1 (Treap.gut kith cx.id Kith.bunt).dep 1024
  generalize hme : Treap.gut kith cx.id Kith.bunt = me at hkith hlte
  obtain ⟨up, n, near, dep⟩ := me
  have hbK : Kith.toNoun (Kith.bunt : Kith FinMap) = C (A 0) (C (A 0) (C (A 0) (A 0))) := by
    unfold Kith.bunt Kith.toNoun; simp [unitNoun, empty_toNoun]
  rw [hbK] at hkith
  simp only [Kith.toNoun] at hkith hlte
  have ht : tryB cx df sc (⟨want, indi, seek, callees, area, low, back, g, done, order, stk, fam, kith, next, moved, tick,
      ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ : GenS FinMap R)
      = decide (df = false ∧ sc ≠ Cape.no ∧ eva ≠ 0 ∧ bud ≠ 0 ∧ dep ≤ 1024) := by
    unfold tryB; simp only [hme, evDeep]
  rw [ht]
  unfold callSubj folSubj prodN
  simp only [GenS.toNoun, SkaState.toNoun]
  nockW_open op2Try
  by_cases h1 : eva = 0
  · subst h1; simp (disch := ffar_disch) [nock_exec, flag]
  have h1' : ¬ (0 = eva) := fun h => h1 h.symm
  by_cases h2 : bud = 0
  · subst h2; simp (disch := ffar_disch) [nock_exec, flag, h1, h1']
  have h2' : ¬ (0 = bud) := fun h => h2 h.symm
  by_cases h3 : dep ≤ 1024
  · cases df <;> cases sc <;>
      simp (disch := ffar_disch) [nock_exec, hcf, hl1, hl2, hana, hid, by_arm, by.gut.arm_at, hkith, lte.arm_at, lte_arm, hlte,
        evDeep_at, flag, Hoon.loob, h1, h1', h2, h2', h3, Cape.toNoun]
  · simp (disch := ffar_disch) [nock_exec, hcf, hl1, hl2, hana, hid, by_arm, by.gut.arm_at, hkith, lte.arm_at, lte_arm, hlte,
        evDeep_at, flag, Hoon.loob, h1, h1', h2, h2', h3]

include hcf hana in
theorem op2_kok (hk : slot? 2 rest = some cx.kon.toNoun) (tr fn nf m1 sd src1 fl1 : Noun) (sc : Cape) (gen : GenS FinMap R) :
    nockW c (C tr (callSubj regsNoun rest fol sub seat mk bc df fn nf (prodN m1 sc sd src1 fl1) gen)) op2Kok
      = some (konOf cx.kon src1).toNoun := by
  have h := kon_of_gate cx.kon src1
  unfold callSubj folSubj prodN
  nockW_open op2Kok
  generalize sc.toNoun = nsc
  generalize gen.toNoun regsNoun = ng
  simp (disch := ffar_disch) [nock_exec, hcf, hana, hk, konOf_at, konOf_arm, h]

set_option maxHeartbeats 1000000 in
include hcf hana in
theorem op2_ran {ev : EvCall R → Option EvEnd} (hev : EvRuns c regsNoun ev) (tr : Bool) (kok : Cape)
    (fn m1 m2 sd src1 src2 fl1 fl2 fa fb : Noun) (sc fc : Cape) (gen : GenS FinMap R) :
    nockW c (C kok.toNoun (C (flag tr) (callSubj regsNoun rest fol sub seat mk bc df (C fa fb) (prodN m2 fc fn src2 fl2)
        (prodN m1 sc sd src1 fl1) gen))) op2Ran
      = if tr = true then (ev ⟨Sock.mk sc sd, gen.st.regs, gen.st.sta, src1, kok, C fa fb, gen.st.eva, batteryOf src1 src2⟩).map
          fun e => C (A 0) e.toNoun else some (A 0) := by
  have hlib := rest_lib hana
  have e1 : ∀ s, c s evArm = nock s evArm := fun s => hcf s _ evArm_far
  have e2 : ∀ s, c s evEvalArm = nock s evEvalArm := fun s => hcf s _ evEvalArm_far
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  obtain ⟨u, hb, hu⟩ := battery_of_gate src1 src2
  have h := hev ⟨Sock.mk sc sd, regs, sta, src1, kok, C fa fb, eva, batteryOf src1 src2⟩
  unfold evGate at h
  rw [← hu] at h ⊢
  unfold callSubj folSubj prodN
  simp only [GenS.toNoun, SkaState.toNoun, Sock.toNoun] at h ⊢
  nockW_open op2Ran
  cases tr
  · simp (disch := ffar_disch) [nock_exec, flag]
  · cases u <;> simp only [Option.isSome, flag, unitNoun, Bool.false_eq_true, ↓reduceIte] at h hb ⊢ <;>
      simp (disch := ffar_disch) [nock_exec, hcf, hana, hlib, ev_at, e1, e2, ev_arm, evEval_at, evEval_arm, batteryOf_at,
        batteryOf_arm, hb, h, flag, unitNoun] <;>
      (generalize ev _ = r; cases r <;> rfl)

/-- The state that the try leaves: counted where there was one. -/
def countO (o : Option EvEnd) (gen : GenS FinMap R) : GenS FinMap R :=
  match o with
  | none => gen
  | some e => countTry e gen

set_option maxHeartbeats 1000000 in
include hcf hana in
/-- The counts of a try. -/
theorem op2_count (o : Option EvEnd) (nkok fn nf m1 sd src1 fl1 : Noun) (sc : Cape) (gen : GenS FinMap R)
    (hb : o.isSome = true → gen.st.bud ≠ 0) (K : Noun) :
    nockW c (C (unitNoun EvEnd.toNoun o) (C nkok (C (flag o.isSome) (callSubj regsNoun rest fol sub seat mk bc df fn nf
        (prodN m1 sc sd src1 fl1) gen)))) (C (A 7) (C op2Bud (C (A 7) (C op2Tries (C (A 7) (C op2Waste K))))))
      = nockW c (C (unitNoun EvEnd.toNoun o) (C nkok (C (flag o.isSome) (callSubj regsNoun rest fol sub seat mk bc df fn nf
        (prodN m1 sc sd src1 fl1) (countO o gen))))) K := by
  have hl1 := rest_layer1 hana
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  obtain ⟨runs, passes, lateRuns, misses, culled, folds, fuel, tries, parts, waste⟩ := stats
  unfold callSubj folSubj prodN
  unfold op2Bud op2Tries op2Waste
  cases o with
  | none =>
    simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, countO, unitNoun, Option.isSome, flag]
    simp (disch := ffar_disch) [nock_exec]
    rfl
  | some e =>
    have hb' : 0 < bud := Nat.pos_of_ne_zero (hb rfl)
    have hd := dec_gate layer1 bud hb'
    cases e with
    | full pro rid fas used =>
      simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, countO, countTry, EvEnd.waste, unitNoun, Option.isSome, flag,
        EvEnd.toNoun]
      simp (disch := ffar_disch) [nock_exec, hcf, hl1, dec.arm_at, dec_arm, hd]
      rfl
    | part v sok src rid fas used =>
      simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, countO, countTry, EvEnd.waste, unitNoun, Option.isSome, flag,
        EvEnd.toNoun]
      simp (disch := ffar_disch) [nock_exec, hcf, hl1, dec.arm_at, dec_arm, hd]
      rfl
    | fail used =>
      have ha := add_gate layer1 arith_layer1.1.2 waste used
      simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, countO, countTry, EvEnd.waste, unitNoun, Option.isSome, flag,
        EvEnd.toNoun]
      simp (disch := ffar_disch) [nock_exec, hcf, hl1, dec.arm_at, dec_arm, hd, add.arm_at, add_arm, ha]
      rfl

/-! ## The registrations of a run -/

theorem has_in_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) (k : κ) :
    nock (C in.has.battery (C (TKey.enc k) (C in.battery (C (Treap.setNoun m) layer2)))) in.has.battery
      = some (loob (Treap.has m k)) := by
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (FinMap.setNoun m) (TKey.enc k) (FinMap.isSet_setNoun m)
  show nock (C in.has.battery (C (TKey.enc k) (C in.battery (C (FinMap.setNoun m) layer2)))) in.has.battery = _
  rw [has_in_gate layer2 gorIn_morIn_layer2.1 _ _ t ht]
  congr 2
  apply Bool.eq_iff_iff.2
  rw [hiff, FinMap.has_setNoun]
  constructor
  · rintro ⟨k', h1, h2⟩
    rw [TKey.enc_inj _ _ h2.symm] at h1
    show (m.1 k).isSome = true
    rw [h1]; rfl
  · intro h
    refine ⟨k, ?_, rfl⟩
    show m.1 k = some ()
    revert h
    show (m.1 k).isSome = true → m.1 k = some ()
    cases m.1 k <;> simp

/-- The subject of the loop over the registrations. -/
noncomputable def fasSubj (rest fol : Noun) (sub : Anno) (seat mk : Option Noun) (bc df : Bool)
    (nred nran nkok ntr fn nf ns : Noun) (gen : GenS FinMap R) (fas : List (Sock × Sock)) : Noun :=
  C fol_loop.fas (C (fasNoun fas) (C nred (C nran (C nkok (C ntr
    (callSubj regsNoun rest fol sub seat mk bc df fn nf ns gen))))))

set_option maxHeartbeats 1000000 in
include hana in
theorem fas_loop {env : Env R} (hreg : RegisterFastIs regsNoun env) (nred nran nkok ntr fn nf ns : Noun) :
    ∀ (fas : List (Sock × Sock)) (gen : GenS FinMap R),
      nock (fasSubj regsNoun rest fol sub seat mk bc df nred nran nkok ntr fn nf ns gen fas) fol_loop.fas
        = (regFas env fas (gen.st.faz, gen.st.regs)).map fun r => regsNoun r.2
  | [], gen => by
    obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
    obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
    unfold fasSubj callSubj folSubj
    simp only [fasNoun, listNoun, GenS.toNoun, SkaState.toNoun, regFas, Option.map_some]
    nock_open fol_loop.fas
    simp [nock_exec]
  | (p, q) :: fas, gen => by
    have hl2 := rest_layer2 hana
    have ih := fas_loop hreg nred nran nkok ntr fn nf ns fas
    have hb := ev_bat_gate q
    have hr := hreg p q gen.st.regs
    obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
    obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
    have ih1 := ih ⟨want, indi, seek, callees, area, low, back, g, done, order, stk, fam, kith, next, moved, tick, ticks,
      regs, sta, eva, bud, faz, caps, kons, stats⟩
    have ih2 := fun f r => ih ⟨want, indi, seek, callees, area, low, back, g, done, order, stk, fam, kith, next, moved, tick,
      ticks, r, sta, eva, bud, f, caps, kons, stats⟩
    unfold fasSubj callSubj folSubj at ih1 ih2 ⊢
    simp only [GenS.toNoun, SkaState.toNoun] at ih1 ih2 hr ⊢
    have hc : fasNoun ((p, q) :: fas) = C (C p.toNoun q.toNoun) (fasNoun fas) := rfl
    rw [hc]
    generalize fasNoun fas = nfas at ih1 ih2 ⊢
    conv => lhs; arg 2; unfold fol_loop.fas
    simp only [regFas]
    cases eb : evBat q with
    | none =>
      rw [eb] at hb
      cases er : env.registerFast p q regs with
      | none =>
        rw [er] at hr
        simp [nock_exec, hana, evBat_at, evBat_arm, hb, unitNoun, fol_loop.register_fast.arm_at, register_fast_arm, hr]
      | some r =>
        rw [er, Option.map_some] at hr
        simp [nock_exec, hana, evBat_at, evBat_arm, hb, unitNoun, fol_loop.register_fast.arm_at, register_fast_arm, hr]
        exact ih2 _ _
    | some b =>
      rw [eb] at hb
      have hh : nock (C in.has.battery (C b (C in.battery (C (Treap.setNoun faz) layer2)))) in.has.battery
          = some (loob (Treap.has faz b)) := has_in_setNoun faz b
      have hp : nock (C in.put.battery (C b (C in.battery (C (Treap.setNoun faz) layer2)))) in.put.battery
          = some (Treap.setNoun (Treap.ins faz b)) :=
        put_in_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.putInF_setNoun faz b)
      have hcell : ∃ b1 b2, b = C b1 b2 := by
        unfold evBat at eb
        split at eb <;> try cases eb
        split at eb <;> cases eb
        exact ⟨_, _, rfl⟩
      obtain ⟨b1, b2, rfl⟩ := hcell
      cases et : Treap.has faz (C b1 b2) with
      | true =>
        rw [et] at hh
        simp [nock_exec, hana, hl2, evBat_at, evBat_arm, hb, unitNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hh,
          Hoon.loob, et]
        exact ih1
      | false =>
        rw [et] at hh
        cases er : env.registerFast p q regs with
        | none =>
          rw [er] at hr
          simp [nock_exec, hana, hl2, evBat_at, evBat_arm, hb, unitNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hh,
            Hoon.loob, in.put.arm_at, put_in_arm, hp, fol_loop.register_fast.arm_at, register_fast_arm, hr, et, er]
        | some r =>
          rw [er, Option.map_some] at hr
          simp [nock_exec, hana, hl2, evBat_at, evBat_arm, hb, unitNoun, in.arm_at, in_arm, in.has.arm_at, has_in_arm, hh,
            Hoon.loob, in.put.arm_at, put_in_arm, hp, fol_loop.register_fast.arm_at, register_fast_arm, hr, et, er]
          exact ih2 _ _

/-- `red` as a noun. -/
def redNoun (o : Option EvEnd) : Noun := unitNoun (fun r : Cape × List (Sock × Sock) => C r.1.toNoun (fasNoun r.2)) (o.bind EvEnd.red)

/-- The state after the pins of a try. -/
noncomputable def pinO (env : Env R) (src : Noun) (o : Option EvEnd) (gen : GenS FinMap R) : Option (GenS FinMap R) :=
  match o with
  | none => some gen
  | some e => pinRun env src e gen

theorem fasNoun_rev (l : List (Sock × Sock)) : fasNoun l = listN (l.map fun p => C p.1.toNoun p.2.toNoun) := by
  induction l with
  | nil => rfl
  | cons p l ih => unfold fasNoun at ih ⊢; rw [listNoun_cons, ih]; rfl

include hcf in
theorem op2_red (o : Option EvEnd) (X : Noun) :
    nockW c (C (unitNoun EvEnd.toNoun o) X) op2Red = some (redNoun o) := by
  nockW_open op2Red
  rcases o with _ | ⟨_ | _ | _⟩ <;>
    simp (disch := ffar_disch) [nock_exec, unitNoun, EvEnd.toNoun, redNoun, EvEnd.red]

set_option maxHeartbeats 2000000 in
include hcf hana in
/-- The pins and the registrations of a run. -/
theorem op2_pin {env : Env R} (hreg : RegisterFastIs regsNoun env) (o : Option EvEnd) (nran nkok ntr fn nf m1 sd src1 fl1 : Noun)
    (sc : Cape) (gen : GenS FinMap R) :
    nockW c (C (redNoun o) (C nran (C nkok (C ntr (callSubj regsNoun rest fol sub seat mk bc df fn nf
        (prodN m1 sc sd src1 fl1) gen))))) op2Pin
      = (pinO env src1 o gen).map fun g => C (redNoun o) (C nran (C nkok (C ntr (callSubj regsNoun rest fol sub seat mk bc df
          fn nf (prodN m1 sc sd src1 fl1) g)))) := by
  have hlib := rest_lib hana
  have hl2 := rest_layer2 hana
  cases hr : o.bind EvEnd.red with
  | none =>
    have hp : pinO env src1 o gen = some gen := by
      rcases o with _ | e
      · rfl
      · simp only [Option.bind_some] at hr; simp only [pinO, pinRun, hr]
    rw [hp]
    unfold redNoun callSubj folSubj prodN
    rw [hr]
    nockW_open op2Pin
    simp (disch := ffar_disch) [nock_exec, unitNoun]
  | some r =>
    obtain ⟨rid, fas⟩ := r
    have hp : pinO env src1 o gen = (regFas env fas.reverse (gen.st.faz, gen.st.regs)).map fun r =>
        { gen with want := Ca.uni gen.want (distribute rid src1), st := { gen.st with regs := r.2 } } := by
      rcases o with _ | e
      · cases hr
      · simp only [Option.bind_some] at hr; simp only [pinO, pinRun, hr]
    rw [hp]
    have hloop := fas_loop regsNoun rest hana fol sub seat mk bc df hreg (redNoun o) nran nkok ntr fn nf
      (prodN m1 sc sd src1 fl1) fas.reverse { gen with want := Ca.uni gen.want (distribute rid src1) }
    have hfl := flop_gate layer2 homoIn_layer2 (fas.map fun p => C p.1.toNoun p.2.toNoun)
    rw [← List.map_reverse, ← fasNoun_rev, ← fasNoun_rev] at hfl
    have hd := distribute_pill rid src1
    have hu := ca_uni_pill gen.want (distribute rid src1)
    have hrn : redNoun o = C (A 0) (C rid.toNoun (fasNoun fas)) := by unfold redNoun; rw [hr]; rfl
    unfold fasSubj at hloop
    rw [hrn] at hloop ⊢
    unfold callSubj folSubj prodN at hloop ⊢
    obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
    obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
    simp only [GenS.toNoun, SkaState.toNoun] at hloop hu ⊢
    generalize flag df = n1 at hloop ⊢
    generalize flag bc = n2 at hloop ⊢
    generalize unitNoun id mk = n3 at hloop ⊢
    generalize unitNoun id seat = n4 at hloop ⊢
    generalize hn5 : unitNoun (fun x => x) area = n5 at hloop ⊢
    generalize hn6 : flag back = n6 at hloop ⊢
    generalize hn7 : flag sta = n7 at hloop ⊢
    have hf1 : ∀ s, c s fol_loop.fas = nock s fol_loop.fas := fun s => hcf s _ (by decide)
    nockW_open op2Pin
    cases ef : regFas env fas.reverse (faz, regs) with
    | none =>
      rw [ef] at hloop
      simp (disch := ffar_disch) [nock_exec, hcf, hana, hlib, hl2, ca.lib.arm_at, ca_lib_arm, ca.uni.arm_at, ca_uni_arm,
        distribute.arm_at, distribute_arm, hd, hu, flop.arm_at, flop_arm, hfl, hf1, hloop]
    | some r =>
      rw [ef] at hloop
      simp (disch := ffar_disch) [nock_exec, hcf, hana, hlib, hl2, ca.lib.arm_at, ca_lib_arm, ca.uni.arm_at, ca_uni_arm,
        distribute.arm_at, distribute_arm, hd, hu, flop.arm_at, flop_arm, hfl, hf1, hloop]
      exact ⟨hn5.symm, hn6.symm, hn7.symm⟩

/-! ## The product of the case -/

theorem op2_foldTest (o : Option EvEnd) (nred X : Noun) :
    nockW c (C nred (C (unitNoun EvEnd.toNoun o) X)) op2FoldTest
      = some (flag (match o with | some (EvEnd.full ..) => true | _ => false)) := by
  nockW_open op2FoldTest
  rcases o with _ | ⟨_ | _ | _⟩ <;> simp (disch := ffar_disch) [nock_exec, unitNoun, EvEnd.toNoun, flag] <;> rfl

set_option maxHeartbeats 1000000 in
include hcf hana in
/-- **A fold.** -/
theorem op2_fold (pro : Noun) (rid : Cape) (fas : List (Sock × Sock)) (used : Nat) (nred nkok ntr fn : Noun) (s f : FolOut)
    (gen : GenS FinMap R) :
    nockW c (C nred (C (unitNoun EvEnd.toNoun (some (EvEnd.full pro rid fas used))) (C nkok (C ntr
        (callSubj regsNoun rest fol sub seat mk bc df fn f.toNoun s.toNoun gen))))) op2Fold
      = some (folOutNoun regsNoun (foldOut s f pro, countFold f.prod.src used gen)) := by
  have hlib := rest_lib hana
  have hl1 := rest_layer1 hana
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  obtain ⟨runs, passes, lateRuns, misses, culled, folds, fuel, tries, parts, waste⟩ := stats
  obtain ⟨ms, ⟨ss, srcs⟩, fs⟩ := s
  obtain ⟨mf, ⟨sf, srcf⟩, ff⟩ := f
  have hd := distribute_pill Cape.yes srcf
  rw [cape_yes_toNoun] at hd
  have hu := ca_uni_pill want (distribute Cape.yes srcf)
  have ha := add_gate layer1 arith_layer1.1.2 fuel used
  have h1 := safe_nomm_gate ana ms
  have h2 := safe_nomm_gate ana mf
  have hsn : slot? 21878 ana = some safe_nomm.arm := safe_nomm.arm_at
  unfold callSubj folSubj
  simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, unitNoun, EvEnd.toNoun, FolOut.toNoun, Anno.toNoun]
  nockW_open op2Fold
  cases e1 : safeNomm ms <;> cases e2 : safeNomm mf <;> rw [e1] at h1 <;> rw [e2] at h2 <;>
    simp (disch := ffar_disch) [nock_exec, hcf, hana, hlib, hl1, ca.lib.arm_at, ca_lib_arm, ca.uni.arm_at, ca_uni_arm,
      distribute.arm_at, distribute_arm, hd, hu, add.arm_at, add_arm, ha, hsn, safe_nomm_arm, h1, h2, Hoon.loob,
      folOutNoun, FolOut.toNoun, foldOut, countFold, foldNomm, e1, e2, Nomm.toNoun, Anno.toNoun, Sock.toNoun, Cape.toNoun,
      GenS.toNoun, SkaState.toNoun, Stats.toNoun, flag] <;>
    cases area <;> exact ⟨rfl, rfl, rfl⟩

/-- `part`: what stands for the product of a call whose product `+ev` knows in part. -/
def partO (src : Noun) : Option EvEnd → Option Anno
  | some (EvEnd.part _ sok esrc _ _ _) => some ⟨sok, Pi.compose esrc src⟩
  | _ => none

/-- `pval`. -/
def pvalO : Option EvEnd → Option EvVal
  | some (EvEnd.part v ..) => some v
  | _ => none

/-- The count of a product known in part. -/
def cntO (o : Option EvEnd) (gen : GenS FinMap R) : GenS FinMap R :=
  match o with
  | some (EvEnd.part ..) => countPart gen
  | _ => gen

set_option maxHeartbeats 1000000 in
include hcf hana in
/-- `part`, `pval` and the count of the parts. -/
theorem op2_part (o : Option EvEnd) (nred nkok ntr fn nf m1 sd src1 fl1 : Noun) (sc : Cape) (gen : GenS FinMap R) (K : Noun) :
    nockW c (C nred (C (unitNoun EvEnd.toNoun o) (C nkok (C ntr (callSubj regsNoun rest fol sub seat mk bc df fn nf
        (prodN m1 sc sd src1 fl1) gen))))) (C (A 8) (C op2Part (C (A 8) (C op2Pval (C (A 7) (C op2Parts K))))))
      = nockW c (C (unitNoun EvVal.toNoun (pvalO o)) (C (unitNoun Anno.toNoun (partO src1 o)) (C nred
          (C (unitNoun EvEnd.toNoun o) (C nkok (C ntr (callSubj regsNoun rest fol sub seat mk bc df fn nf
          (prodN m1 sc sd src1 fl1) (cntO o gen)))))))) K := by
  have hlib := rest_lib hana
  obtain ⟨want, indi, seek, callees, area, low, back, st⟩ := gen
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  obtain ⟨runs, passes, lateRuns, misses, culled, folds, fuel, tries, parts, waste⟩ := stats
  unfold callSubj folSubj prodN
  unfold op2Part op2Pval op2Parts
  rcases o with _ | ⟨_ | ⟨v, sok, esrc, rid, fas, used⟩ | _⟩
  · simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, cntO, unitNoun, pvalO, partO]
    simp (disch := ffar_disch) [nock_exec]
  · simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, cntO, unitNoun, pvalO, partO, EvEnd.toNoun]
    simp (disch := ffar_disch) [nock_exec]
  · have hc := pi_compose_pill esrc src1
    simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, cntO, countPart, unitNoun, pvalO, partO, EvEnd.toNoun, Anno.toNoun]
    simp (disch := ffar_disch) [nock_exec, hcf, hlib, pi.lib.arm_at, pi_lib_arm, pi.compose.arm_at, pi_compose_arm, hc]
  · simp only [GenS.toNoun, SkaState.toNoun, Stats.toNoun, cntO, unitNoun, pvalO, partO, EvEnd.toNoun]
    simp (disch := ffar_disch) [nock_exec]

end Compiler
end Formalization
