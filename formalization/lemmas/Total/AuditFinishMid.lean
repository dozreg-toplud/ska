import lemmas.Total.FinishMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! Audit of `FinishMid.lean` (track TOT, run twenty-two, task 1): the predicate `MidN` of the states between the
steps behind the walk of the compile by arguments, and the statements of the steps.  `CoerceMid`, `SoftMid`,
`BakeMid`, `PesMid`, `StraightN` are DEFINITIONS (statements); which of them are theorems is said in the files
that prove them. -/

open Formalization.SkaModel.Total

#check @midView
#check @MidN
#check @CoerceMid
#check @SoftMid
#check @BakeMid
#check @PesMid
#check @StraightN
