import checks.Ska.DefFirstRunCheck

/-! # `DefFirst`'s run invariant, EXECUTED: the facts of the proved case of `+soft-emit` (track O49j,
TEST ONLY)

One of the guard files of `DefFirstRunCheck.lean` (the runner).  Here: at the finish the stages [30]
and [31]. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, finishes, and per stage the records that fail:
-- (track O49j) [30] the facts `Raw.SoftK1Facts` (but `sese`, part of [22]) at every entry of kind 1
-- with tries whose `+soft-free` holds before the entry (`k1W`, `Raw.SoftK1`); [31] no such entry
-- (fails: the records [30] covers)
#guard tallyF [30, 31] == [(257, 257, [0, 11]), (171, 171, [0, 12]), (55, 55, [0, 0]), (18, 18, [0, 6])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
