import checks.Ska.DefFirstRunCheck

/-! # `DefFirst`'s run invariant, EXECUTED: the facts of the proved case of `+soft-emit` (track O49j,
TEST ONLY)

One of the guard files of `DefFirstRunCheck.lean` (the runner).  Here: at the finish the stages [30],
[31] and [32]. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, finishes, and per stage the records that fail:
-- (track O49j; track O49k: both branches of `+soft-free`) [30] the facts `Raw.SoftK1Facts` (but `sese`,
-- part of [22]) at every entry of kind 1 with tries (`k1W`, `Raw.SoftK1`; the gaps where `+soft-free`
-- holds before the entry); [31] no such entry (fails: the records [30] covers); [32] no such entry whose
-- `+soft-free` fails (fails: the records with one; none: at kind 1 the flag branch is never taken)
#guard tallyF [30, 31, 32] == [(257, 257, [0, 11, 0]), (171, 171, [0, 12, 0]), (55, 55, [0, 0, 0]), (18, 18, [0, 6, 0])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
