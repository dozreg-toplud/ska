import checks.Ska.DefFirstRunCheck

/-! # `DefFirst`'s run invariant, EXECUTED: the facts of the try step of `+soft-emit` (track O49j, track
O49k; TEST ONLY)

One of the guard files of `DefFirstRunCheck.lean` (the runner).  Here: at the finish the stages [30]
to [36]. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, finishes, and per stage the records that fail:
-- (track O49j; track O49k: both branches of `+soft-free`) [30] the facts `Raw.SoftK1Facts` (but `sese`,
-- part of [22]) at every entry of kind 1 with tries (`k1W`, `Raw.SoftK1`; the gaps where `+soft-free`
-- holds before the entry); [31] no such entry (fails: the records [30] covers); [32] no such entry whose
-- `+soft-free` fails (fails: the records with one; none: at kind 1 the flag branch is never taken)
#guard tallyF [30, 31, 32] == [(257, 257, [0, 11, 0]), (171, 171, [0, 12, 0]), (55, 55, [0, 0, 0]), (18, 18, [0, 6, 0])]

-- (track O49k; track O49l: all of `Raw.SoftK1Facts` at kind 0, `k1W 0`) [33] the facts kind 0 needs
-- (those of [30], and `last` hops to `plain`, `plain` is the call `+soft-emit` re-emits into `pro`
-- hopping to `out`, it is not the head, no later head at `last` or `plain`, and with `+soft-free` no
-- try register but `pro` live at `out`) at every entry of kind 0 with tries; [34] no such entry (fails: the records [33] covers); [35] no such entry whose
-- `+soft-free` fails (none: kind 0 never takes the flag either); [36] no entry of kind 2 with tries
-- (none fails: no `%mean` entry has tries)
#guard tallyF [33, 34, 35, 36] == [(257, 257, [0, 3, 0, 0]), (171, 171, [0, 30, 0, 0]), (55, 55, [0, 6, 0, 0]), (18, 18, [0, 6, 0, 0])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
