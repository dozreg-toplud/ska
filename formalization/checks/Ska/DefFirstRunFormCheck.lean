import checks.Ska.DefFirstRunCheck

/-! # `DefFirst`'s run invariant, EXECUTED: the forms (track O49, TEST ONLY; split by track O49h)

The guards of `DefFirstRunCheck.lean` (the runner: every definition, read its header for the forms
and the results) are split over three files of under a minute each, each running only its tests of
`fails` and its stages of `tallyF`.  Here: at every sub-run the tests none, (N) at goals, (N) at
answers, (LC); at the finish the stages [0] to [10]. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, and per test (none, (N) at goals, (N) at answers, (LC)) the records where some
-- sub-run fails it: (LC) fails
#guard fails [0, 1, 2, 3] == [(257, [0, 0, 0, 14]), (171, [0, 0, 0, 70]), (55, [0, 0, 0, 20]), (18, [0, 0, 0, 8])]

-- per set: records, finishes, and per stage the records that fail: [0] the orphan form at the end of
-- the run, [1] nothing live with the tree's and soft kills, [2] with the tree's kills only, [3] (N)
-- after the run, [4] after `+coerce-lazy`: live with the soft kills undefined and no req register,
-- [5] `unpL` is `Raw.unpM`, [6] (N) modulo `unproxy` after `+soft-done`, [7] after the immediates,
-- [8 .. 10] (N) raw after `+coerce-lazy`, `+soft-done`, the immediates
#guard tallyF (List.range' 0 11) == [(257, 257, [0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0]),
  (171, 171, [0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0]), (55, 55, [0, 2, 20, 0, 0, 0, 0, 0, 0, 0, 0]),
  (18, 18, [0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
