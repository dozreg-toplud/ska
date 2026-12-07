import checks.Ska.DefFirstRunCheck

/-! # `DefFirst`'s run invariant, EXECUTED: (LCS), the straight, the run's end (track O49, TEST
ONLY; split by track O49h)

One of the three guard files of `DefFirstRunCheck.lean` (the runner).  Here: at every sub-run the
test (LCS); at the finish the stages [11] to [21], and (track O49i) [29]. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, and the records where some sub-run fails (LCS): the 2 orphans
#guard fails [4] == [(257, [0]), (171, [0]), (55, [2]), (18, [0])]

-- per set: records, finishes, and per stage the records that fail: [11] `DefFirst` of the straight;
-- (track O49c) the state facts of `Raw.DFCoEnd` at the run's end: [12] `defLt`, [13] `unp` (every key
-- of `cond` maps to itself or is below `re` and of no node of the tree), [14] `into` (every jump into
-- a soft key comes from its head), [15] `ent`
-- (track O49d) [16] [4] and [17] [0] with each soft head reading its req sources after its body
-- (`srcRd`), [18] no soft call has a req at `+soft-done` (fails: the records it covers)
-- (track O49e) [19] [16] and [20] [17] in the virtual form (`virtRd`: each head reads its sources
-- and defines its req needs after its body, no soft kills; [19] also below `re`), [21] `unproxy`
-- keeps every req register of the run's end
-- (track O49i) [29] the three gaps of the region of `+soft-emit` (`gapsW`, `Raw.SoftGaps`) at every
-- entry with tries and `+soft-free` (the entries of [27])
#guard tallyF (List.range' 11 11 ++ [29]) == [(257, 257, [0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0]),
  (171, 171, [0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0]), (55, 55, [0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0]),
  (18, 18, [0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
