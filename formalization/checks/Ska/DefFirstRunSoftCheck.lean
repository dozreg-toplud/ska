import checks.Ska.DefFirstRunCheck

/-! # `DefFirst`'s run invariant, EXECUTED: (LCO), `+soft-done`, `+coerce-soft` (track O49, TEST
ONLY; split by track O49h)

One of the three guard files of `DefFirstRunCheck.lean` (the runner).  Here: at every sub-run the
test (LCO); at the finish the stages [22] to [28]. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, and the records where some sub-run fails (LCO): none
#guard fails [5] == [(257, [0]), (171, [0]), (55, [0]), (18, [0])]

-- per set: records, finishes, and per stage the records that fail:
-- (track O49f) [22] `Raw.SoftInv` after every entry of `+soft-done` (`stepsB`), [23] no entry has
-- tries (fails: the records with tries)
-- (track O49g) [24] the structural facts `Raw.SoftSese` (`sB`; track O49j: with the head not `last` and
-- not in the region) of every soft entry at the run's end
-- (`Raw.DFCoEnd.sese`), [25] where `+soft-done` starts; after every entry they are part of [22];
-- [26] the start facts of `+coerce-soft` at the input need `(bake nedF).1` and `g4`, `Raw.PesStart`
-- (the entry below `bo`; its registers
-- distinct, below `re`, undefined, kept by `unproxy`; `unproxy` keeps every register from `re` on;
-- the defined registers below `re`; labels and jumps below `bo`; the registers live at the entry
-- below `re`)
-- (track O49h) [27] THE REGION (`regionW`): at every entry with tries whose `+soft-free` holds, no
-- try register is live at the key, killed at `last`, in the virtual form of the entries after it,
-- modulo `unproxy`, every block's end counted; [28] no such entry (fails: the records [27] covers,
-- every record with tries)
#guard tallyF (List.range' 22 7) == [(257, 257, [0, 14, 0, 0, 0, 0, 14]),
  (171, 171, [0, 42, 0, 0, 0, 0, 42]), (55, 55, [0, 6, 0, 0, 0, 0, 6]), (18, 18, [0, 6, 0, 0, 0, 0, 6])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
