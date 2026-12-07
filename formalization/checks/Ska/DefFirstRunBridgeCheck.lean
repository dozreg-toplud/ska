import checks.Ska.DefFirstRunCheck

/-! # `DFRunEnd`'s end bridge from the raw orphan form to `unproxy`, EXECUTED (track O51b; TEST ONLY)

One of the guard files of `DefFirstRunCheck.lean` (the runner).  Here: at the top run's end the stages
[37] and [38].

**Finding** (track O51b): the bridge track O51 proposed (O51 7.2), "a proxy key raw-live at the run's entry
has an undefined original" [37], is FALSE: it fails at 157 of the 501 registered compiles (264 keys).
At every failing key the original is DEFINED (modulo `unproxy`) and NOT live modulo `unproxy` at the
entry: every path from the entry to a read of the key passes the original's definition first, while the
key itself is never defined in the blocks as they are ([38]: 0 failures), so it stays raw-live.  Smallest:
183 nodes (key `4`, original `3`).  What the bridge lemma `Raw.dfOrphan_unproxy` (`Ska/DFEnd.lean`) needs
in its place is the orphan form modulo `unproxy` at the originals of the proper keys only (implied by
[20], 0 failures). -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

-- per set: records, finishes, and per stage the records that fail:
-- [37] the bridge of O51 7.2: every proper key of `cond` (`unproxy` moves it) live at the run's entry in
-- the virtual blocks as they are (no `unproxy`; the answer's tree's kills) has an original that is an
-- orphan modulo `unproxy` (FAILS: the original is defined, before every read of the key);
-- [38] no proper key of `cond` is defined in the blocks as they are (holds)
#guard tallyF [37, 38] == [(257, 257, [41, 0]), (171, 171, [76, 0]), (55, 55, [32, 0]), (18, 18, [8, 0])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
