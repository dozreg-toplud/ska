import checks.Ska.SoftAgreeCheck
import lemmas.Ska.SccLoopHintRegCheck
import checks.Ska.TabModelRegCheck

/-! # `SoftAgree` at the REGISTERED corpus (track X7, TEST ONLY)

`SoftAgreeCheck.lean`'s comparisons (the ring reference `finishLFCR` against the soft model
`finishLFCS2`; codes of `cmp`: `0` the same straight, `1` the same after ring erasure only, `3` /
`4` / `5` need / `n-args` / blocks differ, `10` / `11` / `12` neither / only the soft model / only
the ring model answers) at the two registered dumps of track X7:

* the tables of `TabModelRegData.lean` (20 cases, 105 keys, none pessimized), at `envK` (a ring
  `ringN` at the 40 ringed keys: the dump has the fact, not the noun);
* the 257 `%done` compiles of `SccLoopHintRegData.lean`, at `HintRegCheck.envG`: the dumped views
  with the REAL rings of `call.cole` and `+sound` on the dumped code table; there the ring reference,
  where it answers, is also compared with the compiler's straight.

Result: no `1`, `3`, `4`, `5` or `12`.  Where both answer (46 keys, 110 compiles) the straights are
the SAME, among them 2 keys and 9 compiles whose nomm calls a ringed bell (on the old corpora no key
where both answer called one); the ring reference gives the compiler's straight wherever it
answers. -/

namespace Formalization.SkaModel.SccLoop.SoftAgreeRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.SoftAgreeCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.HintRegCheck (regs envG snd)

-- the tables: both answer at 46 keys, the same straight; only the soft model at 59
#guard tally (TabRegCheck.cs.map caseAgree).flatten = [(0, 46), (11, 59)]
-- the soft model's need is the compiler's entry at every key
#guard TabRegCheck.cs.all fun c => match decCase c with
  | some ks => (ks.filter (·.pes.isNone)).all (softNeedK ks)
  | none => false
-- 2 keys where both answer call a ringed bell (0 on `TabModelData`)
#guard ((TabRegCheck.cs.filterMap decCase).map fun ks =>
  ((ks.filter fun k => k.pes.isNone && agreeK ks k == 0).filter fun k =>
    (callInfos k.inl).any fun i => ((key? ks i.1).map (·.ring)).getD false).length).sum = 2
-- the `%done` compiles, with the real rings: none pessimized; both answer at 110, the same straight
#guard regs.all fun g => notPess g.d
#guard tally (regs.map fun g => (doneAgree (envG g) snd g.d).1) = [(0, 110), (11, 147)]
-- the ring reference gives the compiler's straight wherever it answers
#guard regs.all fun g => (doneAgree (envG g) snd g.d).2
-- 9 compiles where both answer call a ringed callee
#guard (regs.filter fun g => (doneAgree (envG g) snd g.d).1 == 0 &&
  match RealCheck.decode g.d with
  | some d => (callInfos d.nm).any fun i => (HintRegCheck.ringsOf g).any (·.1 == i.1.toNoun)
  | none => false).length = 9

end Formalization.SkaModel.SccLoop.SoftAgreeRegCheck
