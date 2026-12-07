import checks.Ska.DoneFinCheck
import lemmas.Ska.RawInvSoftEmit

/-! # The named premises of `SoftDoneCnt`, executed (track O47, TEST ONLY)

`Raw.softDoneCnt_of` (`Ska/RawInvSoftEmit.lean`) proves `SoftDoneCnt` from `SoftCntSt`: where
`+soft-done` starts (after the `%done` run, `+need-ord-alloc-regs` and `+coerce-lazy`), every entry `c`
of the soft map has `Raw.SoftCntEnt` at the blocks:
[0] `src`: for each `(r, ned)` of `c.req`, `r` is no register of `ned` (`¬ NMem ned r`; `+crash-need`
skips `p.atom`, so no more than that is asked);
[1] `plain`: at `kin = 0`, `plain ≠ head` and the block at `plain` exists and defines `pro`
(`pro ∈ blockDefs`: the block of 4049, `(emit ~ ~[(call-op ~ pro)] %hop ~ out)`, kept by the frame).
Executed at the 501 `%done` runs of `DoneFinCheck.lean` (`entsAll _ true`, the treaps), at every entry,
with [2..4] = [`req ≠ ~`, kin 0, the plain block defines `pro` and nothing else].

Result: NOTHING FAILS.  163 entries (161 with `req ≠ ~`, 65 of kin 0); at every kin-0 entry the
plain block defines exactly `[pro]`. -/

namespace Formalization.SkaModel.SccLoop.SoftCntCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.DoneFinCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- the facts of `SoftCntEnt` at the entry `s` at `g`, then [`req ≠ ~`, kin 0, plain defines `[pro]`] -/
def cntFacts (g : Comp.Gen (TreapMap mugF)) (s : SoftCall) : List Bool :=
  let pla := HoonMap.get g.blocks s.plain
  [s.req.all fun p => !(flattenNeed p.2).contains p.1,
   s.kin != 0 || (s.plain != s.head && pla.any fun b => (Opt.blockDefs b).contains s.pro),
   !s.req.isEmpty, s.kin == 0,
   s.kin != 0 || pla.any fun b => Opt.blockDefs b == [s.pro]]

/-- [entries, with `req ≠ ~`, of kin 0], then the entries where [0], [1], [4] FAIL -/
def cntSummary : List Nat × List Nat :=
  let es := entsAll (fun st => (TreapMap.rap st.soft).map fun e => cntFacts st.g e.2) true
  ([es.length, (es.filter (·.getD 2 false)).length, (es.filter (·.getD 3 false)).length],
   [0, 1, 4].map fun i => (es.filter fun l => !(l.getD i false)).length)

-- where `+soft-done` starts: 163 entries (161 with `req ≠ ~`, 65 of kin 0); nothing fails
#guard cntSummary == ([163, 161, 65], [0, 0, 0])

end Formalization.SkaModel.SccLoop.SoftCntCheck
