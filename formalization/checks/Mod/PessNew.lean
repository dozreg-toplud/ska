import checks.Mod.Pess
import checks.Mod.PessNewData

/-! # Track MOD: the pessimized `%done` compile against the dump of the current compiler

Four compiles where `need-pessimized` is not `need-new` (`PessNewData`: `r4-9` and `r5-57`, plain and as `%fast`
cores whose bell has a ring).  The code of such a function is ``(finish `need-pessimized)``: `+coerce-lazy`,
`+soft-done`, the baked registers, then the arm `+coerce-soft` and `+to-straight` of its product.  Compared: the run
as in `doneOk`, the arm `+coerce-soft` alone on its dumped call (`Pess.csOk`), and the straight of `memberDone` (the
whole `member`) against the dumped straight of the pessimized `finish`. -/

namespace Formalization.SkaModel.Mod.PessNew

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.Mod
open Formalization.SkaModel.SccLoop.PessData (CsRec PessRec)
open Formalization.SkaModel.SccLoop
open Formalization.Compiler (TreapMap)

/-- **A pessimized compile against its record.**  `0`: every item agrees.  `1` the record or its bell does not
decode; `2` `memberRes` is `none`; `3` `laz`; `4` the block `o`; `5` `ned-final`; `6` `ord`; `7` `need-new`; `8` the
raw `sur`; `9` the soft map after the run; `10` there is no previous entry, or `+msg-need-ord-kept` of `need-new`
and the previous entry is not the record's `need-pessimized`; `11` the record is not pessimized; `12` the dumped
call of `+coerce-soft` has another `u.pessimized` than `need-pessimized`; `13` `memberDone` is `none`; `14` the need
of its straight, `15` its `n-args`, `16` its blocks, against the dumped straight of ``(finish `need-pessimized)``. -/
def pessOk (p : PessRec) : Nat :=
  match decode p.d, bellOf (nounOfStr p.c.bell) with
  | some d, some b =>
    let rg : Option (List (Noun × Noun)) :=
      if p.cole.isEmpty then none
      else some (p.cole.filterMap fun s => match nounOfStr s with | Noun.cell k r => some (k, r) | _ => none)
    let env := envOf [] rg d
    if b.less != Sock.mk d.cape d.data then 1 else
    match memberRes env (sndTab []) d.nm b.less with
    | none => 2
    | some (res, st) =>
      if lazyN res.laz != lazyN d.laz then 3 else
      if res.o != p.d.o then 4 else
      if res.nedFinal != d.nedF then 5 else
      if needToOrd res.nedFinal != d.ord then 6 else
      if res.needNew != d.nn then 7 else
      if res.sur != d.sur then 8 else
      if softList st.soft != sortByKey p.d.soft then 9 else
      match d.prev with
      | none => 10
      | some pv =>
        if msgOrdKept res.needNew pv d.cape != some d.np then 10 else
        if d.np == res.needNew then 11 else
        if ordOf (nounOfStr p.c.np) != some d.np then 12 else
        match memberDone env (sndTab []) b d.nm false none d.prev NeedOrd.none with
        | none => 13
        | some out =>
          if out.str.need.toNoun != nounOfStr p.qneed then 14 else
          if out.str.nargs != p.qnargs then 15 else
          if blockList out.str.blocks != sortByKey p.qblocks then 16 else 0
  | _, _ => 1

#guard PessNewData.recs.map pessOk = [0, 0]
#guard PessNewData.fast.map pessOk = [0, 0]

/-! The arm alone on the six calls of the new dump (the two compiles, the two `%fast` ones, the same two at
`mode.gen` `%drop`). -/
#guard PessNewData.recs.map (fun p => Pess.csOk #[] p.c) = [0, 0]
#guard PessNewData.fast.map (fun p => Pess.csOk #[] p.c) = [0, 0]
#guard PessNewData.drops.map (fun c => Pess.csOk #[] c true) = [0, 0]

end Formalization.SkaModel.Mod.PessNew
