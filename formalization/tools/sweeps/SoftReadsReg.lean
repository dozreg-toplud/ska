import lemmas.Glue.SoftReads
import lemmas.Ska.SccLoopPessCheck

/-!
# F2's test at every pessimized bell with a fall of the REGISTERED corpus (track SR2)

The 33 pessimized straights of the registered corpus whose `+coerce-soft` makes tries (all in `ream`; S5),
read at run time from `tools/hoon/readsdump-reg.tsv` (`sccreal.py --reads-tsv` of the run of
`sccreal.py --reads-lib` on the library of `softrun.py OUT --cases CASES.txt --pre PRE.hoon --falls`,
`tools/hoon/README.md`): the bell (over a table of shared nodes: each bell holds the parser, 313 billion
cells as a tree), the pessimized need `np` (`c.need` of the raw straight) and the plain need `need-new`
(`np0`).  Per bell: the Lean `forcedS np0 np b.less` (F2 vacuous, `rebuildMink_of_forced`; so `f2Test`
holds at every depth), S5's Hoon `[%xforced ..]`, and `coverLe np np0` (the decidable half of
`rebuildMink_of_cover`).  With a second argument `D`, also `readsSelf D np b`: at `D = 0` it is false
on the first bell (`2146638710`, a few seconds) and does not end in 300 s on the second (the analysis runs
on the parser the bell knows; cause not measured: the inline analysis, or the derived equality of nouns walking shared nodes as a tree); F2 does not
need it there, the bells being forced.  Run from `formalization/` (in no library; `lemmas` built; 6 s):

    tools/heavy.sh 4G lake env lean --run tools/sweeps/SoftReadsReg.lean [tools/hoon/readsdump-reg.tsv [D]]

It prints one line per bell, then `same` (every bell forced, the Lean test agreeing with S5's, `coverLe`
true) or `DIFF`, and exits 1 on a `DIFF`.
-/

namespace Formalization.SkaModel.Glue.ReadsReg

open Nock SccLoop.RealCheck

/-- A line of the dump. -/
structure Rec where
  cs : String
  mug : Nat
  tries : Nat
  drop : Bool
  forced : Option Bool
  bell : String
  np : String
  ned : String
  np0 : String

def parseRec (l : String) : Option Rec :=
  match l.splitOn "\t" with
  | [cs, mug, tries, drop, forced, bell, np, ned, np0] =>
    some ⟨cs, mug.toNat!, tries.toNat!, drop == "1",
      if forced == "y" then some true else if forced == "n" then some false else none, bell, np, ned, np0⟩
  | _ => none

/-- The bell, the pessimized need and the plain need of a record, if they decode. -/
def decodeRec (tab : Array Noun) (r : Rec) : Option (Bell × NeedOrd × NeedOrd) :=
  match bellOf (SccLoop.PessCheck.nounOfT tab r.bell), ordOf (nounOfStr r.np), ordOf (nounOfStr r.np0) with
  | some b, some np, some np0 => some (b, np, np0)
  | _, _, _ => none

def run (args : List String) : IO UInt32 := do
  let path := args.headD "tools/hoon/readsdump-reg.tsv"
  let depth : Option Nat := args[1]?.bind String.toNat?
  let ls := ((← IO.FS.readFile path).splitOn "\n").filter (· ≠ "")
  let tab := SccLoop.PessCheck.tabOf (ls.headD "")
  let recs := ls.tail.filterMap parseRec
  IO.println s!"{recs.length} records, {tab.size} shared nodes"
  let mut ok := recs.length + 1 == ls.length
  let mut nf := 0
  for r in recs do
    match decodeRec tab r with
    | none =>
      IO.println s!"{r.cs} {r.mug}: does not decode"
      ok := false
    | some (b, np, np0) =>
      let fz := Glue.forcedS np0 np b.less
      let cv := Glue.coverLe np np0
      if fz then nf := nf + 1
      let rs : String := match depth with
        | some d => s!" readsSelf {d}: {Reads.readsSelf d np b}"
        | none => ""
      IO.println s!"{r.cs} {r.mug} tries {r.tries} drop {r.drop} xforced {r.forced} forcedS {fz} coverLe {cv}{rs}"
      (← IO.getStdout).flush
      ok := ok && fz && some fz == r.forced && cv && r.tries > 0 && !r.drop
  IO.println s!"forced (F2 vacuous, f2Test true at every depth): {nf} of {recs.length}"
  IO.println (if ok then "same" else "DIFF")
  return if ok then 0 else 1

end Formalization.SkaModel.Glue.ReadsReg

def main (args : List String) : IO UInt32 := Formalization.SkaModel.Glue.ReadsReg.run args
