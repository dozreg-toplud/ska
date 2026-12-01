import lemmas.Ska.SccLoopSoftTryCheck
import lemmas.Ska.SccLoopPessData
import lemmas.Compiler.TreapList
import lemmas.Ska.CompHintArms

/-! # `+coerce-soft` and the pessimized finish against the real compiler (LEDGER 10 `scc`)

The final (`%done`) pass of `+compile-scc-in` finishes a member with ``(finish `need-pessimized)``
when the kept join keeps the entry's need although the compile found a finer one
(`tools/hoon/pessfinal.py`, `pessreal.hoon`).  On the dumps of `tools/hoon/sccreal.py --pess`
(the small SCCs `r4-9`, `r5-57`) and `--pess-real` (`ream`, 8 of its 839 n-ary functions):

* `csOk`: `coerceSoftM` (`Ska/CoerceSoft.lean`) alone, from the dumped inputs and counters of
  `gen`: the entry need, the first block, the counters after, every block the arm emitted.  For
  `ream` the bell holds the parser (313 billion cells as a tree, 183 thousand shared nodes): its
  nouns are read from a table of shared nodes (`tabOf`, `nounOfT`: `#k` is the entry `k`) and
  compared with `nounEq`, which stops at one shared node on both sides;
* `pesOk`: the whole straight, `finishLFCS2` at `pes := some (bell, need-pessimized)`: its need
  (the pessimized one), `n-args`, every block;
* the `%jsf` branch (the bell has a ring: `%fast`-registered gates, `--pess-fast`) and the
  `dropping` branch (the arm called at `mode.gen = %drop`), track I7. -/

namespace Formalization.SkaModel.SccLoop.PessCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.PessData
open Formalization.Compiler Formalization.Hoon

/-- The table of shared nodes: entries in order, `N ` an atom, `i.j ` the cell of the entries `i`
and `j`. -/
def tabOf (s : String) : Array Noun :=
  (s.foldl (fun (st : Array Noun × Nat × Option Nat) c =>
    if c.isDigit then (st.1, st.2.1 * 10 + (c.toNat - 48), st.2.2)
    else if c == '.' then (st.1, 0, some st.2.1)
    else (st.1.push (match st.2.2 with
      | none => A st.2.1
      | some i => C (st.1.getD i (A 0xbad)) (st.1.getD st.2.1 (A 0xbad))), 0, none)) (#[], 0, none)).1

/-- The state of `nounOfT`: the open brackets with their items (last first), the number being
read, and whether it is a `#k`. -/
structure PS where
  stack : List (List Noun)
  cur : Option Nat
  isRef : Bool

/-- A noun from its compact syntax (atoms in decimal, cells `[h t]`), with `#k` the entry `k` of
the table. -/
def nounOfT (tab : Array Noun) (s : String) : Noun :=
  let flush (st : PS) : PS :=
    match st.cur with
    | none => st
    | some n =>
      let x := if st.isRef then tab.getD n (A 0xbad) else A n
      match st.stack with
      | top :: rest => ⟨(x :: top) :: rest, none, false⟩
      | [] => ⟨[[x]], none, false⟩
  let close (items : List Noun) : Noun :=
    match items with
    | [] => A 0xbad
    | x :: rest => rest.foldl (fun r y => C y r) x
  let step (st : PS) (c : Char) : PS :=
    if c.isDigit then { st with cur := some (st.cur.getD 0 * 10 + (c.toNat - 48)) }
    else if c == '#' then { st with isRef := true }
    else
      let st := flush st
      if c == '[' then { st with stack := [] :: st.stack }
      else if c == ']' then
        match st.stack with
        | top :: next :: rest => { st with stack := (close top :: next) :: rest }
        | _ => st
      else st
  match (flush (s.foldl step ⟨[[]], none, false⟩)).stack with
  | [x] :: _ => x
  | _ => A 0xbad

/-- Equality of nouns that stops at one shared node on both sides (`withPtrEqDecEq`): the nouns
of a table are compared in the time of the cells around the shared nodes. -/
def nounEq : (a b : Noun) → Decidable (a = b)
  | Noun.atom x, Noun.atom y => if h : x = y then isTrue (by rw [h]) else isFalse (fun e => h (Noun.atom.inj e))
  | Noun.atom _, Noun.cell _ _ => isFalse nofun
  | Noun.cell _ _, Noun.atom _ => isFalse nofun
  | Noun.cell h t, Noun.cell h' t' =>
    withPtrEqDecEq (Noun.cell h t) (Noun.cell h' t') fun _ =>
      match nounEq h h' with
      | isFalse p => isFalse (fun e => p (Noun.cell.inj e).1)
      | isTrue p =>
        match nounEq t t' with
        | isFalse q => isFalse (fun e => q (Noun.cell.inj e).2)
        | isTrue q => isTrue (by rw [p, q])

def nounsEq (xs ys : List Noun) : Bool :=
  xs.length == ys.length && (xs.zip ys).all fun (a, b) => @decide _ (nounEq a b)

/-- Dumped blocks `[o blob]`, sorted by label. -/
def sortBlocksT (tab : Array Noun) (bs : List String) : List Noun :=
  let key : Noun → Nat := fun n => match n with | Noun.cell (Noun.atom o) _ => o | _ => 0
  (bs.map (nounOfT tab)).mergeSort fun a b => key a ≤ key b

def sortBlocks (bs : List String) : List Noun := sortBlocksT #[] bs

/-- The blocks of a map over the treaps, `[o blob]`, sorted by label. -/
def blockListT (m : TreapMap mugF Blob) : List Noun :=
  ((TreapMap.tap m).mergeSort fun a b => a.1 ≤ b.1).map fun (k, b) => C (A k) b.toNoun

/-- `+coerce-soft` alone, over the TREAPS of the compiler, the nouns read over the table `tab`, at
`mode.gen` `%run` or (`drop`) `%drop`.  `0` agrees; `1` decode, `2` the model crashes, `3` the
need, `4` the first block, `5` the counters, `6` the blocks. -/
def csOk (tab : Array Noun) (c : CsRec) (drop : Bool := false) : Nat :=
  match bellOf (nounOfT tab c.bell), ordOf (nounOfStr c.np), RealCheck.needOf (nounOfStr c.ned) with
  | some b, some np, some ned =>
    let rin : Option Noun := match nounOfT tab c.rin with
      | Noun.cell (Noun.atom 0) u => some u
      | _ => none
    match coerceSoftM (Map := TreapMap mugF) b rin np ned c.o
        { (gen0 : Comp.Gen (TreapMap mugF)) with re := c.re, bo := c.bo, drop := drop } with
    | none => 2
    | some ((nd, first), g) =>
      if nd.toNoun != nounOfStr c.cned then 3 else if first != c.first then 4 else
      if g.re != c.re1 || g.bo != c.bo1 then 5 else
      if !nounsEq (blockListT g.blocks) (sortBlocksT tab c.blocks) then 6 else 0
  | _, _, _ => 1

/-- The ring of a bell in a dumped `call.cole` (`[bell ring]` each). -/
def ringOfCole (cole : List Noun) (b : Bell) : Option Noun :=
  cole.findSome? fun
    | Noun.cell k r => if k == b.toNoun then some r else none
    | _ => none

/-- The nomm without the hints that `+run` does not keep: a static hint that is not `$hint-static`
is its formula, a dynamic hint that is not `$hint-dynamic` with a safe hint formula is its formula
(the first lines of the cases `%11` of `+run`; `runLCHR` has them, `runLCS2` has NO hint case). -/
def dropHints : Nomm → Nomm
  | Nomm.cons p q => Nomm.cons (dropHints p) (dropHints q)
  | Nomm.n2 p q i => Nomm.n2 (dropHints p) (dropHints q) i
  | Nomm.n3 p => Nomm.n3 (dropHints p)
  | Nomm.n4 p => Nomm.n4 (dropHints p)
  | Nomm.n5 p q => Nomm.n5 (dropHints p) (dropHints q)
  | Nomm.n6 p q r => Nomm.n6 (dropHints p) (dropHints q) (dropHints r)
  | Nomm.n7 p q => Nomm.n7 (dropHints p) (dropHints q)
  | Nomm.n10 a v q => Nomm.n10 a (dropHints v) (dropHints q)
  | Nomm.n11s tag q body => if !(hintStatic tag) then dropHints q else Nomm.n11s tag (dropHints q) body
  | Nomm.n11d tag h q body =>
    if !(hintDynamic tag) && safeNomm h then dropHints q else Nomm.n11d tag (dropHints h) (dropHints q) body
  | Nomm.n12 p q => Nomm.n12 (dropHints p) (dropHints q)
  | n => n

/-- `finishLFCS2` of a dumped compile at `pes`, over the TREAPS of the compiler (`TreapMap mugF`):
`+to-straight` of a coerced subject renumbers the registers in the order in which `~(rep by
blocks)` meets them, and `+soft-done` runs in the order of `~(tap by soft.gen)`; the list maps `FM`
of the other checks have neither order.  With `cole` (the `%fast` cases) the rings of the callees
are those of the dumped `call.cole`; with `drop` the nomm is `dropHints` of the dumped one. -/
def finT (r : DoneRec) (d : Dec) (pes : Option (Bell × NeedOrd)) (cole : List String := [])
    (drop : Bool := false) : Option (Straight (TreapMap mugF)) :=
  let e := sofOf r (envOf d.mem d.out)
  let cn := cole.map nounOfStr
  finishLFCS2 (S := LS) (Map := TreapMap mugF) (if cole.isEmpty then e else { e with ring := ringOfCole cn })
    (fun _ _ => true) TreapMap.tap (if drop then dropHints d.nm else d.nm) d.ord d.cape
    (fun ned => bakeNeed ned (Sock.mk d.cape d.data)) pes

/-- The pessimized finish.  `0` agrees; `1` decode, `2` `finishLFCS2` fails, `3` the need is not
the pessimized one, `4` `n-args`, `5` the blocks, `6` the compile did not pessimize. -/
def pesOk (p : PessRec) (drop : Bool := false) : Nat :=
  match decode p.d, bellOf (nounOfStr p.c.bell), ordOf (nounOfStr p.c.np) with
  | some d, some b, some np =>
    if np == d.nn then 6 else
    match finT p.d d (some (b, np)) p.cole drop with
    | none => 2
    | some st =>
      if st.need.toNoun != nounOfStr p.qneed || st.need != np then 3 else if st.nargs != p.qnargs then 4 else
      if blockListT st.blocks != sortBlocks p.qblocks then 5 else 0
  | _, _, _ => 1

/-- The same compile at `pes := none` (`(finish ~)`): its need is `need-new`, not the entry's. -/
def plainNeed (p : PessRec) : Bool :=
  match decode p.d with
  | none => false
  | some d =>
    match finT p.d d none with
    | none => false
    | some st => st.need == d.nn && st.need.toNoun != nounOfStr p.qneed

-- `r4-9` and `r5-57`: `+coerce-soft` alone and the whole pessimized straight
#guard PessData.recs.map (·.d.cs) = ["r4-9", "r5-57"]
#guard PessData.recs.all fun p => csOk #[] p.c == 0
#guard PessData.recs.all fun p => pesOk p == 0 && pesOk p true == 0
-- the old reference (`(finish ~)`) has another need there: the finding of track I5
#guard PessData.recs.all plainNeed
-- `ream`, two of its eight pessimized members: the calls of `+coerce-soft`.  The first makes no
-- try (the pessimized need is wider where the code reads nothing: one more register), the second
-- three (seven blocks: the fall to its own subject version by `%jsp`, and the tries)
#guard (tabOf PessData.tabStr).size = 186420
#guard let tab := tabOf PessData.tabStr; PessData.real.map (csOk tab) = [0, 0]
#guard PessData.real.map (·.blocks.length) = [0, 7]
-- the same two SCCs as `%fast`-registered gates (`sccreal.py OUT --pess-fast`, track I7): the bell
-- has a ring in `call.cole`, so the arm falls to the subject version by `%jsf` with that ring, and
-- the members call one another by ring (`%caf` / `%jmf`): the arm alone, and the whole straight
#guard PessData.fast.map (·.d.cs) = ["fast-r4-9", "fast-r5-57"]
#guard PessData.fast.all fun p => p.c.rin != "0" && p.cole.length > 0
#guard PessData.fast.map (fun p => csOk #[] p.c) = [0, 0]
-- FINDING (track I7): the nomm of such a member holds the `%fast` hints of the sibling arms that
-- `+inlined` put into it (`[9 2 0 7]` of a `~/` gate), and the soft model `runLCS2` (like the runs
-- of every n-ary reference: `runLCMR env false` of `finishLFCR`) has no hint case: it is `none`
-- where the compiler returns a straight
#guard PessData.fast.all fun p => (decode p.d).any fun d => !d.nm.noHint && (dropHints d.nm).noHint
#guard PessData.fast.map (fun p => pesOk p) = [2, 2]
-- on the nomm without the hints that `+run` does not keep the model agrees block for block (45 and
-- 75 blocks: the ring calls, the tries, the fall by `%jsf`)
#guard PessData.fast.map (fun p => pesOk p true) = [0, 0]
-- the arm at `mode.gen = %drop` (the `dropping` branch: no compile reaches it, the instrumented
-- library calls the arm on the sample of the real call): the walk allocates, nothing is emitted
#guard PessData.drops.map (fun c => csOk #[] c true) = [0, 0]
#guard PessData.drops.all fun c => c.blocks.isEmpty && c.first == c.o && c.re1 > c.re

end Formalization.SkaModel.SccLoop.PessCheck
