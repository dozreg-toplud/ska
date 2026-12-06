import lemmas.Ska.TabModel
import lemmas.Ska.TabModelData
import lemmas.Ska.TabModelSeqData
import lemmas.Ska.SccLoopSoft2Check
import lemmas.Glue.Inline

/-! # The model of the final table against the real compiler (track M, 2026-12-01)

`tools/hoon/tabdump.py` runs the real compiler on 73 formulas (the 18 of `sccloop.py`, the cases
`EXTRA`, `FLAG`, `HINT` and `FASTCK` of `sccreal.py`, the two of `pessfinal.py`), each from the
state the core is built with, and after `+ska-poke` compiles EVERY key of the code table (241 keys).
`TabModelData.lean` has, per case, the code table (bell, nomm, `pure`, `calls`), the SCC and the
`kids` of every key in `+tap:in` order, and what the compiler ends with at every key: the need of its
`nary.cache` entry, its `sure.cache` entry, its `inl.cache` nomm, the `ord` of `+shape-collapse` in
its `%done` compile, and the pessimized need that `finish` got (or none).

Here the table of `Ska/TabModel.lean` is EVALUATED from the code table alone and compared with those,
at every key.  The configuration is `cfgRealSS2` of `Ska/SccLoopSoft2Shape.lean` with the computable
sets `LS` and maps `FM` in place of the pill's (`cfgChk`: the same polymorphic `runLCS2`, `runShape`,
`shapeColT`, `lazeCollapseT` (the collapses to their fixed point), `lazeMay`, `bakeNeed`, `bakeNeedOrd`, `msgOrdKept`, `dfsOrder`; `sureOfS`
for `sureOf`), under `cfgSof`.  Read from the dump and not computed: the SCC of a key and its `kids`
as lists in `+tap:in` order (their ORDER depends on the mugs).  The inlined nomm is computed
(`inlinedM`, `Glue/Inline.lean`) and compared too.  No ring is given to the model (the table does
not take the jets noun): 3 keys of the corpus have a ring in `call.cole`.

The evaluation is bottom-up: the list `tab` holds, for the keys in the order of the number of keys
they reach (the bells below a bell come first), `sccRun src b (envBelow src b (look tab))`, which is
`tabAt` by THE FIXED POINT EQUATION `tabAt_eq`.  (`tabRun` itself recomputes the table below at every
call of the environment.) -/

namespace Formalization.SkaModel.SccLoop.TabCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.Soft2Check
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.Glue

/-- A decoded key. -/
structure Key where
  bell : Bell
  nm : Nomm
  pure : Bool
  calls : List Nat
  scc : List Nat
  kids : List Nat
  ring : Bool
  inl : Nomm
  need : NeedOrd
  sure : NeedOrd
  ord : NeedOrd
  pes : Option NeedOrd

def decKey (r : KeyRec) : Option Key :=
  (bellOf (nounOfStr r.bell)).bind fun b =>
  (nommOf (nounOfStr r.nomm)).bind fun nm =>
  (nommOf (nounOfStr r.inl)).bind fun inl =>
  (ordOf (nounOfStr r.need)).bind fun need =>
  (ordOf (nounOfStr r.sure)).bind fun sure =>
  (ordOf (nounOfStr r.ord)).bind fun ord =>
  (match nounOfStr r.pes with
    | Noun.atom 0 => some none
    | Noun.cell (Noun.atom 0) p => (ordOf p).map some
    | _ => none).map fun pes =>
  ⟨b, nm, r.pure, r.calls, r.scc, r.kids, r.ring, inl, need, sure, ord, pes⟩

def decCase (c : CaseRec) : Option (List Key) := c.keys.mapM decKey

/-- The decoders invert the nouns of the bells and of the nomms. -/
def decOk (c : CaseRec) : Bool :=
  match decCase c with
  | none => false
  | some ks => (ks.zip c.keys).all fun (k, r) => k.bell.toNoun == nounOfStr r.bell &&
      k.nm.toNoun == nounOfStr r.nomm && k.inl.toNoun == nounOfStr r.inl

section Table

variable (ks : List Key)

def idx (b : Bell) : Option Nat := ks.findIdx? fun k => k.bell == b
def idxN (n : Noun) : Option Nat := ks.findIdx? fun k => k.bell.toNoun == n
def key? (b : Bell) : Option Key := ks.find? fun k => k.bell == b
def nounsOf (l : List Nat) : List Noun := l.filterMap fun i => (ks[i]?).map fun k => k.bell.toNoun

/-- The keys a key reaches through `calls` (itself included), by `n` rounds. -/
def reachN : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => reachN n ((l ++ l.flatMap fun i => ((ks[i]?).map (·.calls)).getD []).eraseDups)

def reach (i : Nat) : List Nat := reachN ks ks.length [i]

/-- `b` reaches `c` and `c` does not reach `b`. -/
def belowB (b c : Bell) : Bool :=
  match idx ks b, idx ks c with
  | some i, some j => (reach ks i).contains j && !(reach ks j).contains i
  | _, _ => false

/-- The nomm of the code table. -/
def codN (b : Bell) : Option Nomm := (key? ks b).map (·.nm)

/-- `+sound`: `+sound-far` at depth 3 on the code table. -/
def sndT (n : Nomm) (d : NeedOrd) : Bool := (soundFar (codN ks) 3 n d).getD false

/-- **`+inlined` as the model** on the table: no hot jet, `single` from the dumped SCC. -/
def inlM (b : Bell) : Option Nomm :=
  inlinedM (codN ks)
    (fun c d => match key? ks c, idx ks d with
      | some k, some j => k.calls.contains j
      | _, _ => false)
    (fun _ => false) (fun c => ((key? ks c).map fun k => k.scc.length == 1).getD false) (ks.length + 1) b

/-- The member data: the inlined nomm, `less`, and the fuel `0` (read by no model since track W3). -/
def infoC (n : Noun) : MemInfo :=
  match (idxN ks n).bind fun i => ks[i]? with
  | some k => match k.bell.less with
    | Sock.mk cape data => ⟨(inlM ks k.bell).getD (Nomm.n0 0), cape, data, 0⟩
    | Sock.void => ⟨Nomm.n0 0, Cape.no, A 0, 0⟩
  | none => ⟨Nomm.n0 0, Cape.no, A 0, 0⟩

def kidsC (n : Noun) : List Noun :=
  match (idxN ks n).bind fun i => ks[i]? with
  | some k => nounsOf ks k.kids
  | none => []

def xC : ShapeX := ⟨fun _ => false, codN ks⟩

/-- `memDoneMS2` over `LS`, `FM` (`memDoneLSS2` of `SccLoopSoft2Check.lean`): the `Out`. -/
def doneC (env : CallEnv) (m : MemInfo) : Option (Out NeedOrd) :=
  match memDoneLSS2 env (sndT ks) m.nm m.cape m.data with
  | some (_, _, _, o, _) => some o
  | none => none

/-- **`cfgRealSS2` over `LS`, `FM`** for the SCC `scc` at the environment `e`. -/
def cfgChk (scc : List Noun) (e : CallEnv) : Cfg Noun NeedOrd :=
  ⟨scc, dfsOrder (kidsC ks) scc, kidsC ks, NeedOrd.none, fun b a p => msgOrdKept a p (infoC ks b).cape, meetSure,
   fun b mode vn vs =>
    let env := envView e scc vn vs
    let m := infoC ks b
    (match mode with
      | Mode.done => doneC ks env m
      | _ => sweepM ⟨scc, infoC ks, e, lazeRealG (S := LS) (xC ks)⟩ mode env m).getD ⟨NeedOrd.none, NeedOrd.none⟩⟩

def sccOf (b : Bell) : List Noun := nounsOf ks (((key? ks b).map (·.scc)).getD [])

def doneB (b : Bell) : Bool := (sccOf ks b).length == 1 && !(kidsC ks b.toNoun).contains b.toNoun

/-- The environment outside: `pure` and the code entry from the table, no ring. -/
def baseC : CallEnv :=
  ⟨fun _ => none, fun _ => NeedOrd.none, fun b => ((key? ks b).map (·.pure)).getD false, fun _ => none,
   fun b => (key? ks b).map (·.pure), fun _ _ _ _ _ => false⟩

/-- The keys `b` reaches through `calls`. -/
def reachOf (b : Bell) : List Nat := ((idx ks b).map (reach ks)).getD []

/-- **The test `sof` of the compiles of a bell that reaches the keys `rs`**, at the callees' sure
needs: `sofMask` (`+sound-far` at depth 3, `+hinted`, the sure needs, all on the reached keys). -/
def tstC (rs : List Nat) (sure : Bell → NeedOrd) : Nomm → Nomm → Nomm → Bell → NeedOrd → Bool :=
  sofMask (fun c => match idx ks c with | some j => rs.contains j | none => false) (codN ks)
    (fun c => (key? ks c).map (·.pure)) sure

/-- **The source of the table of a case.** -/
def srcC : TabSrc where
  cfg b env := cfgSof (sccOf ks b) (tstC ks (reachOf ks b)) (cfgChk ks (sccOf ks b)) (doneB ks b) 200 env
  done := doneB ks
  fuel _ _ := 200
  base := baseC ks
  below := belowB ks

/-- What the model gives at a key: the final state of the loop on its SCC, the `ord` of
`+shape-collapse` of its `%done` compile (rerun at the views the state recorded), and whether the
`%must` compile (`+run-shape`, `+laze-collapse`, `+bake-need-ord`) AT THOSE VIEWS gives the
`need-new` of the `%done` compile: the compiler's debug assert `%shape-mismatch` (lines 3552 to
3561), in the model; it is `Hyp.shape` of `Ska/SccLoop.lean` at the views the final pass reads. -/
def keyOut (tab : List (Bell × Option (St Noun NeedOrd))) (b : Bell) :
    Option (St Noun NeedOrd) × Option NeedOrd × Bool :=
  let run : Bell → Option (St Noun NeedOrd) := fun c => (tab.find? fun p => p.1 == c).bind (·.2)
  let env := envBelow (srcC ks) b run
  let scc := sccOf ks b
  let e2 := envSof scc (tstC ks (reachOf ks b)) (cfgChk ks scc) (doneB ks b) 200 env
  let s := compileSccIn (cfgChk ks scc e2) (doneB ks b) 200 St.empty
  let m := infoC ks b.toNoun
  let ord := s.bind fun x => (x.rd b.toNoun).bind fun r =>
    match memDoneLSS2 (envView e2 scc r.1 r.2.1) (sndT ks) m.nm m.cape m.data with
    | some (_, ord, _, _, _) => some ord
    | none => none
  let sh := (s.bind fun x => (x.rd b.toNoun).map fun r =>
    ((cfgChk ks scc e2).comp b.toNoun Mode.must r.1 r.2.1).nn == r.2.2.nn).getD false
  (s, ord, sh)

/-- The keys in the order of the number of keys they reach. -/
def order : List Nat :=
  ((List.range ks.length).map fun i => ((reach ks i).length, i)).mergeSort (fun a b => a.1 ≤ b.1) |>.map (·.2)

/-- **The table of the case, bottom-up.** -/
def table : List (Bell × Option (St Noun NeedOrd) × Option NeedOrd × Bool) :=
  (order ks).foldl (fun acc i => match ks[i]? with
    | some k =>
      let o := keyOut ks (acc.map fun p => (p.1, p.2.1)) k.bell
      acc ++ [(k.bell, o.1, o.2)]
    | none => acc) []

/-- Per key, `0` where the model agrees with the compiler, else the first that differs: `1` no
state, `2` the need of the entry, `3` the sure need, `4` `ord`, `5` the pessimized need, `6` the
inlined nomm, `7` the model's own `%must` compile at the views of the `%done` compile gives another
`need-new` (`keyOut`). -/
def keyOk (t : List (Bell × Option (St Noun NeedOrd) × Option NeedOrd × Bool)) (k : Key) : Nat :=
  match (t.find? fun p => p.1 == k.bell).map (·.2) with
  | some (some s, ord, sh) =>
    if s.ml k.bell.toNoun != some k.need then 2 else
    if (s.sure k.bell.toNoun).getD NeedOrd.none != k.sure then 3 else
    if ord != some k.ord then 4 else
    if finPes s k.bell.toNoun != k.pes then 5 else
    if (inlM ks k.bell).map (·.toNoun) != some k.inl.toNoun then 6 else
    if !sh then 7 else 0
  | _ => 1

end Table

/-- The check of a case: per key, `keyOk`. -/
def caseOk (c : CaseRec) : List Nat :=
  match decCase c with
  | none => [9]
  | some ks => let t := table ks; ks.map (keyOk ks t)

/-- The fixed point equation one level up, by `tabRun` itself (slow: used on small cases). -/
def runOk (c : CaseRec) : Bool :=
  match decCase c with
  | none => false
  | some ks => ks.all fun k =>
      match tabRun (srcC ks) (ks.length + 1) k.bell with
      | some s => s.ml k.bell.toNoun == some k.need && (s.sure k.bell.toNoun).getD NeedOrd.none == k.sure
      | none => false

/-- Every decoded key of the corpus. -/
def allKeys : List Key := (cases.filterMap decCase).flatten

/-- The source without `cfgSof`: the test `sof` always `|`. -/
def srcNoSof (ks : List Key) : TabSrc := { srcC ks with cfg := fun b env => cfgChk ks (sccOf ks b) env }

/-- Need and sure need of every key by `tabRun` on a source. -/
def needsOk (src : List Key → TabSrc) (c : CaseRec) : List Bool :=
  match decCase c with
  | none => []
  | some ks => ks.map fun k =>
      match tabRun (src ks) (ks.length + 1) k.bell with
      | some s => s.ml k.bell.toNoun == some k.need && (s.sure k.bell.toNoun).getD NeedOrd.none == k.sure
      | none => false

/-! ## The checks

73 cases, 241 keys (every key of every table).  Of them: 64 in SCCs of two bells or more, 49 alone
in their SCC and calling themselves, 4 that the final pass pessimizes (`r4-9`, `r5-57` and the same
two as `%fast`-registered gates), 3 with a ring in `call.cole`, 19 whose inlined nomm holds a hint,
50 whose inlined nomm is not the table's nomm (a callee was inlined), 196 with a sure need other
than `[%none ~]`. -/

#guard cases.length = 73
#guard cases.all decOk
#guard allKeys.length = 241
#guard (allKeys.filter (·.scc.length > 1)).length = 64
#guard (allKeys.filter fun k => k.scc.length == 1 && k.kids.length == 1).length = 49
#guard (allKeys.filter (·.pes.isSome)).length = 4
#guard (allKeys.filter (·.ring)).length = 3
#guard (allKeys.filter fun k => !k.inl.noHint).length = 19
#guard (allKeys.filter fun k => k.inl.toNoun != k.nm.toNoun).length = 50
#guard (allKeys.filter fun k => k.sure != NeedOrd.none).length = 196
-- THE CHECK: at every key of every case the model, evaluated from the code table alone, gives the
-- compiler's need (`nary.cache`), sure need (`sure.cache`), `ord`, pessimized need and inlined nomm
#guard cases.all fun c => (caseOk c).length == c.keys.length && (caseOk c).all (· == 0)
-- the same need and sure need by the recursion `tabRun` itself, on the first 12 cases
#guard (cases.take 12).all runOk
-- the test `sof` is read: with `sof` always `|` (no `cfgSof`) 87 keys of 54 cases get another need
-- or sure need
#guard ((cases.map (needsOk srcNoSof)).flatten.filter (!·)).length = 87
#guard (cases.filter fun c => (needsOk srcNoSof c).any (!·)).length = 54

/-! ## Several pokes in a row on one state (track M2, 2026-12-01)

`tabdump.py --seq`: 31 runs of up to 6 pokes on ONE state, 164 pokes: the commands of
`stable.hoon` (`%full` at known subjects, `%fast`, `[%jets ~]`; real `+poke`s), the contexts of
`answers.hoon` around its `dec` (`%full` at `[[1 2] 3 4]`), and the 73 formulas of the one-poke
corpus above, six in a row.  After EVERY poke every key of the table is compiled twice: on the
caches as the pokes left them (old keys are cache hits) and from `*comp-cache` in the reverse
order.  On the compiler (`tabdump.py --hist tools/hoon/tabseq1.txt tools/hoon/tabseq2.txt`): the
two histories agree at all 1186 (table, key) pairs, and at the 831 (old key, later poke) pairs the
cold compile gives the same need, sure need, inlined nomm, `ord`, `need-new` and pessimized need
as before the poke.  `TabModelSeqData.lean` has, per run, the last table with its keys in the order
the pokes added them, and the sizes of the table after the pokes: the table after a poke is a
prefix of the keys.

Here the model is evaluated at EVERY table of every run (152 tables that differ, 1133 keys in
all) and gives the compiler's data at every key.  Since a key's expected data is one record for
all the tables that hold it, this is also the frame of the MODEL on the corpus: the model's
need, sure need, `ord`, pessimized need and inlined nomm at an old key do not move when a poke
adds keys. -/

/-- A run cut after a poke: the first `n` keys. -/
def cutCase (c : CaseRec) (n : Nat) : CaseRec := { c with keys := c.keys.take n }

#guard seqs.length = 31
#guard (seqs.map fun p => p.1.keys.length).sum = 355
#guard (seqs.map fun p => p.2.length).sum = 152
#guard (seqs.map fun p => p.2.sum).sum = 1133
#guard seqs.all fun p => p.2.getLast? == some p.1.keys.length
-- THE CHECK ACROSS POKES: at every table of every run the model gives the compiler's data at every key
#guard seqs.all fun p => p.2.all fun n =>
  let c := cutCase p.1 n
  decOk c && (caseOk c).length == n && (caseOk c).all (· == 0)

/-! ## The test `sof`, as a function, reads the code table where no compile calls it

`FrameTab.sof` (`Glue/Instance17.lean`) asks `T.sof L' h b = T.sof L h b` as functions.  With the
compiler's test (`sofTest` on `+sound-far` of the table) that fails when the table gains an entry:
at a `made` nomm that is a direct call of a bell `cW`, `+sound-far` has no code entry before (the
model reads `|`) and answers `&` once `cW` has a nomm that is a cons (the need `[this this]`). -/

def cW : Bell := ⟨Sock.mk Cape.no (A 0), C (A 0) (A 0)⟩
def madeW : Nomm := Nomm.n2 (Nomm.n0 1) (Nomm.n1 (A 0)) (some (cW, none))
def sndW (cod : Bell → Option Nomm) (m : Nomm) (d : NeedOrd) : Bool := (soundFar cod 3 m d).getD false

-- before: no entry at `cW`; the test holds
#guard sofTest (sndW fun _ => none) (fun _ => none) (fun _ => NeedOrd.none) madeW (Nomm.n0 1) (Nomm.n1 (A 0)) cW
  (NeedOrd.pair NeedOrd.this NeedOrd.this) = true
-- after: `cW` has the nomm `[[0 2] [0 3]]`; `+sound` holds, the test does not
#guard sofTest (sndW fun b => if b = cW then some (Nomm.cons (Nomm.n0 2) (Nomm.n0 3)) else none) (fun _ => none)
  (fun _ => NeedOrd.none) madeW (Nomm.n0 1) (Nomm.n1 (A 0)) cW (NeedOrd.pair NeedOrd.this NeedOrd.this) = false
-- M2: the table's test is `sofMask`, on what the bell reaches; an old bell does not reach `cW`, and
-- the masked test is the same on the two tables (as a function: `sofMask_congr`, `tabOf_frame_sof`)
#guard sofMask (fun _ => false) (fun b => if b = cW then some (Nomm.cons (Nomm.n0 2) (Nomm.n0 3)) else none)
  (fun _ => none) (fun _ => NeedOrd.none) madeW (Nomm.n0 1) (Nomm.n1 (A 0)) cW (NeedOrd.pair NeedOrd.this NeedOrd.this)
  = sofMask (fun _ => false) (fun _ => none) (fun _ => none) (fun _ => NeedOrd.none) madeW (Nomm.n0 1) (Nomm.n1 (A 0)) cW
      (NeedOrd.pair NeedOrd.this NeedOrd.this)

end Formalization.SkaModel.SccLoop.TabCheck
