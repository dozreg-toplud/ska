import lemmas.Run.Model.Ska.Member
import lemmas.Run.Model.Ska.SoundFar
import lemmas.Ska.SccLoopHintRegData
import lemmas.Ska.EvalFin

/-! # Track MOD: the decoder of the dumps and the comparisons of the `%done` compile (2026-12-17)

The records of the dumps (`DoneRec`, `RegRec`: strings and numbers that `tools/hoon/sccreal.py` wrote from the
compiler's own prints) are read into the model's types, and the model of the compile of one function
(`lemmas/Run/Model/Ska/Member.lean`: `memberRes`, `finishS`, on `runModel`, `collapseShapeS`, `bakeNeed`, `sureOfS`,
`coerceLazyLS`, `softDone`, `finPes`, `toStraightF`) is compared with what the compiler printed.  This module and
those that import it import the models of the tree that BUILDS; nothing here is a copy of a model.  The decoder's text
was `lemmas/Ska/SccLoopRealCheck.lean`, `SccLoopSoftCheck.lean`, `SccLoopHintRegCheck.lean` (behind the old chain). -/

namespace Formalization.SkaModel.Mod

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

def needN : Need → Noun
  | Need.pair p q => C (needN p) (needN q)
  | Need.both r h t => C (A Tag.both) (C (A r) (C (needN h) (needN t)))
  | Need.lax g r h t => C (A Tag.lax) (C (A g) (C (A r) (C (needN h) (needN t))))
  | Need.this r => C (A Tag.this) (A r)
  | Need.none => C (A Tag.none) (A 0)

def step (st : List (List Noun) × Option Nat) (c : Char) : List (List Noun) × Option Nat :=
  let flush : List (List Noun) := match st.2, st.1 with
    | some n, top :: rest => (A n :: top) :: rest
    | _, s => s
  if c.isDigit then (st.1, some ((st.2.getD 0) * 10 + (c.toNat - '0'.toNat)))
  else if c = '[' then ([] :: flush, none)
  else if c = ']' then
    match flush with
    | [t, h] :: up :: rest => ((C h t :: up) :: rest, none)
    | s => (s, none)
  else (flush, none)

/-- A noun from its compact syntax (atoms in decimal, cells `[h t]`). -/
def nounOfStr (s : String) : Noun :=
  match s.foldl step ([[]], none) with
  | ([x] :: _, none) => x
  | (_, some n) => A n
  | _ => A 0xbad

def capeOf : Noun → Cape
  | Noun.atom 0 => Cape.yes
  | Noun.atom _ => Cape.no
  | Noun.cell h t => Cape.cell (capeOf h) (capeOf t)

def ordOf : Noun → Option NeedOrd
  | Noun.cell (Noun.atom t) (Noun.atom _) =>
    if t = Tag.this then some NeedOrd.this else if t = Tag.none then some NeedOrd.none else none
  | Noun.cell (Noun.atom t) (Noun.cell h tl) =>
    if t = Tag.both then (ordOf h).bind fun a => (ordOf tl).map fun b => NeedOrd.both a b
    else if t = Tag.lax then (ordOf h).bind fun a => (ordOf tl).map fun b => NeedOrd.lax a b else none
  | Noun.cell p q => (ordOf p).bind fun a => (ordOf q).map fun b => NeedOrd.pair a b
  | Noun.atom _ => none

def needOf : Noun → Option Need
  | Noun.cell (Noun.atom t) (Noun.atom r) =>
    if t = Tag.this then some (Need.this r) else if t = Tag.none then some Need.none else none
  | Noun.cell (Noun.atom t) (Noun.cell (Noun.atom g) (Noun.cell (Noun.atom r) (Noun.cell h tl))) =>
    -- `[%lax g r h t]`: the head of the third part is an atom only there (a need is a cell)
    if t = Tag.lax then (needOf h).bind fun a => (needOf tl).map fun b => Need.lax g r a b else none
  | Noun.cell (Noun.atom t) (Noun.cell (Noun.atom r) (Noun.cell h tl)) =>
    if t = Tag.both then (needOf h).bind fun a => (needOf tl).map fun b => Need.both r a b else none
  | Noun.cell p q => (needOf p).bind fun a => (needOf q).map fun b => Need.pair a b
  | Noun.atom _ => none

/-- The atoms of a treap set, in the order of `+rep:in` (node, left, right). -/
def setList : Noun → List Nat
  | Noun.cell (Noun.atom n) (Noun.cell l r) => n :: (setList l ++ setList r)
  | _ => []

def lsOf (n : Noun) : LS := (setList n).foldl HoonSet.put HoonSet.empty

/-- A `lazy-way` from its noun: a list of `[f y]`. -/
def wayOf : Noun → Option LazyWay
  | Noun.atom 0 => some []
  | Noun.cell (Noun.cell (Noun.atom f) (Noun.atom y)) rest => (wayOf rest).map fun r => (f, y == 0) :: r
  | _ => none

/-- The entries of a `need-lazy` from their noun: a list of `[o way sure]`. -/
def entsOf : Noun → Option (List (LazyEnt LS))
  | Noun.atom 0 => some []
  | Noun.cell (Noun.cell (Noun.atom o) (Noun.cell way (Noun.cell ned lok))) rest =>
    (wayOf way).bind fun w => (needOf ned).bind fun nd => (entsOf rest).map fun r => ⟨o, w, ⟨nd, lsOf lok⟩⟩ :: r
  | _ => none

def lazyOf : Noun → Option (Lazy LS)
  | Noun.cell (Noun.cell ned lok) ents =>
    (needOf ned).bind fun nd => (entsOf ents).map fun es => ⟨⟨nd, lsOf lok⟩, es⟩
  | _ => none

/-- Sorted without duplicates: a set compared as a set. -/
def norm (l : List Nat) : List Nat := (l.eraseDups).mergeSort

/-- A list of atoms as a noun. -/
def listNat : List Nat → Noun
  | [] => A 0
  | x :: r => C (A x) (listNat r)

/-- A `lazy-way` as a noun. -/
def wayN : LazyWay → Noun
  | [] => A 0
  | (f, y) :: r => C (C (A f) (A (if y then 0 else 1))) (wayN r)

/-- `laz` with its sets as sorted lists: the noun compared. -/
def lazyN (l : Lazy LS) : Noun :=
  C (C (needN l.sure.ned) (listNat (norm (HoonSet.toList l.sure.lok)))) (entsN l.ents)
where
  entsN : List (LazyEnt LS) → Noun
    | [] => A 0
    | e :: rest => C (C (A e.o) (C (wayN e.way) (C (needN e.sure.ned) (listNat (norm (HoonSet.toList e.sure.lok)))))) (entsN rest)

def bellOf (n : Noun) : Option Bell := Bell.ofNoun? n

def nommOf : Noun → Option Nomm
  | Noun.cell (Noun.cell a b) q => (nommOf (Noun.cell a b)).bind fun x => (nommOf q).map fun y => Nomm.cons x y
  | Noun.cell (Noun.atom 0) (Noun.atom p) => some (Nomm.n0 p)
  | Noun.cell (Noun.atom 1) x => some (Nomm.n1 x)
  | Noun.cell (Noun.atom 2) (Noun.cell p (Noun.cell q (Noun.atom 0))) =>
    (nommOf p).bind fun x => (nommOf q).map fun y => Nomm.n2 x y none
  | Noun.cell (Noun.atom 2) (Noun.cell p (Noun.cell q (Noun.cell (Noun.atom 0) (Noun.cell b k)))) =>
    (nommOf p).bind fun x => (nommOf q).bind fun y => (bellOf b).bind fun bl =>
      match k with
      | Noun.atom 0 => some (Nomm.n2 x y (some (bl, none)))
      | Noun.cell (Noun.atom 0) v => some (Nomm.n2 x y (some (bl, some v)))
      | _ => none
  | Noun.cell (Noun.atom 3) p => (nommOf p).map Nomm.n3
  | Noun.cell (Noun.atom 4) p => (nommOf p).map Nomm.n4
  | Noun.cell (Noun.atom 5) (Noun.cell p q) => (nommOf p).bind fun x => (nommOf q).map fun y => Nomm.n5 x y
  | Noun.cell (Noun.atom 6) (Noun.cell p (Noun.cell q r)) =>
    (nommOf p).bind fun x => (nommOf q).bind fun y => (nommOf r).map fun z => Nomm.n6 x y z
  | Noun.cell (Noun.atom 7) (Noun.cell p q) => (nommOf p).bind fun x => (nommOf q).map fun y => Nomm.n7 x y
  | Noun.cell (Noun.atom 10) (Noun.cell (Noun.cell (Noun.atom a) v) q) =>
    (nommOf v).bind fun x => (nommOf q).map fun y => Nomm.n10 a x y
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom tag) (Noun.cell q body)) =>
    (nommOf q).map fun y => Nomm.n11s tag y body
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.cell (Noun.atom tag) h) (Noun.cell q body)) =>
    (nommOf h).bind fun x => (nommOf q).map fun y => Nomm.n11d tag x y body
  | Noun.cell (Noun.atom 12) (Noun.cell p q) => (nommOf p).bind fun x => (nommOf q).map fun y => Nomm.n12 x y
  | Noun.cell (Noun.atom 0x6e61656d) (Noun.cell p (Noun.cell b (Noun.cell q (Noun.cell body k)))) =>
    (nommOf p).bind fun x => (bellOf b).bind fun bl => (nommOf q).bind fun y =>
      match k with
      | Noun.atom 0 => some (Nomm.mean x bl y body none)
      | Noun.cell (Noun.atom 0) v => some (Nomm.mean x bl y body (some v))
      | _ => none
  | _ => none


/-- An entry `[bell need sure pure jet]` of the views or of the outside callees. -/
structure Ent where
  bell : Noun
  need : NeedOrd
  sure : NeedOrd
  pure : Bool
  jet : Bool

def entOf (s : String) : Option Ent :=
  match nounOfStr s with
  | Noun.cell b (Noun.cell n (Noun.cell su (Noun.cell (Noun.atom p) (Noun.atom j)))) =>
    (ordOf n).bind fun nd => (ordOf su).map fun sd => ⟨b, nd, sd, p == 0, j == 0⟩
  | _ => none

def look (es : List Ent) (k : Noun) : Option Ent := es.find? fun e => e.bell == k

/-- A decoded `%done` record. -/
structure Dec where
  cape : Cape
  data : Noun
  nm : Nomm
  laz : Lazy LS
  ord : NeedOrd
  nedF : Need
  nn : NeedOrd
  sur : NeedOrd
  mem : List Ent
  out : List Ent
  prev : Option NeedOrd
  np : NeedOrd

def decode (r : DoneRec) : Option Dec :=
  match nounOfStr r.less, nounOfStr r.prev with
  | Noun.cell c d, pv =>
    (nommOf (nounOfStr r.nomm)).bind fun nm =>
    (lazyOf (nounOfStr r.laz)).bind fun laz =>
    (ordOf (nounOfStr r.ord)).bind fun ord =>
    (needOf (nounOfStr r.nedf)).bind fun nedF =>
    (ordOf (nounOfStr r.nn)).bind fun nn =>
    (ordOf (nounOfStr r.sur)).bind fun sur =>
    (r.mem.mapM entOf).bind fun mem =>
    (r.out.mapM entOf).bind fun out =>
    (ordOf (nounOfStr r.np)).bind fun np =>
    let prev := match pv with
      | Noun.cell (Noun.atom 0) p => ordOf p
      | _ => none
    if (pv != A 0) && prev.isNone then none else
    some ⟨capeOf c, d, nm, laz, ord, nedF, nn, sur, mem, out, prev, np⟩
  | _, _ => none

/-- The code table `[bell nomm pure]` of a dump (`code.long-ska` as the dump prints it). -/
def tabOf (codes : List String) : List (Noun × Nomm × Bool) := codes.filterMap fun s =>
  match nounOfStr s with
  | Noun.cell k (Noun.cell n p) => (nommOf n).map fun nm => (k, nm, p == A 0)
  | _ => none

/-- The rings of a record: `[bell ring]` of its members and outside callees that have one. -/
def ringsOf (g : RegRec) : List (Noun × Noun) := g.rings.filterMap fun s =>
  match nounOfStr s with
  | Noun.cell b r => some (b, r)
  | _ => none

/-- `+sound` of a compile: `+sound-far` at depth 3 on the code table. -/
def sndTab (tab : List (Noun × Nomm × Bool)) : Nomm → NeedOrd → Bool :=
  sndOf fun b => (tab.find? (·.1 == b.toNoun)).map (·.2.1)

/-- `+mean-konst` on the code table of a dump (the Hoon round of 2026-12-22: `+eval-finalized` of the bell's entry
of `code.long-ska`, with the flags of the table at its direct calls).  `none`: the arm crashes (no entry). -/
def konstTab (tab : List (Noun × Nomm × Bool)) (b : Bell) : Option (Option Noun) :=
  PokeF.meanKonstF (fun c => (tab.find? (·.1 == c.toNoun)).map (·.2.1))
    (fun c => (tab.find? (·.1 == c.toNoun)).map (·.2.2)) b

/-- The environment of a dumped compile.  `need`: the view of a member, the need of an outside callee, none
elsewhere.  `sure`: the same, `[%none ~]` elsewhere.  `pure` and `cod`: the flag of the code table, then of the
views and callees.  `ring`: the dump's `call.cole` entries (`rg`), or, with no ring list, the jet flag of the
entry.  `sof`: the model's test at `+sound` of the table. -/
def envOf (tab : List (Noun × Nomm × Bool)) (rg : Option (List (Noun × Noun))) (d : Dec) : CallEnv :=
  let all := d.mem ++ d.out
  let cod : Bell → Option Bool := fun b => match tab.find? (·.1 == b.toNoun) with
    | some x => some x.2.2
    | none => (look all b.toNoun).map (·.pure)
  let sure : Bell → NeedOrd := fun b => ((look all b.toNoun).map (·.sure)).getD NeedOrd.none
  { need := fun b => (look all b.toNoun).map (·.need)
    sure := sure
    pure := fun b => (cod b).getD false
    ring := fun b => match rg with
      | some l => (l.find? (·.1 == b.toNoun)).map (·.2)
      | none => if ((look all b.toNoun).map (·.jet)).getD false then some (A 0) else none
    cod := cod
    sof := sofTest (sndTab tab) cod sure
    konst := fun b => (konstTab tab b).getD none }

/-- A `soft-call` as the noun the dump prints (`aux`: `~`, or `[epil body]` of a `%mean`). -/
def softNoun (o : Nat) (c : SoftCall) : Noun :=
  C (A o) (C (A (if c.kin = 1 then 1818845556 else if c.kin = 0 then 1819042147 else 1851876717))
    (C c.b.toNoun (C (match c.rin with | none => A 0 | some r => C (A 0) r) (C (needN c.ned)
      (C c.sur.toNoun (C (A c.plain) (C (A c.head) (C (A c.last) (C (A c.pro) (C (A c.out)
        (C (match c.aux with | none => A 0 | some (e, body) => C (A e) body)
        (C (match c.key with | none => A 0 | some k => C (A 0) k)
        (c.req.foldr (fun (s, n, node, pre) acc => C (C (A s) (C (needN n) (C (A node) (A pre)))) acc) (A 0))))))))))))))

/-- The entries of a soft map over the treaps, sorted by block. -/
def softList (m : TreapMap mugF SoftCall) : List Noun :=
  ((TreapMap.tap m).mergeSort fun a b => a.1 ≤ b.1).map fun (k, c) => softNoun k c

def sortByKey (l : List String) : List Noun :=
  let key : Noun → Nat := fun n => match n with | Noun.cell (Noun.atom o) _ => o | _ => 0
  (l.map nounOfStr).mergeSort fun a b => key a ≤ key b

/-- The blocks of a map over the treaps, `[o blob]`, sorted by label. -/
def blockList (m : TreapMap mugF Blob) : List Noun :=
  ((TreapMap.tap m).mergeSort fun a b => a.1 ≤ b.1).map fun (k, b) => C (A k) b.toNoun

/-- **The compile of one function at `%done` against its record.**  `0`: every item agrees.  `1` the record does
not decode; `2` `memberRes` is `none` (the run, `+collapse-shape`, `+bake-need` or `+sure-of`); `3` `laz`; `4` the
block `o`; `5` `ned-final` (and with it the registers `+need-ord-alloc-regs` gave); `6` the `ord` of
`+shape-collapse` (`ned-final` without its registers); `7` `need-new` (`+bake-need`); `8` the raw `sur`
(`+sure-of`); `9` the soft map after the run; `10` `+msg-need-ord-kept` of `need-new` and the previous entry is not
`need-pessimized`; `11` `+coerce-lazy` is `none`, `12` the soft map after it; `17` no member has the record's mug, or its sock is
not the record's `less`; `13` `memberDone` (the whole `member`, with the previous entry of the record) is `none`,
`14` the need of its straight, `15` its `n-args`, `16` its blocks (the record's straight is `(finish ~)`: in every
set of the dumps `need-pessimized` is `need-new`, and the pessimized compiles are the set `PessData`, checked in
`checks/Mod/Pess.lean`); `18` its `.sur`. -/
def doneOk (tab : List (Noun × Nomm × Bool)) (rg : Option (List (Noun × Noun))) (r : DoneRec) : Nat :=
  match decode r with
  | none => 1
  | some d =>
    let env := envOf tab rg d
    match memberRes env (sndTab tab) d.nm (Sock.mk d.cape d.data) with
    | none => 2
    | some (res, st) =>
      if lazyN res.laz != lazyN d.laz then 3 else
      if res.o != r.o then 4 else
      if res.nedFinal != d.nedF then 5 else
      if needToOrd res.nedFinal != d.ord then 6 else
      if res.needNew != d.nn then 7 else
      if res.sur != d.sur then 8 else
      if softList st.soft != sortByKey r.soft then 9 else
      if (match d.prev with
          | none => d.np != d.nn
          | some p => msgOrdKept res.needNew p d.cape != some d.np) then 10 else
      match coerceLazyLS res.nedFinal d.cape res.o res.laz st with
      | none => 11
      | some (_, g3) =>
        if softList g3.soft != sortByKey r.csoft then 12 else
        -- the bell: the member whose mug is the record's `b`
        match (d.mem.find? fun e => mugF e.bell == r.b).bind fun e => bellOf e.bell with
        | none => 17
        | some b =>
          if b.less != Sock.mk d.cape d.data then 17 else
          -- `member` itself; `keep` and `was` move only `chg` and `.sur`, which the record does not hold
          match memberDone env (sndTab tab) b d.nm false none d.prev NeedOrd.none with
          | none => 13
          | some out =>
            if out.str.need.toNoun != nounOfStr r.zneed then 14 else
            if out.str.nargs != r.znargs then 15 else
            if blockList out.str.blocks != sortByKey r.zblocks then 16 else
            if out.sur != d.sur then 18 else 0

/-- `doneOk` at a record with its rings. -/
def regOk (tab : List (Noun × Nomm × Bool)) (g : RegRec) : Nat := doneOk tab (some (ringsOf g)) g.d

/-- The records that differ: `(index, case, code)`. -/
def diffs (tab : List (Noun × Nomm × Bool)) (regs : List RegRec) : List (Nat × String × Nat) :=
  (regs.zipIdx.map fun (g, i) => (i, g.d.cs, regOk tab g)).filter fun x => x.2.2 != 0

end Formalization.SkaModel.Mod
