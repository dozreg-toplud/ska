import checks.Glue.BakeTabCheck
import checks.Ska.BakeDoneCheck
import checks.Ska.OptRingCheck
import lemmas.Ska.RawInvCheck
import lemmas.Glue.DirFrag

/-! # The n-ary class with direct calls on real code, EXECUTED (track B2, 2026-12-07, TEST FIRST)

B1 (`BakeTabCheck`) found `inFrag` at `FN16` (`Glue/BakeClass.lean`) true at 7 of the 87 keys where
the no-ring reference answers, the other 80 having a DIRECT CALL.  The n-ary class with direct calls
that has its raw contract is `CallTreeDNB` (`Glue/MonoCalls.lean`: `CallTreeDN` of
`Ska/CompNaryTopDN.lean` at the bell's formula and the bell's subjects, nothing baked).  Here
`CallTreeDN` is decided (`ctdn`: the index, or the first failure) on the same keys at the same `envK`,
on 10 subjects of the bell (`BakeRun.fillC`, `fillN`; the subject sets of `[7 p q]` are the products
of `p` on them), with every premise of its `direct` constructor tested (`dirBad`; `sof` at `m = p`):

* at the BELL'S FORMULA (what `CallTreeDNB` asks) NONE of the 80 is in the class: `CallTreeDN` pairs
  the nomm with the formula constructor by constructor, and the formula has a `%8` where the nomm has
  `%7`/cons (31) or a `%6` (49, no `%6` constructor);
* even at the nomm's OWN formula (`folOf`) only 8 of the 80 are in it: 49 stop at a `%6`, 20 at a
  `%10` (neither is a constructor of `CallTreeDN`), 3 at `SplitsLess` (the callee's need asks a cell
  the sock does not know);
* so `inFrag` at `bakeN SockB (FN15 ∪ CallTreeDNB)` holds at the same 7 keys as at `FN16`;
* the raw n-ary contract with the direct-call oracle (`BakeRun`) at the 80: 489 runs agree, none
  disagrees or answers on one side only (139 oracle gaps, 172 `split` refusals): the CODE is right,
  the CLASS does not reach it;
* the other model facts at the reference's straights, at all 87 (the 80 included): `OptIn` (the eight
  checked fields, `Raw.checkOut`) 87/87, and the model's `+optimize` (`OptRingCheck.run`) returns at
  87/87.

At the 501 `%done` compiles (own formula, their env): 16 in `CallTreeDN`, 3 of them with a direct
call (483 have one); the others stop at `%6` (254), a hint (78), a `%mean` (72), `%10` (62),
`SplitsLess` (13), `sof` (3), a ring (3).  The smallest class the 80 keys need: direct calls, `%6` and
`%10`, at ANY formula that annotates the nomm (as `Frag0` reads its formula through `+mink`).

The last sections: the TABLE FACT of B1 7.2 is false at 3 real final compiles (`bakeRecs`), and at
their 6 baked finishes `OptIn` and the model's `+optimize` hold (`fins`). -/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck
open Formalization.SkaModel.BakeRun Formalization.SkaModel.SccLoop.BakeTabCheck
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.DoneFinCheck

/-- `FitsCape` as a test. -/
def fitsCB : Cape → Noun → Noun → Bool
  | Cape.yes, d, n => n == d
  | Cape.no, _, _ => true
  | Cape.cell h t, d, n => (h.isNo && t.isNo) || match d, n with
    | Noun.cell dh dt, Noun.cell nh nt => fitsCB h dh nh && fitsCB t dt nt
    | _, _ => false

def fitsB : Sock → Noun → Bool
  | Sock.void, _ => false
  | Sock.mk c d, n => fitsCB c d n

/-- `SplitsLess` structurally: the need asks a cell only where the sock knows one. -/
def splitsB : NeedOrd → Cape → Noun → Bool
  | NeedOrd.none, _, _ => true
  | NeedOrd.this, _, _ => true
  | NeedOrd.pair p q, Cape.yes, Noun.cell dh dt => splitsB p Cape.yes dh && splitsB q Cape.yes dt
  | NeedOrd.both p q, Cape.yes, Noun.cell dh dt => splitsB p Cape.yes dh && splitsB q Cape.yes dt
  | NeedOrd.pair p q, Cape.cell h t, Noun.cell dh dt => !(h.isNo && t.isNo) && splitsB p h dh && splitsB q t dt
  | NeedOrd.both p q, Cape.cell h t, Noun.cell dh dt => !(h.isNo && t.isNo) && splitsB p h dh && splitsB q t dt
  | _, _, _ => false

/-- The products of `f` on the subjects (`Img`). -/
def img (xs : List Noun) (f : Noun) : List Noun :=
  xs.filterMap fun x => match minkF libRow (A 0) fuel [] x f with | some (Tone.zero y) => some y | _ => none

/-- `QDirect.ret`/`.mink` on the subjects: `fq` returns the callee's formula. -/
def retB (xs : List Noun) (fq fol : Noun) : Bool :=
  xs.all fun x => match minkF libRow (A 0) fuel [] x fq with | some (Tone.zero y) => y == fol | _ => false

/-- The first premise of `CallTreeDN.direct` that fails (`0`: none): 1 no need, 2 a ring, 3 `sof`,
4 pure, 5 `cod`, 6 `safeFolFol`/`%6` in `q`, 7 `SplitsLess`, 8 `fq`, 9 a product of `p` outside the
callee's sock. -/
def dirBad (env : CallEnv) (xs : List Noun) (fb fq : Noun) (p q : Nomm) (bl : Bell) : Nat :=
  match env.need bl with
  | some bNed =>
    if !(env.ring bl).isNone then 2 else
    if env.sof p p q bl bNed then 3 else
    if env.pure bl then 4 else
    if env.cod bl != some false then 5 else
    if !(safeFolFol q && sixCount q == 0) then 6 else
    if !(match bl.less with | Sock.mk c d => splitsB bNed c d | _ => false) then 7 else
    if !retB xs fq bl.fol then 8 else
    if !(img xs fb).all (fitsB bl.less) then 9 else 0
  | none => 1

/-- **`CallTreeDN` as a test**: its index, or the first failure (`10 +` a code of `dirBad`, `98` the
`p` of a `%7` of index `false`, `100 + op` the formula's opcode where no constructor pairs it with the
nomm, `99` else). -/
def ctdn (env : CallEnv) : List Noun → Noun → Nomm → Except Nat Bool
  | _, f, Nomm.n0 a => if f == C (A 0) (A a) then .ok true else .error 99
  | _, f, Nomm.n1 k => if f == C (A 1) k then .ok true else .error 99
  | xs, Noun.cell (Noun.cell a1 a2) b, Nomm.cons p q => do
      let b1 ← ctdn env xs (C a1 a2) p; let b2 ← ctdn env xs b q; pure (b2 && (b1 || !q.pure))
  | xs, Noun.cell (Noun.atom 2) (Noun.cell b c), Nomm.n2 p q Option.none => do
      let _ ← ctdn env xs b p; let _ ← ctdn env xs c q; pure true
  | xs, Noun.cell (Noun.atom 7) (Noun.cell b c), Nomm.n7 p q => do
      let b1 ← ctdn env xs b p; if b1 then ctdn env (img xs b) c q else .error 98
  | xs, Noun.cell (Noun.atom 4) b, Nomm.n4 p => do let _ ← ctdn env xs b p; pure false
  | xs, Noun.cell (Noun.atom 3) b, Nomm.n3 p => do let _ ← ctdn env xs b p; pure false
  | xs, Noun.cell (Noun.atom 5) (Noun.cell b c), Nomm.n5 p q => do
      let _ ← ctdn env xs b p; let _ ← ctdn env xs c q; pure false
  | xs, Noun.cell (Noun.atom 2) (Noun.cell fb fq), Nomm.n2 p q (some (bl, Option.none)) => do
      let _ ← ctdn env xs fb p
      let e := dirBad env xs fb fq p q bl
      if e == 0 then pure true else .error (10 + e)
  | _, Noun.cell (Noun.atom o) _, _ => .error (100 + o)
  | _, _, _ => .error 99

def code (r : Except Nat Bool) : Nat := match r with | .ok _ => 0 | .error e => e

/-- Has a direct call (`%2` with a bell). -/
def hasCall : Nomm → Bool
  | Nomm.n2 p q i => i.isSome || hasCall p || hasCall q
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n12 p q | Nomm.n10 _ p q | Nomm.n11d _ p q _ =>
    hasCall p || hasCall q
  | Nomm.n3 p | Nomm.n4 p | Nomm.n11s _ p _ => hasCall p
  | Nomm.n6 c a b => hasCall c || hasCall a || hasCall b
  | Nomm.mean p _ q _ _ => hasCall p || hasCall q
  | Nomm.n0 _ | Nomm.n1 _ => false

/-- The 10 subjects of a sock (`BakeRun.runAll`'s). -/
def subjects (cape : Cape) (data : Noun) (ord : NeedOrd) : List Noun :=
  fills.map (fillC cape data) ++ fills.map (fillN ord cape data)

/-- The count of each code of `cs` in `l`. -/
def counts (cs l : List Nat) : List Nat := cs.map fun c => (l.filter (· == c)).length

structure KRow where
  dir : Bool
  atBell : Nat
  atOwn : Nat
  optIn : Bool
  opt : Bool
  runs : List Nat

/-- Per key where the no-ring reference answers. -/
def krow (ks : List Key) (k : Key) : Option KRow :=
  let env := envK ks false k.bell
  match refK env k, k.bell.less with
  | some s, Sock.mk cape data =>
    let xs := subjects cape data k.ord
    some ⟨hasCall k.inl, code (ctdn env xs k.bell.fol k.inl), code (ctdn env xs (folOf k.inl) k.inl),
      Raw.checkOut s.blocks, (OptRingCheck.run s.nargs (Raw.blocksOf s.blocks)).isSome,
      runAll env.need k.bell.fol cape data s⟩
  | _, _ => none

def krows : List KRow := (keys.map fun (_, ks) => ks.filterMap (krow ks)).flatten
def dirs : List KRow := krows.filter (·.dir)

-- 87 keys answer, 80 with a direct call; the other 7 are the `FragX` ones of `BakeTabCheck`
#guard (krows.length, dirs.length) = (87, 80)
#guard (krows.filter fun r => !r.dir).all fun r => r.atBell == 0
-- at the bell's formula none of the 80 is in `CallTreeDN`: a `%8` (31) or a `%6` (49) of the formula
#guard counts [0, 108, 106] (dirs.map (·.atBell)) = [0, 31, 49]
-- at the nomm's own formula: 8 in, 49 stop at `%6`, 20 at `%10`, 3 at `SplitsLess`
#guard counts [0, 106, 110, 17] (dirs.map (·.atOwn)) = [8, 49, 20, 3]
-- `OptIn` and the model's `+optimize` at the reference's straights: all 87
#guard ((krows.filter (·.optIn)).length, (krows.filter (·.opt)).length) = (87, 87)
-- the contract at the 80 (10 subjects each): 489 agree, none disagrees, none one-sided
#guard BakeRun.tally (dirs.map (·.runs)).flatten = [489, 0, 0, 0, 0, 139, 172]

/-- Per `%done` record: (a direct call, the code of `CallTreeDN` at its own formula). -/
def drow (env : DoneRec → Dec → CallEnv) (r : DoneRec) : Option (Bool × Nat) :=
  (decode r).map fun d => (hasCall d.nm, code (ctdn (env r d) (subjects d.cape d.data d.ord) (folOf d.nm) d.nm))

def drows : List (Bool × Nat) :=
  HintRegCheck.regs.filterMap (fun g => drow (HintRegCheck.envG g) g.d) ++
  HintSoftCheck.regs.filterMap (fun g => drow (HintSoftCheck.envG g) g.d) ++
  HintSoftCheck.regsM.filterMap (fun g => drow (HintSoftCheck.envM g) g.d) ++
  HintSoftCheck.regsO.filterMap (fun g => drow (HintSoftCheck.envO g) g.d)

-- 501 compiles, 483 with a direct call; 16 in `CallTreeDN` (3 with a direct call); the rest stop at
-- `%6`, a hint (`%11`), a `%mean` (its formula a `%7`), `%10`, `SplitsLess`, `sof`, a ring
#guard (drows.length, (drows.filter (·.1)).length) = (501, 483)
#guard counts [0, 106, 111, 107, 110, 17, 13, 12] (drows.map (·.2)) = [16, 254, 78, 72, 62, 13, 3, 3]
#guard ((drows.filter fun r => r.1 && r.2 == 0)).length = 3


/-! ## `DirFrag` (track B3): direct calls, `%6`, `%10`, the formula read through `+mink`

`Glue/DirFrag.lean`: `DirFrag lib env .. bake nm := PureBut (DirCall lib env) nm ∧ shapeOK nm ∧ nothing
baked`; but for `CalleeNec` (added by B4, tested in the next section) a property of the nomm and the env (the formula is read through the annotation, as `Frag0B`).  `dfc`
decides it (the first failure, `0` none): a hint `41` (`%11` static), `42` (`%11` dynamic), `43`
`%mean`, `44` `%12`, `45` an indirect call; at a direct call `30` `q` not `[1 k]`, `31` a key, then
`20 +` the code of `envBad` (`1` no need, `2` a ring, `3` `sof` at `made = p`, `4` pure, `5` `cod`);
`50` `shapeOK`'s `[7 p q]` clause.  Results:

* at the 87 keys `DirFrag` holds at 84 (the 7 `FragX` keys and 77 of the 80 with a direct call); 2
  have a soft call (`sof`), 1 a `[7 p q]` with `p` not of `consShape` and a `%6` in `q`; so `inFrag`
  at `bakeN SockB (FN15 ∪ DirFrag)` holds at 84 of 87;
* `SplitsLess` (not asked by `DirFrag`) fails at 35 of the 84 (structurally: the callee's need asks a
  cell where its sock knows nothing), and at those the products of `p` split by the callee's need on
  every subject that the straight's own need splits (34; the 35th has none among its ten subjects);
  with `SplitsLess` asked the class would reach 49;
* at the 501 `%done` compiles: 164 in it; the others stop at a dynamic hint (198), a `%mean` (76), a
  soft call (41) or a ring (22);
* the raw contract `rawNaryD_dirFrag` rested on the named premise `DirFragRun` (B3; since B5 on
  `DirFragDone` and `DirFragLabs`, last section); the contract it gives
  agrees at the 84 members on 520 runs (none disagrees or is one-sided); the shape of the 84 for its
  proof: 72 call only at the tail (`tailOnly`), none in a `%6` test, 47 have a `%6`, 66 a `%10`. -/

/-- The callee premises of `DirCall` as a test (`sof` at `made = p`, as `dirBad`). -/
def envBad (env : CallEnv) (p q : Nomm) (bl : Bell) : Nat :=
  match env.need bl with
  | some bNed =>
    if !(env.ring bl).isNone then 2 else
    if env.sof p p q bl bNed then 3 else
    if env.pure bl then 4 else
    if env.cod bl != some false then 5 else 0
  | none => 1

/-- **`DirFrag` as a test** (without the bake): the first failure. -/
def dfc (env : CallEnv) : Nomm → Except Nat Unit
  | Nomm.n0 _ | Nomm.n1 _ => .ok ()
  | Nomm.cons p q | Nomm.n5 p q => do dfc env p; dfc env q
  | Nomm.n3 p | Nomm.n4 p => dfc env p
  | Nomm.n6 c a b => do dfc env c; dfc env a; dfc env b
  | Nomm.n7 p q => do dfc env p; dfc env q; if consShape p || noSix q then .ok () else .error 50
  | Nomm.n10 _ v q => do dfc env v; dfc env q
  | Nomm.n11s _ _ _ => .error 41
  | Nomm.n11d _ _ _ _ => .error 42
  | Nomm.mean _ _ _ _ _ => .error 43
  | Nomm.n12 _ _ => .error 44
  | Nomm.n2 _ _ Option.none => .error 45
  | Nomm.n2 p q (some (bl, k)) => do
      dfc env p
      match q with
      | Nomm.n1 _ => pure ()
      | _ => .error 30
      if k.isSome then .error 31 else pure ()
      let e := envBad env p q bl
      if e == 0 then pure () else .error (20 + e)

def codeU (r : Except Nat Unit) : Nat := match r with | .ok _ => 0 | .error e => e

/-- `SplitsLess` at every direct call, structurally (`splitsB`). -/
def splitsAll (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q => splitsAll env p && splitsAll env q
  | Nomm.n3 p | Nomm.n4 p => splitsAll env p
  | Nomm.n6 c a b => splitsAll env c && splitsAll env a && splitsAll env b
  | Nomm.n2 p _ (some (bl, _)) => splitsAll env p && match env.need bl, bl.less with
    | some bNed, Sock.mk c d => splitsB bNed c d
    | _, _ => false
  | _ => true

/-- Do the products of `p` split by the callee's need at every direct call where `SplitsLess` fails
structurally, on the subjects `xs` (mapped through `Img` at every `[7 p q]`, the nomm's own formula)?
`0` yes, `1` some product does not split, `2` a call with no product at all. -/
def splitsOn (env : CallEnv) : List Noun → Nomm → Nat
  | xs, Nomm.cons p q | xs, Nomm.n5 p q | xs, Nomm.n10 _ p q => max (splitsOn env xs p) (splitsOn env xs q)
  | xs, Nomm.n3 p | xs, Nomm.n4 p => splitsOn env xs p
  | xs, Nomm.n6 c a b => max (splitsOn env xs c) (max (splitsOn env xs a) (splitsOn env xs b))
  | xs, Nomm.n7 p q => max (splitsOn env xs p) (splitsOn env (img xs (folOf p)) q)
  | xs, Nomm.n2 p _ (some (bl, _)) =>
      let r := splitsOn env xs p
      match env.need bl, bl.less with
      | some bNed, Sock.mk c d =>
        if splitsB bNed c d then r else
        let ys := img xs (folOf p)
        max r (if ys.isEmpty then 2 else if ys.all fun y => (split bNed y).isSome then 0 else 1)
      | _, _ => r
  | _, _ => 0

/-- Per answering key: (`DirFrag`'s code, `SplitsLess` structurally, the split of the products on
the subjects the straight's need splits). -/
def drow3 (ks : List Key) (k : Key) : Option (Nat × Bool × Nat) :=
  let env := envK ks false k.bell
  match refK env k, k.bell.less with
  | some s, Sock.mk cape data =>
    some (codeU (dfc env k.inl), splitsAll env k.inl,
      splitsOn env ((subjects cape data k.ord).filter fun x => (split s.need x).isSome) k.inl)
  | _, _ => none

def drows3 : List (Nat × Bool × Nat) := (keys.map fun (_, ks) => ks.filterMap (drow3 ks)).flatten

-- `DirFrag` at 84 of the 87 keys (the 7 `FragX` keys among them), 2 a soft call, 1 `shapeOK`
#guard (drows3.length, counts [0, 23, 50] (drows3.map (·.1))) = (87, [84, 2, 1])
#guard (krows.zip drows3).all fun (r, d) => r.dir || d.1 == 0
-- `SplitsLess` fails at 35 of the 84; there the products split on the accepted subjects (34, one has none)
#guard counts [0, 1, 2] ((drows3.filter fun d => d.1 == 0 && !d.2.1).map (·.2.2)) = [34, 0, 1]

/-- The direct calls of a nomm. -/
def ncalls : Nomm → Nat
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q => ncalls p + ncalls q
  | Nomm.n3 p | Nomm.n4 p => ncalls p
  | Nomm.n6 c a b => ncalls c + ncalls a + ncalls b
  | Nomm.n2 p q i => ncalls p + ncalls q + (if i.isSome then 1 else 0)
  | _ => 0

/-- Direct calls only at the tail: the `q` of a `%7` chain, the branches of a `%6` at the tail. -/
def tailOnly : Nomm → Bool
  | Nomm.n7 p q => ncalls p == 0 && tailOnly q
  | Nomm.n6 c a b => ncalls c == 0 && tailOnly a && tailOnly b
  | Nomm.n2 p _ (some _) => ncalls p == 0
  | nm => ncalls nm == 0

/-- A direct call inside the test of a `%6`. -/
def callInTest : Nomm → Bool
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q | Nomm.n2 p q _ => callInTest p || callInTest q
  | Nomm.n3 p | Nomm.n4 p => callInTest p
  | Nomm.n6 c a b => ncalls c != 0 || callInTest a || callInTest b
  | _ => false

def hasTen : Nomm → Bool
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n2 p q _ => hasTen p || hasTen q
  | Nomm.n10 _ _ _ => true
  | Nomm.n3 p | Nomm.n4 p => hasTen p
  | Nomm.n6 c a b => hasTen c || hasTen a || hasTen b
  | _ => false

/-- The members among the answering keys (`krows` and `drows3` are in the same order). -/
def members : List KRow := ((krows.zip drows3).filter fun (_, d) => d.1 == 0).map (·.1)
def memberNomms : List Nomm := ((keys.map fun (_, ks) => ks.filterMap fun k =>
  match refK (envK ks false k.bell) k with
  | some _ => some k.inl
  | none => none).flatten.zip drows3).filterMap fun (nm, d) => if d.1 == 0 then some nm else none

-- the shape of the 84 members (for the run fact's proof): 72 call only at the tail, none in a `%6`
-- test; 47 have a `%6`, 66 a `%10`
#guard (memberNomms.length, (memberNomms.filter tailOnly).length, (memberNomms.filter callInTest).length,
  (memberNomms.filter fun nm => !noSix nm).length, (memberNomms.filter hasTen).length) = (84, 72, 0, 47, 66)
-- the contract (`rawNaryD_dirFrag`'s consequence) at the 84 members, 10 subjects each: 520 agree, none
-- disagrees or answers on one side only (135 oracle gaps, 185 `split` refusals)
#guard BakeRun.tally (members.map (·.runs)).flatten = [520, 0, 0, 0, 0, 135, 185]

-- the 501 `%done` compiles: 164 in `DirFrag`; the rest stop at a dynamic hint, a `%mean`, a soft call, a ring
def dones3 : List Nat :=
  let f := fun (env : DoneRec → Dec → CallEnv) (r : DoneRec) => (decode r).map fun d => codeU (dfc (env r d) d.nm)
  HintRegCheck.regs.filterMap (fun g => f (HintRegCheck.envG g) g.d) ++
  HintSoftCheck.regs.filterMap (fun g => f (HintSoftCheck.envG g) g.d) ++
  HintSoftCheck.regsM.filterMap (fun g => f (HintSoftCheck.envM g) g.d) ++
  HintSoftCheck.regsO.filterMap (fun g => f (HintSoftCheck.envO g) g.d)

#guard (dones3.length, counts [0, 42, 43, 23, 22] dones3) = (501, [164, 198, 76, 41, 22])


/-! ## The table fact is false on real code

The route of B1 7.2 (a `BakeFix` premise on the n-ary fields, fed by the TABLE FACT
`bakeNeedOrd (T.ord L h b) b.less = T.ord L h b`) needs the table's shape to be a `+bake-need-ord`
fixed point at every bell.  It is at the 241 keys of the one-poke tables (`BakeTabCheck.fixK`), but
NOT at the 3 `%done` compiles of the registered corpus whose `ned-final` bakes (`BakeDoneCheck`): each
is the ONLY `%done` compile of its bell in its case (so the final one, whose `+shape-collapse` is the
table's `ord`), in the cases `sum`, `k21`, `k39`, all at the same bell. -/

/-- Per `%done` record whose `ned-final` bakes: its case, its bell, whether its shape is a
`+bake-need-ord` fixed point, the number of `%done` records of its case and bell in its set, and how
many come after it. -/
def bakeRecs : List (String × Nat × Bool × Nat × Nat) :=
  [HintRegCheck.regs.map (·.d), HintSoftCheck.regs.map (·.d), HintSoftCheck.regsM.map (·.d),
    HintSoftCheck.regsO.map (·.d)].flatMap fun l => l.zipIdx.filterMap fun (r, i) =>
    (decode r).bind fun d =>
      let k := Sock.mk d.cape d.data
      if (bakeNeed d.nedF k).2.isEmpty then none else
      some (r.cs, r.b, bakeNeedOrd d.ord k == d.ord, (l.filter fun (x : DoneRec) => x.cs == r.cs && x.b == r.b).length,
        ((l.drop (i + 1)).filter fun (x : DoneRec) => x.cs == r.cs && x.b == r.b).length)

#guard bakeRecs = [("sum", 1330062456, false, 1, 0), ("k21", 1330062456, false, 1, 0),
  ("k39", 1330062456, false, 1, 0)]


/-! ## `BakedLeaves` where the compiler bakes

So the n-ary facts of baked code (`BakedLeaves` of `Glue/BakeClass.lean`) are reached on real code.
At the 3 compiles above, the finishes with the bake (plain and pessimized, `finishLFCS2` as in
`BakeDoneCheck`, 6 straights, one `imm` op each): `OptIn` (the eight fields, `Raw.checkOut`) holds and
the model's `+optimize` returns at 6 of 6 (the contract: 60 runs of 60, `BakeDoneCheck`). -/

/-- The finishes (plain and pessimized, as `BakeDoneCheck.runsRec`) of a record whose `ned-final`
bakes, on the map `FM`. -/
def finsRec (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (List (Option (Straight FM))) :=
  (decode r).bind fun d =>
    let k := Sock.mk d.cape d.data
    if (bakeNeed d.nedF k).2.isEmpty then none else
    let e := env r d
    some <| match runLCS2 (S := LS) (Map := FM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => []
    | some (nex, g1) =>
      match (shapeColT nex.laz d.cape).bind fun ord => (needOrdAllocRegs ord g1.g).map fun x => (ord, x) with
      | Option.none => []
      | some (ord, nedF, _) =>
        let new := needToOrd (bakeNeed nedF k).1
        let b : Bell := ⟨k, Noun.atom 0⟩
        (Option.none :: (prevs d).filterMap fun p =>
            let np := msgOrdKept new p d.cape
            if np == new then Option.none else some (some (b, np))).map fun pes =>
          finishLFCS2 (S := LS) (Map := FM) e snd tapFM d.nm ord d.cape (fun n => bakeNeed n k) pes

def fins : List (Option (Straight FM)) :=
  (HintRegCheck.regs.filterMap (fun g => finsRec (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
  HintSoftCheck.regs.filterMap (fun g => finsRec (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
  HintSoftCheck.regsM.filterMap (fun g => finsRec (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
  HintSoftCheck.regsO.filterMap (fun g => finsRec (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)).flatten

def imms (s : Straight FM) : Nat := (Raw.blocksOf s.blocks).foldl (fun n (_, b) => n + (b.body.filter fun
  | Pole.imm _ _ => true | _ => false).length) 0

#guard fins.map (fun o => o.map fun s => (Raw.checkOut s.blocks,
    (OptRingCheck.run s.nargs (Raw.blocksOf s.blocks)).isSome, imms s)) = List.replicate 6 (some (true, true, 1))


/-! ## `DirFrag`'s callee (track B4): `CalleeNec` in place of `SplitsLess`

The n-ary code computes `p` straight into the registers of the callee's need, so it crashes where a
product of `p` does not split by that need, before the call, while `+mink` runs the callee there.  The
run lemmas (`jmpN_run`, `callN_run` and those above them) asked `SplitsLess` to make that case empty;
since B4 they ask `CalleeNec` (the callee crashes at once there, with the trace as it is), which
`SplitsLess.nec` gives, and `DirCall` asks it on the callee's sock.

* WITNESS that some such fact is needed: with `env.sof` false at a callee `[1 0]` whose need is
  `[this this]`, the caller `[2 [0 3] [1 [1 0]]]` (`cxY`) and the same call under a `%6` (`cxX`) are in
  `DirFrag` as B3 stated it (`dfc` gives `0`), and their n-ary code entered with the need `this`
  crashes on `[0 5]` and `[[0 0] 5]` where `+mink` gives `0` (code `3`, a disagreement).  So B3's
  `DirFragRun` and `RawNaryD S Map lib DirFrag` (with `DirCall` without `CalleeNec`) were false.
* At the 84 members, every direct call: 134 fills of the callee's sock (`fillC`) and 26 products of
  `p` on the straight's 10 subjects (through `Img` at `%7`) do not split by the callee's need, and on
  all 160 the callee crashes at once with the trace as it is (`necOne` `0`; none `1`, no answer `3`). -/

/-- `0` the callee crashes at once with the trace as it is, `1` the noun does not split and the callee
does something else, `2` the noun splits, `3` no answer within the fuel. -/
def necOne (bl : Bell) (bNed : NeedOrd) (u : Noun) : Nat :=
  if (split bNed u).isSome then 2 else
  match minkF libRow (A 0) fuel [] u bl.fol with
  | some (Tone.two []) => 0
  | some _ => 1
  | none => 3

/-- At every direct call: the callee's sock filled (`fillC`), and the products of `p` on `xs`. -/
def necAt (env : CallEnv) : List Noun → Nomm → List Nat × List Nat
  | xs, Nomm.cons p q | xs, Nomm.n5 p q | xs, Nomm.n10 _ p q =>
      let a := necAt env xs p; let b := necAt env xs q; (a.1 ++ b.1, a.2 ++ b.2)
  | xs, Nomm.n3 p | xs, Nomm.n4 p => necAt env xs p
  | xs, Nomm.n6 c a b =>
      let x := necAt env xs c; let y := necAt env xs a; let z := necAt env xs b
      (x.1 ++ y.1 ++ z.1, x.2 ++ y.2 ++ z.2)
  | xs, Nomm.n7 p q =>
      let a := necAt env xs p; let b := necAt env (img xs (folOf p)) q; (a.1 ++ b.1, a.2 ++ b.2)
  | xs, Nomm.n2 p _ (some (bl, _)) =>
      let r := necAt env xs p
      match env.need bl, bl.less with
      | some bNed, Sock.mk c d =>
        (r.1 ++ fills.map (fun f => necOne bl bNed (fillC c d f)), r.2 ++ (img xs (folOf p)).map (necOne bl bNed))
      | _, _ => r
  | _, _ => ([], [])

def necRow (ks : List Key) (k : Key) : Option (List Nat × List Nat) :=
  let env := envK ks false k.bell
  match refK env k, k.bell.less with
  | some _, Sock.mk cape data =>
    if codeU (dfc env k.inl) == 0 then some (necAt env (subjects cape data k.ord) k.inl) else none
  | _, _ => none

def necRows : List (List Nat × List Nat) := (keys.map fun (_, ks) => ks.filterMap (necRow ks)).flatten

-- the 84 members: 134 sock fills and 26 products do not split, the callee crashes at once on all
#guard (necRows.length, counts [0, 1, 2, 3] (necRows.map (·.1)).flatten,
  counts [0, 1, 2, 3] (necRows.map (·.2)).flatten) = (84, [134, 0, 376, 0], [26, 0, 577, 0])

/-- The witness: a callee `[1 0]` with the need `[this this]`, no soft call anywhere. -/
def cxFol : Noun := C (A 1) (A 0)
def cxBell : Bell := ⟨Sock.mk Cape.no (A 0), cxFol⟩
def cxEnv : CallEnv :=
  { need := fun b => if b = cxBell then some (NeedOrd.pair NeedOrd.this NeedOrd.this) else none
    sure := fun _ => NeedOrd.none
    pure := fun _ => false
    ring := fun _ => none
    cod := fun b => if b = cxBell then some false else none
    sof := fun _ _ _ _ _ => false }
/-- `[2 [0 3] [1 [1 0]]]` -/
def cxY : Nomm := Nomm.n2 (Nomm.n0 3) (Nomm.n1 cxFol) (some (cxBell, none))
def cxFolY : Noun := C (A 2) (C (C (A 0) (A 3)) (C (A 1) cxFol))
/-- `[6 [5 [0 2] [0 2]] [2 [0 3] [1 [1 0]]] [1 7]]` -/
def cxX : Nomm := Nomm.n6 (Nomm.n5 (Nomm.n0 2) (Nomm.n0 2)) cxY (Nomm.n1 (A 7))
def cxFolX : Noun := C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 2)))) (C cxFolY (C (A 1) (A 7))))
def cxSubs : List Noun := [C (A 0) (A 5), C (C (A 0) (A 0)) (A 5), C (A 0) (C (A 1) (A 2)), A 3]
def cxRuns (nm : Nomm) (fol : Noun) : Option (List Nat) :=
  (finishLFC (S := LS) (Map := FM) cxEnv nm NeedOrd.this Cape.no (fun n => (n, []))).map fun s =>
    cxSubs.map (runOne cxEnv.need fol s)

-- in `DirFrag` but for `CalleeNec`, which fails (`[1 0]` gives `0` on the atom `5`)
#guard (codeU (dfc cxEnv cxY), codeU (dfc cxEnv cxX), Comp.shapeOK cxX) = (0, 0, true)
#guard necOne cxBell (NeedOrd.pair NeedOrd.this NeedOrd.this) (A 5) = 1
-- the code and `+mink` disagree (`3`) at `[0 5]` and `[[0 0] 5]`, with and without the `%6`
#guard (cxRuns cxY cxFolY, cxRuns cxX cxFolX) = (some [3, 3, 0, 0], some [3, 3, 0, 0])
#guard cxSubs.map (fun x => minkF libRow (A 0) fuel [] x cxFolX) =
  [some (Tone.zero (A 0)), some (Tone.zero (A 0)), some (Tone.zero (A 0)), some (Tone.two [])]


/-! ## `DirFrag's labels` and `TailAnn` (track B5): the run fact on the new tower

`rawNaryD_dirFrag` (`Glue/DirFrag.lean`) now reads `RunOKGD` of the run under `%done` from `gen0`
(`DoneGS`, the class of `frag0_all`) with the jump and the entries' labels pairwise distinct
(`DirFragLabs`, a named premise: `RunOKGD` asks only `LabDisj`, `+coerce-lazy`'s spec reads distinct
labels).  EXECUTED here at the 84 members, each at its `envK`: the run returns at all 84, and the jump
with the labels is duplicate-free at all 84 (the results have up to 8 entries).  `DoneGS` is proved on
`TailAnn` (`doneGS_tailAnn`); `tailAnnB` is its nomm side (pure, `[7 p q]` with `p` pure of
`consShape`, `[6 c a b]` with `c` pure, the direct call with `p` pure). -/

/-- The nomm side of `TailAnn` (track B6: at a `%7`, `p` of `consShape` or `q` without `%6`, also not in
the subject of a call of `q`: `sixCount`; B5's had `consShape` only and held at 18). -/
def tailAnnB : Nomm → Bool
  | Nomm.n7 p q => (p.pure && q.pure) || (p.pure && (consShape p || sixCount q == 0) && tailAnnB q)
  | Nomm.n6 c a b => c.pure && tailAnnB a && tailAnnB b
  | Nomm.n2 p (Nomm.n1 _) (some (_, Option.none)) => p.pure
  | nm => nm.pure

/-- The members with their env. -/
def memberEnvs : List (CallEnv × Nomm) := ((keys.map fun (_, ks) => ks.filterMap fun k =>
  let env := envK ks false k.bell
  match refK env k with
  | some _ => some (env, k.inl)
  | none => none).flatten.zip drows3).filterMap fun (x, d) => if d.1 == 0 then some x else none

/-- Per member: the run returns, the jump and the labels apart, the number of entries. -/
def labRow (env : CallEnv) (nm : Nomm) : Bool × Bool × Nat :=
  match runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
  | some (nex, _) =>
    let l := nex.th.there :: (entries nex.laz).map Prod.fst
    (true, l.eraseDups.length == l.length, l.length - 1)
  | none => (false, false, 0)

def labRows : List (Bool × Bool × Nat) := memberEnvs.map fun (e, nm) => labRow e nm

-- `DirFragLabs` at the 84 members: all return, all apart; 8 entries at most
#guard (labRows.length, (labRows.filter (·.1)).length, (labRows.filter (·.2.1)).length,
  (labRows.map (·.2.2)).foldl max 0) = (84, 84, 84, 8)
-- `TailAnn`'s nomm side at 72 of the 84 members: every member that calls only at the tail
-- (`tailOnly`); B5's (`consShape` only at a `%7`) held at 18, `noSix q` (stopping at a call) at 72 too
#guard ((memberNomms.filter tailAnnB).length, (memberNomms.filter fun nm => tailOnly nm != tailAnnB nm).length)
  = (72, 0)

/-! ## `DirFragLabs` beyond the members (track B6): small nomms of the class

`DirFragLabs` is asked of EVERY nomm of the class, so it is tested here on the call-free part of
`DirFrag` (pure, `shapeOK`) beyond the 84 members: every nomm built from `[0 2]`, `[0 3]`, `[0 6]`,
`[1 0]` by a cons or a `%6` (`lv1`), then a `%7`, a cons or a `%6` of two of those (`lv2`), then a `%7`
or a cons of one of `lv2` with a `%6` whose branches are cells (`lv3`: a cons-shaped `p` splits the
forked need of `q`, and `+copy` merges the forks at the same label, `mergeForks`).  Under `%done`
from `gen0` (at the first member's env): all run, the jump and the entries' labels are apart at all.
-/

/-- 0 no run, 1 the jump and the labels apart, 2 a label repeats, 3 the jump among the labels; and the
number of entries. -/
def labCode (env : CallEnv) (nm : Nomm) : Nat × Nat :=
  match runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
  | some (nex, _) =>
    let ls := (entries nex.laz).map Prod.fst
    (if ls.eraseDups.length != ls.length then 2 else if ls.contains nex.th.there then 3 else 1, ls.length)
  | none => (0, 0)

def lv0 : List Nomm := [Nomm.n0 2, Nomm.n0 3, Nomm.n0 6, Nomm.n1 (A 0)]
def lv1 : List Nomm := lv0 ++ (lv0.flatMap fun a => lv0.flatMap fun b => [Nomm.cons a b, Nomm.n6 (Nomm.n0 2) a b])
def lv2 : List Nomm := (lv1.flatMap fun a => lv1.flatMap fun b =>
  [Nomm.n7 a b, Nomm.cons a b, Nomm.n6 (Nomm.n0 3) a b]).filter fun nm => nm.pure && shapeOK nm
def forks : List Nomm := [Nomm.n6 (Nomm.n0 2) (Nomm.cons (Nomm.n0 2) (Nomm.n0 3)) (Nomm.cons (Nomm.n0 3) (Nomm.n0 2)),
  Nomm.n6 (Nomm.n0 2) (Nomm.n0 6) (Nomm.n0 3)]
def lv3 : List Nomm := (lv2.flatMap fun a => forks.flatMap fun b => [Nomm.n7 a b, Nomm.cons a b, Nomm.n7 b a]).filter
  fun nm => nm.pure && shapeOK nm

def labCodes : List (Nat × Nat) := (memberEnvs.take 1).flatMap fun (e, _) => (lv2 ++ lv3).map (labCode e)

-- 14,096 nomms of the class: all run, the jump and the labels apart at all; up to 8 entries
#guard ((lv2 ++ lv3).length, counts [0, 1, 2, 3] (labCodes.map (·.1)), (labCodes.map (·.2)).foldl max 0) =
  (14096, [0, 14096, 0, 0], 8)

/-! ## The jump above the labels (track B15)

The first clause of `DirFragLabs` as a run fact (`DirFragLabs` = the jump at no label and the labels
apart): "the result's jump is above every label of its entries" (`jumpAbove`).  At `%done` from `gen0`
it holds at the 84 members (so the jump is at no label there) and at the 14,096 nomms of `lv2`, `lv3`
(B15 scratch `b15/TestJump.lean`).  As a RELATIVE run fact, at a goal with entries whose jump is above
its labels (the `%done` results of `lv3` nomms with entries): the result's jump is above its labels for
every nomm run there; here 10 such goals with `lv1` and the 84 members (with their direct calls); the
scratch test ran 40 goals with 400 nomms of `lv1`, `lv2` (16,000 runs) and the 84 members (3,360
runs): all hold. -/

/-- The jump above every label of the result's entries. -/
def jumpAbove (nex : NextL LS) : Bool := (entries nex.laz).all fun e => decide (e.1 < nex.th.there)

/-- At `%done` from `gen0`: 0 no run, 1 `jumpAbove`, 2 not. -/
def jumpDone (env : CallEnv) (nm : Nomm) : Nat :=
  match runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
  | some (nex, _) => if jumpAbove nex then 1 else 2
  | none => 0

-- at the 84 members, each at its env
#guard counts [0, 1, 2] (memberEnvs.map fun (e, nm) => jumpDone e nm) = [0, 84, 0]

/-- Goals with entries and the clause: the `%done` results of the first `lv3` nomms with entries. -/
def jumpGoals (env : CallEnv) : List (NextL LS × Comp.Gen FM) := (lv3.filterMap fun x =>
  match runLC (S := LS) (Map := FM) env Option.none x (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
  | some (nex, g) => if (entries nex.laz).length > 1 && jumpAbove nex then some (nex, g) else none
  | none => none).take 10

/-- Under `%next` at such a goal: 0 no run, 1 `jumpAbove`, 2 not. -/
def jumpNext (env : CallEnv) (nm : Nomm) (gx : NextL LS × Comp.Gen FM) : Nat :=
  match runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.next gx.1.laz gx.1.th) [] gx.2 with
  | some (nex, _) => if jumpAbove nex then 1 else 2
  | none => 0

-- the relative clause: 10 goals with `lv1` (36 nomms) at the first member's env, and the 84 members at theirs
#guard ((memberEnvs.take 1).flatMap fun (e, _) => [[(jumpGoals e).length],
    counts [0, 1, 2] ((jumpGoals e).flatMap fun gx => lv1.map fun nm => jumpNext e nm gx),
    counts [0, 1, 2] ((jumpGoals e).flatMap fun gx => memberEnvs.map fun (e', nm) => jumpNext e' nm gx)])
  = [[10], [0, 360, 0], [0, 840, 0]]

/-! ## The 12 off-tail members park (track B7)

`DirFragDone` is asked at the 12 members that call off the tail.  Every direct call of the 84 has the
subject `[0 a]`, and the 12 call in a `%7` chain that is the new part of a `%10` or a half of a cons.
A direct call to a callee that is not pure is hinted (`hinted`: `cod b` is `some false`, negated), so
the `+past` in front of it parks the need of the other half (a cons) or of the recipient (`%10`) when
that need asks something.  EXECUTED: with the calls unhinted (`cod` saying every callee is pure, so
`+past` never parks over a call) the run under `%done` from `gen0` differs (fewer blocks: no parking
block) at all 12, and at none of the 72 that call only at the tail.  So `DirFragDone` at the 12 needs
a cons and a `%10` with a parked half in the new tower (`NextGC0` / `DoneGS`), which neither tower has
for `%10`; the calls themselves run at entry-free goals there (`nextGC0_dirN`). -/

/-- The subjects of the direct calls of a nomm. -/
def callPs : Nomm → List Nomm
  | Nomm.cons p q | Nomm.n5 p q | Nomm.n7 p q | Nomm.n10 _ p q => callPs p ++ callPs q
  | Nomm.n3 p | Nomm.n4 p => callPs p
  | Nomm.n6 c a b => callPs c ++ callPs a ++ callPs b
  | Nomm.n2 p q (some _) => p :: (callPs p ++ callPs q)
  | Nomm.n2 p q Option.none => callPs p ++ callPs q
  | _ => []

/-- The run's blocks and entries under `%done` from `gen0`. -/
def runShape (env : CallEnv) (nm : Nomm) : Option (Nat × Nat) :=
  match runLC (S := LS) (Map := FM) env Option.none nm (CGoalL.done : CGoalL LS) [] (gen0 : Comp.Gen FM) with
  | some (nex, g) => some (g.bo, (entries nex.laz).length)
  | none => none

/-- The calls unhinted: `cod` says every callee is pure. -/
def unh (env : CallEnv) : CallEnv := { env with cod := fun _ => some true }

def parks (env : CallEnv) (nm : Nomm) : Bool := runShape env nm != runShape (unh env) nm

-- every direct call of the 84 members has the subject `[0 a]`, `a ≥ 1` (102 calls)
#guard ((memberNomms.flatMap callPs).length, (memberNomms.flatMap callPs).all fun p =>
  match p with | Nomm.n0 a => a != 0 | _ => false) = (102, true)
-- `+past` parks over a call at all 12 off-tail members, at none of the 72 tail-only ones
#guard ((memberEnvs.filter fun (e, nm) => !tailOnly nm && parks e nm).length,
  (memberEnvs.filter fun (e, nm) => tailOnly nm && parks e nm).length) = (12, 0)

/-- The nomm side of `TailCalls` (`Glue/DirFrag.lean`, track B7): pure, `[7 p q]` with `p` pure, the
direct call `[2 p [1 k] b]` with `p` pure and the callee not pure. -/
def tailCallsB (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => (p.pure && q.pure) || (p.pure && tailCallsB env q)
  | Nomm.n2 p (Nomm.n1 _) (some (bl, Option.none)) => p.pure && !env.pure bl
  | nm => nm.pure

-- `DirFragLabs` is proved on `TailCalls` without `%6` (no entry): 35 of the 84 members; asked at 49
#guard ((memberEnvs.filter fun (e, nm) => tailCallsB e nm && sixCount nm == 0).length,
  (memberEnvs.filter fun (e, nm) => !(tailCallsB e nm && sixCount nm == 0)).length) = (35, 49)

/-! ## Where the 12 park, by kind (track B8)

The `+past` sites of the 12 off-tail members, read off the nomm (`parkSites`, a code `10 k + j` per
cons or `%10` with a hinted part, `hinted env.cod _ = some true`).  `k = 1`: a cons whose tail is
hinted, so `+past` parks the head's half of the goal and the head runs at a goal with that one entry
(`j = 1`: the head is pure of `consShape`, `2`: it calls).  `k = 2`: a cons whose head is hinted, so
`+past` parks the tail's result (`j = 1`: the tail is pure without `%6`, its result has no entry;
`2`: it calls, `TailCalls` without `%6`; `3`: other).  `k = 3`: a `%10` whose new part `v` is
hinted, so `+past` parks the recipient's half of the goal (`j = 1`: the recipient is `[1 k]`, `2`:
`[0 1]`, `3`: other).  `k = 4`: a `%10` whose recipient is hinted, so `+past` parks the new part's
result (`j = 1`: `v` pure without `%6`).  EXECUTED: 22 sites, `[11, 12, 21, 22, 23, 31, 32, 41]` counted
`[2, 2, 4, 1, 1, 9, 2, 1]`; every cons and `%10` site runs at an entry-free goal (the members' shapes,
B7's skeletons).  Members 11 and 12 park only at kind 21, member 10 only at kind 11. -/

/-- The parking sites of a nomm, coded as above. -/
def parkSites (env : CallEnv) : Nomm → List Nat
  | Nomm.cons p q =>
    let h := fun nm => hinted env.cod nm == some true
    (if h q then [if p.pure && consShape p then 11 else if h p then 12 else 13] else []) ++
    (if h p then [if q.pure && sixCount q == 0 then 21
      else if tailCallsB env q && sixCount q == 0 then 22 else 23] else []) ++
    parkSites env p ++ parkSites env q
  | Nomm.n10 _ v q =>
    let h := fun nm => hinted env.cod nm == some true
    (if h v then [match q with | Nomm.n1 _ => 31 | Nomm.n0 1 => 32 | _ => 33] else []) ++
    (if h q then [if v.pure && sixCount v == 0 then 41 else 42] else []) ++
    parkSites env v ++ parkSites env q
  | Nomm.n7 p q | Nomm.n5 p q => parkSites env p ++ parkSites env q
  | Nomm.n6 c a b => parkSites env c ++ parkSites env a ++ parkSites env b
  | Nomm.n3 p | Nomm.n4 p => parkSites env p
  | Nomm.n2 p q _ => parkSites env p ++ parkSites env q
  | _ => []

def offSites : List (List Nat) := (memberEnvs.filter fun (_, nm) => !tailOnly nm).map fun (e, nm) => parkSites e nm

-- 22 sites at the 12, none at the 72; by kind
#guard ((offSites.map List.length).foldl (· + ·) 0,
  ((memberEnvs.filter fun (_, nm) => tailOnly nm).map fun (e, nm) => (parkSites e nm).length).foldl (· + ·) 0,
  counts [11, 12, 21, 22, 23, 31, 32, 41] offSites.flatten) = (22, 0, [2, 2, 4, 1, 1, 9, 2, 1])
-- members 11 and 12 park only at kind 21 (a hinted head, a pure tail), member 10 only at kind 11
#guard (offSites.filter fun l => l.all (· == 21)).length = 2 ∧ (offSites.filter fun l => l.all (· == 11)).length = 1

/-! ## ConsPark (track B9)

`DirFragDone` is no longer asked at `ConsPark` (`doneGS_consPark`): a cons whose head is in
`TailAnn` without `%6`, calls at an axis and is hinted (so `+past` parks the tail's result), over a
pure tail of `shapeOK` without `%6` (the nomm side, `consParkB`).  EXECUTED: 1 of the 84 members
(member 11), one of the 12 off-tail members. -/

def consParkB (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q => tailAnnB p && sixCount p == 0 && Glue.callsAt0 p && hinted env.cod p == some true &&
      q.pure && shapeOK q && sixCount q == 0
  | _ => false

#guard ((memberEnvs.filter fun (e, nm) => consParkB e nm).length,
  (memberEnvs.filter fun (e, nm) => consParkB e nm && tailOnly nm).length) = (1, 0)

/-! ## The parked half (track B10, TEST FIRST)

The 15 sites where `+past` parks the HALF of a goal (B8's kinds 11, 12, 31, 32: a cons whose tail is
hinted, a `%10` whose new part `v` is hinted), at members 1 to 10.  `runLC_consG_apart` and
`runLC_ten_apart` now take any part apart (`nh`: the half after `+past`, B10).  Each site is run here
alone at the representative goal `[this r]` (the goal of a cons under `%done`; the real goal at the
site is entry-free, B8): the split (or `+into`) at its block `o`, then `+past` of the half behind
the hinted part, the hinted part at `nh`, the other part `p` at the parked half, the copy.
EXECUTED: at all 15 the half is parked (`nh = [bunt ~ [o+1 hed]]`, the parking block `o+1 = [hop o]`
right after the split's or `+into`'s, so it is NOT in the hinted part's range); `p` is `[1 k]` at 10,
`[0 1]` at 2, of `consShape` at 1, a call at 2 (kind 12, the head calls too); `p` FILLS the parked
entry (`+mede` or the call's `+kerf` add one op to block `o+1`, the entry is gone from `p`'s result)
exactly where `p` is `[1 k]` or a call, and KEEPS it (no op, the entry passes to `p`'s result and
the copy's) exactly where `p` is `[0 1]` or of `consShape`.  So the generalized cons (B9 7.1) takes
the parked half as part of the split (`gS` after the parking block, `q`'s jump `jmp0 (o+1)`), and the
semantics of block `o+1` is `p`'s front there (`FrontsSG` at `o+1`) or, when `p` keeps it, the
whole's entry (`AgreeGA`, `runOKGen_park`'s pattern). -/

/-- The parked-half sites of a nomm: (kind 11 a cons, 31 a `%10`; `p` the part at the parked half,
`q` the hinted one, the axis). -/
def halfSites (env : CallEnv) : Nomm → List (Nat × Nomm × Nomm × Nat)
  | Nomm.cons p q =>
    (if hinted env.cod q == some true then [(11, p, q, 0)] else []) ++ halfSites env p ++ halfSites env q
  | Nomm.n10 a v q =>
    (if hinted env.cod v == some true then [(31, q, v, a)] else []) ++ halfSites env v ++ halfSites env q
  | Nomm.n7 p q | Nomm.n5 p q => halfSites env p ++ halfSites env q
  | Nomm.n6 c a b => halfSites env c ++ halfSites env a ++ halfSites env b
  | Nomm.n3 p | Nomm.n4 p => halfSites env p
  | Nomm.n2 p q _ => halfSites env p ++ halfSites env q
  | _ => []

/-- `p`'s kind: 1 `[1 k]`, 2 `[0 1]`, 3 pure of `consShape`, 4 other (here a call). -/
def pKind : Nomm → Nat
  | Nomm.n1 _ => 1
  | Nomm.n0 1 => 2
  | nm => if nm.pure && consShape nm then 3 else 4

/-- The site at `[this r]`: (the half parked behind `o+1`, `p`'s result keeps `o+1`, the whole's
entries, the ops of block `o+1`). -/
def siteRun (env : CallEnv) (kd : Nat) (p q : Nomm) (a : Nat) : CM FM (Bool × Bool × Nat × Nat) := do
  let r ← re
  let od ← emit ⟨[], [], Termin.don r⟩
  let L : Lazy LS := Lazy.ofSure (lazyReg r)
  let th := jmp0 od
  let (hed, tel, o) ← (if kd = 11 then splitL ⟨L, th⟩ else intoL ⟨L, th⟩ a)
  let nh ← pastL env.cod ⟨hed, jmp0 o⟩ q []
  let nq ← runLC env Option.none q (CGoalL.next tel nh.th) []
  let nq ← pastL env.cod nq p []
  let np ← runLC env Option.none p (CGoalL.next nh.laz nq.th) []
  let nex ← copyL np nq.laz
  let g ← get
  let ops := match HoonMap.get g.blocks (o + 1) with | some b => b.body.length | Option.none => 999
  pure (nh.th == jmp0 (o + 1) && nh.laz.bond.map Prod.fst == [o + 1] && nh.laz.sure.ned == Need.none,
    (entries np.laz).any (·.1 == o + 1), (entries nex.laz).length, ops)

def siteRows : List (Nat × Nat × Option (Bool × Bool × Nat × Nat)) :=
  ((memberEnvs.filter fun (_, nm) => !tailOnly nm).flatMap fun (e, nm) =>
    (halfSites e nm).map fun (kd, p, q, a) => (kd, pKind p, ((siteRun e kd p q a) (gen0 : Comp.Gen FM)).map (·.1)))

-- 15 sites (4 cons, 11 `%10`); `p` is `[1 k]` at 10, `[0 1]` at 2, `consShape` at 1, a call at 2
#guard (siteRows.length, counts [11, 31] (siteRows.map (·.1)), counts [1, 2, 3, 4] (siteRows.map (·.2.1))) =
  (15, [4, 11], [10, 2, 1, 2])
-- all run and park behind `o+1`; `p` keeps the entry iff it is `[0 1]` or of `consShape`, and adds one
-- op to block `o+1` iff it does not
#guard siteRows.all fun (_, k, r) => match r with
  | some (pk, keep, _, ops) => pk && keep == (k == 2 || k == 3) && ops == (if keep then 0 else 1)
  | Option.none => false

/-! ## `HalfAnn` (track B10)

The nomm side of `NextAnn` and `HalfAnn` (`Glue/DirFrag.lean`): `rawNaryD_dirFrag` proves `DoneGS` on
`HalfAnn` through `ParkHalf` (a cons or `%10` with a parked half over a part of `consShape`; a premise
until track B13, now the theorem `parkHalf`), and `DirFragDone` is asked only outside it.  EXECUTED: 81 of the 84 members (the 72 of
`TailAnn`, member 11 of `ConsPark`, members 1 to 6, 9, 10); asked at 3 (members 7, 8, 12).  Track B14
(`NextAnn.halfC`, `callChainB`): a parked half whose two parts are hinted call chains (`TailAnn`
without `%6`, calls at an axis) puts member 8 in: 82 of the 84, asked at members 7 and 12.  Track B15
(`halfC` over any `q` of `NextAnn`, `NextAnn.n7c`, `NextAnn.n7x`): member 7 in, 83 of the 84, asked at
member 12; with `HalfAnn.n7c` at a head of `tenShape` (`tenShapeB`, given the named premise
`TenShapeG7`) member 12 is in too: 84 of the 84. -/

def pOK (p : Nomm) : Bool := p.pure && shapeOK p && consShape p

/-- a chain that calls only at its tail, without `%6`, its calls at an axis -/
def callChainB (nm : Nomm) : Bool := tailAnnB nm && sixCount nm == 0 && Glue.callsAt0 nm

def nextAnnB (env : CallEnv) : Nomm → Bool
  | Nomm.cons p q =>
    (tailAnnB (Nomm.cons p q) && sixCount (Nomm.cons p q) == 0 && Glue.callsAt0 (Nomm.cons p q)) ||
    consParkB env (Nomm.cons p q) || (hinted env.cod q == some true && pOK p && nextAnnB env q) ||
    (hinted env.cod q == some true && hinted env.cod p == some true && callChainB p && nextAnnB env q)
  | Nomm.n10 a v r =>
    (tailAnnB (Nomm.n10 a v r) && sixCount (Nomm.n10 a v r) == 0 && Glue.callsAt0 (Nomm.n10 a v r)) ||
    (a != 0 && hinted env.cod v == some true && pOK r && nextAnnB env v) ||
    (a != 0 && hinted env.cod v == some true && hinted env.cod r == some true && callChainB r && nextAnnB env v) ||
    (a != 0 && hinted env.cod r == some true && v.pure && shapeOK v && sixCount v == 0 && nextAnnB env r)
  | Nomm.n7 p q =>
    (tailAnnB (Nomm.n7 p q) && sixCount (Nomm.n7 p q) == 0 && Glue.callsAt0 (Nomm.n7 p q)) ||
    (pOK p && nextAnnB env q) || (nextAnnB env p && callChainB q)
  | nm => tailAnnB nm && sixCount nm == 0 && Glue.callsAt0 nm

/-- the nomm side of `Glue.tenShape` (with `n7c`'s purity and `shapeOK`) -/
def tenShapeB (nm : Nomm) : Bool := match nm with
  | Nomm.n10 a v q => a != 0 && consShape v && consShape q
  | _ => false

def halfAnnB (env : CallEnv) : Nomm → Bool
  | Nomm.n7 p q => tailAnnB (Nomm.n7 p q) || ((pOK p || (p.pure && shapeOK p && tenShapeB p)) && halfAnnB env q) ||
      (nextAnnB env p && tailAnnB q && sixCount q == 0)
  | Nomm.n6 c a b => tailAnnB (Nomm.n6 c a b) || (c.pure && shapeOK c && halfAnnB env a && halfAnnB env b)
  | Nomm.cons p q => tailAnnB (Nomm.cons p q) || nextAnnB env (Nomm.cons p q)
  | nm => tailAnnB nm

-- 84 of the 84 members (member 12 through a head of `tenShape`)
#guard ((memberEnvs.filter fun (e, nm) => halfAnnB e nm).length,
  (memberEnvs.filter fun (_, nm) => !tailOnly nm).map fun (e, nm) => halfAnnB e nm) =
  (84, [true, true, true, true, true, true, true, true, true, true, true, true])

end Formalization.SkaModel.SccLoop.BakeDirCheck
