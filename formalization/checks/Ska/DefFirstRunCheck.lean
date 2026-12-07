import checks.Ska.GoalRegCheck
import checks.Ska.RawStGenCheck
import checks.Ska.RawInvRegCheck
import lemmas.Ska.RawInvCLSpec

/-! # `DefFirst`'s run invariant in liveness form, EXECUTED (track O49, TEST ONLY)

`Compiler.optTotal_finishLFCS2_treap` (`Ska/TotInvFinish.lean`) asks `Opt.DefFirst c.blocks` of the
straight; `Raw.defFirst_of_live` (`Ska/RawInvBase.lean`) gives it when no register with a definition
is live at block `0`.  Liveness here is the least solution of the equations (`liveArrK`: `rfM` the
registers a block reads first, `defM` the ones it defines, `K` the kills of `Raw.LiveK`).  Executed at
the start and end of EVERY sub-run of `runLCS2` (`GoalRegCheck.runG`: every recursive call, the runs
of `+call` and of `%6` included) at the 501 records of `GoalRegCheck` (the registered corpus, sets
257 / 171 / 55 / 18), and at every stage of the finish (`stages`: the text of `finishLFCS2` at
`pes = ~`).  The forms, at a goal or answer `[%next laz th]` of a state (`%pick`: both targets with
no kills; `%done`: nothing live):

* (A) a register live at `th.there` with a definition is in `laz`; (R) the same, root only; (N) no
  register with a definition is live there; (S) every live register is in `laz`;
* (LC) track D's relational `Raw.LiveC` modulo `unproxy` (`unpL`, as `Raw.unpM`): a register live at
  the answer's target, each entry of its tree defining its need first (`killsOf`, `Raw.lazK`), is
  live at the goal's target with the goal's tree's kills, before the run;
* (LCS) (LC) with the soft kills of each state too (`softK`: each soft call's head first defines its
  req needs, the virtual parameters `softV` of `DPV`, which `+soft-emit` defines there);
* (LCO) (LCS), or the register is an ORPHAN after the run (`orphans`: below `re`, no definition, of no
  node of the answer's tree, of no req need).

**Results.**  At every sub-run (`fails`, guarded; (A), (R), (S) and the raw forms in scratch runs):
(A), (R), (N) at every goal and every answer: 0 failures; (S) fails at EVERY record (registers live but not yet needed); (LC)
fails at 14 / 70 / 20 / 8 records (raw: 41 / 76 / 32 / 8); (LCS) at 0 / 0 / 2 / 0 (raw: 41 / 48 /
24 / 6); (LCO): 0.  So (N) holds but does not compose (a register of a lazy entry's need, live at the
target on a path avoiding the entry, is defined there by `+coerce-lazy`); the composing form is
(LCO), modulo `unproxy`, with the soft kills and the orphans.  The orphans: in the two `%mean`
compiles where (LCS) fails (the smaller one: 5,282 characters of nomm, entry `49`, register `r2`),
block `7` hops to the join `10` passing `r2`, which nothing defines; it is reached from the entry
`49` only through `23 → .. → 13` (a `%cal`) `→ 12 → 5 → 6 → 3 → 2 → 11`, and `11` is `brz r1`
choosing `7` on the value of `r1` for which `24` (`brn r1`) went to the crash `22`, not to `23`: an
infeasible path, so the read is harmless (no definition, `DefFirst` does not see it).
At the finish (`tallyF`, guarded): the orphan form at the end of the run, (N) after the run, the
form after `+coerce-lazy` (live with the soft kills: undefined and no req register), (N) modulo
`unproxy` after `+soft-done` and after the immediates, (N) raw after each, `DefFirst` of the
straight: 0 failures; nothing live with the tree's and the soft kills fails at the 2 orphans, with
the tree's kills only at 14 / 70 / 20 / 8.  Track O49c: the four state facts of `Raw.DFCoEnd` at the
end of the run (`defLt`, `unp`, `into`, `ent`, which the proof of the stage `coerce` reads): 0
failures.  Track O49d: `+soft-emit` reads each req SOURCE at its soft call's head, which the soft-kill
forms do not see; with each head reading its sources after its body (`srcRd`), the form after
`+coerce-lazy` [16] and the orphan form at the run's end [17]: 0 failures, at the 139 records
(35 / 76 / 18 / 10) whose soft map has a req where `+soft-done` starts [18].  Track O49g: the
structural facts `Raw.SoftSese` of every soft entry (the head hops to the key; the entry is outside the
region from the key to `last`; jumps into the region or `last` come from the region or the head; jumps
into `plain` come from `last`): 0 failures at the run's end [24], where `+soft-done` starts [25], and
after every entry (in `invB`, [22]); the facts `+coerce-soft` needs where it starts, at `g4` and
the input need `(bake nedF).1` [26]: 0 failures. -/

namespace Formalization.SkaModel.Raw.DefFirstRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.GoalRegCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk blocks bit maskOf allDefsM reach)
open Formalization.Compiler (TreapMap)
open Lazy

/-- `m` without the bits of `d` -/
def minus (m d : Nat) : Nat := m ^^^ (m &&& d)

/-- the registers block `b` reads before it defines them (`Raw.BlockRF`) -/
def rfM (b : Blob) : Nat :=
  let add (d m r : Nat) : Nat := if d.testBit r then m else m ||| bit r
  let c := b.body.foldl (fun (c : Nat × Nat) op =>
    ((match Opt.aliasDst op with | some x => c.1 ||| bit x | none => c.1),
     (Opt.aliasReads op).foldl (add c.1) c.2)) (0, 0)
  minus ((Opt.finRegs b.fin).foldl (add c.1) c.2) (maskOf b.par)

/-- the definitions of `b` (`Opt.blockDefs`) -/
def defM (b : Blob) : Nat := maskOf (Opt.blockDefs b)

/-- one pass of the liveness equations with the kills (`Raw.LiveK`: the block at `x` first defines
its kills), in label order, over each block's (label, registers read first, kills, definitions,
jump targets); `true` if a set grew -/
def livePass (info : List (Nat × Nat × Nat × Nat × List Nat)) (L : Array Nat) : Array Nat × Bool :=
  info.foldl (fun (c : Array Nat × Bool) (p : Nat × Nat × Nat × Nat × List Nat) =>
    let out := p.2.2.2.2.foldl (fun m t => m ||| c.1.getD t 0) 0
    let v := minus (p.2.1 ||| minus out p.2.2.2.1) p.2.2.1
    if v == c.1.getD p.1 0 then c else (c.1.setIfInBounds p.1 v, true)) (L, false)

/-- the live sets of every label, `none` when the fuel runs out -/
def liveGo (info : List (Nat × Nat × Nat × Nat × List Nat)) : Nat → Array Nat → Option (Array Nat)
  | 0, _ => none
  | n + 1, L => let r := livePass info L; if r.2 then liveGo info n r.1 else some r.1

/-- `Raw.LiveK` with the kills `K` at every label (`Raw.Live` at `K = 0`) -/
def liveArrK (a : Blk) (K : Nat → Nat) : Option (Array Nat) :=
  let info := (blocks a).map fun (o, b) =>
    (o, rfM b, K o, defM b, (Opt.getJmps b.fin).map (·.there))
  liveGo info (4 * a.size + 4) (Array.replicate a.size 0)

def liveArr (a : Blk) : Option (Array Nat) := liveArrK a fun _ => 0

/-- the registers of every node of a lazy tree -/
def treeM (laz : Lazy LS) : Nat := maskOf ((nodes 0 0 laz).flatMap fun e => regsB e.2.2.ned)

/-- the registers of the root of a lazy tree -/
def rootM (laz : Lazy LS) : Nat := maskOf (regsB laz.sure.ned)

/-- the forms: `0` (A), `1` (R), `2` (N), `3` (S) -/
def allowed (form : Nat) (laz : Lazy LS) : Nat :=
  match form with
  | 0 => treeM laz
  | 1 => rootM laz
  | _ => if form == 3 then treeM laz else 0

/-- the form `form` at the goal `goal` of the blocks `bl` (`false` when the fuel runs out) -/
def formB (form : Nat) (bl : TM Blob) (goal : CGoalL LS) : Bool :=
  let a := mkBlk (TreapMap.tap bl)
  match liveArr a with
  | none => false
  | some L =>
    let D := allDefsM a
    let okAt (t T : Nat) : Bool := minus (if form == 3 then L.getD t 0 else L.getD t 0 &&& D) T == 0
    match goal with
    | CGoalL.next laz th => okAt th.there (allowed form laz)
    | CGoalL.pick z o => okAt z.there 0 && okAt o.there 0
    | CGoalL.done => true

/-- (N) at the label `e` -/
def nB (bl : TM Blob) (e : Nat) : Bool := formB 2 bl (CGoalL.next (ofSure Sure.bunt) (jmp0 e))

/-- the kills of a tree at `o` (`Raw.lazK`): each node's label, its sure need's registers -/
def killsOf (o : Nat) (laz : Lazy LS) : Nat → Nat :=
  let l := (nodes o 0 laz).map fun e => (e.1, maskOf (regsB e.2.2.ned))
  fun x => l.foldl (fun m p => if p.1 == x then m ||| p.2 else m) 0

/-- the kills of the soft map: at each entry's head the registers of its req needs (the virtual
parameters `softV` of `DownParVFin.lean`, which `+soft-emit` defines there) -/
def softK (sf : TM SoftCall) : Nat → Nat :=
  let l := (TreapMap.tap sf).map fun (_, c) => (c.head, maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2))
  fun x => l.foldl (fun m p => if p.1 == x then m ||| p.2 else m) 0

/-- the blocks of `g` read modulo `unproxy` as a list (`Raw.unpM g` by `get_mapVals`, the proxy map
looked up in its list: faster than the treap) -/
def unpL (g : Comp.Gen TM) : List (Nat × Blob) :=
  let c := TreapMap.tap g.cond
  let u : Nat → Nat := fun r => match c.lookup r with | some e => e.1 | Option.none => r
  (TreapMap.tap g.blocks).map fun (k, b) => (k, renBlob u b)

/-- the registers `LiveK (O ∪ lazK th.there laz) th.there` of a goal in the blocks `l` with the outer
kills `O` (`Raw.GLiveKL`): at both targets of `%pick`, nothing at `%done`; `none` when the fuel runs
out -/
def gLiveO (O : Nat → Nat) (l : List (Nat × Blob)) : CGoalL LS → Option Nat
  | CGoalL.next laz th =>
    (liveArrK (mkBlk l) (fun x => O x ||| killsOf th.there laz x)).map fun L => L.getD th.there 0
  | CGoalL.pick z o =>
    (liveArrK (mkBlk l) O).map fun L => L.getD z.there 0 ||| L.getD o.there 0
  | CGoalL.done => some 0

def gLive (l : List (Nat × Blob)) : CGoalL LS → Option Nat := gLiveO (fun _ => 0) l

/-- the ORPHANS of a state (its blocks modulo `unproxy` `l`) at an answer: registers below `re` with
no definition, of no node of the answer's tree and of no req need of a soft call -/
def orphans (s : GenSf TM) (l : List (Nat × Blob)) (nex : NextL LS) : Nat :=
  let D := allDefsM (mkBlk l)
  let R := (TreapMap.tap s.soft).foldl (fun m (_, c) =>
    m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
  minus (minus (minus ((1 <<< s.g.re) - 1) D) (treeM nex.laz)) R

/-- (LCO) `lcsB` modulo `unproxy`, a register live after the run that the goal may not leave live
being an orphan after it -/
def lcoB (goal : CGoalL LS) (s0 s1 : GenSf TM) (nex : NextL LS) : Bool :=
  let l1 := unpL s1.g
  match gLiveO (softK s1.soft) l1 nex.goal, gLiveO (softK s0.soft) (unpL s0.g) goal with
  | some m1, some m0 => minus (minus m1 m0) (orphans s1 l1 nex) == 0
  | _, _ => false

/-- (LCS) `lcB` with the soft kills of each state as outer kills -/
def lcsB (unp : Bool) (goal : CGoalL LS) (s0 s1 : GenSf TM) (nex : NextL LS) : Bool :=
  let b0 := if unp then unpL s0.g else TreapMap.tap s0.g.blocks
  let b1 := if unp then unpL s1.g else TreapMap.tap s1.g.blocks
  match gLiveO (softK s1.soft) b1 nex.goal, gLiveO (softK s0.soft) b0 goal with
  | some l1, some l0 => minus l1 l0 == 0
  | _, _ => false

/-- (LC) track D's relational spec `Raw.LiveC` at no outer kills, on the blocks as they are
(`unp = false`) or read modulo `unproxy` (`Raw.unpM`, `unp = true`): a register live at the
answer's target with its tree's kills, after the run, is one the goal may leave live, before -/
def lcB (unp : Bool) (goal : CGoalL LS) (g0 g1 : Comp.Gen TM) (nex : NextL LS) : Bool :=
  let b0 := if unp then unpL g0 else TreapMap.tap g0.blocks
  let b1 := if unp then unpL g1 else TreapMap.tap g1.blocks
  match gLive b1 nex.goal, gLive b0 goal with
  | some l1, some l0 => minus l1 l0 == 0
  | _, _ => false

/-- all the forms: `[0]` none; `[1]` (N) at every goal and `[2]` at every answer; `[3]` (LC) modulo
`unproxy`; `[4]` (LCS) modulo `unproxy`; `[5]` (LCO) -/
def tests : List (PreT × PostT) :=
  [(noP, noQ),
   (fun _ _ g st => formB 2 st.g.blocks g, noQ),
   (noP, fun _ _ _ _ nex st' => formB 2 st'.g.blocks (CGoalL.next nex.laz nex.th)),
   (noP, fun _ _ g st nex st' => lcB true g st.g st'.g nex),
   (noP, fun _ _ g st nex st' => lcsB true g st st' nex),
   (noP, fun _ _ g st nex st' => lcoB g st st' nex)]

/-- per test, whether `runG` answers at the record -/
def runsAt (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d => tests.map fun (P, Q) =>
      (runG P Q (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0)).isSome

/-- the four sets of the registered corpus as (records, environment, `snd`) -/
def sets : List (List RegRec × (RegRec → DoneRec → Dec → CallEnv) × (Nomm → NeedOrd → Bool)) :=
  [(HintRegCheck.regs, HintRegCheck.envG, HintRegCheck.snd),
   (HintSoftCheck.regs, HintSoftCheck.envG, HintSoftCheck.snd),
   (HintSoftCheck.regsM, HintSoftCheck.envM, HintSoftCheck.sndM),
   (HintSoftCheck.regsO, HintSoftCheck.envO, HintSoftCheck.sndO)]

/-- per set: records, and per test the records where `runG` does not answer -/
def fails : List (Nat × List Nat) :=
  sets.map fun (rs, env, snd) =>
    let xs := rs.map fun g => runsAt (env g) snd g.d
    (rs.length, (List.range tests.length).map fun i => (xs.filter fun l => !(l.getD i false)).length)

/-- (track O49d) the blocks with each soft call's head reading its req sources after its body (a
`%cel` of each: a read, no definition), as `+soft-emit` will read them there -/
def srcRd (sf : TM SoftCall) (bl : TM Blob) : TM Blob :=
  (TreapMap.tap sf).foldl (fun m (_, c) => match HoonMap.get m c.head with
    | some b => HoonMap.put m c.head { b with body := b.body ++ c.req.map fun p => Pole.cel p.1 }
    | Option.none => m) bl

/-- (track O49e) the VIRTUAL blocks of `+soft-emit` (`Raw.vOpsL`): each head, after its body, reads
the req sources of its soft calls (a `%cel` of each), then defines the registers of their req needs
(an `%imm` each), as the ops of `+soft-cut` will; no kill at the head -/
def virtRd (cs : List SoftCall) (bl : TM Blob) : TM Blob :=
  let add (f : SoftCall → List Pole) (bl : TM Blob) : TM Blob :=
    cs.foldl (fun m c => match HoonMap.get m c.head with
      | some b => HoonMap.put m c.head { b with body := b.body ++ f c }
      | Option.none => m) bl
  add (fun c => c.req.flatMap fun p => (flattenNeed p.2).map fun y => Pole.imm (A 0) y)
    (add (fun c => c.req.map fun p => Pole.cel p.1) bl)


/-- (track O49g) the labels reached from `o` before `las` (`Raw.SoftReg`), by jumps -/
def regL (bl : TM Blob) (las : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, i :: todo, seen =>
    if i = las ∨ i ∈ seen then regL bl las n todo seen else
    match HoonMap.get bl i with
    | some b => regL bl las n ((Opt.getJmps b.fin).map (·.there) ++ todo) (i :: seen)
    | Option.none => regL bl las n todo (i :: seen)

/-- (track O49g) the structural facts of `Raw.SoftInv` at each remaining entry `(o, c)` (`Raw.SoftSese`):
the head hops to the key; the run's entry `e` is not in the region from the key before `last`, nor
`last` nor `plain`; every jump into the region or into `last` comes from the region or is the head's
into the key; every jump into `plain` comes from `last` -/
def sB (e : Nat) (cs : List (Nat × SoftCall)) (bl : TM Blob) : Bool :=
  let L := TreapMap.tap bl
  let F := 4 * L.length + 4
  cs.all fun (o, c) =>
    let R := regL bl c.last F [o] []
    (match HoonMap.get bl c.head with
      | some b => match b.fin with
        | Termin.hop j => j.there == o
        | _ => false
      | Option.none => false) &&
    !(R.contains e) && e != c.last && e != c.plain &&
    L.all fun (k, b) => (Opt.getJmps b.fin).all fun j =>
      (!(R.contains j.there || j.there == c.last) || R.contains k || (k == c.head && j.there == o)) &&
      (j.there != c.plain || k == c.last)

/-- (track O49f) the live part of `Raw.SoftInv` at a state with the calls `cs` still to emit: every
register live at `e` in the virtual blocks of `cs` is below `re`, undefined (modulo `unproxy`), and no
req register of `cs`; (track O49g) the structural part, `sB` -/
def invB (e : Nat) (cs : List (Nat × SoftCall)) (g : Comp.Gen TM) : Bool :=
  let D := allDefsM (mkBlk (TreapMap.tap (unpM g)))
  let R := cs.foldl (fun m (_, c) => m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
  (liveArr (mkBlk (unpL { g with blocks := virtRd (cs.map Prod.snd) g.blocks }))).any
    (fun L => (L.getD e 0 &&& (D ||| R)) == 0 && L.getD e 0 >>> g.re == 0) && sB e cs g.blocks

/-- (track O49f) `+soft-done` entry by entry: `invB` after every entry (`Raw.DFStages.softTry` at the
entries with tries, `Raw.softInv_noTry` at the others) -/
def stepsB (e : Nat) : List (Nat × SoftCall) → Comp.Gen TM → Bool
  | [], _ => true
  | (o, s) :: rest, g => match (softEmit o s : CM TM Unit) g with
    | some (_, g') => invB e rest g' && stepsB e rest g'
    | Option.none => false

/-- (track O49f) `Raw.SoftTries`: the entry's loop over `req` gives a cell need -/
def triesB (s : SoftCall) (g : Comp.Gen TM) : Bool :=
  match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
      CM TM (List Pole × List (Nat × Nat × Need))) g with
  | some ((_, tops), _) => !s.req.isEmpty && !(softTriesP tops).isEmpty
  | Option.none => false

/-- The stages of `finishLFCS2` at `pes = ~`: after the run and after `+need-ord-alloc-regs` the
forms (A), (N) with the result's tree; after `+coerce-lazy`, `+soft-done`, the immediates (N) at the
entry; `DefFirst` of the straight. -/
def stages (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (ord : NeedOrd) (less : Cape)
    (bake : Need → Need × List (Nat × Noun)) : Option (List Bool) :=
  (runLCS2 (S := LS) (Map := TM) env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0)).bind fun (nex, g1) =>
    if nex.th.args ≠ [] then Option.none else
    let e := nex.th.there
    (needOrdAllocRegs ord g1.g).bind fun (nedFinal, g2) =>
      let bak := bake nedFinal
      (coerceLazyLS nedFinal less e nex.laz ⟨g2, g1.soft⟩).bind fun (_, g3) =>
        (softDone softEmit TreapMap.tap g3).bind fun g3' =>
        (addOps e (bak.2.map fun (r, v) => Pole.imm v r) g3').bind fun (_, g4) =>
          let K3 := softK g3.soft
          let R3 := (TreapMap.tap g3.soft).foldl (fun m (_, c) =>
            m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
          let l1 := unpL g1.g
          let D3 := allDefsM (mkBlk (TreapMap.tap (unpM g3.g)))
          some [(gLiveO (softK g1.soft) l1 nex.goal).any fun l => minus l (orphans g1 l1 nex) == 0,
            gLiveO (softK g1.soft) l1 nex.goal == some 0,
            gLive l1 nex.goal == some 0,
            formB 2 g1.g.blocks nex.goal,
            (liveArrK (mkBlk (TreapMap.tap (unpM g3.g))) K3).any fun L => (L.getD e 0 &&& (D3 ||| R3)) == 0,
            mkBlk (unpL g1.g) == mkBlk (TreapMap.tap (unpM g1.g)),
            nB (unpM g3') e, nB (unpM g4) e,
            nB g3.g.blocks e, nB g3'.blocks e, nB g4.blocks e,
            match finPes env.ring Option.none bak.1 e g4 with
            | some s => let a := mkBlk (TreapMap.tap s.blocks); (Formalization.SkaModel.RawInvRegCheck.defFirstB a (reach a)).getD false
            | Option.none => false,
            -- track O49c: the state facts of `Raw.DFCoEnd` at the run's end
            allDefsM (mkBlk l1) >>> g1.g.re == 0,
            (TreapMap.tap g1.g.cond).all (fun (k, c) => c.1 == k || (decide (k < g1.g.re) && (treeM nex.laz >>> k) &&& 1 == 0)),
            l1.all (fun (k, b) => (Opt.getJmps b.fin).all fun j => match HoonMap.get g1.soft j.there with
              | some c => k == c.head
              | Option.none => true),
            (HoonMap.get g1.soft e).isNone,
            -- track O49d: [16] [4] and [17] [0] with the req sources read at the heads
            (liveArrK (mkBlk (unpL { g3.g with blocks := srcRd g3.soft g3.g.blocks })) K3).any
              fun L => (L.getD e 0 &&& (D3 ||| R3)) == 0,
            (gLiveO (softK g1.soft) (unpL { g1.g with blocks := srcRd g1.soft g1.g.blocks }) nex.goal).any
              fun l => minus l (orphans g1 l1 nex) == 0,
            -- [18] no soft call asks (its failures: the records whose soft map has a req, the cover of [16])
            (TreapMap.tap g3.soft).all fun (_, c) => c.req.isEmpty,
            -- track O49e: [19] [16] and [20] [17] in the virtual form (`virtRd`, no soft kills), [19]
            -- also `< re`; [21] `unproxy` keeps every req register at the run's end
            (liveArr (mkBlk (unpL { g3.g with blocks := virtRd ((TreapMap.tap g3.soft).map Prod.snd) g3.g.blocks }))).any
              fun L => (L.getD e 0 &&& (D3 ||| R3)) == 0 && L.getD e 0 >>> g3.g.re == 0,
            (gLiveO (fun _ => 0) (unpL { g1.g with blocks := virtRd ((TreapMap.tap g1.soft).map Prod.snd) g1.g.blocks }) nex.goal).any
              fun l => minus l (orphans g1 l1 nex) == 0,
            let R1 := (TreapMap.tap g1.soft).foldl (fun m (_, c) =>
              m ||| maskOf (c.req.flatMap fun (p : Nat × Need) => flattenNeed p.2)) 0
            (TreapMap.tap g1.g.cond).all (fun (k, c) => c.1 == k || (R1 >>> k) &&& 1 == 0),
            -- track O49f: [22] `Raw.SoftInv` after every entry of `+soft-done`; [23] no entry has
            -- tries (its failures: the records with tries, the cover of [22] at `DFStages.softTry`)
            stepsB e (TreapMap.tap g3.soft) g3.g,
            (TreapMap.tap g3.soft).all fun (_, c) => !triesB c g3.g,
            -- track O49g: [24] the structural facts (`sB`, `Raw.DFCoEnd.sese`) at the run's end, [25]
            -- where `+soft-done` starts (after every entry they are in [22])
            sB e (TreapMap.tap g1.soft) g1.g.blocks,
            sB e (TreapMap.tap g3.soft) g3.g.blocks,
            -- [26] the facts `+coerce-soft` needs where it starts (at `pes = ~` too: they are of `g4`)
            let ned := bak.1
            let fl := flattenNeed ned
            let D4 := allDefsM (mkBlk (TreapMap.tap (unpM g4)))
            let N := maskOf fl
            fl.eraseDups.length == fl.length && N >>> g4.re == 0 && N &&& D4 == 0 &&
              fl.all (fun y => unproxy g4.cond y == y) &&
              (TreapMap.tap g4.cond).all (fun (k, c) => decide (k < g4.re) || c.1 == k) &&
              D4 >>> g4.re == 0 &&
              (TreapMap.tap g4.blocks).all (fun (k, b) => decide (k < g4.bo) &&
                (Opt.getJmps b.fin).all fun j => decide (j.there < g4.bo)) &&
              (liveArr (mkBlk (unpL g4))).any fun L => L.getD e 0 >>> g4.re == 0]

/-- per set: records, finishes that return, and per stage the records that fail -/
def tallyF : List (Nat × Nat × List Nat) :=
  sets.map fun (rs, env, snd) =>
    let xs := rs.filterMap fun g => match decode g.d with
      | Option.none => Option.none
      | some d => stages (env g g.d d) snd d.nm d.ord d.cape (fun ned => bakeNeed ned (Sock.mk d.cape d.data))
    (rs.length, xs.length, (List.range 27).map fun k => (xs.filter fun x => !(x.getD k false)).length)

def tmOf (l : List (Nat × Blob)) : TM Blob := l.foldl (fun m p => HoonMap.put m p.1 p.2) HoonMap.empty
def ex1 : TM Blob := tmOf [(1, ⟨[5], [], Termin.don 5⟩), (2, ⟨[], [], Termin.hop ⟨[some 5], 1⟩⟩)]
-- block 2 passes `r5`, the parameter of block 1: live at 2 and defined; not live at 1
#guard (nB ex1 1, nB ex1 2, formB 0 ex1 (CGoalL.next (ofSure (lazyReg 5)) (jmp0 2))) = (true, false, true)

-- per set: records, and per test (none, (N) at goals, (N) at answers, (LC), (LCS), (LCO)) the
-- records where some sub-run fails it: (LC) fails, (LCS) at the 2 orphans, (LCO) nowhere
#guard fails == [(257, [0, 0, 0, 14, 0, 0]), (171, [0, 0, 0, 70, 0, 0]), (55, [0, 0, 0, 20, 2, 0]),
  (18, [0, 0, 0, 8, 0, 0])]

-- per set: records, finishes, and per stage the records that fail: [0] the orphan form at the end of
-- the run, [1] nothing live with the tree's and soft kills, [2] with the tree's kills only, [3] (N)
-- after the run, [4] after `+coerce-lazy`: live with the soft kills undefined and no req register,
-- [5] `unpL` is `Raw.unpM`, [6] (N) modulo `unproxy` after `+soft-done`, [7] after the immediates,
-- [8 .. 10] (N) raw after `+coerce-lazy`, `+soft-done`, the immediates, [11] `DefFirst` of the straight;
-- (track O49c) the state facts of `Raw.DFCoEnd` at the run's end: [12] `defLt`, [13] `unp` (every key
-- of `cond` maps to itself or is below `re` and of no node of the tree), [14] `into` (every jump into
-- a soft key comes from its head), [15] `ent`
-- (track O49d) [16] [4] and [17] [0] with each soft head reading its req sources after its body
-- (`srcRd`), [18] no soft call has a req at `+soft-done` (fails: the records it covers)
-- (track O49e) [19] [16] and [20] [17] in the virtual form (`virtRd`: each head reads its sources
-- and defines its req needs after its body, no soft kills; [19] also below `re`), [21] `unproxy`
-- keeps every req register of the run's end
-- (track O49f) [22] `Raw.SoftInv` after every entry of `+soft-done` (`stepsB`), [23] no entry has
-- tries (fails: the records with tries)
-- (track O49g) [24] the structural facts `Raw.SoftSese` (`sB`) of every soft entry at the run's end
-- (`Raw.DFCoEnd.sese`), [25] where `+soft-done` starts; after every entry they are part of [22];
-- [26] the start facts of `+coerce-soft` at the input need `(bake nedF).1` and `g4` (its registers
-- distinct, below `re`, undefined, kept by `unproxy`; `unproxy` keeps every register from `re` on;
-- the defined registers below `re`; labels and jumps below `bo`; the registers live at the entry
-- below `re`)
#guard tallyF == [(257, 257, [0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 35, 0, 0, 0, 0, 14, 0, 0, 0]),
  (171, 171, [0, 0, 70, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 76, 0, 0, 0, 0, 42, 0, 0, 0]),
  (55, 55, [0, 2, 20, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18, 0, 0, 0, 0, 6, 0, 0, 0]),
  (18, 18, [0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 6, 0, 0, 0])]

end Formalization.SkaModel.Raw.DefFirstRunCheck
