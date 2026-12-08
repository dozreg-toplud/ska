import checks.Sweep
import checks.Ska.RawStGenCheck
import lemmas.Ska.RawInvCLSARunBase
import checks.Ska.RawInvRegCheck
import checks.Ska.DownParV

/-! # The run invariant of `RawSt` EXECUTED at every sub-run of `runLCS2` (track O6, TEST ONLY)

`lemmas/Ska/RawStRun.lean` states the invariant of the generator that gives `RawSt` (track O5's
premise of `finishLFCS2_stInv`): the state invariant `RG`, the jumps `JFit`, the frame `Fr`.  Here
their Bool twins are asked at EVERY sub-run of the model's run, on the registered corpus of
`RawStGenCheck.lean` (the 483 compiles of `SccLoopHintRegCheck` (257), `SccLoopHintSoftCheck`
(171) and its `%mean` set (55)).  `runW` is the text of `runLCS2` (`Ska/SccLoopSoft2.lean`, its
hint cases included) with every recursive call `runLCS2 env snd sup p` replaced by
`W mode (runW mode env snd sup p)`, also where it is handed to `sixNextLCS` and `callLS`; `W`
checks the clauses of `mode` (a bit mask) and fails (`none`) when one fails:
* `1` / `2`: the state before / after the sub-run: no `drop`, `1 ≤ bo`, every label and jump
  target below `bo`, and the four twins of `RawSt` (`rawStB`: labels and targets at least `1`,
  arity at existing targets, two-way ends pass nothing, no cycle by Kahn);
* `4`: the goal before: its jumps at least `1`, below `bo`, with the arity of an existing target,
  a `%pick` goal's jumps pass nothing, the labels of its lazy entries in `[1, bo)`;
* `8`: the result's jump after, the same;
* `16`: the frame (`frameB`): `bo` up, `drop` kept, every old block keeps its parameters and
  (unless it is a goal entry) its end, no block put at an old label that had none, and every jump
  into an old label is a jump the same block had before, a goal target, or an old target of a
  goal entry (the end `+fork`'s `insertHop` moves).  Clauses 2 and 3 are `Keep` of the run post
  (`RawStSix.lean`): old labels off the goal entries keep parameters and end, no block stays no block;
* `32` (track O9, `resB`): the goal's and the result's jumps pass nothing (`%next` too), the result's
  target is new or a goal target or an old target of a goal entry, and the labels of the result's
  lazy entries are in `[1, bo)` and new or goal entries (the clauses `th`, `ent` of the run post).
* `64` (track O19, `gxB`): the registers of the goal's whole lazy tree (`sarG`) are distinct and
  below `re` before, and so are those of the result's tree (`sarR`) after (`GX` of `KIMidX`,
  `RawInvCLKIMidU.lean`): so every need a `+fork` splits is `Distinct`;
* `128` (track O19, `parB`): after, every block's parameters are distinct, below `re`, and none is
  a key of `cond` (no parameter is a proxy register);
* `256` (track O24, `downParAllB`): `DownPar` on ALL blocks of the state, before and after (no jump
  passes a parameter of a block reachable from its target; the twin `downParB` of `RawInvRegCheck`);
* `512` (track O24, `defOnceAllB`): one definition site per register on ALL blocks of the state,
  before and after (`DefUniq`, stronger than `DefOnceR`; the twin `defOnceRB` at every block).
`allW 0` (no clause) is the guard that the copy computes what `runLCS2` computes: the wrapped run
returns, with the same jump, at every record where `runLCS2` returns.  `allW 63` asks every clause
at every sub-run: NOTHING FAILS.  Each mode alone was also run (scratch): 0 failures each.
`allW 256` and `allW 512` (track O24): NOTHING FAILS either (about 22 s together).
* `1024` (track O30, `duB`): every defined register (a parameter or an op's destination) below `re`,
  and no register of the goal's tree defined before, none of the result's tree after (the author's
  invariant of 2026-12-07 behind `DefUniq`);
* `2048` (track O30, `reqB`): every need of every soft entry's `req` has distinct registers below
  `re`, before and after (`SoftReqLt`, the premise `SoftReqEnd` of `TotInvSoftDone.lean`).
`allW 1024` and `allW 2048` (track O30): NOTHING FAILS.
* `4096` (track O32, `dfB`): O30 7.2's `DefFirst` invariant: on every path of blocks from the goal's
  jumps, a defined register is read only after a parameter, an earlier op or an earlier block of the
  path defines it, before and after (`defFirstB` from the entries); `allW 4096`: NOTHING FAILS.
* `8192`: the same with the entries of the goal's tree as entries too: FAILS (98, 23, 27 records).
`frameB` sees a changed parameter list, a put at a reserved label, a new jump into an old label
(`fbad1` .. `fbad3`).  The guards run on every 8th record (`allWS`, every 32nd for `63`); the full
sweeps (430 s) are in `tools/sweeps/RawStRunCheck.lean`. -/

namespace Formalization.SkaModel.Raw.RawStRunCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Lazy

/-- The state clauses: no drop, `1 ≤ bo`, labels and jump targets below `bo`, `RawSt`. -/
def stB (g : Comp.Gen TM) : Bool :=
  let l := Formalization.Compiler.TreapMap.tap g.blocks
  !g.drop && 1 ≤ g.bo && l.all (fun (k, b) => k < g.bo && (jmpsOf b).all fun j => j.there < g.bo) &&
    (rawStB g.blocks).all id

/-- A jump a block may hold: at least `1`, below `bo`, the arity of an existing target. -/
def jokB (g : Comp.Gen TM) (j : Jmp) : Bool :=
  1 ≤ j.there && j.there < g.bo && match HoonMap.get g.blocks j.there with
    | some b => j.args.length == b.par.length
    | Option.none => true

def goalB (g : Comp.Gen TM) : CGoalL LS → Bool
  | CGoalL.done => true
  | CGoalL.next laz th => jokB g th && (entries laz).all fun e => 1 ≤ e.1 && e.1 < g.bo
  | CGoalL.pick z o => z.args.isEmpty && o.args.isEmpty && jokB g z && jokB g o

def entL : CGoalL LS → List Nat
  | CGoalL.next laz _ => (entries laz).map (·.1)
  | _ => []

def tgtL : CGoalL LS → List Nat
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick z o => [z.there, o.there]
  | CGoalL.done => []

/-- The frame of a sub-run: `bo` up, old blocks keep `par` and (unless a goal entry) `fin`, no
block put at an old label that had none, and a jump into an old label is an old jump of the same
block, a goal target, or an old target of a goal entry. -/
def frameB (goal : CGoalL LS) (g0 g1 : Comp.Gen TM) : Nat :=
  let E := entL goal
  let T := tgtL goal ++ E.flatMap fun e => match HoonMap.get g0.blocks e with
    | some b => (jmpsOf b).map (·.there) | Option.none => []
  if !(g0.bo ≤ g1.bo && g1.drop == g0.drop) then 1 else
  if !((Formalization.Compiler.TreapMap.tap g0.blocks).all fun (k, b) => match HoonMap.get g1.blocks k with
    | some b' => b'.par == b.par && (b'.fin == b.fin || E.contains k)
    | Option.none => false) then 2 else
  if !((Formalization.Compiler.TreapMap.tap g1.blocks).all fun (k, _) =>
    g0.bo ≤ k || (HoonMap.get g0.blocks k).isSome) then 3 else
  if !((Formalization.Compiler.TreapMap.tap g1.blocks).all fun (k, b') => (jmpsOf b').all fun j =>
    g0.bo ≤ j.there || T.contains j.there || match HoonMap.get g0.blocks k with
      | some b => (jmpsOf b).contains j
      | Option.none => false) then 4 else 0

/-- The result against the goal (track O9): no arguments, the target new or in the frame's `T`,
the result's entries in `[1, bo)` and new or goal entries. -/
def resB (goal : CGoalL LS) (g0 g1 : Comp.Gen TM) (nex : NextL LS) : Bool :=
  let E := entL goal
  let T := tgtL goal ++ E.flatMap fun e => match HoonMap.get g0.blocks e with
    | some b => (jmpsOf b).map (·.there) | Option.none => []
  let ga : Bool := match goal with
    | CGoalL.next _ th => th.args.isEmpty
    | _ => true
  ga && nex.th.args.isEmpty && (g0.bo ≤ nex.th.there || T.contains nex.th.there) &&
    (entries nex.laz).all fun e => 1 ≤ e.1 && e.1 < g1.bo && (g0.bo ≤ e.1 || E.contains e.1)

/-- `List.Nodup` as a Bool. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- The registers of a tree distinct and below `r` (`GXL`). -/
def gxB (r : Nat) (l : List Nat) : Bool := nodupB l && l.all (· < r)

/-- Every block's parameters distinct, below `re`, and none a key of `cond` (track O19). -/
def parB (g : Comp.Gen TM) : Bool :=
  (Formalization.Compiler.TreapMap.tap g.blocks).all fun (_, b) =>
    nodupB b.par && b.par.all fun r => r < g.re && (HoonMap.get g.cond r).isNone

/-- `DownPar` on all blocks of the state (`RawInvRegCheck.downParB`, track O24). -/
def downParAllB (g : Comp.Gen TM) : Bool :=
  Formalization.SkaModel.RawInvRegCheck.downParB
    (Formalization.SkaModel.RawInvRegCheck.mkBlk (Formalization.Compiler.TreapMap.tap g.blocks))

/-- One definition site per register on all blocks of the state (`DefUniq`, stronger than
`DefOnceR`; `RawInvRegCheck.defOnceRB` with every block reached, track O24). -/
def defOnceAllB (g : Comp.Gen TM) : Bool :=
  let a := Formalization.SkaModel.RawInvRegCheck.mkBlk (Formalization.Compiler.TreapMap.tap g.blocks)
  Formalization.SkaModel.RawInvRegCheck.defOnceRB a (Array.replicate a.size true)

/-- Every register defined on the state: a parameter or an op's destination (`Opt.blockDefs`). -/
def defsAll (g : Comp.Gen TM) : List Nat :=
  (Formalization.Compiler.TreapMap.tap g.blocks).flatMap fun (_, b) => Opt.blockDefs b

/-- `1024` (track O30, `DefUniq`'s run invariant, the author's 2026-12-07): every defined register is
below `re`, and none of `l` (the goal's tree before, the result's tree after) is defined. -/
def duB (g : Comp.Gen TM) (l : List Nat) : Bool :=
  let D := defsAll g
  D.all (· < g.re) && l.all fun y => !D.contains y

/-- `2048` (track O30, `SoftReqLt`): every need of every soft entry's `req` has distinct registers
below `re` (the premise of `+soft-try`'s merge, `TotInvSoftDone.lean`). -/
def reqB (s : GenSf TM) : Bool :=
  (Formalization.Compiler.TreapMap.tap s.soft).all fun (_, e) => e.req.all fun (_, n) => gxB s.g.re (flattenNeed n)

/-- The labels where the code emitted later enters the blocks of the state: the goal's jumps. -/
def entG : CGoalL LS → List Nat
  | CGoalL.done => []
  | CGoalL.next _ th => [th.there]
  | CGoalL.pick z o => [z.there, o.there]

/-- `entG` and the entries of the goal's tree (`entL`): the reading of O30 7.2 that FAILS (`8192`). -/
def entGL : CGoalL LS → List Nat
  | CGoalL.next laz th => th.there :: (entries laz).map (·.1)
  | g => entG g

open Formalization.SkaModel.RawInvRegCheck in
/-- `4096` (track O32, O30 7.2's `DefFirst` invariant, with the author): on every path of blocks from
an entry `E` (`IN e = ∅`), a defined register (a parameter or an op's destination of some block) is
read, by an op or by the end, only after a parameter, an earlier op or an earlier block of the path
defines it (`defFirstB` from the entries, at the blocks reached from them; `false` when the fuel of
`inGo` runs out).  A register of the goal's tree is undefined (`1024`), so its reads pass.  The
entries: the goal's jumps (`entG`, `4096`), or those and the entries of the goal's tree (`entGL`,
`8192`). -/
def dfB (g : Comp.Gen TM) (E : List Nat) : Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap g.blocks)
  let E := E.filter (· < a.size)
  let V := E.foldl (fun v e => v.setIfInBounds e true) (Array.replicate a.size false)
  let R := reachGo a (a.size + E.length + 2) E V
  let D := allDefsM a
  match inGo a ((a.size + 2) * (a.size + 2) + E.length) E (Array.replicate a.size 0) V with
  | Option.none => false
  | some I =>
    (blocks a).all fun (o, b) => !R.getD o false ||
      let ok (cur r : Nat) : Bool := !D.testBit r || cur.testBit r
      let c := b.body.foldl (fun (c : Nat × Bool) op =>
        (match Opt.aliasDst op with | some d => c.1 ||| bit d | none => c.1, c.2 && (Opt.aliasReads op).all (ok c.1)))
        (I.getD o 0 ||| maskOf b.par, true)
      c.2 && (Opt.finRegs b.fin).all (ok c.1)

/-- The wrapper, `mode` a bit mask: `1` state before, `2` state after, `4` goal before,
`8` result after, `16` frame, `32` the result against the goal, `64` the trees' registers, `128`
the parameters, `256` `DownPar`, `512` one definition per register, `1024` the goal's registers
undefined, `2048` the req fact, `4096` `DefFirst` from the goal's jumps, `8192` from those and the
tree's entries, `16384` `DPV` (track C2, `DownParV.dpvSt`); a failing check is `none`. -/
def W (mode : Nat) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) : CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    if mode &&& 1 != 0 && !(stB s.g) then Option.none else
    if mode &&& 4 != 0 && !(goalB s.g goal) then Option.none else
    if mode &&& 64 != 0 && !(gxB s.g.re (sarG goal)) then Option.none else
    if mode &&& 256 != 0 && !(downParAllB s.g) then Option.none else
    if mode &&& 512 != 0 && !(defOnceAllB s.g) then Option.none else
    if mode &&& 1024 != 0 && !(duB s.g (sarG goal)) then Option.none else
    if mode &&& 2048 != 0 && !(reqB s) then Option.none else
    if mode &&& 4096 != 0 && !(dfB s.g (entG goal)) then Option.none else
    if mode &&& 8192 != 0 && !(dfB s.g (entGL goal)) then Option.none else
    if mode &&& 16384 != 0 && !(DownParV.dpvSt (Formalization.Compiler.TreapMap.tap s.g.blocks) (DownParV.goalT goal)
        (Formalization.Compiler.TreapMap.tap s.soft)) then Option.none else
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') =>
      if mode &&& 2 != 0 && !(stB s'.g) then Option.none else
      if mode &&& 8 != 0 && !(jokB s'.g nex.th) then Option.none else
      if mode &&& 16 != 0 && frameB goal s.g s'.g != 0 then Option.none else
      if mode &&& 32 != 0 && !(resB goal s.g s'.g nex) then Option.none else
      if mode &&& 64 != 0 && !(gxB s'.g.re (sarR nex.laz)) then Option.none else
      if mode &&& 128 != 0 && !(parB s'.g) then Option.none else
      if mode &&& 256 != 0 && !(downParAllB s'.g) then Option.none else
      if mode &&& 512 != 0 && !(defOnceAllB s'.g) then Option.none else
      if mode &&& 1024 != 0 && !(duB s'.g (sarR nex.laz)) then Option.none else
      if mode &&& 2048 != 0 && !(reqB s') then Option.none else
      if mode &&& 4096 != 0 && !(dfB s'.g (entG (CGoalL.next nex.laz nex.th))) then Option.none else
      if mode &&& 8192 != 0 && !(dfB s'.g (entGL (CGoalL.next nex.laz nex.th))) then Option.none else
      if mode &&& 16384 != 0 && !(DownParV.dpvSt (Formalization.Compiler.TreapMap.tap s'.g.blocks)
          (some (nex.laz, nex.th.there)) (Formalization.Compiler.TreapMap.tap s'.soft)) then Option.none else
      some (nex, s')

/-- `+copy` behind a gate `cp` on the state and its two arguments (`none` when the gate fails). -/
def cpy (cp : GenSf TM → NextL LS → Lazy LS → Bool) (first : NextL LS) (second : Lazy LS) : CMS TM (NextL LS) :=
  fun s => if !(cp s first second) then Option.none else liftS (copyL first second) s

/-- **The gates of the asking steps** (track W28t): the `+mede` the runner runs (`medeLS`, or a copy that
checks its loop, `MeanRunCheck.medeLSC`), a gate on the state and the goal before every `+collapse-lazy-atom`
of the runner's text (`%3`, `%4`, `%5` on `%next`), and one on the state, the label and the rider before its
`+lazy-shut` (`%6` off `%next`, and since track W28u the two inside `sixNextLCS`, through its copy `sixNextLCSG`).
`{}`: no gate. -/
structure AskG where
  mede : Jmp → Noun → Lazy LS → CMS TM Nat := medeLS
  col : GenSf TM → NextL LS → Bool := fun _ _ => true
  shut : GenSf TM → Nat → Lazy LS → Bool := fun _ _ _ => true
  /-- (track W28u) A gate on the state and the trees the runner's text holds while it runs a sub-run (the
  riders and the outer elements of the stack; those inside `sixNextLCS` and `callLS` are not gated). -/
  hold : GenSf TM → List (Lazy LS) → Bool := fun _ _ => true

/-- `+collapse-lazy-atom` behind the gate `col` of `ag`. -/
def colG (ag : AskG) (nex : NextL LS) : CMS TM (Option (Nat × Nat)) :=
  fun s => if !(ag.col s nex) then Option.none else collapseLazyAtomLS nex s

/-- `+lazy-shut` behind the gate `shut` of `ag`. -/
def shutG (ag : AskG) (o : Nat) (laz : Lazy LS) : CMS TM (Lazy LS) :=
  fun s => if !(ag.shut s o laz) then Option.none else lazyShutS o laz s

/-- `sixNextForkCS` with its `+lazy-shut` behind the gate `shut` of `ag` (track W28u: a copy of the text; the
tallies check that the runner returns what `runLCS2` returns). -/
def sixNextForkCSG (ag : AskG) (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let rCond ← liftS re
  let (g0, g1) ← liftS (forkL ⟨laz, th⟩ rCond)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← liftS getCond
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let o ← liftS (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← shutG ag o lazy
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  liftS (copyL nexCond lazy)

/-- `sixNextSimpleCS` with its `+lazy-shut` behind the gate `shut` of `ag` (track W28u, a copy). -/
def sixNextSimpleCSG (ag : AskG) (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS))
    (p : Nomm) (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let o0 ← liftS oo
  let o1 ← liftS oo
  let (s0, s1) ← liftS (forkSure laz.sure th.there o0 o1)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← liftS getCond
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 o0 o1 rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← shutG ag o lazy
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

/-- `sixNextLCS` through the two gated copies (track W28u). -/
def sixNextLCSG (ag : AskG) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) :
    Nat → Lazy LS → Jmp → List Nat → CMS TM (NextL LS)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixNextLCSG ag cod snd rp rq rr p q r fuel rest th region
      liftS (copyAll nex bys)
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        withSoft fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (unsoundQR snd q r) laz then do
          let (out, pro) ← kerfS ⟨laz, th⟩
          sixNextLCSG ag cod snd rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else sixNextForkCSG ag cod rp rq rr p laz th region
      else sixNextSimpleCSG ag cod rp rq rr p laz th region

/-- A sub-run behind the gate `hold` of `ag` on the trees `ls` held while it runs (track W28u). -/
def holdG {α : Type} (ag : AskG) (ls : List (Lazy LS)) (m : CMS TM α) : CMS TM α :=
  fun s => if !(ag.hold s ls) then Option.none else m s

/-- **The one runner** (track C9f): the text of `runLCS2` with every recursive call through a wrapper `wr`
(a check before and after a sub-run: `W` here, `SoftKeyRunCheck.WK`, `MeanRunCheck.WC`), a gate `six`
on the state and the tree at `%6` on `%next` (`SoftKeyRunCheck`'s modes `4` and `8`; `true` elsewhere)
and (track W28m) a gate `cp` on the state and the two arguments of every `+copy` of this text
(`MeanRunCheck`'s joins at a `%mean` key; the copies inside `sixNextLCS` and `callLS` are not gated), and
(track W28t) the gates `ag` of the asking steps.  `runG` is its instance with no copy gate and no ask gate. -/
def runGates (wr : (CGoalL LS → List Nat → CMS TM (NextL LS)) → CGoalL LS → List Nat → CMS TM (NextL LS))
    (six : GenSf TM → Lazy LS → Bool) (cp : GenSf TM → NextL LS → Lazy LS → Bool) (ag : AskG) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS)
  | sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← liftS re
            let o ← liftS (emit ⟨[], [], Termin.don r⟩)
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CMS TM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← liftS (emit ⟨[], [], Termin.bom Option.none⟩)
          let nex2 ← wr (runGates wr six cp ag env snd sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← holdG ag [nex2.laz] (wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region)
          cpy cp nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← holdG ag [nexh.laz] (wr (runGates wr six cp ag env snd sup q) (CGoalL.next tel nexh.th) region)
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← holdG ag [nex2.laz] (wr (runGates wr six cp ag env snd sup p) (CGoalL.next nexh.laz nex2.th) region)
          cpy cp nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | sup, Nomm.n0 ax, goal, region => liftS (runLC env sup (Nomm.n0 ax) goal region)
  | sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← ag.mede th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env sup (Nomm.n1 k) g region)
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then wr (runGates wr six cp ag env snd sup p) (CGoalL.next laz th) region else do
            let a ← colG ag ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← colG ag ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done => do
            let (o0, o1) ← liftS doneBlocks
            liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
        | CGoalL.next laz th => do
            let a ← colG ag ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS TM Nat)
      let nexq ← wr (runGates wr six cp ag env snd sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← holdG ag [nexq.laz] (wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region)
      cpy cp nexp nexq.laz
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => fun s => if !(six s laz) then Option.none else
          sixNextLCSG ag env.cod snd (wr (runGates wr six cp ag env snd sup p)) (wr (runGates wr six cp ag env snd sup q))
          (wr (runGates wr six cp ag env snd sup r)) p q r 3 laz th region s
      | _ => do
          let nex1 ← wr (runGates wr six cp ag env snd sup r) goal region
          let nex0 ← holdG ag [nex1.laz] (wr (runGates wr six cp ag env snd sup q) goal region)
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← holdG ag [lazy] (wr (runGates wr six cp ag env snd sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region)
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then cpy cp nexCond lazy else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← shutG ag o lazy
            cpy cp ⟨nexCond.laz, jmp0 o⟩ lazy
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← wr (runGates wr six cp ag env snd (some p) q) goal region
      wr (runGates wr six cp ag env snd sup p) nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← holdG ag [nexR.laz] (wr (runGates wr six cp ag env snd sup v) (CGoalL.next don nexR.th) region)
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← holdG ag [nexDon.laz] (wr (runGates wr six cp ag env snd sup q) (CGoalL.next nexR.laz nexDon.th) region)
      cpy cp nexRec nexDon.laz
  | sup, Nomm.n2 p q info, goal, region =>
      callLS env (wr (runGates wr six cp ag env snd sup p)) (wr (runGates wr six cp ag env snd sup q)) p q info sup goal region
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then wr (runGates wr six cp ag env snd sup q) goal region else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← wr (runGates wr six cp ag env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← wr (runGates wr six cp ag env snd sup q) goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← holdG ag [nexFol.laz] (wr (runGates wr six cp ag env snd sup h) (CGoalL.next (ofSure Sure.bunt) nexFol.th) region)
        cpy cp nexToke nexFol.laz
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← wr (runGates wr six cp ag env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← holdG ag [nexFol2.laz] (wr (runGates wr six cp ag env snd sup h) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region)
      cpy cp nexToke nexFol2.laz
  | sup, Nomm.mean p b q body k, goal, region =>
      let konst := meanKonst env b k
      match (match konst with | some _ => some NeedOrd.none | Option.none => env.need b) with
      | Option.none => fun _ => Option.none
      | some bNed => do
          let subNed ← liftS (needOrdAllocRegs bNed)
          let subV := flattenNeed subNed
          let nex ← liftS (simpleNextL goal)
          let nex ← liftS (pastIfL snd nex q region)
          let epil ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hce n body | Option.none => Pole.hme b subV body], Termin.hop nex.th⟩)
          let nexFol1 ← wr (runGates wr six cp ag env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← holdG ag [nexFol2.laz] (wr (runGates wr six cp ag env snd sup p) (CGoalL.next nexArg.laz nexArg.th) region)
          cpy cp nexTrap nexFol2.laz
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← wr (runGates wr six cp ag env snd sup q) (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← holdG ag [nexPath.laz] (wr (runGates wr six cp ag env snd sup p) (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region)
      cpy cp nexRef nexPath.laz

/-- The runner with a gate at `%6` on `%next` and no copy gate (`SoftKeyRunCheck`, `MeanRunCheck`). -/
def runG (wr : (CGoalL LS → List Nat → CMS TM (NextL LS)) → CGoalL LS → List Nat → CMS TM (NextL LS))
    (six : GenSf TM → Lazy LS → Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS) :=
  runGates wr six (fun _ _ _ => true) {} env snd

/-- The runner of this file: `runG` at the wrapper `W mode`, no gate at `%6`. -/
def runW (mode : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Option Nomm → Nomm → CGoalL LS → List Nat → CMS TM (NextL LS) :=
  runG (W mode) (fun _ _ => true) env snd

def nsz : Noun → Nat
  | Noun.atom _ => 1
  | Noun.cell a b => nsz a + nsz b + 1

/-- At a record: `none` when the run does not return; else whether the wrapped run returns. -/
def atRecW (mode : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some x =>
      let y := W mode (runW mode e snd Option.none d.nm) CGoalL.done [] (GenSf.ofGen gen0)
      some (y.isSome && (y.map (·.1.th)) == some x.1.th, nsz d.nm.toNoun)

/-- Per set: records, runs that return, runs whose wrapped run fails, the smallest failing size. -/
def tallyW (mode : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => atRecW mode (env g) snd g.d
  let bad := xs.filter fun x => !x.1
  (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

def allW (mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyW mode Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyW mode Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyW mode Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

/-- `allW` on every `k`-th record of each set (the slices the guards below keep; `allW` at every mode on all
483 records, 430 s, is in `tools/sweeps/RawStRunCheck.lean`, track T5, 2026-12-07; last run: all same). -/
def allWS (k mode : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyW mode (Sweep.stride k Formalization.SkaModel.SccLoop.HintRegCheck.regs) Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyW mode (Sweep.stride k Formalization.SkaModel.SccLoop.HintSoftCheck.regs) Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyW mode (Sweep.stride k Formalization.SkaModel.SccLoop.HintSoftCheck.regsM) Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

def g0t : Comp.Gen TM := { (gen0 : Comp.Gen TM) with bo := 4, blocks := tmOf [(1, ⟨[5], [], Termin.don 5⟩), (2, hb 1 [some 5])] }
/-- a changed parameter list -/
def fbad1 : Comp.Gen TM := { g0t with blocks := tmOf [(1, ⟨[], [], Termin.don 5⟩), (2, hb 1 [some 5])] }
/-- a block put at the reserved label `3` -/
def fbad2 : Comp.Gen TM := { g0t with blocks := tmOf [(1, ⟨[5], [], Termin.don 5⟩), (2, hb 1 [some 5]), (3, hb 1 [some 5])] }
/-- a new block jumping into the old label `1` -/
def fbad3 : Comp.Gen TM := { g0t with bo := 5, blocks := tmOf [(1, ⟨[5], [], Termin.don 5⟩), (2, hb 1 [some 5]), (4, hb 1 [some 5])] }
#guard (frameB CGoalL.done g0t g0t, frameB CGoalL.done g0t fbad1, frameB CGoalL.done g0t fbad2,
  frameB CGoalL.done g0t fbad3, frameB (CGoalL.next (Lazy.mk Sure.bunt [] []) ⟨[some 5], 1⟩) g0t fbad3) = (0, 2, 3, 4, 0)

#guard allWS 8 0 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
#guard allWS 32 63 = [(9, 9, 0, []), (6, 6, 0, []), (2, 2, 0, [])]

-- track O19: the registers of the goal's whole lazy tree distinct and below `re` before every sub-run,
-- and of the result's tree after (`64`); every block's parameters distinct, below `re`, none a proxy
-- (`128`), after every sub-run: NOTHING fails
#guard allWS 8 64 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
#guard allWS 8 128 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]

-- track O24: the twins see a failure: `g0t` passes `r5` into block 1 whose parameter is `r5` (not
-- `DownPar`); `dbad` has two blocks with the parameter `r5` (two definition sites)
def dbad : Comp.Gen TM := { g0t with blocks := tmOf [(1, ⟨[5], [], Termin.don 5⟩), (3, ⟨[5], [], Termin.don 5⟩)] }
#guard (downParAllB g0t, downParAllB dbad, defOnceAllB g0t, defOnceAllB dbad) = (false, true, true, false)
-- `DownPar` (`256`) and one definition site per register (`512`) on ALL blocks of the state, before
-- and after every sub-run: NOTHING fails
#guard allWS 8 256 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
#guard allWS 8 512 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]

-- track O30: `duB` sees a defined goal register and a definition at or above `re`
#guard (duB g0t [], duB g0t [5], duB { g0t with re := 5 } [], duB { g0t with re := 6 } [7]) = (false, false, false, true)
-- `DefUniq`'s run invariant (`1024`: every defined register below `re`, the goal's tree undefined
-- before every sub-run, the result's tree undefined after) and the req fact (`2048`, `SoftReqLt`)
-- before and after every sub-run: NOTHING fails
#guard allWS 8 1024 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
#guard allWS 8 2048 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]

-- track O32: `dfB` sees block 2 pass `r5`, the parameter of block 1, with no definition on the path
#guard (dfB g0t [], dfB g0t [1], dfB g0t [2], dfB g0t [2, 1]) = (true, true, false, false)
-- `DefFirst`'s run invariant (O30 7.2) from the goal's jumps (`4096`), before and after every
-- sub-run: NOTHING fails
#guard allWS 8 4096 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
-- with the entries of the goal's tree as entries too (`8192`, `IN e = ∅` there) it FAILS: the
-- smallest case (`regsM`, before a sub-run, `re = 6`, tree `[0, 2]`, entries `[19, 4]`): the chain
-- `19 → .. → 6 → 5 → 4 → 3 → 2 → 1`, block 5 defines `r1`, block 1 reads `r0 r1 r2`; from the tree's
-- entry `4` the path `4 → 3 → 2 → 1` reads `r1` with no definition (scratch `track-o32/dfdiag*.lean`)
-- (on all 483: `allW 8192 = [(257, 257, 98, [159, 159, 159]), (171, 171, 23, [441, 441, 441]), (55, 55, 27,
-- [141, 141, 913])]`; on every 8th record the smallest failing sizes 159, 441, 141 are kept)
#guard allWS 8 8192 = [(33, 33, 15, [159, 159, 159]), (22, 22, 4, [441, 1079, 1307]), (7, 7, 4, [141, 913, 2433])]

-- track C2: `DPV` (`DownParV.lean`: `DownPar` with the ops' destinations, the sure needs of the goal's
-- tree at their entries (the root at the target) and the soft calls' req needs at their heads as
-- parameters too), on ALL blocks, before every sub-run with the goal's tree and after with the
-- result's: NOTHING fails
#guard allWS 8 16384 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]

end Formalization.SkaModel.Raw.RawStRunCheck
