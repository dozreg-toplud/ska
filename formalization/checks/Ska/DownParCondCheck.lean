import checks.Sweep
import checks.Ska.RawStRunCheck

/-! # `CondSite` EXECUTED right before `+sect` (track C4, TEST ONLY)

`downParV_sect` (`Ska/DownParVSect.lean`) asks `SectCondOK` at the state `+sect` starts from, and
`sectCondOK_of_site` (`Ska/DownParVCond.lean`) gives it from `GXD defD` and `CondSite`: each
definition `df` that `+sect` threads to the join (a proxy a branch made, `cond` after the branch minus
before, whose tag does not hold the branch's region `rid`) is a virtual parameter of, or defined in, a
label `o` the join's target `t` does not reach.  Here both are asked at EVERY `+sect` of the model's
run on the registered corpus (the 483 compiles of `RawStGenCheck`: 257, 171, 55): `runC` is
`RawStRunCheck.runW` (the text of `runLCS2`) with every recursive call to itself and its `%6` case for
a goal `%next` through `sixH`, a copy of `sixNextLCS` / `sixNextForkCS` / `sixNextSimpleCS` that runs
`hook` right before `sect`.  The hook fails the run (`none`) when a clause of the mask `hm` fails:
* `1` `CondSite`, with `V` the virtual parameters of `DPV` there (`DownParV.dpvSt`'s: the two
  branches' result trees at their targets, the soft calls' req needs at their heads, the ops'
  destinations);
* `2` `SectCondOK` with the same `V`;
* `4` the coordinator's reading: each threaded `df` is defined (a parameter or an op's destination)
  in a block the branch made (its label in `[bo, bo')` of the branch's run), or is a register of the
  sure need of the ROOT of the branch's result tree;
* `8` the same with a register of ANY node of the branch's result tree;
* `16` defined in a block the branch made (the first half of `4` alone);
* `32` nothing is threaded (so the records failing `32` are those where the checks above are not
  vacuous);
* `64` the join's target `t`, `o-0-end` and `o-1-end` are three labels (`downParV_sect`'s `hc`);
* `128` each threaded `df` is defined in some block (a parameter or an op's destination).
* `256` (at EVERY sub-run, `Wc`) the run clause behind `CondSite` (`runCondB`): every entry of `cond`
  the sub-run put (new or changed) whose tag does not hold the head `rid` of its region has its
  definition defined in a block the sub-run made that no target of the goal reaches; `512` nor any
  entry of the goal's tree;
* `8192` .. `8388608` (aim 3, at every `+insert-hop`, through `forkLH`): the region facts of
  C4's `downParV_insertHop` (deleted by track M34: `fs_forkL` reads `+fork`'s exact spec), see `ihB`.
`hm = 0` is the guard that the copy computes what `runLCS2` computes.

**Result** (the guards at the end): `CondSite`, `SectCondOK`, the coordinator's reading and the
stronger "defined in a block the branch made" hold at every `+sect` (threading at 0 / 9 / 2
records); the run clause holds at every sub-run; `F1` to `F4` (and C2's form of the third, and `DPV`
before and after with `V` the goal's tree, the soft calls and the two trees the fork returns) hold
at every `+insert-hop` (called at 0 / 9 / 5 records; a jump with arguments reaches `o2` there, one
reaches `a` at 0 / 3 / 3). -/

namespace Formalization.SkaModel.Raw.DownParCondCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks reachGo)
open Formalization.SkaModel.DownParV (virtTree virtSoft virtOps vArr dpvA)
open Lazy

/-- The labels `t` reaches (`RFrom`, reflexive). -/
def reachFrom (a : Blk) (t : Nat) : Array Bool :=
  reachGo a (a.size + 2) [t] ((Array.replicate a.size false).setIfInBounds t true)

/-- The blocks that define `df`: a parameter or an op's destination. -/
def defLabs (a : Blk) (df : Nat) : List Nat :=
  (blocks a).filterMap fun (o, b) =>
    if b.par.contains df || (b.body.filterMap Opt.aliasDst).contains df then some o else Option.none

/-- The threaded definitions: `(df, yes)` for each proxy the yes branch (`cond` minus `cw`) or the no
branch (`cw` minus `cb`) made whose tag does not hold `rid`. -/
def threaded (cond cb cw : TM (Nat × List Nat)) (rid : Nat) : List (Nat × Bool) :=
  let f (m : TM (Nat × List Nat)) (yes : Bool) : List (Nat × Bool) :=
    (Formalization.Compiler.TreapMap.tap m).filterMap fun (_, (df, tag)) =>
      if tag.any (· == rid) then Option.none else some (df, yes)
  f (difM cond cw) true ++ f (difM cw cb) false

/-- The clauses of the mask `hm` at the state `s` `+sect` starts from (`true` where `+sect` crashes or
drops). -/
def condB (hm : Nat) (s : GenSf TM) (nex0 nex1 : NextL LS) (o0end o1end : Nat) (rb : List Nat)
    (cb cw : TM (Nat × List Nat)) (bo1 bo0 : Nat) : Bool :=
  match rb with
  | [] => true
  | rid :: _ =>
  if s.g.drop then true else
  let a := mkBlk (Formalization.Compiler.TreapMap.tap s.g.blocks)
  match getB a o0end with
  | Option.none => true
  | some b0 => match b0.fin with
    | Termin.hop t0 =>
      let t := t0.there
      let rch := reachFrom a t
      let V := virtTree nex0.laz nex0.th.there ++ virtTree nex1.laz nex1.th.there ++
        virtSoft (Formalization.Compiler.TreapMap.tap s.soft)
      let Vo := virtOps a ++ V
      let va := vArr a.size Vo
      let th := threaded s.g.cond cb cw rid
      let sites (df : Nat) : List Nat := (Vo.filter fun (_, rs) => rs.contains df).map (·.1) ++ defLabs a df
      let made (df : Nat) (yes : Bool) : Bool :=
        let (lo, hi) := if yes then (bo0, s.g.bo) else (bo1, bo0)
        (defLabs a df).any fun o => lo ≤ o && o < hi
      let nexI (yes : Bool) := if yes then nex0 else nex1
      let root (df : Nat) (yes : Bool) : Bool := (flattenNeed (nexI yes).laz.sure.ned).contains df
      let tree (df : Nat) (yes : Bool) : Bool :=
        (virtTree (nexI yes).laz (nexI yes).th.there).any fun (_, rs) => rs.contains df
      (hm &&& 1 == 0 || th.all fun (df, _) => (sites df).any fun o => !(rch.getD o false)) &&
      (hm &&& 2 == 0 || th.all fun (df, _) => df < s.g.re && (List.range a.size).all fun z =>
        !(rch.getD z false) || (!(va.getD z []).contains df &&
          match getB a z with | Option.none => true | some bz => !bz.par.contains df)) &&
      (hm &&& 4 == 0 || th.all fun (df, y) => made df y || root df y) &&
      (hm &&& 8 == 0 || th.all fun (df, y) => made df y || tree df y) &&
      (hm &&& 16 == 0 || th.all fun (df, y) => made df y) &&
      (hm &&& 32 == 0 || th.isEmpty) &&
      (hm &&& 64 == 0 || (o0end != t && o1end != t && o0end != o1end)) &&
      (hm &&& 128 == 0 || th.all fun (df, _) => !(defLabs a df).isEmpty)
    | _ => true

/-- The hook: fails when a clause of `hm` fails. -/
def hook (hm : Nat) (nex0 nex1 : NextL LS) (o0end o1end : Nat) (rb : List Nat)
    (cb cw : TM (Nat × List Nat)) (bo1 bo0 : Nat) : CMS TM Unit := fun s =>
  if condB hm s nex0 nex1 o0end o1end rb cb cw bo1 bo0 then some ((), s) else Option.none

def getBo : CMS TM Nat := fun s => some (s.g.bo, s)

/-- The run clause behind `CondSite` at a sub-run from `s` to `s'` with the region `rid :: _`: every
entry of `cond` the sub-run put (new or changed) whose tag does not hold `rid` has its definition
defined in a block the sub-run made (a label in `[s.bo, s'.bo)`) that no target of the goal reaches
(`ent`: nor any entry of the goal's lazy tree). -/
def runCondB (ent : Bool) (s s' : GenSf TM) (goal : CGoalL LS) (region : List Nat) : Bool :=
  match region with
  | [] => true
  | rid :: _ =>
  if s'.g.drop then true else
  let a := mkBlk (Formalization.Compiler.TreapMap.tap s'.g.blocks)
  let xs := Formalization.SkaModel.Raw.RawStRunCheck.tgtL goal ++
    (if ent then Formalization.SkaModel.Raw.RawStRunCheck.entL goal else [])
  let rs := xs.map (reachFrom a)
  (Formalization.Compiler.TreapMap.tap s'.g.cond).all fun (k, (df, tag)) =>
    HoonMap.get s.g.cond k == some (df, tag) || tag.any (· == rid) ||
      (defLabs a df).any fun o => s.g.bo ≤ o && o < s'.g.bo && rs.all fun r => !(r.getD o false)

/-- (track C8) The body frame of a sub-run from `s` to `s'`: every block at an old label (below
`s.bo`) off the goal's entries keeps its body up to ops put in front (the old body is a suffix of the
new), so a definition by an op there stays a definition there (`DefSite` up to its index). -/
def bodyKeepB (s s' : GenSf TM) (goal : CGoalL LS) : Bool :=
  if s'.g.drop then true else
  let en := Formalization.SkaModel.Raw.RawStRunCheck.entL goal
  (Formalization.Compiler.TreapMap.tap s.g.blocks).all fun (o, b) =>
    !(decide (o < s.g.bo)) || en.contains o || match HoonMap.get s'.g.blocks o with
      | some b' => b.body.isSuffixOf b'.body
      | Option.none => false

/-- The wrapper of the sub-runs: `256` the run clause at the goal's targets, `512` and its entries;
`1024` (track C8) the body frame (`bodyKeepB`). -/
def Wc (hm : Nat) (f : CGoalL LS → List Nat → CMS TM (NextL LS)) : CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region s =>
    match f goal region s with
    | Option.none => Option.none
    | some (nex, s') =>
      if hm &&& 256 != 0 && !(runCondB false s s' goal region) then Option.none else
      if hm &&& 512 != 0 && !(runCondB true s s' goal region) then Option.none else
      if hm &&& 1024 != 0 && !(bodyKeepB s s' goal) then Option.none else
      some (nex, s')

/-! ## `+insert-hop` (aim 3): the region facts at every call -/

/-- No block `rch` marks has a parameter or a virtual parameter in `rs`. -/
def safeAt (a : Blk) (va : Array (List Nat)) (rs : List Nat) (rch : Array Bool) : Bool :=
  (List.range a.size).all fun z => !(rch.getD z false) || (!((va.getD z []).any rs.contains) &&
    match getB a z with | Option.none => true | some bz => !(bz.par.any rs.contains))

/-- The facts at `insertHop a0 o1 o2` on `g` with the virtual parameters `V` (`R0`: `re` where the fork
began): `8192` the `o1` region does not reach `a0`; `16384` the `t` region (`t` the target of `a0`'s
hop) reaches neither `a0` nor `o2`; `32768` every jump with arguments that reaches `a0` is safe at the
`o1` region; `65536` every jump with arguments that reaches `o2` is safe at the `t` region; `131072`
`o2` has no block; `262144` C2's form of the third: the parameters and virtual parameters of the `o1`
region are in `V a0` or at least `R0`; `524288` `DPV` before; `1048576` `DPV` after.  To count the calls where the facts say something:
`2097152` no call (fails at every call), `4194304` no jump with arguments reaches `o2`, `8388608` none
reaches `a0`. -/
def ihB (hm : Nat) (V : List (Nat × List Nat)) (R0 : Nat) (g : Comp.Gen TM) (a0 o1 o2 : Nat) : Bool :=
  if g.drop then true else
  let a := mkBlk (Formalization.Compiler.TreapMap.tap g.blocks)
  match getB a a0 with
  | Option.none => true
  | some b => match b.fin with
    | Termin.hop t =>
      if !b.par.isEmpty then true else
      let va := vArr a.size (virtOps a ++ V)
      let r1 := reachFrom a o1
      let rt := reachFrom a t.there
      let jr := (blocks a).flatMap fun (_, bb) => (Opt.getJmps bb.fin).filterMap fun j =>
        let rs := Opt.jmpRegs j
        if rs.isEmpty then Option.none else some (rs, reachFrom a j.there)
      (hm &&& 8192 == 0 || !(r1.getD a0 false)) &&
      (hm &&& 16384 == 0 || (!(rt.getD a0 false) && !(rt.getD o2 false))) &&
      (hm &&& 32768 == 0 || jr.all fun (rs, rch) => !(rch.getD a0 false) || safeAt a va rs r1) &&
      (hm &&& 65536 == 0 || jr.all fun (rs, rch) => !(rch.getD o2 false) || safeAt a va rs rt) &&
      (hm &&& 131072 == 0 || (getB a o2).isNone) &&
      (hm &&& 262144 == 0 || (List.range a.size).all fun z => !(r1.getD z false) ||
        ((va.getD z [] ++ (match getB a z with | Option.none => [] | some bz => bz.par)).all fun r =>
          (va.getD a0 []).contains r || R0 ≤ r)) &&
      (hm &&& 524288 == 0 || dpvA a va) &&
      (hm &&& 2097152 == 0) &&
      (hm &&& 4194304 == 0 || !(jr.any fun (_, rch) => rch.getD o2 false)) &&
      (hm &&& 8388608 == 0 || !(jr.any fun (_, rch) => rch.getD a0 false)) &&
      (hm &&& 1048576 == 0 || match (insertHop a0 o1 o2 : CM TM Unit) g with
        | Option.none => true
        | some (_, g') =>
          let a' := mkBlk (Formalization.Compiler.TreapMap.tap g'.blocks)
          dpvA a' (vArr a'.size (virtOps a' ++ V)))
    | _ => true

def ihook (hm : Nat) (V : List (Nat × List Nat)) (R0 : Nat) (a0 o1 o2 : Nat) : CM TM Unit := fun g =>
  if ihB hm V R0 g a0 o1 o2 then some ((), g) else Option.none

mutual
/-- `forkLoop` with `ihook` before each `insertHop`. -/
def forkLoopH (hm : Nat) (V : List (Nat × List Nat)) (R0 : Nat) (rc : Nat) :
    Lazy LS → Nat → Nat → Nat → CM TM (Lazy LS × Lazy LS)
  | mk sur fk bd, o, o0, o1 => do
    let (s0, s1) ← forkSure sur o o0 o1
    let (f0, f1) ← forkForksH hm V R0 rc fk
    let (b0, b1) ← forkBondsH hm V R0 rc bd
    pure (mk s0 f0 b0, mk s1 f1 b1)

def forkForksH (hm : Nat) (V : List (Nat × List Nat)) (R0 : Nat) (rc : Nat) :
    List ((Nat × Lazy LS) × (Nat × Lazy LS)) →
    CM TM (List ((Nat × Lazy LS) × (Nat × Lazy LS)) × List ((Nat × Lazy LS) × (Nat × Lazy LS)))
  | [] => pure ([], [])
  | ((oy, y), (on, n)) :: rest => do
    let o0ky ← oo
    let o1ky ← oo
    let o0kn ← oo
    let o1kn ← oo
    let oi2y ← oo
    let oi2n ← oo
    copyTag oy [o0ky, o1ky]
    copyTag on [o0kn, o1kn]
    let (ly0, ly1) ← forkLoopH hm V R0 rc y oi2y o0ky o1ky
    let (ln0, ln1) ← forkLoopH hm V R0 rc n oi2n o0kn o1kn
    let py ← proxy rc oy
    let pn ← proxy rc on
    let oi1y ← emit ⟨[], [], Termin.brz py (jmp0 o0ky) (jmp0 o1ky)⟩
    let oi1n ← emit ⟨[], [], Termin.brz pn (jmp0 o0kn) (jmp0 o1kn)⟩
    ihook hm V R0 oy oi1y oi2y
    insertHop oy oi1y oi2y
    ihook hm V R0 on oi1n oi2n
    insertHop on oi1n oi2n
    let (r0, r1) ← forkForksH hm V R0 rc rest
    pure ((((o0ky, ly0), (o0kn, ln0)) :: r0), (((o1ky, ly1), (o1kn, ln1)) :: r1))

def forkBondsH (hm : Nat) (V : List (Nat × List Nat)) (R0 : Nat) (rc : Nat) :
    List (Nat × Lazy LS) → CM TM (List (Nat × Lazy LS) × List (Nat × Lazy LS))
  | [] => pure ([], [])
  | (ob, lb) :: rest => do
    let o0k ← oo
    let o1k ← oo
    let oi2 ← oo
    copyTag ob [o0k, o1k]
    let (l0, l1) ← forkLoopH hm V R0 rc lb oi2 o0k o1k
    let p ← proxy rc ob
    let oi1 ← emit ⟨[], [], Termin.brz p (jmp0 o0k) (jmp0 o1k)⟩
    ihook hm V R0 ob oi1 oi2
    insertHop ob oi1 oi2
    let (r0, r1) ← forkBondsH hm V R0 rc rest
    pure (((o0k, l0) :: r0), ((o1k, l1) :: r1))
end

/-- `forkL` through `forkLoopH`, with `V`: the goal's tree, the soft calls, and the two trees the fork
returns (a dry run of `forkL` from the same state). -/
def forkLH (hm : Nat) (nex : NextL LS) (rc : Nat) : CMS TM (NextL LS × NextL LS) := fun s =>
  let VF := match (forkL nex rc : CM TM _) s.g with
    | some ((g0, g1), _) => virtTree g0.laz g0.th.there ++ virtTree g1.laz g1.th.there
    | Option.none => []
  let V := virtTree nex.laz nex.th.there ++ virtSoft (Formalization.Compiler.TreapMap.tap s.soft) ++ VF
  liftS (do
    let o0 ← oo
    let o1 ← oo
    if nex.th.args ≠ [] then fun _ => Option.none else do
    let (l0, l1) ← forkLoopH hm V s.g.re rc nex.laz nex.th.there o0 o1
    pure (⟨l0, jmp0 o0⟩, ⟨l1, jmp0 o1⟩)) s

/-- `sixNextForkCS` with `hook` before `sect`. -/
def sixForkH (hm : Nat) (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let rCond ← liftS re
  let (g0, g1) ← forkLH hm ⟨laz, th⟩ rCond
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let bo1 ← getBo
  let nex1 ← rr (CGoalL.next g1.laz g1.th) rb
  let condBetween ← liftS getCond
  let bo0 ← getBo
  let nex0 ← rq (CGoalL.next g0.laz g0.th) rb
  hook hm nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween bo1 bo0
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 g0.th.there g1.th.there rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let o ← liftS (emit ⟨[], [], Termin.brn rCond (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← lazyShutS o lazy
  let nexCond ← rp (CGoalL.next (ofSure ⟨Need.this rCond, HoonSet.empty⟩) (jmp0 o)) region
  liftS (copyL nexCond lazy)

/-- `sixNextSimpleCS` with `hook` before `sect`. -/
def sixSimpleH (hm : Nat) (cod : Bell → Option Bool) (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p : Nomm)
    (laz : Lazy LS) (th : Jmp) (region : List Nat) : CMS TM (NextL LS) := do
  let o0 ← liftS oo
  let o1 ← liftS oo
  let (s0, s1) ← liftS (forkSure laz.sure th.there o0 o1)
  let rid ← liftS idM
  let rb := rid :: region
  let condBefore ← liftS getCond
  let bo1 ← getBo
  let nex1 ← rr (CGoalL.next (ofSure s1) (jmp0 o1)) rb
  let condBetween ← liftS getCond
  let bo0 ← getBo
  let nex0 ← rq (CGoalL.next (ofSure s0) (jmp0 o0)) rb
  hook hm nex0 nex1 o0 o1 rb condBefore condBetween bo1 bo0
  let (lazy, yes, nuh) ← liftS (sect nex0 nex1 o0 o1 rb condBefore condBetween)
  let lazy ← liftS (liftO (pastFork cod lazy p))
  let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
  withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
    let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
    let lazy ← lazyShutS o lazy
    liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)

/-- `sixNextLCS` through `sixForkH` / `sixSimpleH`. -/
def sixH (hm : Nat) (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL LS → List Nat → CMS TM (NextL LS)) (p q r : Nomm) :
    Nat → Lazy LS → Jmp → List Nat → CMS TM (NextL LS)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixH hm cod snd rp rq rr p q r fuel rest th region
      liftS (copyAll nex bys)
    | some Option.none =>
      if !(noneEquivalentL (mk Sure.bunt laz.fork laz.bond)) then
        withSoft fun sf =>
        if (whole q && whole r) || thisOnly laz || lazyBig (softLess sf laz) ||
            softFork sf (unsoundQR snd q r) laz then do
          let (out, pro) ← kerfS ⟨laz, th⟩
          sixH hm cod snd rp rq rr p q r fuel (ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region
        else sixForkH hm cod rp rq rr p laz th region
      else sixSimpleH hm cod rp rq rr p laz th region

/-- `RawStRunCheck.runW` with `sixH` in its `%6` case and no wrapper. -/
def runC (hm : Nat) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) :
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
          let nex2 ← Wc hm (runC hm env snd sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.next laz th => do
          let (hed, tel, o) ← liftS (splitL ⟨laz, th⟩)
          let nexh ← liftS (pastL env.cod ⟨hed, jmp0 o⟩ q region)
          let nex2 ← Wc hm (runC hm env snd sup q) (CGoalL.next tel nexh.th) region
          let nex2 ← liftS (pastL env.cod nex2 p region)
          let nex1 ← Wc hm (runC hm env snd sup p) (CGoalL.next nexh.laz nex2.th) region
          liftS (copyL nex1 nex2.laz)
      | CGoalL.done => fun _ => Option.none
  | sup, Nomm.n0 ax, goal, region => liftS (runLC env sup (Nomm.n0 ax) goal region)
  | sup, Nomm.n1 k, goal, region =>
      match goal with
      | CGoalL.next laz th => do
          let o ← medeLS th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | g => liftS (runLC env sup (Nomm.n1 k) g region)
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then Wc hm (runC hm env snd sup p) (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                let r' ← liftS re
                let oc ← liftS (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
                Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r z o⟩)
          Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← liftS doneBlocks
          let r ← liftS re
          let oc ← liftS (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
          Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← liftS re
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
          Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← liftS re
          let arg ← liftS re
          let o' ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
          Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomLS ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← liftS re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS TM (Nat × Nat))
          let arg ← liftS re
          let o ← liftS (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
          Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
      let rp ← liftS re
      let rq ← liftS re
      let o ← (match goal with
        | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq rp rq z o⟩)
        | CGoalL.done => do
            let (o0, o1) ← liftS doneBlocks
            liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩)
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomLS ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then liftS (emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩)
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← liftS (forl r o)
                liftS (emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩) : CMS TM Nat)
      let nexq ← Wc hm (runC hm env snd sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← liftS (pastL env.cod nexq p region)
      let nexp ← Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      liftS (copyL nexp nexq.laz)
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixH hm env.cod snd (Wc hm (runC hm env snd sup p)) (Wc hm (runC hm env snd sup q))
          (Wc hm (runC hm env snd sup r)) p q r 3 laz th region
      | _ => do
          let nex1 ← Wc hm (runC hm env snd sup r) goal region
          let nex0 ← Wc hm (runC hm env snd sup q) goal region
          let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
          let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
          liftS (setTag yes region)
          liftS (setTag nuh region)
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftS (liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
          let nexCond ← Wc hm (runC hm env snd sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          withSoft fun sf => if !(lazyBig (softLess sf lazy)) then liftS (copyL nexCond lazy) else do
            let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
            let lazy ← lazyShutS o lazy
            liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← Wc hm (runC hm env snd (some p) q) goal region
      Wc hm (runC hm env snd sup p) nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← liftS (simpleNextL goal)
      let (don, rec, o) ← liftS (intoL next a)
      let nexR ← liftS (pastL env.cod ⟨rec, jmp0 o⟩ v region)
      let nexDon ← Wc hm (runC hm env snd sup v) (CGoalL.next don nexR.th) region
      let nexDon ← liftS (pastL env.cod nexDon q region)
      let nexRec ← Wc hm (runC hm env snd sup q) (CGoalL.next nexR.laz nexDon.th) region
      liftS (copyL nexRec nexDon.laz)
  | sup, Nomm.n2 p q info, goal, region =>
      callLS env (Wc hm (runC hm env snd sup p)) (Wc hm (runC hm env snd sup q)) p q info sup goal region
  | sup, Nomm.n11s tag q body, goal, region =>
      if !(hintStatic tag) then Wc hm (runC hm env snd sup q) goal region else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let epil ← liftS (emit ⟨[], [Pole.hse tag body], Termin.hop nex.th⟩)
      let nexFol ← Wc hm (runC hm env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol ← liftS (lazyBound nexFol region)
      let prol ← liftS (emit ⟨[], [Pole.hsp tag body], Termin.hop nexFol.th⟩)
      pure ⟨nexFol.laz, jmp0 prol⟩
  | sup, Nomm.n11d tag h q body, goal, region =>
      if !(hintDynamic tag) then do
        let nexFol ← Wc hm (runC hm env snd sup q) goal region
        if safeNomm h then pure nexFol else do
        let nexFol ← liftS (pastL env.cod nexFol h region)
        let nexToke ← Wc hm (runC hm env snd sup h) (CGoalL.next (ofSure Sure.bunt) nexFol.th) region
        liftS (copyL nexToke nexFol.laz)
      else do
      let nex ← liftS (simpleNextL goal)
      let nex ← liftS (pastIfL snd nex q region)
      let toke ← liftS (re)
      let epil ← liftS (emit ⟨[], [Pole.hde tag toke body], Termin.hop nex.th⟩)
      let nexFol1 ← Wc hm (runC hm env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
      let nexFol2 ← liftS (lazyBound nexFol1 region)
      let prol ← liftS (emit ⟨[], [Pole.hdp tag toke body], Termin.hop nexFol2.th⟩)
      let nexToke ← Wc hm (runC hm env snd sup h) (CGoalL.next (ofSure (lazyReg toke)) (jmp0 prol)) region
      liftS (copyL nexToke nexFol2.laz)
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
          let nexFol1 ← Wc hm (runC hm env snd sup q) (CGoalL.next nex.laz (jmp0 epil)) region
          let nexFol2 ← liftS (lazyBound nexFol1 region)
          let prol ← liftS (emit ⟨[], [match konst with
            | some n => Pole.hcp n body | Option.none => Pole.hmp b subV body], Termin.hop nexFol2.th⟩)
          let nexArg0 : NextL LS := ⟨ofSure ⟨subNed, HoonSet.empty⟩, jmp0 prol⟩
          let nexArg ← (if snd p bNed then pure nexArg0 else do
            softNew prol 2 b Option.none subNed NeedOrd.none 0 nexFol2.th.there (some (epil, body))
            softBond nexArg0 region : CMS TM (NextL LS))
          let nexTrap ← Wc hm (runC hm env snd sup p) (CGoalL.next nexArg.laz nexArg.th) region
          liftS (copyL nexTrap nexFol2.laz)
  | sup, Nomm.n12 p q, goal, region => do
      let nex ← liftS (simpleNextL goal)
      let (out, pro) ← kerfS nex
      let rPath ← liftS (re)
      let rRef ← liftS (re)
      let oSpy ← liftS (emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩)
      let nexPath ← Wc hm (runC hm env snd sup q) (CGoalL.next (ofSure (lazyReg rPath)) (jmp0 oSpy)) region
      let nexPath ← liftS (pastL env.cod nexPath p region)
      let nexRef ← Wc hm (runC hm env snd sup p) (CGoalL.next (ofSure (lazyReg rRef)) nexPath.th) region
      liftS (copyL nexRef nexPath.laz)

def nsz : Noun → Nat
  | Noun.atom _ => 1
  | Noun.cell a b => nsz a + nsz b + 1

/-- At a record: `none` when the run does not return; else whether the hooked run returns the same
jump, with the formula's size. -/
def atRecC (hm : Nat) (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) :
    Option (Bool × Nat) :=
  match decode r with
  | Option.none => Option.none
  | some d =>
    let e := env r d
    match runLCS2 (S := LS) (Map := TM) e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => Option.none
    | some x =>
      let y := runC hm e snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0)
      some (y.isSome && (y.map (·.1.th)) == some x.1.th, nsz d.nm.toNoun)

/-- Per set: records, runs that return, runs whose hooked run fails, the smallest failing sizes. -/
def tallyC (hm : Nat) (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    Nat × Nat × Nat × List Nat :=
  let xs := rs.filterMap fun g => atRecC hm (env g) snd g.d
  let bad := xs.filter fun x => !x.1
  (rs.length, xs.length, bad.length, ((bad.map (·.2)).mergeSort).take 3)

def allC (hm : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyC hm Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyC hm Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyC hm Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

/-- `allC` on every `k`-th record of each set (the slices the guards below keep; `allC` at every mode on all
483 records, 135 s, is in `tools/sweeps/DownParCondCheck.lean`, track T5, 2026-12-07; last run: all same). -/
def allCS (k hm : Nat) : List (Nat × Nat × Nat × List Nat) :=
  [tallyC hm (Sweep.stride k Formalization.SkaModel.SccLoop.HintRegCheck.regs) Formalization.SkaModel.SccLoop.HintRegCheck.envG
     Formalization.SkaModel.SccLoop.HintRegCheck.snd,
   tallyC hm (Sweep.stride k Formalization.SkaModel.SccLoop.HintSoftCheck.regs) Formalization.SkaModel.SccLoop.HintSoftCheck.envG
     Formalization.SkaModel.SccLoop.HintSoftCheck.snd,
   tallyC hm (Sweep.stride k Formalization.SkaModel.SccLoop.HintSoftCheck.regsM) Formalization.SkaModel.SccLoop.HintSoftCheck.envM
     Formalization.SkaModel.SccLoop.HintSoftCheck.sndM]

-- the copy computes what `runLCS2` computes
#guard allCS 8 0 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
-- `+sect` threads something at 0 / 9 / 2 records (so the checks below say something there)
-- (on all 483: `allC 32 = [(257, 257, 0, []), (171, 171, 9, [517, 517, 517]), (55, 55, 2, [2289, 2289])]`)
#guard allCS 8 32 = [(33, 33, 0, []), (22, 22, 3, [517, 549, 1307]), (7, 7, 0, [])]
-- THE CHECK of aim 1: `CondSite`, `SectCondOK`, the readings, the labels, at every `+sect`; the run
-- clause at every sub-run: NOTHING FAILS
#guard allCS 8 (1 + 2 + 4 + 8 + 16 + 64 + 128 + 256 + 512) = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
-- (track C8) the body frame at every sub-run: blocks at old labels off the goal's entries keep
-- their bodies up to ops put in front: NOTHING FAILS
#guard allCS 8 1024 = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
-- THE CHECK of aim 3: the region facts, C2's form, `DPV` before and after, at every `+insert-hop`
#guard allCS 8 (8192 + 16384 + 32768 + 65536 + 131072 + 262144 + 524288 + 1048576) = [(33, 33, 0, []), (22, 22, 0, []), (7, 7, 0, [])]
-- the records with a `+insert-hop`, with a jump with arguments reaching `o2`, reaching `a`
-- (on all 483: `allC 2097152 = [(257, 257, 0, []), (171, 171, 9, [517, 517, 517]), (55, 55, 5, [2289, 2289, 3681])]`)
#guard allCS 8 2097152 = [(33, 33, 0, []), (22, 22, 3, [517, 549, 1307]), (7, 7, 0, [])]
-- (on all 483: `allC 4194304 = [(257, 257, 0, []), (171, 171, 9, [517, 517, 517]), (55, 55, 5, [2289, 2289, 3681])]`)
#guard allCS 8 4194304 = [(33, 33, 0, []), (22, 22, 3, [517, 549, 1307]), (7, 7, 0, [])]
-- (on all 483: `allC 8388608 = [(257, 257, 0, []), (171, 171, 3, [1307, 1307, 1307]), (55, 55, 3, [3681, 3823, 3823])]`)
#guard allCS 8 8388608 = [(33, 33, 0, []), (22, 22, 1, [1307]), (7, 7, 0, [])]

end Formalization.SkaModel.Raw.DownParCondCheck
