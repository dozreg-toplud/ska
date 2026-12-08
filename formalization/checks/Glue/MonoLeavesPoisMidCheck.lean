import checks.Glue.MonoLeavesPoisCtxCheck

/-! # `PoisCtx` at the INTERMEDIATE states of the hinted run, EXECUTED (track H10, 2026-12-09, TEST ONLY)

H9 reduced `PoisEnd` to `PoisCtxRaw` (`Glue/EntryPoisCtx.lean`): a static annotation `PoisCtx` of the
unproxied view at the state the top `+kerf` leaves.  A proof by a run invariant needs the annotation at
every state the run passes, read BACKWARD: `ctx o` is the facts block `o` NEEDS at entry (its
precondition), and an entry that no jump reaches yet needs only the facts that the branches enclosing it
will give (`(rCond, side)` of every enclosing `%6` of `+fork`, `sixNextForkC`: the `brn rCond` comes after
the branches).  This file tests that candidate invariant:

* `runT` is the text of `runLCM` (`CompRunLCM.lean`, so `runLCH` on these hint-free nomms) with every
  recursive run wrapped by `snapW`, which logs, at the END of the sub-run, the unproxied view of the
  CURRENT state (`cond` of that moment), the entry the sub-run returned, and the sides of the enclosing
  branches (`(rid, side)`: `rq` is the yes side, `rr` the no side of `sixNextLC`).  The log lives in a
  map type `LM` (`FM` with a log), so `sixNextLC` and the other arms run unchanged.  `snapP` (the test of a
  `%6` of `+fork`) records `rid ↦ rCond` from the `brn` its goal enters.  `#guard`: the final blocks and
  `cond` of `runT` are those of `runLCM`.
* `checkSnap`: at a snapshot, the entries (blocks no jump of the view reaches) start the least
  certificate with their requirement (the snapshot's own entry: its region's facts; an older entry: the
  facts of the snapshot that returned it; any other: none); `annot` / `verify` (`MonoLeavesPoisCtxCheck`)
  give the candidates and decide every local field of `PoisCtx` at every block.  Columns: `[an entry's
  ctx not within its requirement, ~ argument with no guard, ctx not derived, a guard that fails a read
  or an edge, a least state not covered]`.

RESULTS (scratch run `formalization-keep/scratch-2026-12-08/track-h2/h10/Full.lean`, 32 minutes; the guards
below take `nm1`, 9 and 18 family nomms): `same` everywhere; `tallyM false` at every 4th nomm of `famA` (96
nomms, 1056 snapshots, 192 with a `~`), `famD` (54, 918, 104), `famE` (48, 816, 192) and `tallyM true` at
every 8th of the three (99, 1395, 244): every column `0`.  So the annotation exists at every snapshot with
the requirements and also WITHOUT them (every `~` and its `brn` are emitted inside one `sixNextForkC`, and
the re-test facts come from `brz` edges already in the view).  Not vacuous: with no guards, exactly the
snapshots with a `~` fail.  `tallyK` (`PoisCtxKerf`): `0` at `nm1` and at all 792 nomms. -/

namespace Formalization.SkaModel.Glue.MonoLeavesPoisMidCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck

/-- A snapshot at the end of a sub-run: the unproxied view of the current state, the entry the sub-run
returned, its region, and the sides of the enclosing branches. -/
structure Snap where
  view : List (Nat × Blob)
  entry : Nat
  region : List Nat
  stk : List (Nat × Bool)
  /-- The branch side (`some true`: the yes branch), the goal's target, `cond` at the start, the end state
  (track H12, for `MonoLeavesPoisSectCheck`). -/
  side : Option Bool := Option.none
  tgt : Nat := 0
  cond0 : FM (Nat × List Nat) := HoonMap.empty
  gEnd : Option (Comp.Gen FM) := Option.none

/-- `FM` with the log of snapshots, the stack of branch sides, and `rid ↦ rCond` (only the block map's
copies are read). -/
structure LM (ν : Type) where
  m : FM ν
  log : List Snap
  stk : List (Nat × Bool)
  rids : List (Nat × Nat)

instance : HoonMap LM where
  empty := ⟨HoonMap.empty, [], [], []⟩
  get x k := HoonMap.get x.m k
  put x k v := { x with m := HoonMap.put x.m k v }
  del x k := { x with m := HoonMap.del x.m k }
  toNoun f x := HoonMap.toNoun f x.m
  get_empty k := HoonMap.get_empty (Map := FM) k
  get_put x k v k' := HoonMap.get_put x.m k v k'
  get_del x k k' := HoonMap.get_del x.m k k'
  toNoun_empty f := HoonMap.toNoun_empty (Map := FM) f

instance : HoonMapKeys LM where
  keys x := HoonMapKeys.keys x.m
  mem_keys x k := HoonMapKeys.mem_keys x.m k

/-- The unproxied view of the current blocks (the current `cond`). -/
def viewNow (g : Comp.Gen LM) : List (Nat × Blob) :=
  let f := fun r => if hasProxies g.cond then unproxy g.cond r else r
  (Raw.blocksOf g.blocks.m).map fun (k, b) => (k, renBlob f b)

/-- A sub-run, logged at its end (`side`: a branch of a `%6` of `+fork`, pushed while it runs). -/
def snapW (side : Option Bool) (r : CGoalL LS → List Nat → CM LM (NextL LS)) (goal : CGoalL LS)
    (region : List Nat) : CM LM (NextL LS) := fun g =>
  let g := match side, region with
    | some b, rid :: _ => { g with blocks := { g.blocks with stk := (rid, b) :: g.blocks.stk } }
    | _, _ => g
  let tgt := match goal with | CGoalL.next _ th => th.there | _ => 0
  (r goal region g).map fun (nex, g') =>
    let gE : Comp.Gen FM := ⟨g'.re, g'.bo, g'.id, g'.drop, g'.blocks.m, g'.tags.m, g'.cond.m⟩
    let sn : Snap := Snap.mk (viewNow g') nex.th.there region g'.blocks.stk side tgt g.cond.m (some gE)
    let stk := match side, region with | some _, _ :: _ => g'.blocks.stk.drop 1 | _, _ => g'.blocks.stk
    (nex, { g' with blocks := { g'.blocks with log := sn :: g'.blocks.log, stk := stk } })

/-- The test of a `%6`: when its goal enters a `brn s` whose yes block is tagged `rid :: _`, record
`rid ↦ s`. -/
def snapP (r : CGoalL LS → List Nat → CM LM (NextL LS)) (goal : CGoalL LS) (region : List Nat) :
    CM LM (NextL LS) := fun g =>
  let e : Option (Nat × Nat) := match goal with
    | CGoalL.next _ th => match (HoonMap.get g.blocks th.there).map (·.fin) with
      | some (Termin.brn s z _) => match HoonMap.get g.tags z.there with
        | some (rid :: _) => some (rid, s)
        | _ => Option.none
      | _ => Option.none
    | _ => Option.none
  let g := match e with
    | some e => { g with blocks := { g.blocks with rids := e :: g.blocks.rids } }
    | Option.none => g
  snapW Option.none r goal region g

open Lazy in
/-- `runLCM` with every recursive run logged (the text of `CompRunLCM.lean`). -/
def runT (env : CallEnv) (mono : Bool) : Option Nomm → Nomm → CGoalL LS → List Nat → CM LM (NextL LS)
  | sup, Nomm.cons p q, goal, region => do
      let goal ← (match goal with
        | CGoalL.done => do
            let r ← re
            let o ← emit ⟨[], [], Termin.don r⟩
            pure (CGoalL.next (ofSure (lazyReg r)) (jmp0 o))
        | g => pure g : CM LM (CGoalL LS))
      match goal with
      | CGoalL.pick _ _ => do
          let o ← emit ⟨[], [], Termin.bom Option.none⟩
          let nex2 ← snapW none (runT env mono sup q) (CGoalL.next (ofSure Sure.bunt) (jmp0 o)) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← snapW none (runT env mono sup p) (CGoalL.next (ofSure Sure.bunt) nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.next laz th => do
          let (hed, tel, o) ← splitL ⟨laz, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q region
          let nex2 ← snapW none (runT env mono sup q) (CGoalL.next tel nexh.th) region
          let nex2 ← pastL env.cod nex2 p region
          let nex1 ← snapW none (runT env mono sup p) (CGoalL.next nexh.laz nex2.th) region
          copyL nex1 nex2.laz
      | CGoalL.done => fun _ => Option.none
  | _, Nomm.n0 ax, goal, _ =>
      if ax = 0 then bombL (match goal with | CGoalL.next _ th => some th.there | _ => Option.none)
      else do
        let nex ← simpleNextL goal
        if ax = 1 then pure nex else
        match fromL ax nex.laz with
        | some laz => pure ⟨laz, nex.th⟩
        | Option.none => fun _ => Option.none
  | _, Nomm.n1 k, goal, _ =>
      match goal with
      | CGoalL.done => do
          let r ← re
          let o ← emit ⟨[], [Pole.imm k r], Termin.don r⟩
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
      | CGoalL.pick z o =>
          if k = A 0 then pure ⟨ofSure Sure.bunt, z⟩
          else if k = A 1 then pure ⟨ofSure Sure.bunt, o⟩
          else bombL Option.none
      | CGoalL.next laz th => do
          let o ← medeL th k laz
          pure ⟨ofSure Sure.bunt, jmp0 o⟩
  | sup, Nomm.n3 p, goal, region =>
      match goal with
      | CGoalL.next laz th =>
          if noneEquivalentL laz then snapW none (runT env mono sup p) (CGoalL.next laz th) region else do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none => fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                let r' ← re
                let oc ← emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩
                snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg r')) (jmp0 oc)) region
      | CGoalL.pick z o => do
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r z o⟩
          snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
      | CGoalL.done => do
          let (o0, o1) ← doneBlocks
          let r ← re
          let oc ← emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩
          snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg r)) (jmp0 oc)) region
  | sup, Nomm.n4 p, goal, region =>
      match goal with
      | CGoalL.done => do
          let pro ← re
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩
          snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
      | CGoalL.pick z o => do
          let pro ← re
          let arg ← re
          let o' ← emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩
          snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o')) region
      | CGoalL.next laz th => do
          let a ← collapseLazyAtomL ⟨laz, th⟩
          let (pro, th') ← (match a with
            | some x => pure x
            | Option.none => do
                let r ← re
                if th.args = [] then pure (r, th.there) else fun _ => Option.none : CM LM (Nat × Nat))
          let arg ← re
          let o ← emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩
          snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg arg)) (jmp0 o)) region
  | sup, Nomm.n5 p q, goal, region => do
      let rp ← re
      let rq ← re
      let o ← (match goal with
        | CGoalL.pick z o => emit ⟨[], [], Termin.eqq rp rq z o⟩
        | CGoalL.done => do
            let (o0, o1) ← doneBlocks
            emit ⟨[], [], Termin.eqq rp rq (jmp0 o0) (jmp0 o1)⟩
        | CGoalL.next laz th => do
            let a ← collapseLazyAtomL ⟨laz, th⟩
            match a with
            | Option.none =>
                if th.args = [] then emit ⟨[], [Pole.equ rp rq], Termin.hop (jmp0 th.there)⟩
                else fun _ => Option.none
            | some (r, o) => do
                let (z, o') ← forl r o
                emit ⟨[], [], Termin.eqq rp rq (jmp0 z) (jmp0 o')⟩ : CM LM Nat)
      let nexq ← snapW none (runT env mono sup q) (CGoalL.next (ofSure (lazyReg rq)) (jmp0 o)) region
      let nexq ← pastL env.cod nexq p region
      let nexp ← snapW none (runT env mono sup p) (CGoalL.next (ofSure (lazyReg rp)) nexq.th) region
      copyL nexp nexq.laz
  | sup, Nomm.n6 p q r, goal, region =>
      match goal with
      | CGoalL.next laz th => sixNextLC env.cod (snapP (runT env mono sup p)) (snapW (some true) (runT env mono sup q)) (snapW (some false) (runT env mono sup r)) p q r 3 laz th region
      | _ => do
          let nex1 ← snapW none (runT env mono sup r) goal region
          let nex0 ← snapW none (runT env mono sup q) goal region
          let yes ← emit ⟨[], [], Termin.hop nex0.th⟩
          let nuh ← emit ⟨[], [], Termin.hop nex1.th⟩
          setTag yes region
          setTag nuh region
          if nex0.th.args ≠ [] then fun _ => Option.none else
          if nex1.th.args ≠ [] then fun _ => Option.none else
          let lazy ← liftO (pastFork env.cod (mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p)
          let nexCond ← snapW none (runT env mono sup p) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
          if !(lazyBig (softLess noSoft lazy)) then copyL nexCond lazy else do
            let o ← emit ⟨[], [], Termin.hop nexCond.th⟩
            let lazy ← lazyShut o lazy
            copyL ⟨nexCond.laz, jmp0 o⟩ lazy
  | sup, Nomm.n7 p q, goal, region => do
      let nex ← snapW none (runT env mono (some p) q) goal region
      snapW none (runT env mono sup p) nex.goal region
  | sup, Nomm.n10 a v q, goal, region => do
      let next ← simpleNextL goal
      let (don, rec, o) ← intoL next a
      let nexR ← pastL env.cod ⟨rec, jmp0 o⟩ v region
      let nexDon ← snapW none (runT env mono sup v) (CGoalL.next don nexR.th) region
      let nexDon ← pastL env.cod nexDon q region
      let nexRec ← snapW none (runT env mono sup q) (CGoalL.next nexR.laz nexDon.th) region
      copyL nexRec nexDon.laz
  | sup, Nomm.n2 p q info, goal, region =>
      callLM env mono (snapW none (runT env mono sup p)) (snapW none (runT env mono sup q)) p q info sup goal region
  | _, _, _, _ => fun _ => Option.none

/-- The run from `gen0` under `%done` (as `stateOf`). -/
def runOf (nm : Nomm) : Option (NextL LS × Comp.Gen LM) := runT envD true Option.none nm CGoalL.done [] gen0

def condL (m : FM (Nat × List Nat)) : List (Nat × Nat × List Nat) :=
  (m.ks.eraseDups).filterMap fun k => (m.f k).map fun v => (k, v)

/-- The final blocks and `cond` of `runT` are those of `runLCM`. -/
def same (nm : Nomm) : Bool :=
  match runOf nm, runLCM (S := LS) (Map := FM) envD true Option.none nm CGoalL.done [] gen0 with
  | some (_, g), some (_, g') => Raw.blocksOf g.blocks.m == Raw.blocksOf g'.blocks && condL g.cond.m == condL g'.cond
  | _, _ => false

/-- The requirement of a stack of sides: `(rCond, side)` of each `%6` of `+fork`. -/
def reqOf (rids : List (Nat × Nat)) (stk : List (Nat × Bool)) : FactsL :=
  normF (stk.filterMap fun (rid, b) => (rids.lookup rid).map fun s => (s, b))

/-- The blocks no jump of the view reaches. -/
def indeg0 (bl : List (Nat × Blob)) : List Nat :=
  let tg := bl.flatMap fun (_, b) => (Opt.getJmps b.fin).map (·.there)
  (bl.map (·.1)).filter fun o => !tg.contains o

/-- The candidate annotation at a snapshot (`older`: the snapshots before it, newest first): the entries
(blocks no jump reaches) with their requirements, the least states, `ctx` and the guards. -/
def annSnap (rids : List (Nat × Nat)) (older : List Snap) (sn : Snap) :
    List Nat × (Nat → FactsL) × List St × List (Nat × FactsL) × GMap :=
  let bl := sn.view
  let req := fun e => if e == sn.entry then reqOf rids sn.stk else
    match older.find? (·.entry == e) with
    | some s => reqOf rids s.stk
    | Option.none => []
  let ents := indeg0 bl
  let sts := states.go bl (bl.length * 64 + 64) (ents.map fun e => (e, req e, [])) []
  let (ctxs, G) := annot bl sts
  (ents, req, sts, ctxs, G)

/-- One snapshot (`older`: the snapshots before it, newest first). -/
def checkSnap (rids : List (Nat × Nat)) (older : List Snap) (sn : Snap) : List Nat :=
  let bl := sn.view
  let (ents, req, sts, ctxs, G) := annSnap rids older sn
  let ctx := fun o => (ctxs.lookup o).getD []
  let entBad := ents.countP fun e => !((ctx e).all fun (t, v) => getF (req e) t == some v)
  let noG := (verify bl sts ctxs {}).getD 1 0
  entBad :: (verify bl sts ctxs G).drop 1 ++ [if noG != 0 then 1 else 0]

def checkLog (rids : List (Nat × Nat)) : List Snap → List (List Nat)
  | [] => []
  | s :: rest => checkSnap rids rest s :: checkLog rids rest

/-- `[snapshots, snapshots with a ~, then each column of `checkSnap` counted in snapshots]`, or `[]` when
the run fails. -/
def tallyNm (useReq : Bool) (nm : Nomm) : List Nat :=
  match runOf nm with
  | Option.none => []
  | some (_, g) =>
    let rs := checkLog (if useReq then g.blocks.rids else []) g.blocks.log
    [rs.length, g.blocks.log.countP (fun s => poisonL s.view),
      g.blocks.log.countP (fun s => !(reqOf g.blocks.rids s.stk).isEmpty)] ++
      (List.range 6).map fun i => rs.countP fun r => r.getD i 0 != 0

/-- Summed over nomms: `[nomms, runs failed, not same, snapshots, with a ~, columns...]`. -/
def tallyM (useReq : Bool) (nms : List Nomm) : List Nat :=
  let ts := nms.map (tallyNm useReq)
  let sum := fun i => (ts.map fun t => t.getD i 0).foldl (· + ·) 0
  [nms.length, ts.countP (·.isEmpty), nms.countP (!same ·)] ++ (List.range 9).map sum



open Formalization.SkaModel.Glue.MonoLeavesPoisMidCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck

/-- The state the top `+kerf` leaves (`runLCM envD true ~`, as `stateOf`), unproxied, NOT relabeled, and its
entry `o` (`PoisCtxKerf`'s view). -/
def kerfView (nm : Nomm) : Option (List (Nat × Blob) × Nat) :=
  (runLCM (S := LS) (Map := FM) envD true Option.none nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).map fun ((o, _), g2) =>
      let f := fun r => if hasProxies g2.cond then unproxy g2.cond r else r
      ((Raw.blocksOf g2.blocks).map fun (k, b) => (k, renBlob f b), o)

/-- `PoisCtxKerf` decided: `[a jump to 0, ctx at o, ~ argument with no guard, ctx not derived, a guard
that fails a read or an edge, a least state not covered]`. -/
def checkKerf (bl : List (Nat × Blob)) (o : Nat) : List Nat :=
  let sts := states bl o
  let (ctxs, G) := annot bl sts
  let j0 := bl.countP fun (_, b) => (Opt.getJmps b.fin).any (·.there == 0)
  [j0, if ((ctxs.lookup o).getD []).isEmpty then 0 else 1] ++ (verify bl sts ctxs G).drop 1

/-- `[nomms, no view, then each column of `checkKerf` counted in nomms]`. -/
def tallyK (nms : List Nomm) : List Nat :=
  let vs := nms.map kerfView
  let rs := (vs.filterMap id).map fun (bl, o) => checkKerf bl o
  [vs.length, vs.countP (·.isNone)] ++ (List.range 6).map fun i => rs.countP fun r => r.getD i 0 != 0

end Formalization.SkaModel.Glue.MonoLeavesPoisMidCheck

open Formalization.SkaModel.Glue.MonoLeavesPoisMidCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck

-- `[nomms, runs failed, not same, snapshots, with a ~, with a requirement, entry, ~ unguarded, ctx, gd, cover,
-- fails with no guards]`: every column of `checkSnap` is `0`, with the requirements (`true`) and without (`false`)
#guard tallyM true [nm1] == [1, 0, 0, 11, 2, 5, 0, 0, 0, 0, 0, 2]
#guard tallyM false [nm1] == [1, 0, 0, 11, 2, 5, 0, 0, 0, 0, 0, 2]
#guard tallyM false (every 128 famA ++ every 72 famD ++ every 64 famE) == [9, 0, 0, 135, 24, 63, 0, 0, 0, 0, 0, 24]
-- `PoisCtxKerf`: `[nomms, no view, a jump to 0, ctx at o, ~ unguarded, ctx, gd, cover]`
#guard tallyK [nm1] == [1, 0, 0, 0, 0, 0, 0, 0]
#guard tallyK (every 64 famA ++ every 36 famD ++ every 32 famE) == [18, 0, 0, 0, 0, 0, 0, 0]
