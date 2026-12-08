import checks.Glue.MonoLeavesTopKerfCheck
import Std.Data.HashMap

/-! # The static poison annotation `PoisCtx` of `PoisEnd`'s view, EXECUTED (track H9, 2026-12-09, TEST ONLY)

`PoisCtxEnd` (`Glue/EntryPoisCtx.lean`) asks, at the state the top `+kerf` leaves at the hinted no-ring
run, a static annotation `PoisCtx bl ctx gd` of `PoisEnd`'s view `bl` (`MonoLeavesTopKerfCheck.stateOf`):
facts `ctx o` that hold at every entry of block `o` and guards `gd o q` (facts one of which holds when `q`
may hold `~` at the entry of `o`), with local conditions only (`poisAnn_of_ctx` gives the certificate).
`verify` below decides those conditions for given `ctx` and `gd`, at EVERY block of the view (reached
or not); `annot` computes the candidates from the least certificate (`explore true`'s states): `ctx o`
the greatest facts below the states' common facts that every edge into `o` the facts allow derives
(`ctxGfp`), `gd o q` the greatest sets of the facts the states tell that keep every read of a register
`q` reaches clashing with the block's facts and pass along every such edge (`gfp`).

`viewRaw` is `PoisCtxRaw`'s view (no input renaming).

RESULTS (`[ctx at 0, ~ argument with no guard, ctx not derived, a guard that fails a read or an edge,
a least state not covered]`, each counted in views): at `nm1` and at all 792 nomms of `famA` (384),
`famD` (216), `famE` (192) every column is `0`: `PoisCtxEnd` holds there (all 792 in the one-off scratch
run `formalization-keep/scratch-2026-12-08/track-h2/h9/Full.lean`, about 12 minutes; the guards below take
every 32nd / 18th / 16th nomm, and `viewRaw` at `nm1` and every 64th of `famE`, about 45 s).  Not vacuous: on `nm1`'s view
the guards are needed (`gd` empty fails), and the guard universe must be every possibly poisoned
register at every block (with `gd o q` only where `q` is poisoned in a least state, all of `famE` fails:
a guard of a join parameter that a fork end passes on must ride edges that no least state takes). -/

namespace Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck Formalization.SkaModel.Glue.MonoLeavesTopKerfCheck

abbrev St := Nat × FactsL × List Nat

/-- `edgeOuts` (`Glue/Entry.lean`). -/
def edgeOutsL : Termin → List (Jmp × Option (Nat × Bool))
  | Termin.brn s z o => [(z, some (s, true)), (o, some (s, false))]
  | Termin.brz s z o => [(z, some (s, true)), (o, some (s, false))]
  | f => (Opt.getJmps f).map fun j => (j, Option.none)

/-- The least certificate's states (`explore true`, returning the states). -/
def states (bl : List (Nat × Blob)) (start : Nat) : List St :=
  go (bl.length * 64 + 64) [(start, [], [])] []
where
  go : Nat → List St → List St → List St
  | 0, _, seen => seen
  | _, [], seen => seen
  | f + 1, (o, F, P) :: rest, seen =>
    if seen.contains (o, F, P) then go f rest seen else
    let seen := (o, F, P) :: seen
    match bl.lookup o with
    | Option.none => go f rest seen
    | some b =>
      let (_, F1, P1) := bodyWalk b.body F P
      let nexts := (edges true b.fin F1).filterMap fun (j, fact) =>
        match bl.lookup j.there with
        | Option.none => Option.none
        | some bt =>
          let F2 := match fact with | some (s, v) => setF F1 s v | Option.none => F1
          let (F3, P3) := passA bt.par j.args F2 P1
          some (j.there, normF F3, normP P3)
      go f (nexts ++ rest) seen

/-- The facts common to the states at `o`. -/
def ctxOf (sts : List St) (o : Nat) : FactsL :=
  match (sts.filter (·.1 == o)).map (·.2.1) with
  | [] => []
  | F :: rest => F.filter fun (r, b) => rest.all fun F' => getF F' r == some b

/-- The registers `r` with `poisAt body (· = q) i r`. -/
def trace (body : List Pole) (q : Nat) (i : Nat) : List Nat :=
  (body.take i).foldl (fun S p => match Opt.aliasDst p with
    | Option.none => S
    | some d => match p with
      | Pole.mov s _ => if S.contains s then (if S.contains d then S else d :: S) else S.erase d
      | _ => S.erase d) [q]

/-- `factAt body body.length`. -/
def killBody (body : List Pole) (F : FactsL) : FactsL :=
  body.foldl (fun F p => match Opt.aliasDst p with | some d => killF F d | Option.none => F) F

/-- `PassFactS`. -/
def passFS (F : FactsL) (par : List Nat) (args : List (Option Nat)) (t : Nat) (v : Bool) : Bool :=
  if !par.contains t then getF F t == some v else
  let es := (par.zip args).filter (·.1 == t)
  !es.isEmpty && es.all fun (_, a) => match a with | some s => getF F s == some v | Option.none => false

/-- `Consistent`. -/
def consis (F : FactsL) (bo : Option (Nat × Bool)) : Bool :=
  match bo with | some (s, b) => getF F s != some (!b) | Option.none => true

/-- `addFact`. -/
def addF (F : FactsL) (bo : Option (Nat × Bool)) : FactsL :=
  match bo with | some (s, b) => setF F s b | Option.none => F

abbrev GMap := Std.HashMap (Nat × Nat) (List (Nat × Bool))

def gget (G : GMap) (o q : Nat) : List (Nat × Bool) := G.getD (o, q) []

/-- `PoisCtx.body` and `.fin` at a guard `(t, v)` of `q` at `o`. -/
def readClash (bl : List (Nat × Blob)) (ctx : Nat → FactsL) (o q t : Nat) (v : Bool) : Bool :=
  match bl.lookup o with
  | Option.none => true
  | some b =>
    let bad := (List.range b.body.length).any (fun i => match b.body[i]? with
      | some p => (Path.poleReads (A 1) p).any fun r => (trace b.body q i).contains r
      | Option.none => false) ||
      (Path.finReads b.fin).any fun r => (trace b.body q b.body.length).contains r
    !bad || getF (ctx o) t == some (!v)

/-- `PoisCtx.edgeGuard` at a guard `(t, v)` of `q` at `o`. -/
def transportOK (bl : List (Nat × Blob)) (ctx : Nat → FactsL) (G : GMap) (o q t : Nat) (v : Bool) : Bool :=
  match bl.lookup o with
  | Option.none => true
  | some b =>
    if getF (ctx o) t == some (!v) then true else
    let F1 := killBody b.body (setF (ctx o) t v)
    let S := trace b.body q b.body.length
    (edgeOutsL b.fin).all fun (j, bo) =>
      if !consis F1 bo then true else
      match bl.lookup j.there with
      | Option.none => true
      | some bt =>
        let F2 := addF F1 bo
        let xs := (S.filter fun x => !bt.par.contains x) ++
          ((bt.par.zip j.args).filterMap fun (x, a) => match a with
            | some r => if S.contains r then some x else Option.none
            | Option.none => Option.none)
        xs.all fun x => (gget G j.there x).any fun (t', v') => passFS F2 bt.par j.args t' v'

/-- One round of the guards' gfp (and whether it removed something). -/
def shrink (bl : List (Nat × Blob)) (ctx : Nat → FactsL) (G : GMap) : GMap × Bool :=
  G.fold (fun (acc, ch) (o, q) l =>
    let l' := l.filter fun (t, v) => readClash bl ctx o q t v && transportOK bl ctx G o q t v
    (acc.insert (o, q) l', ch || l'.length != l.length)) (G, false)

def gfp (bl : List (Nat × Blob)) (ctx : Nat → FactsL) : Nat → GMap → GMap
  | 0, G => G
  | n + 1, G => let (G', ch) := shrink bl ctx G; if !ch then G else gfp bl ctx n G'

/-- One round of the facts' gfp: drop a fact that some edge into the block the facts allow does not derive. -/
def ctxShrink (bl : List (Nat × Blob)) (C : List (Nat × FactsL)) : List (Nat × FactsL) :=
  let ctx := fun o => (C.lookup o).getD []
  C.map fun (j, Fj) => (j, Fj.filter fun (t, v) => bl.all fun (o, b) =>
      let F1 := killBody b.body (ctx o)
      (edgeOutsL b.fin).all fun (jj, bo) => if jj.there != j || !consis F1 bo then true else
        match bl.lookup j with
        | Option.none => true
        | some bt => passFS (addF F1 bo) bt.par jj.args t v)

def ctxGfp (bl : List (Nat × Blob)) : Nat → List (Nat × FactsL) → List (Nat × FactsL)
  | 0, C => C
  | n + 1, C => let C' := ctxShrink bl C; if C' == C then C else ctxGfp bl n C'

/-- The candidates `(ctx, gd)` from the least certificate's states. -/
def annot (bl : List (Nat × Blob)) (sts : List St) : List (Nat × FactsL) × GMap :=
  let labs := (sts.map (·.1)).eraseDups
  let ctxs := ctxGfp bl 400 ((bl.map (·.1)).map fun o => (o, if labs.contains o then ctxOf sts o else []))
  let ctx := fun o => (ctxs.lookup o).getD []
  let univF := (sts.flatMap (·.2.1)).eraseDups
  let univP := (sts.flatMap (·.2.2)).eraseDups
  let G0 : GMap := Std.HashMap.ofList (bl.flatMap fun (o, _) => univP.map fun q => ((o, q), univF))
  (ctxs, gfp bl ctx 400 G0)

/-- `PoisCtx bl ctx gd`, decided at every block: `[ctx at 0, ~ argument with no guard, ctx not derived,
a guard that fails a read or an edge]` (`0` each when it holds); then `[least states not covered]`. -/
def verify (bl : List (Nat × Blob)) (sts : List St) (ctxs : List (Nat × FactsL)) (G : GMap) : List Nat :=
  let ctx := fun o => (ctxs.lookup o).getD []
  let noneBad := bl.countP fun (o, b) =>
    let F1 := killBody b.body (ctx o)
    (edgeOutsL b.fin).any fun (j, bo) => consis F1 bo && match bl.lookup j.there with
      | Option.none => false
      | some bt => (bt.par.zip j.args).any fun (x, a) => a.isNone &&
          !((gget G j.there x).any fun (t', v') => passFS (addF F1 bo) bt.par j.args t' v')
  let ctxBad := bl.countP fun (o, b) =>
    let F1 := killBody b.body (ctx o)
    (edgeOutsL b.fin).any fun (j, bo) => consis F1 bo && match bl.lookup j.there with
      | Option.none => false
      | some bt => !((ctx j.there).all fun (t, v) => passFS (addF F1 bo) bt.par j.args t v)
  let gdBad := G.fold (fun n (o, q) l =>
    if l.all (fun (t, v) => readClash bl ctx o q t v && transportOK bl ctx G o q t v) then n else n + 1) 0
  let cover := sts.countP fun (o, F, P) => !(P.all fun q => (gget G o q).any fun (t, v) => getF F t == some v)
  [if (ctx 0).isEmpty then 0 else 1, noneBad, ctxBad, gdBad, cover]

def checkView (bl : List (Nat × Blob)) : List Nat :=
  let sts := states bl 0
  let (ctxs, G) := annot bl sts
  verify bl sts ctxs G

/-- The view of `PoisEnd` (`stateOf`'s). -/
def viewOf (nm : Nomm) : Option (List (Nat × Blob)) := (stateOf nm).bind (·.2)

open Formalization.SkaModel.Glue.MonoLeavesGuardCheck in
/-- `PoisCtxRaw`'s view: as `viewOf`, with the proxies read as their definitions and no input renaming. -/
def viewRaw (nm : Nomm) : Option (List (Nat × Blob)) :=
  (runLCM (S := LS) (Map := FM) envD true Option.none nm CGoalL.done [] gen0).bind fun (nex, g1) =>
    (kerf nex g1).bind fun ((o, _), g2) =>
      (HoonMap.get g2.blocks o).map fun start =>
        let bs := HoonMap.put (HoonMap.del g2.blocks o) 0 start
        let f := fun r => if hasProxies g2.cond then unproxy g2.cond r else r
        (Raw.blocksOf bs).map fun (k, b) => (k, renBlob f b)

/-- Every `n`th element, from the first. -/
def every {α : Type} (n : Nat) (l : List α) : List α :=
  (l.zip (List.range l.length)).filterMap fun (a, i) => if i % n == 0 then some a else Option.none

/-- `[views, no view, then each column of `checkView` counted in views]`. -/
def tallyC (nms : List Nomm) : List Nat :=
  let vs := nms.map viewOf
  let rs := (vs.filterMap id).map checkView
  [vs.length, vs.countP (·.isNone)] ++ (List.range 5).map fun i => rs.countP fun r => r.getD i 0 != 0

end Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck

open Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisonCheck

#guard tallyC [nm1] == [1, 0, 0, 0, 0, 0, 0]
-- not vacuous: with no guards, `nm1`'s view fails (a `~` argument with no guard, a least state not covered)
#guard (viewOf nm1).map (fun bl => let sts := states bl 0; let (c, _) := annot bl sts
  let r := verify bl sts c {}; r.getD 1 0 != 0 && r.getD 4 0 != 0) == some true
-- every 32nd, 18th, 16th nomm of the three families (12 each; all 792 in the scratch run, see the doc)
#guard tallyC (every 32 famA) == [12, 0, 0, 0, 0, 0, 0]
#guard tallyC (every 18 famD) == [12, 0, 0, 0, 0, 0, 0]
#guard tallyC (every 16 famE) == [12, 0, 0, 0, 0, 0, 0]
-- `PoisCtxRaw` (the unproxied view, no input renaming) at `nm1` and every 64th nomm of `famE`
#guard (viewRaw nm1).map checkView == some [0, 0, 0, 0, 0]
#guard (every 64 famE).all fun nm => (viewRaw nm).map checkView == some [0, 0, 0, 0, 0]
