import checks.Glue.MonoLeavesPoisSectCheck

/-! # `poisSt_kerf`'s hypotheses at the end of the top run, EXECUTED (track H15, 2026-12-09, TEST ONLY)

`poisSt_kerf` (`Glue/EntryPoisRun.lean`, track H14) takes the top `+kerf` from the run invariant `PoisSt` at the end
of the top run (`runLCM envD true ~ nm %done` from `gen0`, the hint-free text of `runLCH`), given an annotation of
the unproxied view with NO FACTS at the result's target `nex.th.there` (`hcth`) and NO FACTS and NO GUARDS at the
lazy entries of the result's tree (`hE`).  Its structural hypotheses (`hd`, `hfresh`, `hth`, `hargs`, `hpar`, `hN`)
are facts of `runOK_runLCH`'s post and of the count; the annotation's are decided here.

`endCols`, at the end of the top run:
* H14's form: the least certificate (`states` / `annot` of `MonoLeavesPoisCtxCheck`) seeded with no facts and no `~`
  at the blocks no jump reaches, at the lazy entries and at the target, the guards at the lazy entries DROPPED,
  then `verify`;
* the corrected form (`KernGate` of `Glue/EntryPoisFam.lean`): the least certificate from the blocks no jump
  reaches and the target, its greatest guards with no guard on, and no guard fact on, a register of a lazy entry's
  need there (unproxied, as the view), shrunk again (`gfp`), then `verify`; and the gate: no fact and no such guard
  names a register of that need, or a register not below `re`.
Columns: `[lazy entries, a state at a lazy entry where a register may hold ~, facts at a lazy entry, H14's form
fails` (these four not failures: they say H14's form is FALSE), `facts at the target, then verify with the greatest
guards: ~ argument with no guard, ctx not derived, a guard that fails a read or an edge, a least state not covered;
the same with the guards avoiding the needs; the gate on a need register, the gate below re, the target's
arguments, the target's parameters]`.

RESULTS (scratch run `formalization-keep/scratch-2026-12-08/track-h2/h15/Full.lean`): at `nm1` and at ALL 792 nomms
of `famA` (384), `famD` (216), `famE` (192) every failure column is `0` (the corrected form holds); facts at a lazy
entry at every nomm, a lazy entry where `~` may be at 786 of them (`famD`: 210 of 216), and H14's form FAILS at those
786 (the lazy entries include the top `brn`'s targets, whose facts come from its edges, and the threaded `~` reaches
them: H14's `hE` is false).  The guards below take `nm1` and every 16th nomm.
-/

namespace Formalization.SkaModel.Glue.MonoLeavesPoisEndCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisMidCheck Formalization.SkaModel.Glue.MonoLeavesPoisSectCheck

/-- The columns of one nomm (`none`: the run failed). -/
def endCols (nm : Nomm) : Option (List Nat) :=
  (runLCM (S := LS) (Map := FM) envD true Option.none nm CGoalL.done [] gen0).map fun (nex, g1) =>
    let bl := viewG g1
    let laz := ((Comp.entries nex.laz).map (·.1)).eraseDups
    let th := nex.th.there
    -- H14's form: no facts, no `~` and no guards at the lazy entries (seeded so), checked by `verify`
    let seedsH := (indeg0 bl ++ laz ++ [th]).eraseDups
    let stsH := states.go bl (bl.length * 64 + 64) (seedsH.map fun e => (e, [], [])) []
    let (ctxsH, GH) := annot bl stsH
    let vH := verify bl stsH ctxsH (GH.filter fun (o, _) _ => !laz.contains o)
    -- the honest end: the least certificate from the blocks no jump reaches and the target
    let sts := states.go bl (bl.length * 64 + 64) ((indeg0 bl ++ [th]).eraseDups.map fun e => (e, [], [])) []
    let (ctxs, G) := annot bl sts
    let ctx := fun o => (ctxs.lookup o).getD []
    let v := verify bl sts ctxs G
    -- the guards AVOIDING the needs: the greatest candidate with no guard on, and no guard fact on, a register of
    -- a lazy entry's need there, shrunk again to a fixed point (`gfp`)
    let vf := fun r => if hasProxies g1.cond then unproxy g1.cond r else r
    let wAt := fun (o : Nat) => ((Comp.entries nex.laz).filter (·.1 == o)).flatMap fun (_, l) => (flattenNeed l.sure.ned).map vf
    let G0 : GMap := G.filterMap fun (o, q) l =>
      if (wAt o).contains q then Option.none else some (l.filter fun (t, _) => !(wAt o).contains t)
    let Gm := gfp bl ctx 400 G0
    let vm := verify bl sts ctxs Gm
    let poisLaz := sts.any fun (o, _, P) => laz.contains o && !P.isEmpty
    let par := match bl.lookup th with | some b => b.par.length | Option.none => 0
    -- the weakened gate: at a lazy entry, no fact and no guard (its register, its facts' registers) on a
    -- register of the entry's need (what `+kern-need` writes), and every such register below `re`
    let gs := fun (o : Nat) => (Gm.toList.filter fun ((o', _), l) => o' == o && !l.isEmpty).map fun ((_, q), l) => (q, l)
    let regsAt := fun (o : Nat) => (ctx o).map (·.1) ++ (gs o).flatMap fun (q, l) => q :: l.map (·.1)
    let gateW := (Comp.entries nex.laz).any fun (o, l) =>
      let w := (flattenNeed l.sure.ned).map vf
      (regsAt o).any (w.contains ·)
    let gateR := laz.any fun o => (regsAt o).any fun x => decide (g1.re ≤ x)
    [if laz.isEmpty then 0 else 1, if poisLaz then 1 else 0, if laz.any (fun o => !(ctx o).isEmpty) then 1 else 0,
      if (vH.drop 1).any (· != 0) then 1 else 0, if (ctx th).isEmpty then 0 else 1] ++ v.drop 1 ++ vm.drop 1 ++
      [if gateW then 1 else 0, if gateR then 1 else 0, if nex.th.args.isEmpty then 0 else 1, if par == 0 then 0 else 1]

/-- Summed over nomms: `[nomms, runs failed, then each column counted in nomms]`. -/
def tallyE (nms : List Nomm) : List Nat :=
  let rs := nms.map endCols
  let ok := rs.filterMap id
  [nms.length, rs.countP (·.isNone)] ++ (List.range 17).map fun i => ok.countP fun r => r.getD i 0 != 0

end Formalization.SkaModel.Glue.MonoLeavesPoisEndCheck

open Formalization.SkaModel.Glue.MonoLeavesPoisEndCheck Formalization.SkaModel.Glue.MonoLeavesPoisonCheck in
#guard tallyE [nm1] == [1, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
open Formalization.SkaModel.Glue.MonoLeavesPoisEndCheck Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
  Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck in
#guard tallyE (every 16 famA ++ every 16 famD ++ every 16 famE) ==
  [50, 0, 50, 50, 50, 50, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
