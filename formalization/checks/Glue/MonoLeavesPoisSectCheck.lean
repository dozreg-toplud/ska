import checks.Glue.MonoLeavesPoisMidCheck

/-! # The carried facts of `poisCtx_sect`, EXECUTED at every `+sect` (track H12, 2026-12-09, TEST ONLY)

`poisCtx_sect` (`Glue/EntryPoisSect.lean`) is `+sect`'s threading on the lookup: the view before (`V`, the
unproxied blocks at the end of the yes branch `rq`) and after (`V'`, `sectThread` run on that state).  Its
hypotheses are facts the run must carry.  Here they are decided at every `+sect` of the logged run of
`MonoLeavesPoisMidCheck` (`runT`; the snapshot at the end of `rq` holds the state, the one at the end of `rr`
the no end and `condBefore`).  `D` = the labels reachable from the join `jn` in `V`, `tns` the join's new
parameters, `x0` / `x1` the ends' new arguments, `f` the swap of each definition and its `tn`, `rC` the
fork's flag (`rid ↦ rCond` of the logged run; none at `sixNextSimple`), `v0 = true` (the yes side of `brn`).
Columns of `checkSect`:

0. the threading crashed, or a block it needs is missing;
1. `V'` is not `V` with the blocks of `D` renamed by `f`, the join's parameters `tns ++ par`, the ends'
   arguments `x0 ++ a0`, `x1 ++ a1`, the rest unchanged (`hblD`, `hblj`, `hbl0`, `hbl1`, `hblO`);
2. a block of `D` jumps to `jn`, or an end lies in `D` (`hnj`, `h0D`, `h1D`);
3. `tns` not distinct, meets the join's parameters, `f` moves one of them, or a pair of arguments is not
   one definition and one `~` (`hnd`, `htp`, `hfix`, `hx0`, `hx1`);
4. new parameters with no flag (`rC` unknown: a `sixNextSimple`);
5. `f` moves `rC`, `rC` is a new parameter, a join parameter, a parameter or written in a block of `D`, or
   written in an end (`hfr`, `hrt`, `hrj`, `hrD`, `hw0`, `hw1`);
6. `hU`: a block of `D` in `V'` uses (reads, moves, passes) a register with a guard of `sectG` where the
   candidate facts of the state before (`annSnap`) do not refute the guard;
7. `hr0`, `hr1`: the candidate facts at an end do not tell `rC` its side;
8. `hA0`, `hA1`: a fact at an end on a register `f` moves that the end does not pass to its image;
9. `hAg0`, `hAg1` with the least states: a register that may hold `~` at an end whose state has no fact on
   a register that `f` fixes or the end passes (no guard meeting `hAg` exists);
10. `hP0`, `hP1` with the least states: a register that may hold `~` at an end reaches one that `f` moves
   and the end does not pass;
11. (not a failure: the test is not vacuous) a block of `D` in `V'` uses a register with a guard of `sectG`;
12, 13. columns 9, 10 with the GREATEST candidate guards (`annot`, every poisoned register guarded at every
   block): they fail at 192 of the 384 `+sect`s of `famE` with new parameters (the `~` moved on), so the
   run invariant's guards must be the least ones (only the registers that may hold `~` there).
(track H13) The state facts of `sectThread_desc` and `sectView` (`Glue/EntryPoisThread.lean`), with `Sel` the
threaded proxies (made by a branch, region without `rid`):
14. the ends equal, a threaded definition not below `re` or a key of `cond` (`hlt`, `hdk`), a proxy of the no
   branch whose definition changed since `cW` (`hW`), a key of `cond` not below `re` (`hck`);
15. a raw block outside `D` mentions a threaded proxy (`hO`), a register of a raw block of `D` is no threaded
   proxy and its view is a threaded definition or not below `re` (`hDin`), or so is a parameter of the join
   (`hjp`).
(track H13) `poisCtx_sectThread`'s `hBj`, `hBf` at the blocks outside `D`, no end, that jump into `D`:
16. such a block jumps to the join, or the swap moves a parameter of a target in `D` or a register of its
   candidate facts (`hBj`, `hBf` 1, 2);
17. at such an edge, a guard of the greatest candidate (`annot`) on a register the block may poison there
   (`PoisEdge`) names a register the swap moves (`hBf` 3, with the greatest guards; informative).
18. (track H14; not a failure: 16, 17 are not vacuous) there is a block outside `D`, no end, that jumps into `D`.
19. (track H15) such a block is NOT the end of a branch of an enclosing `%6` (the target of a logged branch run of a
   region in the tail of the `+sect`'s region).

RESULTS: every column `0` but 11 (not vacuous), 12, 13 at `nm1` (2 `+sect`s) and at ALL 792 family nomms (scratch
run `formalization-keep/scratch-2026-12-08/track-h2/h12/Full.lean`, 6 minutes): `famA` 768 `+sect`s, 384 with new
parameters; `famD` 648, 210; `famE` 576, 384, of which 192 fail 12, 13.  The guards below take `nm1` and every
16th nomm of the three families (about 25 s).
Track H13: columns 14 to 17 are `0` at `nm1` and at ALL 792 family nomms (scratch run
`formalization-keep/scratch-2026-12-08/track-h2/h13/Full.lean`, 6 minutes); how many blocks outside `D` jump
into `D` (the non-vacuity of 16, 17) is not counted.
Track H14: column 18 (scratch run `formalization-keep/scratch-2026-12-08/track-h2/h14/Count.lean`, `Kind.lean`): such
blocks exist at 1 of the 2 `+sect`s of `nm1`, 384 of the 768 of `famA`, 432 of 648 of `famD`, 384 of 576 of `famE` (576
blocks); every one (at every 4th family nomm) is older than both ends, a hop with arguments into `D`, below the join
(by that shape, an end of an enclosing `%6` whose join `D` reaches).  So `hBj` / `hBf` stay.
Track H15: column 19 is `0` at `nm1` and at ALL 792 family nomms (scratch run
`formalization-keep/scratch-2026-12-08/track-h2/h15/Full.lean`): every such block IS the end of a branch of an enclosing
`%6`.
-/

namespace Formalization.SkaModel.Glue.MonoLeavesPoisSectCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck
open Formalization.SkaModel.Glue.MonoLeavesPoisMidCheck

/-- The unproxied view of a state. -/
def viewG (g : Comp.Gen FM) : List (Nat × Blob) :=
  let f := fun r => if hasProxies g.cond then unproxy g.cond r else r
  (Raw.blocksOf g.blocks).map fun (k, b) => (k, renBlob f b)

/-- The labels reachable from `o`. -/
def reach (bl : List (Nat × Blob)) (o : Nat) : List Nat :=
  go (bl.length * 8 + 64) [o] []
where
  go : Nat → List Nat → List Nat → List Nat
  | 0, _, seen => seen
  | _, [], seen => seen
  | n + 1, x :: rest, seen =>
    if seen.contains x then go n rest seen else
    let nx := match bl.lookup x with | some b => (Opt.getJmps b.fin).map (·.there) | Option.none => []
    go n (nx ++ rest) (x :: seen)

/-- `x` is used in `b`: read, moved from, passed (`Untouched` fails). -/
def uses (b : Blob) (x : Nat) : Bool :=
  b.body.any (fun p => (Path.poleReads (A 1) p).contains x || (match p with | Pole.mov s _ => s == x | _ => false)) ||
    (Path.finReads b.fin).contains x || (Opt.getJmps b.fin).any fun j => j.args.contains (some x)

def hopArgs (b : Blob) : List (Option Nat) := match b.fin with | Termin.hop t => t.args | _ => []

def hopExt (b : Blob) (xs : List (Option Nat)) : Blob :=
  match b.fin with | Termin.hop t => { b with fin := Termin.hop ⟨xs ++ t.args, t.there⟩ } | _ => b

/-- One `+sect`: `sY` the end of the yes branch, `sN` of the no branch (same `rid`), `older` the snapshots
before `sY` (for the candidate annotation). -/
def checkSect (rids : List (Nat × Nat)) (all older : List Snap) (sY sN : Snap) : Nat × List Nat :=
  let bad : Nat × List Nat := (0, [1] ++ List.replicate 19 0)
  match sY.region, sY.gEnd with
  | [], _ => bad
  | _, Option.none => bad
  | rid :: _, some g =>
  match sectThread (Map := FM) rid sY.tgt sN.tgt sN.cond0 sY.cond0 g with
  | Option.none => bad
  | some ((), g') =>
    let o0e := sY.tgt
    let o1e := sN.tgt
    let V := viewG g
    let V' := viewG g'
    match V.lookup o0e, V.lookup o1e with
    | some b0, some b1 =>
      match b0.fin with
      | Termin.hop t0 =>
        let jn := t0.there
        match V.lookup jn, V'.lookup jn, V'.lookup o0e, V'.lookup o1e with
        | some bj, some bj', some b0', some b1' =>
          let k := bj'.par.length - bj.par.length
          let tns := bj'.par.take k
          let x0 := (hopArgs b0').take k
          let x1 := (hopArgs b1').take k
          let sw : List (Nat × Nat) := (tns.zip x0 ++ tns.zip x1).filterMap fun (tn, a) => a.map fun df => (df, tn)
          let f : Nat → Nat := fun r => match sw.find? (·.1 == r) with
            | some (_, tn) => tn
            | Option.none => match sw.find? (·.2 == r) with | some (df, _) => df | Option.none => r
          let D := reach V jn
          let inD := fun o => D.contains o
          let expect := fun (o : Nat) (b : Blob) =>
            if o == jn then { renBlob f b with par := tns ++ b.par }
            else if inD o then renBlob f b
            else if o == o0e then hopExt b x0
            else if o == o1e then hopExt b x1
            else b
          let c1 := V'.length != V.length || V.any fun (o, b) => V'.lookup o != some (expect o b)
          let c2 := inD o0e || inD o1e || D.any fun o => match V.lookup o with
            | some b => (Opt.getJmps b.fin).any (·.there == jn)
            | Option.none => false
          let pairOK := (x0.zip x1).all fun (a, b) => (a.isSome && b.isNone) || (a.isNone && b.isSome)
          let c3 := tns.eraseDups.length != tns.length || tns.any (bj.par.contains ·) ||
            bj.par.any (fun r => f r != r) || x0.length != k || x1.length != k || !pairOK ||
            sw.any fun (df, tn) => df == tn || tns.contains df
          -- the state facts of `sectThread_desc` and `sectView` (track H13)
          let made0 := difM g.cond sY.cond0
          let made1 := difM sY.cond0 sN.cond0
          let selOf := fun (m : FM (Nat × List Nat)) => (HoonMapKeys.keys m).filterMap fun k =>
            (HoonMap.get m k).bind fun (df, tag) => if tag.any (· == rid) then Option.none else some (k, df)
          let sel := selOf made0 ++ selOf made1
          let isSel := fun (r : Nat) => sel.any (·.1 == r)
          let dfs := sel.map (·.2)
          let vm := fun (r : Nat) => if hasProxies g.cond then unproxy g.cond r else r
          let c14 := o0e == o1e || sel.any (fun (_, df) => decide (g.re ≤ df) || (HoonMap.get g.cond df).isSome) ||
            (HoonMapKeys.keys made1).any (fun k => HoonMap.get g.cond k != HoonMap.get made1 k) ||
            (HoonMapKeys.keys g.cond).any fun k => decide (g.re ≤ k)
          let regs := fun (b : Blob) => b.par ++ b.body.flatMap Comp.poleRegs ++ Opt.finRegs b.fin
          let plain := fun (r : Nat) => !dfs.contains (vm r) && decide (vm r < g.re)
          let c15 := (Raw.blocksOf g.blocks).any (fun (o, b) => if inD o
              then (regs b).any fun r => !isSel r && !plain r
              else (regs b).any isSel) ||
            (match HoonMap.get g.blocks jn with
              | some bt => bt.par.any fun r => isSel r || !plain r
              | Option.none => true)
          -- the non-vacuity of 16, 17 (track H14): the blocks outside `D`, no end, that jump into `D`
          let outIn := V.filter fun (o, b) => !inD o && o != o0e && o != o1e &&
            (Opt.getJmps b.fin).any fun j => inD j.there
          let c18 := !outIn.isEmpty
          -- (track H15) such a block is the end of a branch of an ENCLOSING `%6` (a region of `sY.region`'s tail)
          let enclEnds := all.filterMap fun s => match s.side, s.region with
            | some _, r :: _ => if (sY.region.drop 1).contains r then some s.tgt else Option.none
            | _, _ => Option.none
          let c19 := outIn.any fun (o, _) => !enclEnds.contains o
          let rCo := rids.lookup rid
          let c4 := k != 0 && rCo.isNone
          match rCo with
          | Option.none => (k, [0, if c1 then 1 else 0, if c2 then 1 else 0, if c3 then 1 else 0,
              if c4 then 1 else 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, if c14 then 1 else 0, if c15 then 1 else 0, 0, 0, if c18 then 1 else 0, if c19 then 1 else 0])
          | some rC =>
            let writes := fun (b : Blob) => b.body.any fun p => Opt.aliasDst p == some rC
            let c5 := f rC != rC || tns.contains rC || bj.par.contains rC || writes b0 || writes b1 ||
              D.any fun o => match V.lookup o with | some b => b.par.contains rC || writes b | Option.none => false
            let (_, _, sts, ctxs, G) := annSnap rids older sY
            let ctx := fun o => (ctxs.lookup o).getD []
            -- the guards of `sectG`: `(x, side)`
            let gl : List (Nat × Bool) := ((tns.zip x0).zip x1).flatMap fun ((tn, a0), a1) =>
              (match a0 with | some df => [(df, true)] | Option.none => [(tn, true)]) ++
              (match a1 with | some df => [(df, false)] | Option.none => [(tn, false)])
            let c6 := D.any fun o => match V'.lookup o with
              | some b' => gl.any fun (x, v) => uses b' x && getF (ctx o) rC != some (!v)
              | Option.none => false
            let c7 := getF (ctx o0e) rC != some true || getF (ctx o1e) rC != some false
            let passed := fun (xs : List (Option Nat)) (s : Nat) => f s == s || (tns.zip xs).contains (f s, some s)
            let c8 := (ctx o0e).any (fun (s, _) => !passed x0 s) || (ctx o1e).any (fun (s, _) => !passed x1 s)
            let gs := fun (o : Nat) => (G.toList.filter fun ((o', _), l) => o' == o && !l.isEmpty).map fun ((_, q), l) => (q, l)
            let stAt := fun (o : Nat) => (sts.filter (·.1 == o)).map (·.2)
            -- with the least states: every poisoned register has a fact `f` fixes or the end passes, and what
            -- it reaches that `f` moves is passed
            let l9 := (stAt o0e).any (fun (F, P) => P.any fun _ => !F.any fun (t, _) => passed x0 t) ||
              (stAt o1e).any (fun (F, P) => P.any fun _ => !F.any fun (t, _) => passed x1 t)
            let l10 := (stAt o0e).any (fun (_, P) => P.any fun q => (trace b0.body q b0.body.length).any fun x => !passed x0 x) ||
              (stAt o1e).any (fun (_, P) => P.any fun q => (trace b1.body q b1.body.length).any fun x => !passed x1 x)
            let c9 := (gs o0e).any (fun (_, l) => l.any fun (t, _) => !passed x0 t) ||
              (gs o1e).any (fun (_, l) => l.any fun (t, _) => !passed x1 t)
            let c10 := (gs o0e).any (fun (q, _) => (trace b0.body q b0.body.length).any fun x => !passed x0 x) ||
              (gs o1e).any (fun (q, _) => (trace b1.body q b1.body.length).any fun x => !passed x1 x)
            -- `poisCtx_sectThread`'s `hBj`, `hBf` (track H13): the blocks outside `D`, no end, that jump into `D`
            let c16 := outIn.any fun (_, b) => (Opt.getJmps b.fin).any fun j => inD j.there && (j.there == jn ||
              (match V.lookup j.there with | some bt => bt.par.any (fun r => f r != r) | Option.none => true) ||
              (ctx j.there).any fun (s, _) => f s != s)
            let c17 := outIn.any fun (o, b) => (Opt.getJmps b.fin).any fun j => inD j.there &&
              match V.lookup j.there with
              | some bt =>
                let pz := bt.par.zip j.args
                let pe := fun (x : Nat) => pz.contains (x, Option.none) || (gs o).any fun (q, _) =>
                  let tr := trace b.body q b.body.length
                  (!bt.par.contains x && tr.contains x) || pz.any fun (p, a) => p == x && a.any (tr.contains .)
                (gs j.there).any fun (x, l) => pe x && (f x != x || l.any fun (t, _) => f t != t)
              | Option.none => true
            let u := D.any fun o => match V'.lookup o with
              | some b' => gl.any fun (x, _) => uses b' x
              | Option.none => false
            (k, [0] ++ [c1, c2, c3, c4, c5, c6, c7, c8, l9, l10, u, c9, c10, c14, c15, c16, c17, c18, c19].map fun c => if c then 1 else 0)
        | _, _, _, _ => bad
      | _ => bad
    | _, _ => bad

/-- Every `+sect` of a log (newest first): `(new parameters, columns)`. -/
def sectsOf (rids : List (Nat × Nat)) (all : List Snap) : List Snap → List (Nat × List Nat)
  | [] => []
  | s :: rest =>
    let here := match s.side, s.region with
      | some true, rid :: _ =>
        match rest.find? fun s' => s'.side == some false && s'.region.head? == some rid with
        | some sN => [checkSect rids all rest s sN]
        | Option.none => [(0, [1] ++ List.replicate 19 0)]
      | _, _ => []
    here ++ sectsOf rids all rest

/-- Summed over nomms: `[nomms, runs failed, sects, sects with new parameters, then each column counted in
sects]`. -/
def tallyS (nms : List Nomm) : List Nat :=
  let rs := nms.map fun nm => (runOf nm).map fun (_, g) => sectsOf g.blocks.rids g.blocks.log g.blocks.log
  let ss := rs.flatMap (·.getD [])
  [nms.length, rs.countP (·.isNone), ss.length, ss.countP (·.1 != 0)] ++
    (List.range 20).map fun i => ss.countP fun (_, r) => r.getD i 0 != 0

end Formalization.SkaModel.Glue.MonoLeavesPoisSectCheck

open Formalization.SkaModel.Glue.MonoLeavesPoisSectCheck Formalization.SkaModel.Glue.MonoLeavesPoisonCheck in
#guard tallyS [nm1] == [1, 0, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0]
open Formalization.SkaModel.Glue.MonoLeavesPoisSectCheck Formalization.SkaModel.Glue.MonoLeavesPoisAnnCheck
  Formalization.SkaModel.Glue.MonoLeavesPoisCtxCheck in
#guard tallyS (every 16 famA ++ every 16 famD ++ every 16 famE) ==
  [50, 0, 126, 62, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 62, 12, 12, 0, 0, 0, 0, 76, 0]
