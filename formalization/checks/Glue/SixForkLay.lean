import checks.Glue.BakeDirSix

/-!
# `SixForkRest`'s layout clause EXECUTED (track BF1, 2026-12-09)

`Comp.SixForkRest` (`Ska/SixForkRun.lean`, the named premise under `Comp.runG7_sixFork`) asks, of the
`%6` head at the parked goal where it forks, the fork's blocks in the final state (`Comp.ForkLay`), from
which `Comp.frontRG_fork` proves the entry's `FrontRG`.  Here that clause is run at the head's own run
inside the cons (B28's `forkFrame` sites: every 4th of the 2,064 at the 24 goals of `goals0`, `cxEnv`):
the parked goal `[bunt ~ [o ofSure u]]`, `o` `[hop o1]`, `o1` `[brz p k0 k1]`, both kids hopping into one
join `barg` (parameters `u`'s registers, `hop o2`), `o2` the old body of `o` (the same blocks), `o1`,
`barg`, `o2` new and no result entry, nor `o`, `p` a proxy (`cond`) of `rc = g.re` (the test's register),
`u`'s registers old and no proxy, the kids' arguments registers (`NCopy` by count) made by the run.
Track BF2: `ForkLay` is now PROVED from the run (`Comp.forkLay_of_tail`, `Ska/SixForkRunLay.lean`), and
`SixForkRest` asks `Comp.TailKeep` in its place; this file stays as the execution of the layout.
-/

namespace Formalization.SkaModel.SccLoop.BakeDirCheck
open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.BakeRun

/-- `ForkLay` at a fork run (decided; `NCopy` by the arguments' count): 0 holds, 1 not a fork run,
2 the parked goal not `[bunt ~ [o ofSure u]]`, 3 `o`'s blocks or `o` a result entry, 4 `o1` not
`[brz p k0 k1]`, 5 a kid not a hop into one join, 6 the join or the old body at `o2`, 7 `o1`, `barg`,
`o2` not new or a result entry, 8 `p` not a proxy of `rc`, 9 `u`'s or the kids' registers, 10 no run or
not a site. -/
def forkLay (env : CallEnv) (nm : Nomm) (L : Lazy LS) (th : Jmp) (g0 : Comp.Gen FM) : Nat :=
  match nm with
  | Nomm.cons p q =>
    match p with
    | Nomm.n6 _ a b =>
      match (do
          let (hed, tel, o) ← splitL (S := LS) (Map := FM) ⟨L, th⟩
          let nexh ← pastL env.cod ⟨hed, jmp0 o⟩ q []
          let nex2 ← runLC env Option.none q (CGoalL.next tel nexh.th) []
          let nex2 ← pastL env.cod nex2 p []
          pure (nexh, nex2) : CM FM (NextL LS × NextL LS)) g0 with
      | none => 10
      | some ((nexh, nex2), g2) =>
        if sixPath nexh.laz a b != 2 then 1 else
        match nexh.laz with
        | Lazy.mk s [] [(o, Lazy.mk u [] [])] =>
          if !(s.ned == Need.none) then 2 else
          match runLC (S := LS) (Map := FM) env Option.none p (CGoalL.next nexh.laz nex2.th) [] g2 with
          | none => 10
          | some (nex, g3) =>
            let blk := fun (g : Comp.Gen FM) (k : Nat) => (HoonMap.get g.blocks k : Option Blob)
            let labs := (entries nex.laz).map Prod.fst
            let fresh := fun (y : Nat) => decide (g2.bo ≤ y) && decide (y < g3.bo) && !labs.contains y
            let regs := fun (ys : List Nat) => ys.all fun y => decide (g2.re ≤ y) && decide (y < g3.re)
            match blk g2 o, blk g3 o with
            | some b0, some ⟨[], [], Termin.hop ⟨[], o1⟩⟩ =>
              if !b0.par.isEmpty || labs.contains o then 3 else
              match blk g3 o1 with
              | some ⟨[], [], Termin.brz pp ⟨[], k0⟩ ⟨[], k1⟩⟩ =>
                match blk g3 k0, blk g3 k1 with
                | some ⟨[], _, Termin.hop ⟨a0, barg⟩⟩, some ⟨[], _, Termin.hop ⟨a1, barg'⟩⟩ =>
                  if barg != barg' then 5 else
                  match blk g3 barg with
                  | some ⟨par, [], Termin.hop ⟨[], o2⟩⟩ =>
                    if !(par == flattenNeed u.ned) || !(match blk g3 o2 with
                      | some b2 => b2.par.isEmpty && b2.body == b0.body && b2.fin == b0.fin
                      | none => false) then 6 else
                    if !(fresh o1 && fresh barg && fresh o2) then 7 else
                    if !(decide (pp < g3.re) && (match (HoonMap.get g3.cond pp : Option (Nat × List Nat)) with
                      | some (r, _) => r == g2.re
                      | none => false)) then 8 else
                    let n0 := a0.filterMap id
                    let n1 := a1.filterMap id
                    if !(a0.all Option.isSome && a1.all Option.isSome && n0.length == par.length &&
                      n1.length == par.length && regs n0 && regs n1 && (flattenNeed u.ned).all fun y =>
                        decide (y < g2.re) && (HoonMap.get g3.cond y : Option (Nat × List Nat)).isNone) then 9 else 0
                  | _ => 6
                | _, _ => 5
              | _ => 4
            | _, _ => 3
        | _ => 2
    | _ => 10
  | _ => 10

/-- Counts of the values 0 .. 10. -/
def tl11 (l : List Nat) : List Nat := (List.range 11).map fun c => (l.filter (· == c)).length

-- every 4th of the 2,064 at the 24 goals at `cxEnv` (about 2 s): `ForkLay` holds at all 1,292 fork runs;
-- 11,092 runs do not fork (B28's `forkFrame` counts)
#guard (let nms := Formalization.Sweep.stride 4 six2064
  tl11 (nms.flatMap fun nm => goals0.map fun (L, th, g) => forkLay cxEnv nm L th g)) =
  [1292, 11092, 0, 0, 0, 0, 0, 0, 0, 0, 0]

end Formalization.SkaModel.SccLoop.BakeDirCheck
