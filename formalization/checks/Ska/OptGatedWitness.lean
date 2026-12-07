import checks.Sweep
import checks.Ska.RawInvRegGated

/-! # `Gated` does not give `ReadsLoop` (track O20, TEST ONLY)

Track O17 reduced `Compiler.GatedReadsLoop` (`Opt.Gated` with `StInv` and `TotInv` gives `ReadsLoop`)
to `GatedLoopKeeps` and `GatedWalkLive` (`Compiler/OptLinkTotalFold.lean`).  Both targets are FALSE in
general: below are two straights with the raw invariant except `ReadsIn` (`RawInvRegCheck.clauses`,
as O10's witnesses), with `Gated`, which the structural loop leaves `Gated`, on which the walk of the
model's `+alias` KEEPS a fold-dead block that passes `r50` (defined nowhere) to a join, so `ReadsLoop`
and `GatedWalkLive` fail, and the model's `+optimize` (`optimizeF`) does not return.  The pill's
`+optimize` crashes on both (`tools/hoon/gatedtwo.hoon`).

Why O17's gate argument (its section 7) fails: the fold is path-insensitive.  `Gated` asks that
EACH case of a may-undefined parameter be contradicted at the read, possibly by DIFFERENT literals
(`witTwo`: cases `r0 = 0, r1 = 1` and `r0 = 1, r1 = 0`, read under `r0 = 1` and `r1 = 1`).  When
`+alias` drops the only value edge (a `%clq` it folds, the fold does not), the parameter takes nothing,
but the join MEETS the two `~` edges' literals into loobeans, the re-tests refine them again on the
read's side, and the read site is kept with the parameter undecided, while the fold decides it with
the value edge's fact.  "Every kept path keeps `c = u`" holds of executions, not of the meet.

A literal COMMON to all cases (`gatedC`: one literal in every case, contradicted at the read) is not
enough either (`witMix`: one case, one gate `r0 = 1`; the may-undefined `r6` is passed on to a join
whose other edge passes a value, and `+alias` joins nothing with `0`), and it is FALSE on 7 straights
of the corpus (raw and after the loop: 141, 154, 165, 470, 549, 727, 954), which need the disjunction.
-/

namespace Formalization
namespace SkaModel
namespace OptGatedWitness

open Nock Opt RawInvRegCheck RawInvRegFold RawInvRegGated Gate

/-- **Two `~` edges with different gates** (two arguments).  `3` (`r0 = 0`, `r1 = 1`) and `4`
(`r0 = 1`, `r1 = 0`) pass `~` to the parameter `r6` of the join `5`; `22` passes `r5 = 0` from below
a `%clq` of the atom `5` (`21`) that `+alias` folds to `23` and the fold does not decide.  After `5`:
the side `r0 = 1` (`6`), the side `r1 = 1` (`7`), then `7` tests `r6`.  The fold: `r6` is `0` (the
`~` skipped), `7`'s test is decided, `9` (passes `r50` to the join `10`) is fold-dead.  `+alias`:
`22` is dropped, `r6` takes nothing, `r0` and `r1` are loobeans at `5`, refined to `1` at `6` and `7`,
`7`'s test stays, the walk enters `9` and stops at `10`. -/
def witTwo : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩),
   (1, ⟨[], [], Termin.brn 1 ⟨[], 20⟩ ⟨[], 3⟩⟩),
   (2, ⟨[], [], Termin.brn 1 ⟨[], 4⟩ ⟨[], 21⟩⟩),
   (20, ⟨[], [], Termin.don 0⟩),
   (3, ⟨[], [], Termin.hop ⟨[none], 5⟩⟩),
   (4, ⟨[], [], Termin.hop ⟨[none], 5⟩⟩),
   (21, ⟨[], [Pole.imm (A 5) 4], Termin.clq 4 ⟨[], 22⟩ ⟨[], 23⟩⟩),
   (22, ⟨[], [Pole.imm (A 0) 5], Termin.hop ⟨[some 5], 5⟩⟩),
   (23, ⟨[], [], Termin.don 1⟩),
   (5, ⟨[6], [], Termin.brn 0 ⟨[], 24⟩ ⟨[], 6⟩⟩),
   (24, ⟨[], [], Termin.bom none⟩),
   (6, ⟨[], [], Termin.brn 1 ⟨[], 25⟩ ⟨[], 7⟩⟩),
   (25, ⟨[], [], Termin.don 0⟩),
   (7, ⟨[], [], Termin.brn 6 ⟨[], 8⟩ ⟨[], 9⟩⟩),
   (8, ⟨[], [], Termin.hop ⟨[some 0], 10⟩⟩),
   (9, ⟨[], [], Termin.hop ⟨[some 50], 10⟩⟩),
   (10, ⟨[7], [], Termin.don 7⟩)]

/-- **One common gate, a may-undefined register passed on** (two arguments).  `r6`, the parameter of
`3`, is may-undefined: its `~` edge `12` is under `r0 = 0`, its value edge `11` (`r5 = 0`) below a
`%clq` (`1`) that `+alias` folds to `12`.  `3` passes `r6` to the parameter `r8` of the join `4`, whose
other edge `2` (`r0 = 1`) passes `r7 = 0`; `5` (side `r0 = 1` of `4`) tests `r8`.  The one case of `r8`
holds `r0 = 0`, contradicted at `5`.  The fold: `r8` is `0`, `7` (passes `r50`) is fold-dead.  `+alias`:
`r6` takes nothing, `r8` is the join of nothing and `0`, `5`'s test stays, the walk enters `7`. -/
def witMix : List (Nat × Blob) :=
  [(0, ⟨[], [], Termin.brn 0 ⟨[], 1⟩ ⟨[], 2⟩⟩),
   (1, ⟨[], [Pole.imm (A 5) 4], Termin.clq 4 ⟨[], 11⟩ ⟨[], 12⟩⟩),
   (11, ⟨[], [Pole.imm (A 0) 5], Termin.hop ⟨[some 5], 3⟩⟩),
   (12, ⟨[], [], Termin.hop ⟨[none], 3⟩⟩),
   (3, ⟨[6], [Pole.imm (A 7) 9], Termin.hop ⟨[some 6], 4⟩⟩),
   (2, ⟨[], [Pole.imm (A 0) 7], Termin.hop ⟨[some 7], 4⟩⟩),
   (4, ⟨[8], [], Termin.brn 0 ⟨[], 13⟩ ⟨[], 5⟩⟩),
   (13, ⟨[], [], Termin.don 0⟩),
   (5, ⟨[], [], Termin.brn 8 ⟨[], 6⟩ ⟨[], 7⟩⟩),
   (6, ⟨[], [], Termin.hop ⟨[some 0], 8⟩⟩),
   (7, ⟨[], [], Termin.hop ⟨[some 50], 8⟩⟩),
   (8, ⟨[10], [], Termin.don 10⟩)]

/-! ## The variant with a COMMON literal (`Gate.defAt` with one literal in every case) -/

def defAtC (M : MU) (F : Fold.Facts) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, r => match M.lookup r with
    | none => true
    | some [] => true
    | some (C :: cs) => C.any fun (c, u) =>
        cs.all (fun C' => C'.contains (c, u)) && Fold.look F c == some (1 - u) && defAtC M F fuel c

def casesAtC (M : MU) (F : Fold.Facts) (fuel a : Nat) : Option (List Gate.Case) :=
  match M.lookup a with
  | some cs => if defAtC M F fuel a then none else some cs
  | none => none

def parCasesC (E : LM Fold.Facts) (M : MU) (fuel : Nat) (par : List Nat) (ins : List (Nat × Jmp)) (k : Nat) :
    Option (List Gate.Case) :=
  let cs := ins.filterMap fun (q, j) =>
    let sub : Option (List Gate.Case) := match (j.args[k]?).join with
      | none => some [[]]
      | some a => casesAtC M (Fold.endOf E q) fuel a
    sub.map fun s => s.map fun x => copyLits j.args par (lits (Fold.endOf E q) ++ x)
  if cs.isEmpty then none else some cs.flatten

def muOpC (F : Fold.Facts) (fuel : Nat) (M : MU) : Pole → MU
  | Pole.mov s d => match casesAtC M F fuel s with
    | some cs => (d, cs.map (copyLits [some s] [d])) :: M
    | none => M
  | _ => M

def muBlockC (bl : LM Blob) (rev : LM (List Nat)) (E : LM Fold.Facts) (fuel : Nat) (M : MU) (o : Nat) : MU :=
  match HoonMap.get bl o, HoonMap.get E o with
  | some b, some F =>
    let ins := Fold.foldIns bl rev E o
    b.body.foldl (muOpC F fuel) (b.par.zipIdx.foldl (fun M (p, k) => match parCasesC E M fuel b.par ins k with
      | some cs => (p, cs) :: M
      | none => M) M)
  | _, _ => M

/-- `gatedB` with `defAtC`. -/
def gatedC (n : Nat) (l : List (Nat × Blob)) : Bool :=
  let bl : LM Blob := ⟨l⟩
  match foldRun false bl with
  | none => false
  | some (topo, E) =>
    let D := allDefs bl
    let M := topo.foldl (muBlockC bl (revCfg bl topo) E (D.length + 1)) []
    topo.all fun o => match HoonMap.get bl o, HoonMap.get E o with
      | some b, some F =>
        (b.body.flatMap realReads ++ Path.finReads b.fin).all (defAtC M F (D.length + 1)) &&
          (b.body.flatMap aliasReads ++ finRegs b.fin).all fun r => decide (r < n) || D.contains r
      | _, _ => true

/-- A witness: `(clauses, Gated, the common variant, fold-dead blocks, after the structural loop: its
keys, fold-dead blocks, Gated, the common variant)`. -/
def witInfo (l : List (Nat × Blob)) :
    List Bool × Bool × Bool × List Nat × Option (List Nat × List Nat × Bool × Bool) :=
  (clauses 2 l, gatedL 2 l, gatedC 2 l, foldDead false l,
    (structOut l).map fun l' => (l'.map (·.1), foldDead false l', gatedL 2 l', gatedC 2 l'))

end OptGatedWitness
end SkaModel
end Formalization

open Formalization SkaModel RawInvRegCheck RawInvRegFold RawInvRegGated OptGatedWitness

-- `witTwo`: the raw invariant but `ReadsIn`, `Gated` (not the common variant), the one fold-dead block
-- `9`; the structural loop keeps the blocks, `9` fold-dead and `Gated`
#guard witInfo witTwo == (List.replicate 12 true ++ [false], true, false, [9],
  some ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 20, 21, 22, 23, 24, 25], [9], true, false))

-- `witMix`: the same, `Gated` AND the common variant, the one fold-dead block `7`
#guard witInfo witMix == (List.replicate 12 true ++ [false], true, true, [7],
  some ([0, 1, 2, 3, 4, 5, 6, 7, 8, 11, 12, 13], [7], true, true))

-- the walk of the model's `+alias` on the loop's output (both picks): it does NOT return, it KEEPS the
-- fold-dead block (`GatedWalkLive` false), which has the bad read (`ReadsLoop` false); and the model's
-- `+optimize` does not return (`GatedReadsLoop` false: `optTotal_of_gated` would make it return)
#guard ([(witTwo, 9), (witMix, 7)] : List (List (Nat × Blob) × Nat)).all fun (l, d) =>
  [fun l => l.headD 0, fun l => l.getLastD 0].all (fun pick =>
    let k := keptInfo pick 2 l
    !k.1 && !k.2.1 && k.2.2.1 == [d] && k.2.2.2.1 == [d] && k.2.2.2.2.2 == [d]) &&
  (OptRingCheck.run 2 l).isNone

-- the common variant on the corpus (immediates put back): FALSE on 7 straights, raw and after the loop
-- The full sweeps (all 1,076: the two guards below with `data`, 76 s) are in
-- `tools/sweeps/OptGatedWitness.lean` (track T5, 2026-12-07; last run: all same).  Kept here: every 20th
-- straight and the 7 where the variant fails (`dataW`).
def Formalization.SkaModel.OptGatedWitness.dataW : List Case :=
  (data.zipIdx.filter fun (c, i) => i % 20 == 0 || [141, 154, 165, 470, 549, 727, 954].contains c.idx).map (·.1)
#guard ((dataW.filter fun c => !gatedC c.nargs (unmug c.blks)).map (·.idx)) == [141, 154, 165, 470, 549, 727, 954]
-- (after the loop, without 549 and 954: the loop takes 6 s and 42 s on them; they are in the full sweep)
#guard (((dataW.filter fun c => c.idx != 549 && c.idx != 954).filter fun c => match structOut (unmug c.blks) with
    | some l' => !gatedC c.nargs l'
    | none => true).map (·.idx)) == [141, 154, 165, 470, 727]
