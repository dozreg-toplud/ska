import checks.Ska.KidGateCheck
import lemmas.Compiler.OptLinkTotalReadsCheck

/-! # `KidGate` through the structural loop: three witnesses (track O27, TEST ONLY)

X17's `kidGate` holds after the structural loop on all 1,076 raw straights.  In general it does NOT
survive the loop: three small block maps with the raw invariant (`RawInvRegCheck.clauses`, every
clause of `TotInv` true), on which `kidGate` holds raw and fails on the loop's output, while the
model's `+alias` (`aliasM`, `pick` the head) still drops every block that reads a register defined
nowhere (`ReadsCheck.readsB` true after it).  Register `99` is defined nowhere.

* **`witHop`** (`+remove-hops`): a COPY kid whose join `J` (`3`, parameter `5`) has ONE predecessor,
  by a hop: the pass merges `J` into it and its parameter becomes `%mov 0 5`: no test of `5` and no
  join parameter `5` is left, so the kid is neither DIRECT nor COPY.  `+alias` makes `5` a copy of
  `0`, known `0` behind the side `0 = 0` of block `0`, and folds the test.
* **`witRub`** (`+remove-useless-branching`): `q` (`9`) tests `0` with two equal blobs (both read
  `99`) on its sides, each a DIRECT kid (`q` lies behind `0 = 0` and `0 = 1`); the pass turns the
  test into a hop, `+remove-hops` merges the kid into `q`, which has two predecessors.  The test of
  `0` at `1` dominating `q` survives: `q` is DOMINATED by a DIRECT kid (`4`).
* **`witGuard`** (the same pass, a COPY kid): `34` tests the join parameter `5` with equal blobs
  on both sides, COPY (value edge `22`, `~` edge `20`, guard `34` itself, side `0 = 1` of `32`) on
  one and DIRECT (behind `5 = 1`, side of `30`) on the other.  After the loop the bad block `34`
  is dominated by `32`, the side `5 = 1` of the join's own test, a COPY kid whose guard (`34`, behind
  `0 = 1`) dominates the bad block but not the kid: no block dominating it is a kid of X17's form.

`kidAtW` is the weaker form of `Opt.KidGate` (track O27): some block `K` DOMINATING the bad block is
a DIRECT or COPY kid, the guard of COPY dominating the bad block (not the kid).  It holds on
`witRub` and `witGuard` after the loop, and fails on `witHop` (which needs the copy through
`%mov`, see the report).
-/

namespace Formalization
namespace SkaModel
namespace KidLoopWitness

open Nock Compiler Opt RawInvRegCheck RawInvRegFold KidGateCheck

/-- The loop's output (topo, rev, blocks), as `optimizeOnce` runs it. -/
def loopOut (l : List (Nat × Blob)) : Option (List Nat × LM (List Nat) × LM Blob) :=
  let bl : LM Blob := ⟨l⟩
  let fuel := l.length + 10
  (bbTopo fuel bl).bind fun t0 => structLoop fuel fuel bl t0 (revCfg bl t0)

/-- `ReadsIn` after the model's `+alias` on the loop's output. -/
def aliasReads (n : Nat) (l : List (Nat × Blob)) : Bool :=
  match loopOut l with
  | none => false
  | some r => match aliasM (fun l => l.headD 0) n r.2.2 r.2.1 r.1 with
    | none => false
    | some (_, bl') => ReadsCheck.readsB n bl'

/-- The weaker verdict at a bad block `B`: some `K` dominating `B` is a DIRECT kid (`1`) or a COPY
kid whose guard dominates `B` (`2`); `0` fails. -/
def kidAtW (a : Blk) (pr : Array (List Nat)) (d : Array Nat) (B : Nat) : Nat :=
  let ks := (List.range a.size).filter fun K => (d.getD B 0).testBit K
  let v1 := ks.map fun K => match pr.getD K [] with
    | [q] => match getB a q with
      | none => 0
      | some bq => match (sides bq.fin).filter (·.2.1 == K) with
        | [(s, _, dv, _)] =>
          let v := 1 - dv
          if behind a pr d q s v then 1
          else if (List.range a.size).any (fun J => J != 0 && (d.getD q 0).testBit J &&
              match splitIns a pr J s with
              | none => false
              | some (vals, sig) => vals.all (fun (E, u) => behind a pr d E u v) &&
                  (sig.isEmpty || guardOK a pr d B J sig)) then 2
          else 0
        | _ => 0
    | _ => 0
  v1.foldl max 0

def kidGateW (n : Nat) (l : List (Nat × Blob)) : List (Nat × Nat) :=
  let a := mkBlk l
  let R := reach a
  let bad := badBlocks n a R
  let pr := predsA a R
  let d := domsA a pr (topoOrder a)
  bad.map fun B => (B, kidAtW a pr d B)

def after (l : List (Nat × Blob)) : List (Nat × Blob) := (structOut l).getD []

def hop (as : List (Option Nat)) (t : Nat) : Termin := Termin.hop ⟨as, t⟩
def brn (s z o : Nat) : Termin := Termin.brn s ⟨[], z⟩ ⟨[], o⟩
def brz (s z o : Nat) : Termin := Termin.brz s ⟨[], z⟩ ⟨[], o⟩

/-- `+remove-hops`: the join `3` has one predecessor. -/
def witHop : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], hop [some 0] 3⟩), (2, ⟨[], [], Termin.don 0⟩),
   (3, ⟨[5], [], brz 5 4 6⟩), (4, ⟨[], [], Termin.don 5⟩), (6, ⟨[], [], Termin.don 99⟩)]

/-- `+remove-useless-branching`: two DIRECT kids with equal blobs. -/
def witRub : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 1 2⟩), (1, ⟨[], [], brn 0 3 4⟩), (2, ⟨[], [], Termin.don 0⟩),
   (3, ⟨[], [], Termin.don 1⟩), (4, ⟨[], [], brn 1 7 8⟩),
   (7, ⟨[], [Pole.imm (Noun.atom 1) 10], hop [] 9⟩), (8, ⟨[], [Pole.imm (Noun.atom 2) 11], hop [] 9⟩),
   (9, ⟨[], [], brn 0 5 6⟩), (5, ⟨[], [], Termin.don 99⟩), (6, ⟨[], [], Termin.don 99⟩)]

/-- The same pass on a COPY kid whose guard lies below the join's test. -/
def witGuard : List (Nat × Blob) :=
  [(0, ⟨[], [], brn 0 20 21⟩), (20, ⟨[], [], hop [none] 30⟩), (21, ⟨[], [], brn 1 22 24⟩),
   (22, ⟨[], [], hop [some 1] 30⟩), (24, ⟨[], [], Termin.don 0⟩),
   (30, ⟨[5], [], brn 5 31 32⟩), (31, ⟨[], [], Termin.don 5⟩), (32, ⟨[], [], brn 0 33 34⟩),
   (33, ⟨[], [], Termin.don 1⟩), (34, ⟨[], [], brn 5 35 36⟩),
   (35, ⟨[], [], Termin.don 99⟩), (36, ⟨[], [], Termin.don 99⟩)]

def wits : List (List (Nat × Blob) × Nat) := [(witHop, 1), (witRub, 2), (witGuard, 2)]

-- The raw invariant: every clause but `readsIn` (which fails at `99` by design).
#guard wits.all fun (l, n) => clauses n l == List.replicate 12 true ++ [false]
-- `kidGate` holds raw (DIRECT `1`, COPY `2`) ...
#guard wits.map (fun (l, n) => kidGate n l) == [[(6, 2)], [(5, 1), (6, 1)], [(35, 1), (36, 2)]]
-- ... and fails after the structural loop, ...
#guard wits.map (fun (l, _) => (after l).map (fun (p : Nat × Blob) => p.1)) ==
  [[0, 1, 2, 4, 6], [0, 1, 2, 3, 4, 7, 8, 9], [0, 20, 21, 22, 24, 30, 31, 32, 33, 34]]
#guard wits.map (fun (l, n) => kidGate n (after l)) == [[(6, 0)], [(9, 0)], [(34, 0)]]
-- ... the weaker form holds on two, ...
#guard wits.map (fun (l, n) => kidGateW n (after l)) == [[(6, 0)], [(9, 1)], [(34, 2)]]
-- ... and `+alias` drops the bad blocks of all three.
#guard wits.all fun (l, n) => aliasReads n l

end KidLoopWitness
end SkaModel
end Formalization
