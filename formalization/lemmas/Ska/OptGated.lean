import lemmas.Ska.OptFold
import lemmas.Ska.ExecPath

/-!
# The author's gating rule as a static invariant of a straight (track O17)

The author (2026-12-06): "reads of registers that are defined with either `~` or a real value on
join are gated with the same conditional that defined that register".  `Gated n bl` is that rule,
stated over the facts of the fold of `+alias` (`Opt.foldRun false`, track O10: X10's rule for
`+param-info`, which skips the `~` arguments), with the nesting the generator makes: an inner
`+fork`'s condition threaded through an outer join by `+sect` (Hoon 5805-5860: the definition on one
side, `~` on the other) is a join-parameter COPY of the condition, and its own reads are gated by the
outer condition.

## The definition

* A LITERAL `(c, u)`, `u` = `0` / `1`: the register `c` holds the loobean `u`.  The literals of a
  block are the `0` / `1` facts of its end in the fold (`Gate.lits`).
* MAY-UNDEFINED registers (`Gate.MU`, `muOf`): the parameters of fold-live blocks that a FEASIBLE jump
  (`Fold.foldIns`) passes `~`, or a may-undefined register that its block does not show defined,
  and the product of such a `%mov` (the interpreter poisons a parameter on `~` and `move` carries
  the poison; `+remove-hops` turns hop arguments into `%mov`).  Each has a list of CASES (a disjunction):
  for a feasible jump `q → J` that passes `~` (or `a`, may-undefined with the cases `C`), the case is
  the literals of `q`'s end (each joined with a case of `C`), and through the jump a literal on an
  argument is also one on the parameter it goes to (`Gate.copyLits`: the join-parameter copy).  So:
  "if the register is undefined, then all literals of one of its cases hold".
* DEFINED at facts `F` (`Gate.defAt`): a register that is not may-undefined, or one each of whose cases
  has a literal `(c, u)` with the fact `1 - u` of `c` in `F`, `c` itself defined at `F` (the gate
  chain: a gate that reads a join-parameter copy is itself gated).
* `gatedB n bl`: the fold has an order and at every fold-live block, with the facts of its end (a
  literal's register is defined before the join, so no op of a later block writes it, under
  `DefOnce`; only `%lob` adds the fact `2`, which contradicts nothing),
  (a) every register an op or the end reads for real (`Gate.realReads`, `Path.finReads`: `%mov` and
      jump arguments are moves) is defined, and
  (b) every register any read names (`ReadAt`: the jump arguments too) is defined somewhere in `bl`
      (`allDefs`) or below `n`: O8's clause, `ReadsIn` outside the fold-dead blocks.

## Why this strength

* WEAK ENOUGH: it holds on all 1,076 raw straights of the registered corpus (immediates `0` / `1`
  restored from their mugs) and on code emission's straights at the 483 compiles of
  `TotInvGenCheck` (`checks/Ska/RawInvRegGated.lean`, `checks/Ska/TotInvGenCheck.lean`).  Each of
  its ingredients is needed there: without the facts of `%imm 0` / `%imm 1` 7 straights fail (a
  `%brz` refines its second side only on a loobean; guard); without the disjunction or the copy
  through the join (`Gate.copyLits`) straight 141 fails (`r224` is undefined either by `~` under
  `r131 = 0` or by `r199` under `r160 = 0`, and the gate reads `r223`, the copy of `r160`; executed
  by the prototype `scratch-2026-12-06/track-o17/gated.py`, not a guard).  The literals of the
  edge's own test are NOT needed (the prototype gives the same result with and without them).
* STRONG ENOUGH: it is the condition under which X10's `~`-skipping rule is sound (a parameter is
  read only where it holds a value of an argument that was there), and it is false on O10's three
  witnesses `wit`, `witRun`, `witWalk` (the read of the parameter whose `~` edge `+param-info` skips
  is not gated), two of which are inputs on which the pill's `+optimize` crashes.  The target
  (`Compiler.GatedReadsLoop`, `Compiler/OptLinkTotalFold.lean`) is `Gated` with `StInv` and `TotInv`
  giving `ReadsLoop`.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

namespace Gate

/-- A literal `(c, u)`: the register `c` holds the loobean `u` (`0` or `1`). -/
abbrev Lit := Nat × Nat

/-- A case: literals that all hold when a register is undefined that way. -/
abbrev Case := List Lit

/-- The may-undefined registers, each with its cases (a disjunction). -/
abbrev MU := List (Nat × List Case)

/-- The literals of facts: their `0` / `1` facts. -/
def lits (F : Fold.Facts) : Case := F.filter fun (_, v) => v == 0 || v == 1

/-- Through a jump with arguments `args` into a block with parameters `par`: a literal on an argument
is also one on the parameter it goes to (the join-parameter copy). -/
def copyLits (args : List (Option Nat)) (par : List Nat) (C : Case) : Case :=
  C ++ (args.zip par).flatMap fun (a, t) => match a with
    | some a => (C.filter (·.1 == a)).map fun (_, u) => (t, u)
    | none => []

/-- `r` is defined at the facts `F`: not may-undefined, or every case of it has a literal that `F`
contradicts on a register that is itself defined at `F` (the gate chain). -/
def defAt (M : MU) (F : Fold.Facts) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, r => match M.lookup r with
    | none => true
    | some cs => cs.all fun C => C.any fun (c, u) => Fold.look F c == some (1 - u) && defAt M F fuel c

/-- The cases of a register `a` passed at a block with facts `F`: none when `a` is not
may-undefined or is defined there (`defAt`: the move then carries a value). -/
def casesAt (M : MU) (F : Fold.Facts) (fuel a : Nat) : Option (List Case) :=
  match M.lookup a with
  | some cs => if defAt M F fuel a then none else some cs
  | none => none

/-- The cases of the parameter at position `k` of a block with parameters `par` entered by the
feasible jumps `ins`: `none` when every one passes a register that is defined at its block. -/
def parCases (E : Map Fold.Facts) (M : MU) (fuel : Nat) (par : List Nat) (ins : List (Nat × Jmp)) (k : Nat) :
    Option (List Case) :=
  let cs := ins.filterMap fun (q, j) =>
    let sub : Option (List Case) := match (j.args[k]?).join with
      | none => some [[]]
      | some a => casesAt M (Fold.endOf E q) fuel a
    sub.map fun s => s.map fun x => copyLits j.args par (lits (Fold.endOf E q) ++ x)
  if cs.isEmpty then none else some cs.flatten

/-- One op of a block with facts `F`: `%mov s d` of an `s` that may be undefined there makes `d`
may-undefined with the cases of `s`, a literal on `s` copied to `d` (the interpreter's `move` carries
a poisoned register along). -/
def muOp (F : Fold.Facts) (fuel : Nat) (M : MU) : Pole → MU
  | Pole.mov s d => match casesAt M F fuel s with
    | some cs => (d, cs.map (copyLits [some s] [d])) :: M
    | none => M
  | _ => M

/-- One block, in the order of the fold: its may-undefined parameters, then its `%mov`s. -/
def muBlock (bl : Map Blob) (rev : Map (List Nat)) (E : Map Fold.Facts) (fuel : Nat) (M : MU) (o : Nat) : MU :=
  match HoonMap.get bl o, HoonMap.get E o with
  | some b, some F =>
    let ins := Fold.foldIns bl rev E o
    b.body.foldl (muOp F fuel) (b.par.zipIdx.foldl (fun M (p, k) => match parCases E M fuel b.par ins k with
      | some cs => (p, cs) :: M
      | none => M) M)
  | _, _ => M

/-- The registers an op reads for real: `%mov` is a move (`Interp.move`), every other op reads
`aliasReads`. -/
def realReads : Pole → List Nat
  | Pole.mov _ _ => []
  | op => aliasReads op

end Gate

/-- The may-undefined registers of `bl` with their cases (empty when the fold has no order). -/
def muOf (bl : Map Blob) : Gate.MU :=
  match foldRun false bl with
  | some (topo, E) => topo.foldl (Gate.muBlock bl (revCfg bl topo) E ((allDefs bl).length + 1)) []
  | none => []

/-- **The gating rule, executable**: the fold of `bl` has an order, and at every fold-live block
every register read for real is defined at the block's facts (`Gate.defAt`) and every register any
read names is defined somewhere or below `n`. -/
def gatedB (n : Nat) (bl : Map Blob) : Bool :=
  match foldRun false bl with
  | none => false
  | some (topo, E) =>
    let D := allDefs bl
    let M := topo.foldl (Gate.muBlock bl (revCfg bl topo) E (D.length + 1)) []
    topo.all fun o => match HoonMap.get bl o, HoonMap.get E o with
      | some b, some F =>
        (b.body.flatMap Gate.realReads ++ Path.finReads b.fin).all (Gate.defAt M F (D.length + 1)) &&
          (b.body.flatMap aliasReads ++ finRegs b.fin).all fun r => decide (r < n) || D.contains r
      | _, _ => true

/-- **`Gated n bl`**: the author's gating rule holds of the straight `bl` with `n` arguments. -/
def Gated (n : Nat) (bl : Map Blob) : Prop := gatedB n bl = true

instance (n : Nat) (bl : Map Blob) : Decidable (Gated n bl) :=
  inferInstanceAs (Decidable (gatedB n bl = true))

end Opt
end SkaModel
end Formalization
