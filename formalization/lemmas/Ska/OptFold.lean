import lemmas.Ska.OptAliasField

/-!
# The fold-dead blocks of a straight (track O10)

`FoldDead strict bl o`: the block `o` is reachable from `0` but a static redo of the folding of
`+alias` (the tests it decides) never enters it.  `ReadsIn` holds OUTSIDE it on all 1,076 raw
straights of the registered corpus, where plain `ReadsIn` fails on 20 (`checks/Ska/RawInvRegFold.lean`,
which evaluates THIS definition and compares it with its array twin).  It is NOT the set of
`Compiler.optTotal_of_inv`: `FoldSound` (`Compiler/OptLinkTotalFold.lean`) is false at it (track O10),
and the premise is now `ReadsIn` at the blocks the walk of `+alias` keeps on the output of the
structural loop (`ReadsLoop`, track O12).

## The fold (`foldRun`), rule for rule after the model of `+alias` (`Ska/OptAliasModel.lean`)

The blocks are walked in the order of `+bb-topo` (`bbTopo`, fuel the number of keys and one; no
order, as on a cyclic graph, gives no fold-dead block).  A FACT of a register is `0` / `1`
(`has-imm` the atom) or `2` (`is-loob`, no immediate); a register with no fact is absent.  At `o`:
* LIVE: `o = 0`, or a FEASIBLE jump of a live block enters `o` (`foldIns`, through `+rev-cfg`);
* the start facts are the MEET of the end facts of the live predecessors (`meet`: a fact on all,
  two different facts meet in `2`, as `join-reg` makes `is-loob` of two loobeans);
* with ONE such predecessor whose test the fold did not decide, its side refines the test register
  (`refine`, `aliasStart`): `%brn s`: `0` / `1`, both sides `2`; `%brz s`: `0` on the first side,
  `1` on the second only when `s` is `2`;
* a parameter gets the join of the end facts, at the predecessors, of the arguments passed to it
  that are there (`+param-info`, X10's rule; `strict`: only when every feasible jump passes one);
* the ops (`opF`, `aliasBody`): `%mov s d` gives `d` the fact of `s` (`+alias` makes `d` a copy of
  `s`), `%lob p` gives `p` the fact `2` unless it has one, `%imm` of the atom `0` / `1` gives its
  product that fact; any other written register has no fact;
* the end DECIDES a `%brn s` / `%brz s` whose `s` has the fact `0` (first side only) or `1` (second
  side only); every other jump is feasible (`liveJmps`).

The twin of O8 (`RawInvRegFold.foldRun`) erases the product of every op; `%mov` and `%lob` are
here because the structural passes make them (`+remove-hops` turns a hop argument into a `%mov`,
`+remove-useless-branching` a `%brn` into a `%lob`), and with the twin's rule `+remove-hops` makes a
fold-dead block live (witness `witMov` in the guard file).  On the 1,076 both give the same blocks.
-/

namespace Formalization
namespace SkaModel
namespace Opt

open Nock

variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

namespace Fold

/-- The facts of the registers: `0`, `1` (`has-imm`), `2` (`is-loob`, no immediate). -/
abbrev Facts := List (Nat × Nat)

def look (F : Facts) (r : Nat) : Option Nat := F.lookup r
def eraseF (F : Facts) (r : Nat) : Facts := F.filter (·.1 != r)
def setF (F : Facts) (r v : Nat) : Facts := (r, v) :: eraseF F r

/-- `joinRegE` on the two fields the fold reads. -/
def joinV (v w : Nat) : Nat := if v = w then v else 2

/-- `joinInfoA`: a fact on both sides. -/
def meet (A B : Facts) : Facts := A.filterMap fun (r, v) => (look B r).map fun w => (r, joinV v w)

/-- The test of an end is decided by the facts `E` at the end of its block. -/
def decided (E : Facts) : Termin → Bool
  | Termin.brn s _ _ | Termin.brz s _ _ => match look E s with
    | some 0 | some 1 => true
    | _ => false
  | _ => false

/-- The jumps of an end that the fold keeps (`aliasFin`, `aliasFold`). -/
def liveJmps (E : Facts) : Termin → List Jmp
  | Termin.brn s z o | Termin.brz s z o => match look E s with
    | some 0 => [z]
    | some 1 => [o]
    | _ => [z, o]
  | f => getJmps f

/-- The refinement at `o` after its one predecessor, whose end facts are `E` and end `f`
(`aliasStart`); `F` is `E` there. -/
def refine (o : Nat) (E : Facts) (f : Termin) (F : Facts) : Facts :=
  if decided E f then F else
  match f with
  | Termin.brn s z o' =>
    if z.there = o ∧ o'.there ≠ o then setF F s 0
    else if o'.there = o ∧ z.there ≠ o then setF F s 1
    else if z.there = o ∧ o'.there = o then setF F s 2
    else F
  | Termin.brz s z o' =>
    if z.there = o ∧ o'.there ≠ o then setF F s 0
    else if o'.there = o ∧ z.there ≠ o then (if look F s = some 2 then setF F s 1 else F)
    else F
  | _ => F

/-- One op (`aliasBody`). -/
def opF (F : Facts) : Pole → Facts
  | Pole.mov s d => match look F s with
    | some v => setF F d v
    | none => eraseF F d
  | Pole.lob p => if (look F p).isSome then F else setF F p 2
  | Pole.imm (Noun.atom 0) d => setF F d 0
  | Pole.imm (Noun.atom 1) d => setF F d 1
  | op => match aliasDst op with
    | some d => eraseF F d
    | none => F

/-- The end facts of `q`, empty when `q` is not live. -/
def endOf (E : Map Facts) (q : Nat) : Facts := (HoonMap.get E q).getD []

/-- The feasible jumps into `o` from the live blocks walked (`rev` gives the predecessors). -/
def foldIns (bl : Map Blob) (rev : Map (List Nat)) (E : Map Facts) (o : Nat) : List (Nat × Jmp) :=
  (getJa rev o).eraseDups.flatMap fun q => match HoonMap.get E q, HoonMap.get bl q with
    | some F, some bq => ((liveJmps F bq.fin).filter fun j => j.there = o).map (q, ·)
    | _, _ => []

/-- The fact of the `k`-th parameter of a block entered by the jumps `ins` (`+param-info`). -/
def parFact (strict : Bool) (E : Map Facts) (ins : List (Nat × Jmp)) (k : Nat) : Option Nat :=
  let args := ins.map fun (q, j) => (q, (j.args[k]?).join)
  let pres := args.filterMap fun (q, a) => a.map (q, ·)
  if pres.isEmpty || (strict && pres.length != args.length) then none else
  match pres.mapM (fun (q, u) => look (endOf E q) u) with
  | some (v :: vs) => some (vs.foldl joinV v)
  | _ => none

/-- One block of the walk: the end facts of `o` when it is live. -/
def foldBlock (strict : Bool) (bl : Map Blob) (rev : Map (List Nat)) (E : Map Facts) (o : Nat) : Map Facts :=
  match HoonMap.get bl o with
  | none => E
  | some b =>
    let ins := foldIns bl rev E o
    if o ≠ 0 ∧ ins = [] then E else
    let preds := (ins.map (·.1)).eraseDups
    let F0 : Facts := match preds with
      | [] => []
      | q :: qs => qs.foldl (fun F q' => meet F (endOf E q')) (endOf E q)
    let F1 := match preds with
      | [q] => match HoonMap.get bl q with
        | some bq => refine o (endOf E q) bq.fin F0
        | none => F0
      | _ => F0
    let F2 := b.par.zipIdx.foldl (fun F (p, k) => match parFact strict E ins k with
      | some v => setF F p v
      | none => eraseF F p) F1
    HoonMap.put E o (b.body.foldl opF F2)

end Fold

/-- **The fold**: the order of `+bb-topo` and the end facts of the live blocks. -/
def foldRun (strict : Bool) (bl : Map Blob) : Option (List Nat × Map Fold.Facts) :=
  (bbTopo ((MapKeys.keys bl).length + 1) bl).map fun topo =>
    (topo, topo.foldl (Fold.foldBlock strict bl (revCfg bl topo)) HoonMap.empty)

/-- The fold-dead blocks: walked (so reachable) and not live; none when `+bb-topo` fails. -/
def foldDeadList (strict : Bool) (bl : Map Blob) : List Nat :=
  match foldRun strict bl with
  | some (topo, E) => topo.filter fun o => (HoonMap.get E o).isNone
  | none => []

/-- **`FoldDead strict bl o`**: `o` is a fold-dead block of `bl`. -/
def FoldDead (strict : Bool) (bl : Map Blob) (o : Nat) : Prop := o ∈ foldDeadList strict bl

instance (strict : Bool) (bl : Map Blob) (o : Nat) : Decidable (FoldDead strict bl o) :=
  inferInstanceAs (Decidable (o ∈ foldDeadList strict bl))

end Opt
end SkaModel
end Formalization
