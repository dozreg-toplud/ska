import lemmas.Total.OptCarry.OptAliasLti

/-! CARRIED (track TOT, run eighteen, `carry18.py`) from `lemmas/Ska/OptAliasSSA.lean`, which does not build on
this head by its imports only.  The text is the old one; the declarations that the totality of `+optimize`
does not use are cut, the namespace is mapped under `TotOpt`, the imports are mapped. -/
/-!
# Single assignment as the compiler has it, carried by the driver

## What the real compiler does (`tools/hoon/ssacheck.hoon`)

`AliasSSA` of `OptAliasField.lean` was checked on raw `+comp` output and after
every pass of every round of `+optimize` (so at every call of `+alias`), over
the 143 cases of `optcheck.hoon`, the 41 formulas of `aliascheck.hoon`, and
`thread-a/b/c.hoon` with the subject unknown and known: 553 compiles, 955
calls of `+alias`.

* `DefFirst` holds everywhere (56085 reads of registers with a definition
  checked on raw code, 72162 at the calls).
* `DefOnce` is false: it fails on 32 raw compiles and at 26 calls, always on
  the fill of `+crash-need`.  A need for the parts of an atom makes the block
  `[%cel a] [%imm 0 x1] .. [%imm 0 xk]` and `[%bom ~]`, the `%cel` always
  crashing, and `x1` is often `a` itself, which already has a definition (a
  parameter of the block before, or the destination of an `%inc`).  The
  smallest formulas are `[10 [6 0 1] 5 [0 6] 0 1]` (raw blocks `4` with
  parameter `9`, then `3` = `[%cel 9] [%imm 0 9] [%imm 0 10]`, `[%bom ~]`) and
  `[7 [5 [0 14] 1 5] 10 [2 0 3] 0 1]`; `+eval-blob` of the optimized code
  agrees with `+mock` on them (both crash), and the thread cases agree too, so
  no miscompile comes of it.  This was measured before commit `af5cc39`, which
  applied the change: `+crash-need` no longer fills the register it tests.

The property that holds everywhere (raw, every pass, every call of `+alias`)
is `DefOnceB`: on the blocks reachable from `0`, a register has at most one
definition that is not a *dead fill*, a dead fill of `r` being an `%imm` into
`r` in a block that ends in `%bom`, followed there by `%imm` ops only, with
every read of `r` in a reachable block in that block before it.  Both
restrictions are needed: without reachability it fails on raw code (blocks
that no jump reaches read the register), and without "followed by `%imm` ops
only" it fails after `+remove-hops` merges the `%inc` into the fill's block
(the `%inc` is then itself an op of a `%bom` block followed by a read).

## Why `DefOnceB` is what `+alias` needs

`+alias` keeps `old` global to the walk, so a dropped `%imm 0 x` of a fill
(when another register is known to hold `0` there) renames every later read of
`x`.  Under `DefOnceB` a register with a dead fill is read nowhere but in the
fill's block, before the fill, so no read follows the rename; the ops after the
fill are `%imm` ops whose facts nobody reads, since the block ends in `%bom`
and has no successor.  `AliasFieldSSAB` is `AliasFieldSSA` with `AliasSSAB`
(`DefOnceB` and `DefFirst`) in place of `AliasSSA`.

## The driver

`DInvS` is `DInvT`, `AliasSSAB` and `NoLti` (no end is `%lti`, which
`aliasFin` does not rename; `OptAliasLti.lean`).  `SSAKeep fuel` lists, one field per pass,
that `+remove-hops`, `+remove-useless-branching`, `+remove-empty-middle`,
`+trim-trace-hints` and `+remove-dead-code` keep `AliasSSAB` (the field
`alias` of `DriverRestSSA` gives it back for `+alias`).  **`optimize_keeps_ssa`**:
`optimizeF` keeps the code on blocks with `DInvS`, given `DriverRestSSA` (the
field `alias` at `DInvS`, the real trim pass, the model switch pass) and
`SSAKeep`.  With the model of `+alias` the first is `AliasFieldSSAB`
(`driverRestSSA_of_aliasM`).
-/

namespace Formalization
namespace SkaModel
namespace TotOpt
namespace Opt
open Formalization.SkaModel.Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false

/-- A read of `r` at place `i` of block `b`: by its op `i`, or by its end when
`i = |body|` (the reads of `DefFirst`). -/
def ReadAt (b : Blob) (i r : Nat) : Prop :=
  r ∈ ((b.body.drop i).head?.map aliasReads).getD [] ∨ (i = b.body.length ∧ r ∈ finRegs b.fin)

/-- A place that defines `r`: a parameter of block `o` (`(o, none)`) or its
op `i` (`(o, some i)`). -/
def DefSite (bl : Map Blob) (r : Nat) : Nat × Option Nat → Prop
  | (o, none) => ∃ b, HoonMap.get bl o = some b ∧ r ∈ b.par
  | (o, some i) => ∃ b op, HoonMap.get bl o = some b ∧ b.body[i]? = some op ∧ aliasDst op = some r

/-- **A dead fill** of `r` (`+crash-need`): op `i` of block `o` is an `%imm`
into `r`, the block ends in `%bom`, every op from `i` on is an `%imm`, and every
read of `r` in a block reachable from `0` is in block `o` before `i`. -/
def DeadFill (bl : Map Blob) (r o i : Nat) : Prop :=
  ∃ b, HoonMap.get bl o = some b ∧ (∃ u, b.fin = Termin.bom u) ∧
    (∃ n, b.body[i]? = some (Pole.imm n r)) ∧
    (∀ op ∈ b.body.drop i, ∃ n d, op = Pole.imm n d) ∧
    ∀ o' b' j, Reach bl o' → HoonMap.get bl o' = some b' → ReadAt b' j r → o' = o ∧ j < i

/-- A definition that counts: at a reachable block, and not a dead fill. -/
def LiveDef (bl : Map Blob) (r : Nat) (s : Nat × Option Nat) : Prop :=
  Reach bl s.1 ∧ DefSite bl r s ∧ ∀ i, s.2 = some i → ¬ DeadFill bl r s.1 i

/-- **`DefOnceB`**: every register has at most one definition that counts
(checked on the real compiler: `tools/hoon/ssacheck.hoon`). -/
def DefOnceB (bl : Map Blob) : Prop :=
  ∀ r s s', LiveDef bl r s → LiveDef bl r s' → s = s'

/-- **Single assignment as the compiler has it**: `DefOnceB` and `DefFirst`. -/
def AliasSSAB (bl : Map Blob) : Prop := DefOnceB bl ∧ DefFirst bl

/-- The block invariant the driver carries: `DInvT`, single assignment, and
no `%lti` end (`OptAliasLti.lean`). -/
def DInvS (bl : Map Blob) (Br : Map Blob → Prop := fun bl => ∃ K, TrimBr bl K) : Prop :=
  DInvT bl Br ∧ AliasSSAB bl ∧ NoLti bl

end Opt
end TotOpt
end SkaModel
end Formalization
