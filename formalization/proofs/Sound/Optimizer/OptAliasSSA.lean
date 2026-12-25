import proofs.Sound.Optimizer.OptAliasLti

/-!
# Single assignment as the compiler has it

* `DefOnceB`: on the blocks reachable from `0`, a register has at most one definition that is not a *dead fill*
  (`DeadFill`).  A dead fill of `r` is an `%imm` into `r` in a block that ends in `%bom`, followed there by `%imm` ops
  only, with every read of `r` in a reachable block in that block before it.  Such a block, `[%cel a] [%imm 0 x1] ..
  [%imm 0 xk]` and `[%bom ~]`, is what `+crash-need` emits: a need for the parts of an atom, with a `%cel` that always
  crashes.
* `AliasSSAB`: `DefOnceB` and `DefFirst` (`OptAliasField.lean`).
* `DInvS`: the block invariant `DInvT` with `AliasSSAB` and `NoLti` (no end is `%lti`, which `aliasFin` does not
  rename; `OptAliasLti.lean`).

Both restrictions of a dead fill are needed: without reachability it fails on raw code (blocks that no jump reaches
read the register), and without "followed by `%imm` ops only" it fails after `+remove-hops` merges the `%inc` into
the fill's block (the `%inc` is then itself an op of a `%bom` block followed by a read).

`+alias` keeps `old` global to the walk, so a dropped `%imm 0 x` of a fill (when another register is known to hold
`0` there) renames every later read of `x`.  Under `DefOnceB` a register with a dead fill is read nowhere but in the
fill's block, before the fill, so no read follows the rename.
-/

namespace Formalization
namespace SkaModel
namespace Opt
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

/-- **`DefOnceB`**: every register has at most one definition that counts. -/
def DefOnceB (bl : Map Blob) : Prop :=
  ∀ r s s', LiveDef bl r s → LiveDef bl r s' → s = s'

/-- **Single assignment as the compiler has it**: `DefOnceB` and `DefFirst`. -/
def AliasSSAB (bl : Map Blob) : Prop := DefOnceB bl ∧ DefFirst bl

/-- The block invariant the driver carries: `DInvT`, single assignment, and
no `%lti` end (`OptAliasLti.lean`). -/
def DInvS (bl : Map Blob) (Br : Map Blob → Prop := fun bl => ∃ K, TrimBr bl K) : Prop :=
  DInvT bl Br ∧ AliasSSAB bl ∧ NoLti bl

/-- The invariant of `topo` and `rev` the driver carries: `TopoInv` and
`RevSound`. -/
abbrev TopoInvR (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) : Prop :=
  TopoInv bl topo rev ∧ RevSound bl topo rev

end Opt
end SkaModel
end Formalization
