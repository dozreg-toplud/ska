import proofs.Sound.Optimizer.OptAliasModel
import proofs.Sound.Optimizer.OptSwitch
import proofs.Sound.Optimizer.OptDeadSim
import proofs.Sound.Optimizer.OptTrimBr
import proofs.Model.Ska.OptAliasField

/-!
# Paths of blocks, and "a register is read only after its definition"

* `allDefs`: the registers that a map of blocks defines, by an op or as a parameter.
* `BPath bl`: the paths of blocks from the entry block `0`.
* `DefFirst bl`: on every path of blocks from `0`, a register that has a definition is read only after it.

`+alias` renames a read of an eliminated register `d` to `rn d` in every later block, which is right only if the
register `rn d` is not written again between the eliminated op and the read.  So the proof about the pass needs
single assignment of the input.  For example, with block `0` `[%mov 1 2] [%imm 5 1]` ending in `[%hop ~ 1]`, block
`1` `[%don 2]` and two arguments, `+alias` drops the `%mov` and makes block `1` `[%don 1]`, which returns `5` in the
place of the second argument.  The compiler writes each register once, so no formula gives such blocks.
-/

namespace Formalization
namespace SkaModel
namespace Opt
open Nock
variable {Map : Type → Type} [HoonMap Map] [MapKeys Map]

set_option linter.unusedSectionVars false



/-- The definitions of the whole map. -/
def allDefs (bl : Map Blob) : List Nat :=
  (MapKeys.keys bl).flatMap fun o => ((HoonMap.get bl o).map blockDefs).getD []

/-- A path of blocks from `0` along jumps, the last block first. -/
inductive BPath (bl : Map Blob) : List Nat → Prop
  | start : BPath bl [0]
  | step {p : List Nat} {o : Nat} {b : Blob} {j : Jmp} :
      BPath bl (o :: p) → HoonMap.get bl o = some b → j ∈ getJmps b.fin → BPath bl (j.there :: o :: p)

/-- On every path of blocks from `0`, a register with a definition is read
(by an op at position `i`, or by the end at `i = |body|`) only after it is
defined: by a parameter of the block, an earlier op of it, or an earlier
block of the path. -/
def DefFirst (bl : Map Blob) : Prop :=
  ∀ o p b, BPath bl (o :: p) → HoonMap.get bl o = some b →
    ∀ i r, (r ∈ ((b.body.drop i).head?.map aliasReads).getD [] ∨ (i = b.body.length ∧ r ∈ finRegs b.fin)) →
      r ∈ allDefs bl →
      r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨
        ∃ o' ∈ p, ∃ b', HoonMap.get bl o' = some b' ∧ r ∈ blockDefs b'

end Opt
end SkaModel
end Formalization
