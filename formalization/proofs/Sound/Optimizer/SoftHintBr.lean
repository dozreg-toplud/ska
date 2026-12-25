import proofs.Sound.Optimizer.OptTrimSim

/-!
# The keys of the trace hints that the trim walk keeps

`keptW`: the keys of trace hints that the walk of `+trim-trace-hints` keeps.  `+optimize`'s preservation of the code
reads a bracket `∃ K, Opt.TrimBr s.blocks K` at every `+trim-trace-hints`, and that bracket is FALSE of some real code
with a deferred `%mean`: at the JOIN of `+soft-emit`'s deferred `%mean` (the block `[rum]` that both sides of the flag
`f` of the tries reach) the plain side brings the frame of `%hmp a v` (key `%defer`), and the fail side that of
`%hdp %mean rub` (key `%clue %mean rub`).  The bracket that holds reads the hint ops of the keys that the pass KEEPS
as frames without key: the simulation keeps these frames on both traces.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt

variable {Map : Type → Type} [HoonMap Map]

-- `eraseOp`, `TrimBrE`, `eraseOp_false`, `trimBrE_false` live in `proofs/Sound/Optimizer/OptTrim.lean` (the
-- simulation of `proofs/Sound/Optimizer/OptTrimSim.lean` reads them); the names here are exports.
export Opt (eraseOp TrimBrE eraseOp_false trimBrE_false)

section
variable [MapKeys Map]

/-- **The keys `+trim-trace-hints` keeps** on `bl` at `topo`, `rev`: unsafe after the walk, or opened by no
op (`trimDrop` false at every op of the key); every key where the walk does not return (the pass then
returns nothing). -/
def keptW (bl : Map Blob) (topo : List Nat) (rev : Map (List Nat)) (k : TKey) : Bool :=
  match trimWalk bl rev topo HoonMap.empty fun _ => false with
  | some uns => uns k || !decide (k ∈ trimOpened bl)
  | none => true

end

end Glue
end SkaModel
end Formalization
