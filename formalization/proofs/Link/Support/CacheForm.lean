import proofs.Link.Compile.Callee
import proofs.Link.Compile.Grow

/-!
# The final-cache form: the test arm `+callee-need`

`+callee-need` (Hoon 4661) is the smallest arm of the door `comp` through which `cache.gen` can grow: its last
branch is `+callee-compiled`, which on a miss compiles the SCC of the callee and returns a `gen` with a larger
cache.  The link scripts state such an arm in the final-cache form (`cache=dict(..)` of its entry in
`proofs/generated/tools/linkgen/spec.txt`; the form is described at the head of that file).

This file holds what the TEST entry of `+callee-need` names, and nothing that another file needs:

* **`calleeNeedG`**: the arm on typed tables, the way `calleeSureX` is `+callee-sure` on the cache of
  the poke model.  The tables are the five that the arm reads in the payload of the door (`call.cole.jets.long-ska`,
  `jets-hot`, `scc`, `map-local`, `top`); the cache is ONE fixed cache `U` (the final one), at which
  `+callee-compiled` is a hit.  It is a restated function for the test of the form: the model of the driver is `Drv.needOf`, and
  the refinement to it is not stated here.
* The links of `+has:in` at a key that is a bell and of `+get:by` at a key that is any noun, with the encoders
  written out (`hasInT_link`, `getByT_link`; the form a generated script rewrites with).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **`+has:in`** on a set of bells, the set under `FinMap.setNoun` (the encoder an entry's hypothesis names; the
library's link has the class's `Treap.setNoun`, which no rewrite finds in it). -/
theorem hasInB_link (lib : Lib) (s : FinMap Bell Unit) (k : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.has.battery (C k.toNoun (C in.battery (C (FinMap.setNoun s) layer2))))
      in.has.battery = some (Tone.zero (flag (Treap.has s k))) :=
  hasInT_link lib s k gul tr

/-- **`+get:by`** on a map whose keys are any nouns. -/
theorem getByN_link (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C k (C by.battery (C (FinMap.toNoun f m) layer2))))
      by.get.battery = some (Tone.zero (unitNoun f (Treap.get m k))) :=
  getByT_link lib f m k gul tr

/-! ## The growing form: the model as a function of an environment (`Grow`) -/

/-- A read of the environment, lifted into a state monad (the leaf of `Grow.leaf`). -/
def readM {ε σ α : Type} (f : ε → Option α) : ε → StateT σ Option α := fun e s => (f e).map fun v => (v, s)

/-- **`+callee-need` with no hot jet, over the need that `+callee-compiled` returns** (`need b`):
`calleeNeedX` is this at `need := calleeCompiledX c`. -/
noncomputable def calleeNeedG (scc : FinMap Bell Unit) (ml : FinMap Bell (Straight TM)) (top : FinMap Bell NeedOrd)
    (need : Bell → Option NeedOrd) (b : Bell) : Option NeedOrd :=
  if Treap.has scc b = true then some (((Treap.get ml b).map (·.need)).getD ((Treap.get top b).getD NeedOrd.none))
  else need b

/-- The product of `+gut:by` at the default `[%none ~]`, as the run leaves it. -/
theorem gutNone_noun (o : Option NeedOrd) :
    (o.map NeedOrd.toNoun).getD (C (A 1701736302) (A 0)) = (o.getD NeedOrd.none).toNoun := by
  cases o <;> rfl

/-- `jets-hot` is `~`: the noun of the empty map. -/
theorem hot_empty : A 0 = FinMap.toNoun NeedOrd.toNoun (Treap.empty : FinMap Noun NeedOrd) :=
  (State.toNoun_empty _).symm

/-- The `biff` over the empty map of hot jets. -/
theorem bind_hot_empty (o : Option Ring) :
    o.bind (fun r => Treap.get (Treap.empty : FinMap Noun NeedOrd) r.toNoun) = none := by
  cases o
  · rfl
  · exact Treap.get_empty _

end Link
end Formalization
