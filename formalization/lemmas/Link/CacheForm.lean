import lemmas.Link.Drv.Callee

/-!
# The final-cache form: the test arm `+callee-need` (track PIL, run seven, 2026-12-23)

`+callee-need` (Hoon 4574) is the smallest arm of the door `comp` through which `cache.gen` can grow: its last
branch is `+callee-compiled`, which on a miss compiles the SCC of the callee and returns a `gen` with a larger
cache.  The link scripts state such an arm in the final-cache form (`cache=dict(..)` of its entry in
`tools/linkgen/spec.txt`; the form is described at the head of that file).

This file holds what the TEST entry of `+callee-need` names, and nothing that another file needs:

* **`calleeNeedT`**: the arm on typed tables, the way `calleeSureX` of track DRV is `+callee-sure` on the cache of
  the poke model.  The tables are the five that the arm reads in the payload of the door (`call.cole.jets.long-ska`,
  `jets-hot`, `scc`, `map-local`, `top`); the cache is ONE fixed cache `U` (the final one), at which
  `+callee-compiled` is a hit.  It is a twin for the test of the form: the model of the driver is `Drv.needOf`, and
  the refinement to it is track DRV's (not stated here).
* The links of `+has:in` at a key that is a bell and of `+get:by` at a key that is any noun, with the encoders
  written out (track LIB's `hasInT_l2`, `getByT_l2`; the form a generated script rewrites with).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec SkaModel.PokeM SkaModel.Total SkaModel.Ana Compiler Pill
open Formalization.SkaModel.Raw.RawStGenCheck

/-- **`+callee-need`** (Hoon 4574) on typed tables and one fixed cache `U`. -/
noncomputable def calleeNeedT (callm : FinMap Bell Noun) (hot : FinMap Noun NeedOrd) (scc : FinMap Bell Unit)
    (ml : FinMap Bell (Straight TM)) (top : FinMap Bell NeedOrd) (U : CacheX) (b : Bell) : Option NeedOrd :=
  match (Treap.get callm b).bind (Treap.get hot) with
  | some nd => some nd
  | none =>
    if Treap.has scc b then
      match Treap.get ml b with
      | some s => some s.need
      | none => some ((Treap.get top b).getD NeedOrd.none)
    else calleeCompiledX U b

/-- **`+has:in`** on a set of bells. -/
theorem hasInB_l2 (lib : Lib) (s : FinMap Bell Unit) (k : Bell) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.has.battery (C k.toNoun (C in.battery (C (Treap.setNoun s) layer2))))
      in.has.battery = some (Tone.zero (flag (Treap.has s k))) :=
  hasInT_l2 lib s k gul tr

/-- **`+get:by`** on a map whose keys are any nouns. -/
theorem getByN_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C k (C by.battery (C (FinMap.toNoun f m) layer2))))
      by.get.battery = some (Tone.zero (unitNoun f (Treap.get m k))) :=
  getByT_l2 lib f m k gul tr

end Link
end Formalization

#print axioms Formalization.Link.hasInB_l2
#print axioms Formalization.Link.getByN_l2
