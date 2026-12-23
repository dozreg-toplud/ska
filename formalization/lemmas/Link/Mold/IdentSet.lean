import lemmas.Link.L2Base
import lemmas.Link.Mold.Identity
import lemmas.Link.Lib.TSet
import lemmas.Compiler.TreapSet
import lemmas.Ska.Analysis

/-!
# The mold `(set identity)`, helper k7

The model's type is the set of the analysis at the treap `FinMap`, `FinMap Ana.Ident Unit`, with the encoder
`Treap.setNoun` (as `(set ring)`, helper k1).  A set stays folded: the links of `+in` are stated on it.
`hasInI_l2`, `putInI_l2` are `hasInT_l2`, `putInT_l2` (`lemmas/Link/Lib/TSet.lean`) with the key written as the run
meets it (`identNoun k`, not `TKey.enc k`).  `identSet_single`: the literal set `[id ~ ~]` of `+sweep` (Hoon 2294).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill

theorem hasInI_l2 (lib : Lib) (s : FinMap Ident Unit) (k : Ident) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.has.battery (C (identNoun k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.has.battery = some (Tone.zero (flag (Treap.has s k))) := hasInT_l2 lib s k gul tr

theorem putInI_l2 (lib : Lib) (s : FinMap Ident Unit) (k : Ident) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.put.battery (C (identNoun k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.put.battery = some (Tone.zero (Treap.setNoun (Treap.ins s k))) := putInT_l2 lib s k gul tr

/-- The set of one identity is the noun `[k ~ ~]`. -/
theorem identSet_single (k : Ident) :
    Treap.setNoun (Treap.ins (Treap.empty : FinMap Ident Unit) k) = C (identNoun k) (C (A 0) (A 0)) := by
  have h := FinMap.putInF_setNoun (Treap.empty : FinMap Ident Unit) k
  have he : (Treap.empty : FinMap Ident Unit).setNoun = A 0 := fs_empty
  rw [he] at h
  simp only [putInF, Option.some.injEq] at h
  exact h.symm

end Link
end Formalization

#print axioms Formalization.Link.hasInI_l2
#print axioms Formalization.Link.putInI_l2
#print axioms Formalization.Link.identSet_single
