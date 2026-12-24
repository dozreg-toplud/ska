import lemmas.Compiler.TreapList
import lemmas.Ska.Opt

/-!
# The keys of the optimizer's models on treaps (CARRIED, track TOT, run seventeen, task 3)

`Opt.MapKeys (TreapMap mugF)`: the keys in the order in which `+rep:by` visits them (the node, then the left
subtree, then the right).  CARRIED from `lemmas/Compiler/OptLinkBase.lean` (`Tr.pre_perm`, `rap_keys_nodup`,
`optMapKeys`), which does not build on this head (it reads the pill of the old link).  The text of the proofs is the
old one; only the namespace and the imports changed.
-/

namespace Formalization
namespace SkaModel
namespace TotOpt

open Nock Hoon SkaModel Compiler

namespace Tr

variable {ν : Type}

/-- The pre-order of `+rep` is a permutation of the order of `+tap`. -/
theorem pre_perm : ∀ t : Compiler.Tr ν, (t.pre).Perm t.tapL
  | Compiler.Tr.nil => List.Perm.nil
  | Compiler.Tr.node k v l r => by
    simp only [Compiler.Tr.pre, Compiler.Tr.tapL]
    have hl := pre_perm l
    have hr := pre_perm r
    refine List.Perm.trans (List.Perm.cons _ (List.Perm.append hl hr)) ?_
    refine List.Perm.trans (List.Perm.cons _ List.perm_append_comm) ?_
    exact List.perm_middle.symm

end Tr


theorem rap_keys_nodup {ν : Type} (m : TreapMap mugF ν) : ((TreapMap.rap m).map Prod.fst).Nodup := by
  have hp : ((TreapMap.rap m).map Prod.fst).Perm ((TreapMap.tap m).map Prod.fst) :=
    (Tr.pre_perm m.1).map Prod.fst
  rw [hp.nodup_iff, List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact (TreapMap.tap_pairwise m).imp fun h => h.1

/-- **The keys of the optimizer's models on treaps**: those of `rap`, the
order of `+rep:by`. -/
instance optMapKeys : Opt.MapKeys (TreapMap mugF) where
  keys m := (TreapMap.rap m).map Prod.fst
  mem_keys m k := by
    constructor
    · intro hk
      obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.1 hk
      show (TreapMap.get m k').isSome = true
      rw [(TreapMap.mem_rap m k' v).1 hm]
      rfl
    · intro hk
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hk
      exact List.mem_map.2 ⟨(k, v), (TreapMap.mem_rap m k v).2 hv, rfl⟩
  nodup m := rap_keys_nodup m


end TotOpt
end SkaModel
end Formalization
