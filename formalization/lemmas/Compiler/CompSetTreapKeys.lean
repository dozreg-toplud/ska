import lemmas.Compiler.TreapList
import lemmas.Run.Model.Compiler.CompSetTreapKeys

/-!
# The computable `(set @)` in the pill's order, below the models' checks (tracks I20, I21)

`TSet` (the canonical treap with the pill's `+mug`), its members in fold order and `canonKeys`: the
members of a list, each once, in the order `+rep:in` / `+rep:by` folds the treap that holds them.
This file imports only `TreapList`, so that a container of a check file (`LS`, `FM` of
`Ska/CompCall.lean`, whose `toList` / `keys` are the order of the insertions) can be given the
pill's order at its definition: `toList s := canonKeys s.l`, `keys m := canonKeys m.ks`.  With
that one change every guard of the library that runs a model over `LS` / `FM` runs it in the order
of the theorems (measured on a scratch tree, report `track-I21`, section 2: all pass).  The `HoonSet`
instance of `TSet` and the link to `CSet` (`ts_toList_cs`, `ts_hom`) are in `Compiler/CompSetTreap.lean`.
-/

namespace Formalization
namespace Compiler

open Nock Hoon SkaModel SkaModel.Comp


namespace TSet






end TSet




end Compiler
end Formalization
