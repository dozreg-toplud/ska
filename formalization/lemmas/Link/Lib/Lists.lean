import lemmas.Link.StdLib
import lemmas.Hoon.Lists

/-!
# Library links: the list arms of `hoon.hoon` (track LIB)

Each theorem is the November link of the arm (`lemmas/Hoon/Lists.lean`, over `nock` on `listN`) moved to the form
the generated layer two consumes: over `minkR`, for every trace and scry gate, the sample in the encoder of the
model's type (`listNoun f l`), the result the function the compiler's model calls.  The context is the pill's
own core (`Pill.layer2`) where the arm reads arms of it.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+flop`**: `List.reverse`, on a list of any encoder (`+flop` is wet: one formula for all its bells). -/
theorem flop_l2 (lib : Lib) {α : Type} (f : α → Noun) (l : List α) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C flop.battery (C (listNoun f l) layer2)) flop.battery
      = some (Tone.zero (listNoun f l.reverse)) := by
  rw [listNoun_listN, listNoun_listN, List.map_reverse]
  exact minkR_of_nock lib gul tr (flop_gate layer2 homoIn_layer2 _)

#print axioms flop_l2

end Link
end Formalization
