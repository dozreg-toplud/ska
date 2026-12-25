import proofs.Link.Support.SecondFactBase
import proofs.Link.Molds.Sock
import proofs.Sound.Analysis.Analysis

/-!
# The mold `identity` (`+$ identity [more=sock fol=^]`, Hoon line 641)

The model's type is `Ana.Ident`, the pair `Sock × Noun`, with the encoder `Ana.identNoun` (`proofs/Sound/Analysis/Analysis.lean`).
The encoder is not recursive: a script names the equation `identNoun_mk`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- The encoder at a pair (named in the `simp` of the entry). -/
theorem identNoun_mk (s : Sock) (f : Noun) : Ana.identNoun (s, f) = C s.toNoun f := rfl

end Link
end Formalization
