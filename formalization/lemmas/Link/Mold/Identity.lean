import lemmas.Link.L2Base
import lemmas.Link.Mold.Sock
import lemmas.Ska.Analysis

/-!
# The mold `identity` (`+$  identity  [more=sock fol=^]`, Hoon line 641), helper k4

The model's type is `Ana.Ident`, the pair `Sock × Noun`, with the encoder `Ana.identNoun` (`lemmas/Ska/Analysis.lean`).
The encoder is not recursive: a script names the equation `identNoun_mk`.
-/

namespace Formalization
namespace Link

open Nock SkaModel

/-- The encoder at a pair (named in the `simp` of the entry). -/
theorem identNoun_mk (s : Sock) (f : Noun) : Ana.identNoun (s, f) = C s.toNoun f := rfl

/-- Every value of the mold is a cell. -/
theorem identNoun_wut (i : Ana.Ident) : wut (Ana.identNoun i) = A 0 := rfl

/-- The encoder is injective: `=(a b)` on the nouns is `a = b`. -/
@[simp] theorem identNoun_inj_iff {a b : Ana.Ident} : Ana.identNoun a = Ana.identNoun b ↔ a = b := by
  obtain ⟨s, f⟩ := a; obtain ⟨t, g⟩ := b
  simp [Ana.identNoun, C]

end Link
end Formalization

#print axioms Formalization.Link.identNoun_inj_iff
