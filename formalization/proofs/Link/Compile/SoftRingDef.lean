import proofs.Sound.Interpreter.Types
import proofs.Model.Ska.CompRingCall
import proofs.Model.Ska.Member
import proofs.Model.Checks.Ska.RawStGenCheck

/-! # The ring of a soft call: the definition

`+soft-emit` copies the ring `u.rin.s` of a soft call into `%jsf` / `%caf` / `%csf`; the model writes
`ringOfNoun` of it (`jumpOpR`, `callOpR`).  `SoftCall.rin : Option Noun` is a raw noun, so the two agree only
where the noun is the noun of a ring.

* **`SoftRing g`**: every soft call of `soft.gen` of kind `%call` or `%tail` has a `rin` that is the noun of a
  ring.  At kind 2 (the deferred `%mean`) nothing is asked: `+soft-emit` does not read `rin` there.
* `SoftRing.congr`, `softRing_of_rin` (`SoftRing` from "every entry is of kind 2 or has the ring
  of its bell in `rg`", where the rings of `rg` are nouns of rings).

This file imports the model only, so that the callee text (T4) (`HT4P`, `proofs/Link/Compile/BodyPill.lean`), the
member steps under it and the link of `+soft-done` (`proofs/Link/Run/`) can name `SoftRing`.  That the
model's run supplies `SoftRing`: `proofs/Link/Compile/SoftRingRun.lean`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Hoon

/-- **Every soft call of the gen that `+soft-emit` reads the ring of has the noun of a ring.** -/
def SoftRing (g : GenSf TM) : Prop :=
  ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ ∀ u, c.rin = some u → (ringOfNoun u).toNoun = u

/-- **`SoftRing` from the rings of the bells**: every entry is of kind 2 or holds the ring of its bell in `rg`,
and the rings of `rg` are nouns of rings. -/
theorem softRing_of_rin {rg : Bell → Option Noun} (hrg : ∀ b u, rg b = some u → (ringOfNoun u).toNoun = u)
    {g : GenSf TM} (h : ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ c.rin = rg c.b) : SoftRing g :=
  fun k c hc => by
    rcases h k c hc with h2 | e
    · exact Or.inl h2
    · refine Or.inr fun u hu => hrg c.b u ?_
      rw [← e]
      exact hu

end Formalization.Link
