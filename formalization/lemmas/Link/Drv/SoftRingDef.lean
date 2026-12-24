import lemmas.Ska.Types
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.Member
import lemmas.Run.Model.Checks.Ska.RawStGenCheck

/-! # The ring of a soft call: the definition (track DRV, runs eight and nine, 2026-12-24)

`+soft-emit` (Hoon 5437) copies the ring `u.rin.s` of a soft call into `%jsf` / `%caf` / `%csf`; the model writes
`ringOfNoun` of it (`jumpOpR`, `callOpR`).  `SoftCall.rin : Option Noun` is a raw noun, so the two agree only
where the noun is the noun of a ring.

* **`SoftRing g`**: every soft call of `soft.gen` of kind `%call` or `%tail` has a `rin` that is the noun of a
  ring.  At kind 2 (the deferred `%mean`) nothing is asked: `+soft-emit` does not read `rin` there.
* `softRing_fresh`, `SoftRing.congr`, `softRing_of_rin` (`SoftRing` from "every entry is of kind 2 or has the ring
  of its bell in `rg`", where the rings of `rg` are nouns of rings).

This file imports the model only, so that the callee text (T4) (`HT4P`, `lemmas/Link/Drv/BodyPill.lean`), the
member steps under it and the link of `+soft-done` (`lemmas/Link/Pg/`) can name `SoftRing`.  The definition and
the three lemmas were in `SoftRing.lean` in run eight, word for word; `softRing_of_cole` stays there.  That the
model's run supplies `SoftRing`: `lemmas/Link/Drv/SoftRingRun.lean`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Hoon

/-- **Every soft call of the gen that `+soft-emit` reads the ring of has the noun of a ring.** -/
def SoftRing (g : GenSf TM) : Prop :=
  ∀ k c, HoonMap.get g.soft k = some c → c.kin = 2 ∨ ∀ u, c.rin = some u → (ringOfNoun u).toNoun = u

/-- The fresh gen has no soft call. -/
theorem softRing_fresh (g : Gen TM) : SoftRing (GenSf.ofGen g) := fun k c h => by
  have h' : HoonMap.get (HoonMap.empty : TM SoftCall) k = some c := h
  rw [HoonMap.get_empty] at h'
  cases h'

/-- `SoftRing` reads `soft.gen` only. -/
theorem SoftRing.congr {g g' : GenSf TM} (h : SoftRing g) (e : g'.soft = g.soft) : SoftRing g' := fun k c hc =>
  h k c (e ▸ hc)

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

#print axioms Formalization.Link.softRing_fresh
#print axioms Formalization.Link.softRing_of_rin
