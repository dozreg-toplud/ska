import lemmas.Fin.FinFallRead
import lemmas.Bwd.BwdNeedDetS

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (NEED-DET-M) gives the backward track's `NeedDetS` (track FIN, run twenty)

`NeedDetM lib need b` (`FinFallRead.lean`) is (NEED-DET) said of `+mink` on the formula of the bell, within the
fuel of the run.  `NeedDetS code need gul` (`lemmas/Bwd/BwdNeedDetS.lean`) is the named premise of the backward
track's `ToneRel` clause: the same of the reference on the nomm of the code table, the fuel not kept.  The second
follows from the first at every bell: a nomm with `Annot` returns what `+mink` returns on its formula
(`nomm_agree`, which keeps no fuel: so the fuel of `NeedDetS` is existential), on `x` and on the rebuilt `y`
(`Reb.fits`).  So ONE named hypothesis, `NeedDetM`, stands under both readers.
-/

set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {gul : Noun}

/-- **`NeedDetS` from (NEED-DET-M) at every bell.** -/
theorem needDetS_of_needDetM {code : Bell → Option Nomm} {need : Bell → Option NeedOrd} (hc : CodeOK libT code)
    (h : ∀ b, NeedDetM libT need b) : NeedDetS (gul := gul) code need := by
  intro b nm nd x y t m r hcb hn hx hreb hr
  have hA := hc b nm hcb
  obtain ⟨n, hmx⟩ := (nomm_agree libT gul code hc hA hx t r).2 ⟨m, hr⟩
  obtain ⟨j, r', -, hmy, hts⟩ := h b nd gul n t x y r hn hx hreb hmx
  obtain ⟨m', hm'⟩ := (nomm_agree libT gul code hc hA (Reb.fits hx hreb) t r').1 ⟨j, hmy⟩
  exact ⟨m', r', hm', hts⟩

#print axioms needDetS_of_needDetM

end Formalization.SkaModel.RunSpec
