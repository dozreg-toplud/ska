import proofs.Sound.Run.RunViewOfArg
import proofs.Sound.Run.RunVwKit4

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view lemmas, third part: what needs `proofs/Total`

`srcND_preViewN`: the end form of (SRC-ND).  The
rest of these lemmas is in `RunVwKit3.lean`, below the site files.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.Opt (ReadAt)

open Lazy

/-- **(SRC-ND) of the view from `SrcNDv` of the view without its block 0** (the counterpart of `argND_preViewN`): no
jump goes to the label 0 and the block of a bond is not at the label 0.  With `preViewN_psrcA` this is the field `psrc`
from `SrcFieldFlat` of a top run. -/
theorem srcND_preViewN {nex : NextL LS} {s : GenSf TM} (h : SrcNDv (viewE nex.laz.ents s) s)
    (h0 : ∀ o b j, preViewN nex s o = some b → j ∈ getJmps b.fin → j.there ≠ 0)
    (hk : ∀ o c, HoonMap.get s.soft o = some c → o ≠ 0) : SrcND nex s := by
  intro o c hc q hq hd
  obtain ⟨z, bz, hz, hbz, hdz⟩ := hd
  obtain ⟨hz', hz0⟩ := gFrom_noZero h0 hz (hk o c hc)
  rw [noZero_preViewN] at hz'
  have hbzV : viewE nex.laz.ents s z = some bz := by rw [← noZero_preViewN, noZero_ne _ hz0]; exact hbz
  exact h o c hc q hq ⟨z, bz, hz', hbzV, hdz⟩

end Formalization.SkaModel.Total
