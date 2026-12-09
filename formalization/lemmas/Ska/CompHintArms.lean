import lemmas.Ska.CompRunLCM
import lemmas.Ska.FolLoop

/-!
# The arms the hint cases of `+run` use (README Gaps 24)

* `Nomm.noHint`: no `%11`, `%12`, `%mean` anywhere.

`pastIfL` (`+past-if`) and `meanKonst` (`+mean-konst`) are in `CompRunLC.lean`, before the one
run `runLCX` whose hint cases read them (track M52).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel

/-- No hint, no scry, no `%mean`. -/
def Nomm.noHint : Nomm → Bool
  | Nomm.cons p q => p.noHint && q.noHint
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n2 p q _ => p.noHint && q.noHint
  | Nomm.n3 p => p.noHint
  | Nomm.n4 p => p.noHint
  | Nomm.n5 p q => p.noHint && q.noHint
  | Nomm.n6 p q r => p.noHint && q.noHint && r.noHint
  | Nomm.n7 p q => p.noHint && q.noHint
  | Nomm.n10 _ v q => v.noHint && q.noHint
  | Nomm.n11s _ _ _ => false
  | Nomm.n11d _ _ _ _ => false
  | Nomm.n12 _ _ => false
  | Nomm.mean _ _ _ _ _ => false

end SkaModel
end Formalization
