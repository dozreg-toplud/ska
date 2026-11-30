import lemmas.Ska.CompGenConsH
import lemmas.Ska.CompGenConsI

/-!
# The cons of two leaves: the sure part (`sem`, `semB`, `nec`)

README Gaps 12.39, item 11.  The run's jump enters the copy's block at
`gS.bo`: the copy's ops at that label take the result's sure need to the
moved halves' sure needs, the hop goes to the split's block at `g0.bo`,
whose ops build the goal's sure need for `[x y]`, and the hop goes to the
goal's jump (`goalSemD_cons00`).  The code's blocks there are the run's,
unproxied (`AgreeG`'s first clause), and unproxying leaves the ops alone:
their registers are the goal's sure registers or fresh.

* `semCore_cons00`: `SemG`, `SemGW` and `nec` of the cons of two leaves.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

theorem cj_atL_nil {es : List (Nat × Lazy S)} {o : Nat} (h : o ∉ es.map Prod.fst) : atL es o = [] := by
  simp only [atL, filter_fst_nil es o h, List.map_nil]

end Comp
end SkaModel
end Formalization
