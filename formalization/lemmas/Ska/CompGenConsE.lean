import lemmas.Ska.CompGenConsD
import lemmas.Ska.CompGenSevenD
import lemmas.Ska.CompGenOne
import lemmas.Ska.RawInvCLLabSplit

/-!
# The cons of two leaves under `%next`: the run taken apart, the frame's states

README Gaps 12.39, item 10.  `[[0 a] [0 b]]` (`a`, `b` at least `2`) under
`%next L th`: `+split` of the goal (`splitL_okD`), `+from` of the tail at `b`
and of the head at `a` (no state change), `+copy` of the two (`copyL`: a
fresh block hopping to the split's block, then `copyLazyL_okL`).

* `runLC_cons00_apart`: the run taken apart.
* `copyL_apart`: `copyL` as the emit and `copyLazyL`.
* `ConsSt`, `consSt_of_run`: the states of the run, the per-label specs of
  the split and of the copy, the `LabUniq` of the halves, `GrowU` from the
  start, and that no goal entry is re-pointed.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`+copy`, taken apart**: the fresh block hopping to the first's jump,
then `copyLazyL` at it. -/
theorem copyL_apart {first : NextL S} {second : Lazy S} {g g' : Gen Map} {nex : NextL S}
    (h : copyL first second g = some (nex, g')) :
    nex.th = jmp0 g.bo ∧ copyLazyL g.bo first.laz second (g.emitted ⟨[], [], Termin.hop first.th⟩) = some (nex.laz, g') := by
  unfold copyL at h
  obtain ⟨o, g0, h0, h⟩ := bind_some h
  rw [emit_apply] at h0
  simp only [Option.some.injEq, Prod.mk.injEq] at h0
  obtain ⟨rfl, rfl⟩ := h0
  obtain ⟨laz, g1, h1, h⟩ := bind_some h
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, h1⟩

/-- **The states of the cons of two leaves**: `gE` (the split's block
emitted), `gS` (after the split), `gC` (the copy's block emitted), `g1`. -/
structure ConsSt (L : Lazy S) (th : Jmp) (a b : Nat) (g0 g1 : Gen Map) (nex : NextL S) : Prop where
  ex : ∃ (hed tel hed' tel' : Lazy S) (gS : Gen Map),
    fromL b tel = some tel' ∧ fromL a hed = some hed' ∧
    HoonMap.get (g0.emitted ⟨[], [], Termin.hop th⟩).blocks g0.bo = some ⟨[], [], Termin.hop th⟩ ∧
    SplitOKD (g0.emitted ⟨[], [], Termin.hop th⟩) gS ((g0.bo, L) :: entries L) ((g0.bo, hed) :: entries hed)
      ((g0.bo, tel) :: entries tel) ∧
    Raw.LabUniq hed' ∧ Raw.LabUniq tel' ∧
    nex.th = jmp0 gS.bo ∧ gS.bo = g0.bo + 1 ∧
    HoonMap.get (gS.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩).blocks gS.bo =
      some ⟨[], [], Termin.hop (jmp0 g0.bo)⟩ ∧ gS.drop = false ∧
    CopyOKL (gS.emitted ⟨[], [], Termin.hop (jmp0 g0.bo)⟩) g1 ((gS.bo, hed') :: entries hed')
      ((gS.bo, tel') :: entries tel') ((gS.bo, nex.laz) :: entries nex.laz)
  grow : GrowU g0 g1
  norep : ∀ k ∈ (entries L).map Prod.fst, ¬ RepointG g0 g1 k
  bo : g1.bo = g0.bo + 2
  re : g0.re ≤ g1.re
  drop : g1.drop = g0.drop
  cond : g1.cond = g0.cond

end Comp
end SkaModel
end Formalization
