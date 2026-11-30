import lemmas.Compiler.CompRunHintClass

/-!
# The run link with kept hints: examples (README Gaps 25)

`sfSnd CODE` is the model of `+sound` on the code table `CODE` (`+sound-far`
at depth `3`); `soundAt_sf`: `SoundAt` of every nomm closed for it.  The
examples are what `!:` emits: the dynamic `%spot` with a constant clue around
a cons, the same in a branch of a `%6`, and two nested spots, each on every
goal with `GInv`, against `runLCH env (sfSnd cod) true msup`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

variable {ctx : Noun}

/-- The model of `+sound` on the code table `CODE`. -/
noncomputable def sfSnd (CODE : Noun) : Nomm → NeedOrd → Bool :=
  fun n d => (soundFar (nommOf CODE) 3 n d).getD false

theorem soundAt_sf (h7 : slot? 7 ctx = some compK) {CODE : Noun} (hcode : slot? 52 ctx = some CODE) {nom : Nomm}
    (hc : SfClosed (nommOf CODE) 3 nom) : SoundAt ctx (sfSnd CODE) nom :=
  soundAt_of h7 hcode fun ned => by
    obtain ⟨s, hs⟩ := soundFar_some _ 3 nom hc ned
    simp [sfSnd, hs]

end Compiler
end Formalization
