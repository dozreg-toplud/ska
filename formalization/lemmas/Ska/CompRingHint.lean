import lemmas.Ska.CompRingStraight
import lemmas.Ska.CompRingRunHEq

/-!
# The hinted run through rings simulates the one with no ring (track R2)

The hint cases of `runLCHR` (`CompRingRunH.lean`) emit only plain ops (`%hse`, `%hsp`, `%hde`,
`%hdp`, `%hce`, `%hcp`, `%spy`) and read the environment through `meanKonst` (its `pure`) and
`cod`, never its rings.  So the simulation of `CompRingSim.lean` goes through them.

* `pastIfL_sim`, `lazyBound_sim`: the two arms of the hint cases.
* **`runLCHR_sim`**: `runLCHR env` simulates `runLCHR env.noRing` over any relation of blocks
  that relates the call blocks of every callee, by one induction over the nomm (the hinted twin
  of `runLCMR_sim`).
* **`runLCHR_rings`**: against `runLCH env.noRing`, over `BRing env.rings none`.
* **`ringsH`**: `RingsRel env.rings none` of `finishLUR (runLCHR env snd true ~)` and `finishLUCH
  env.noRing snd` (what `GateRestH.erase` and `GateRestH.uniform` ask, and the hinted half of
  `RingLeaves.uniR` / `uni0`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]
variable {B : Blob → Blob → Prop} [BlobRel B]

cm_sim pastIfL by unfold pastIfL; cmsim
cm_sim lazyBound by unfold lazyBound; cmsim

theorem meanKonst_noRing (env : CallEnv) (b : Bell) (k : Option Noun) : meanKonst env.noRing b k = meanKonst env b k := rfl

section Keys
variable [HoonMapKeys Map]

/-- **The hinted run through rings simulates the hinted run with no ring over `B`**, when `B`
relates the call blocks of every callee. -/
theorem runLCHR_sim (env : CallEnv) (hc : ∀ b, CallRel B b (env.ring b)) (snd : Nomm → NeedOrd → Bool) (mono : Bool) :
    ∀ (nm : Nomm) (sup : Option Nomm) (goal : CGoalL S) (region : List Nat),
      CMSim (Map := Map) B (runLCHR env snd mono sup nm goal region) (runLCHR env.noRing snd mono sup nm goal region) := by
  intro nm
  induction nm <;> intro sup goal region <;> simp only [runLCHR, runLCHG, runLCX, noRing_cod, meanKonst_noRing] <;> cmsim

/-- **The hinted run through rings and the hinted run with no ring**, over the rings. -/
theorem runLCHR_rings (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mono : Bool) (nm : Nomm) (sup : Option Nomm)
    (goal : CGoalL S) (region : List Nat) :
    CMSim (Map := Map) (BRing env.rings fun _ => Option.none) (runLCHR env snd mono sup nm goal region)
      (runLCH env.noRing snd mono sup nm goal region) := by
  rw [← runLCHR_noRing env.noRing (fun _ => rfl) snd mono nm]
  exact runLCHR_sim env (callRel_rings env) snd mono nm sup goal region

/-- **The hinted `+compile-unary` through rings and with none**: the hinted `RingEraseU`, the
ring compile has the rings of `env` in every block, the other none. -/
theorem ringsH (hK : KeysCongr Map) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    RingsRel env.rings (fun _ => Option.none) (finishLUR (S := S) (Map := Map) (runLCHR env snd true Option.none) nm)
      (finishLUCH (S := S) env.noRing snd nm) :=
  finishLUR_rings (R0 := runLCH env.noRing snd true Option.none) hK nm
    (runLCHR_rings env snd true nm Option.none CGoalL.done [])

end Keys

end Comp
end SkaModel
end Formalization
