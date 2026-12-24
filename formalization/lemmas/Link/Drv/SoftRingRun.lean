import lemmas.Run.SoftRingWalk
import lemmas.Run.LawRun
import lemmas.Fin.FinCompose
import lemmas.Link.Drv.SoftRingDef

/-! # The model's run supplies `SoftRing` (track DRV, run nine, 2026-12-24)

The walk `lemmas/Run/SoftRingWalk.lean` in the forms of the member step of `+compile-scc`.

* `softQ_run`: behind `+run` in the soft mode (`runModel false env ..`) from a state with no soft call, every
  entry of `soft.gen` is of kind 2 or holds `env.ring` of its bell.
* `softQ_memberRes`: the same of the state that `memberRes` hands to `finish` (`+collapse-shape` writes the `Gen`
  part only).
* **`softRing_done`**: `SoftRing s3` of the state behind `+coerce-lazy`, which is the gen that `+soft-done`
  gets, from the run and the coerce as the member steps have them (`MemberSteps.run`, `.coerce`), when the rings
  of the environment are nouns of rings (`hrg`; at the instance of the poke that is `ColeRing` of
  `call.cole.jets`).
* **`softRing_finish`**: the same said of the model's `memberRes` and `finishS`: `finishS` runs `softDone` at a
  gen with `SoftRing`.

`hrg` is a hypothesis about the ENVIRONMENT, not about the gen: the gen's part is the theorem. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.Hoon Lazy

/-- **Behind the soft run from a state with no soft call**: every entry is of kind 2 or holds the ring of its
bell in the environment. -/
theorem softQ_run {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {g0 : Gen TM} {nex : NextL LS} {s1 : GenSf TM}
    (h : runModel false env snd sup nm goal region (GenSf.ofGen g0) = some (nex, s1)) :
    SR.SoftQ env.ring s1 :=
  SR.runLCS2_softQ env snd sup nm goal region (GenSf.ofGen g0) s1 nex h (SR.SoftQ.empty rfl)

/-- **The state that `memberRes` hands to `finish`.** -/
theorem softQ_memberRes {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock}
    {r : MemRes LS} {st : GenSf TM} (h : memberRes env snd nm less = some (r, st)) : SR.SoftQ env.ring st := by
  cases less with
  | void => exact nomatch h
  | mk cape dat =>
    obtain ⟨nex, s1, g2, hrun, _, _, _, _, rfl⟩ := memberRes_steps h
    exact (softQ_run hrun).congr rfl

/-- **The gen that `+soft-done` gets has `SoftRing`**, in the form of the member steps: the run from the first
state of a compile, a state `st` with its `soft.gen` (the one behind `+collapse-shape`), and `+coerce-lazy`. -/
theorem softRing_done {env : CallEnv} (hrg : ∀ b u, env.ring b = some u → (ringOfNoun u).toNoun = u)
    {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {nm : Nomm} {goal : CGoalL LS} {region : List Nat}
    {g0 : Gen TM} {nex : NextL LS} {s1 : GenSf TM}
    (hrun : runModel false env snd sup nm goal region (GenSf.ofGen g0) = some (nex, s1))
    {st : GenSf TM} (hst : st.soft = s1.soft)
    {ned : Need} {less : Cape} {o : Nat} {laz : Lazy LS} {u : Unit} {s3 : GenSf TM}
    (hco : coerceLazyLS ned less o laz st = some (u, s3)) : SoftRing s3 :=
  softRing_of_rin hrg (SR.coerceLazyLS_softQ ned less o laz st s3 u hco ((softQ_run hrun).congr hst))

/-- **`finish` of `member` runs `+soft-done` at a gen with `SoftRing`**: on the model's own `memberRes` and
`finishS`. -/
theorem softRing_finish {env : CallEnv} (hrg : ∀ b u, env.ring b = some u → (ringOfNoun u).toNoun = u)
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {less : Sock} {r : MemRes LS} {st : GenSf TM}
    (hres : memberRes env snd nm less = some (r, st))
    {ring : Bell → Option Noun} {b : Bell} {cape : Cape} {pes : Option NeedOrd} {str : Straight TM}
    (hfin : finishS ring TreapMap.tap b cape r pes st = some str) :
    ∃ s3 g3, coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3) ∧ SoftRing s3 ∧
      softDone softEmit TreapMap.tap s3 = some g3 := by
  obtain ⟨s3, g3, g4, hco, hdn, _, _⟩ := finishS_steps hfin
  exact ⟨s3, g3, hco, softRing_of_rin hrg (SR.coerceLazyLS_softQ _ _ _ _ st s3 () hco (softQ_memberRes hres)), hdn⟩

end Formalization.Link

#print axioms Formalization.Link.softQ_run
#print axioms Formalization.Link.softQ_memberRes
#print axioms Formalization.Link.softRing_done
#print axioms Formalization.Link.softRing_finish
