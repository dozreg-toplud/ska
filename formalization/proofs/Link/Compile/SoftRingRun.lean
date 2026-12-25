import proofs.Sound.Run.SoftRingWalk
import proofs.Sound.Run.LawRun
import proofs.Sound.Compile.FinCompose
import proofs.Link.Compile.SoftRingDef

/-! # The model's run supplies `SoftRing`

The walk `proofs/Sound/Run/SoftRingWalk.lean` in the forms of the member step of `+compile-scc`.

* `softQ_run`: behind `+run` in the soft mode (`runModel false env ..`) from a state with no soft call, every
  entry of `soft.gen` is of kind 2 or holds `env.ring` of its bell.
* **`softRing_done`**: `SoftRing s3` of the state behind `+coerce-lazy`, which is the gen that `+soft-done`
  gets, from the run and the coerce as the member steps have them (`MemberSteps.run`, `.coerce`), when the rings
  of the environment are nouns of rings (`hrg`; at the instance of the poke that is `ColeRing` of
  `call.cole.jets`).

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

end Formalization.Link
