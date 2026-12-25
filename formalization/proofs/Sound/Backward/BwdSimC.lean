import proofs.Sound.Backward.BwdEsc
import proofs.Sound.Interpreter.Contract
import proofs.Sound.Run.Run
import proofs.Sound.Interpreter.Theorems

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (BWD): the oracle of the contract is simulated by the oracle of the converse

The contract (`proofs/Sound/Interpreter/Contract.lean`) is asked
against an oracle `O` WITH A STATE that is backward in the sense of `SkaModel.OracleBwd`: an answer at a call of
`b`, on the arguments `argsFor (ν st) b m s` of a subject that fits and at a code trace `ti` that STANDS FOR a
trace `tm` of `+mink` (`Forall2 (FrameRel lib (ν st)) ti tm`), is a return of `+mink` on the formula of `b`.  The
converse of the laws is about `escH code need e` (`BwdEsc.lean`): the reference BY NOMM at a legitimate call, the
escape at any other, state unchanged.

* (B2) `mink_ref`: `+mink` on the formula of a bell and the reference on the nomm of the bell return the same
  tones, on a subject that fits, at every gate and trace: `nomm_agree` at the nomm that `CodeOK` gives.
* THE NEEDS: `argsFor_args`, `argsFor_subj`: the arguments that `LegitCall` splits by the need of the table are
  the arguments `argsFor` of the contract, at every needs above the needs `N` the code was compiled against,
  when `N` holds the needs of the table by arguments (`hNa`) and answers by subject at every bell that has a nomm
  (`hNm`).
* `Stands lib N t`: the code trace `t` stands for some trace of `+mink`.

`Stands` is not closed under the push of a frame (a mean frame of the code stands for one of `+mink` only when
its content is right), so the simulation (`contract_simES`, `BwdToneContract.lean`) is into the oracle with an
escape at the traces that do not stand.  That this escape is not taken is (CALL-TRACE), `TraceInL` of
`BwdLiftTrace.lean`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 2. (B2): the reference by formula and the reference by nomm, on the callee -/

/-- **(B2)**: on a subject that fits the bell, `+mink` on the formula of the bell returns exactly what the
reference returns on the nomm of the bell, at every gate and from every trace. -/
theorem mink_ref {code : Bell → Option Nomm} (hc : CodeOK libT code) {b : Bell} {nm : Nomm}
    (hb : code b = some nm) {x : Noun} (hx : SkaModel.Fits b.less x) (gul : Noun) (t : Trace) (r : Tone) :
    Mink libT gul t x b.fol r ↔ ∃ m, nommF libT gul code m t x nm = some r :=
  nomm_agree libT gul code hc (hc b nm hb) hx t r

/-! ## 3. The needs -/

/-- The arguments by the need of the table are the arguments of the contract, at every needs above `N`. -/
theorem argsFor_args {N N' : Needs} {need : Bell → Option NeedOrd}
    (hNa : ∀ b nd, need b = some nd → N b false = some nd) (hle : N ≤ N') {b : Bell} {x : Noun}
    {vals : List Noun} (hv : (need b).bind (fun nd => split nd x) = some vals) :
    argsFor N' b false x = some vals := by
  obtain ⟨nd, hnd, hs⟩ := Option.bind_eq_some_iff.1 hv
  have hle' : Needs.le N N' := hle
  unfold argsFor
  rw [hle' b false nd (hNa b nd hnd)]
  simpa using hs

/-- The argument of a call by subject is the argument of the contract, where the needs answer by subject. -/
theorem argsFor_subj {N N' : Needs} (hle : N ≤ N') {b : Bell} {nd : NeedOrd} (h : N b true = some nd)
    (y : Noun) : argsFor N' b true y = some [y] := by
  have hle' : Needs.le N N' := hle
  unfold argsFor
  rw [hle' b true nd h]
  rfl

/-! ## 4. The simulation -/

/-- **The code trace `t` stands for a trace of `+mink`.** -/
def Stands (lib : Lib) (N : Needs) (t : Trace) : Prop := ∃ tm, Forall2 (FrameRel lib N) t tm

section
variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

end

end Formalization.SkaModel.RunSpec
