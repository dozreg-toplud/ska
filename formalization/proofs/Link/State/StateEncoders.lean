import proofs.Link.State.Inj
import proofs.Link.State.Jug
import proofs.Total.InstanceTypes

/-!
# The encoders of the state

The nouns of the compiler's state as the pill holds it: `codeNoun`, `jetsNoun`, `longNoun`, `cacheNoun`, `stNoun`
and `coreNoun`, by the molds `long-ska`, `comp-cache` and `state-0`.  What is proved about them (they are
injective on the states with `OkX`, and they make the bridge) is in `proofs/Link/State/Bridge.lean`, where the
molds are described.  The encoders stand in a file of their own because the generated second facts of the trap of
`+run` state their nouns with them and need none of those proofs: so they do not wait for the long line of files
under `proofs/Sound/Run` and `proofs/Sound/Compile` to be built.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Frame

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total
open Formalization.SkaModel.QRet Formalization.Hoon
open Formalization.Link.State Formalization.SkaModel.Jug

/-- The state of the model at the instance of the bridge. -/
abbrev SX := StX FinMap Unit

/-! ## The encoders, by parts -/

/-- A map with its values changed by a function of the key. -/
def mapK {κ ν ν' : Type} (g : κ → ν → ν') (m : FinMap κ ν) : FinMap κ ν' :=
  ⟨fun k => (m.1 k).map (g k), by
    obtain ⟨l, hl⟩ := m.2
    exact ⟨l, fun k h => hl k (fun e => h (by simp [e]))⟩⟩

/-- `[pure total]` of a code entry.  (The option is for the tables inside the SCC loop of `+ska-poke`, where a
bell may have no flags yet: `tabFlags`, `proofs/Link/Analysis/AnaRestLoop.lean`.) -/
def flagsNoun : Option (Bool × Bool) → Noun
  | some p => C (flag p.1) (flag p.2)
  | none => C (flag false) (flag false)

/-- `code.long-ska`: `(map bell [nomm pure total])`. -/
noncomputable def codeNoun (code : FinMap Bell (VarEntry FinMap)) : Noun :=
  (mapK (fun _ e => C e.nomm.toNoun (flagsNoun (some e.flags))) code).toNoun fun x => x

/-- `jets.long-ska`: `[root core batt arms pend cole=[call back]]`. -/
noncomputable def jetsNoun (j : JX FinMap Total.Regs) (pend : Noun) : Noun :=
  C j.reg.root.jugNoun (C j.reg.core.jugNoun (C j.reg.batt.jugNoun (C j.reg.arms.jugNoun (C pend
    (C (FinMap.toNoun Ring.toNoun j.cole) (backNoun j.cole))))))

/-- An entry of `held.long-ska`: `[hel=cape fre=cape]`. -/
def heldNoun (p : Cape × Cape) : Noun := C p.1.toNoun p.2.toNoun

/-- `long-ska`: `[jets memo code calls vars held seek]`. -/
noncomputable def longNoun (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) : Noun :=
  C (jetsNoun j pend) (C (memoNoun L.memo) (C (codeNoun L.code)
    (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code)
      (C (FinMap.toNoun FinMap.setNoun L.vars)
        (C (FinMap.toNoun heldNoun j.held) (FinMap.toNoun (fun e => e.seek.toNoun) L.code))))))

/-- `comp-cache`: `[nary mono sccs rets inl sure]`. -/
noncomputable def cacheNoun (c : PokeM.Cache FinMap TM (CRX FinMap)) : Noun :=
  C (FinMap.toNoun Straight.toNoun c.nary) (C (FinMap.toNoun Straight.toNoun c.mono)
    (C (FinMap.toNoun FinMap.setNoun c.sccs)
      (C (FinMap.toNoun Rets.toNoun c.rest.rets)
        (C (FinMap.toNoun Nomm.toNoun c.rest.inl) (FinMap.toNoun NeedOrd.toNoun c.rest.sure)))))

/-- `state-0`: `[%0 long-ska jets-hot cache]`, `jets-hot` empty. -/
noncomputable def stNoun (st : SX) (pend : Noun) : Noun :=
  C (A 0) (C (longNoun st.long st.jets pend) (C (A 0) (cacheNoun st.cache)))

/-- A compiler's inner core: `[bat2 bat6 state lib]`. -/
noncomputable def coreNoun (b2 b6 lib : Noun) (st : SX) (pend : Noun) : Noun := C b2 (C b6 (C (stNoun st pend) lib))

end Frame
end SkaModel
end Formalization
