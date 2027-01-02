import proofs.generated.Link.Ev.SecondFact.Common
import proofs.generated.Link.Ev.SecondFact.s8_ev_code_pass

/-
Table `Ev`, arm `s8/ev/code/$`: the second fact of the arm.  Where the arm's model function returns, `+mink` on the arm's formula in the
pill returns the noun of the same value.  Written by the link script proofs/generated/tools/linkgen/secondfact.py from the gate header
of the Hoon, the spec entry of the arm if it has one (linkgen/spec*.txt) and the first fact of the arm; do not edit.
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace Link
namespace Gen.Ev
open Nock SkaModel SkaModel.Comp Compiler

/-- What the bell of `s8/ev/code/$` knows of the context of its gate. -/
noncomputable abbrev code_context : Knowledge := Knowledge.slotP store [true, true] «s8/ev/code/$».row.k

theorem code_formula : store.env «s8/ev/code/$».row.f = formula19 := bell19_formula

theorem code_runs_nomm (lib : Lib) (gul : Noun) (t : Trace) {x : Noun} (hx : fits store «s8/ev/code/$».row.k x) :
    minkR lib gul t x formula19 = nommG lib gul t x «s8/ev/code/$».nomm := code_formula ▸ «s8/ev/code/$».runs_nomm lib gul t hx

/-- **The second fact of `+code`** (generated): on the gate with the sample `[a cal]`, the Nock of the pill is `Ana.EvDoor.code`. -/
theorem «s8/ev/code».link (lib : Lib) {ctx : Noun} (hctx : fits store code_context ctx) (D : Ana.EvDoor) (reg : Total.Regs) (a : Nat) (cal : FinMap Nat Unit) (hsuk : slot? 12 ctx = some D.suk.toNoun) (hreg : slot? 26 ctx = some reg.toNoun) (hlib : slot? 31 ctx = some Pill.lib) (hchain : D.chain = reg.chainCape) (hl1 : slot? 65535 ctx = some Pill.layer1) (hl2 : slot? 32767 ctx = some Pill.layer2) (h0 : a ≠ 0) :
    ∀ r, D.code a cal = some r →
    ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C formula19 (C (C (A a) (Ana.Treap.setNoun cal)) ctx)) formula19 = some (Tone.zero (flag r)) := by
  link_no_info (
  intro r he gul tr
  exact code_of_passes (fun up hup a b ha hb gul tr => «s8/ev/code@pass».link lib hctx D reg cal up a hsuk hreg hlib hchain hl1 hl2 hup ha b hb gul tr) a r h0 he gul tr
  )

end Gen.Ev
end Link
end Formalization
