import lemmas.Opt.GapStatic
import lemmas.Opt.CheckDriver

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# (BR) from the check of the bracket at every call of the trim pass (track OPT, run four, 2026-12-23)

`KeepsCache` (`lemmas/Opt/GapStatic.lean`), the one binder of `gapOpt` that track OPT owns, reduced to ONE statement
in the terms of the check (`lemmas/Ska/OptTrimCheck.lean`, `lemmas/Opt/CheckDriver.lean`):

* **`ChkCache pk`** (STATED, NOT PROVED, no binder of the top): at the states of the pokes, every entry of the two
  caches has `ChkArm`: at the input of every call of `+trim-trace-hints` inside `+optimize` of the entry, the trace
  hints are bracketed up to the keys the pass keeps there, as `brCheck` decides it.
* **`keepsCache_of_chk : ChkCache pk → KeepsCache pk`** (a theorem: the other five passes keep the code under the
  invariant of totality, which `InvGL` carries for every entry).

EXECUTED on the real Hoon (run three, six points per round; 2,258 n-ary and 377 mono straights of set m4, the six
wide sets, set S): the bracket up to the kept keys at the input of the trim pass (point 2 of a round, the pass's own
`topo` and `rev`) 0 false.  The two ways to have `ChkCache`: prove it of what the compiler builds (an invariant of
the join of a deferred `%mean` of `+soft-emit` through all six passes, round after round), or let the pass test it
(a change of the compiler; then the statement is about the changed pass and holds by its text).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt
namespace QRetO

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.SkaModel.Total.OptP Formalization.Pill

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The check passes at every call of the trim pass, for every entry of the two caches** (STATED, NOT PROVED;
no binder of the top), at the states with `InvGL` and `StaticX`. -/
def ChkCache (pk : StX M H → Ovum → Option (Prod TM × StX M H)) : Prop :=
  ∀ st, InvGL (M := M) (H := H) libT pk st ∧ StaticX st → ∀ b c,
    Treap.get st.cache.mono b = some c ∨ Treap.get st.cache.nary b = some c → ChkArm c

/-- **(BR) from `ChkCache`.** -/
theorem keepsCache_of_chk {pk : StX M H → Ovum → Option (Prod TM × StX M H)}
    (h : ChkCache (M := M) (H := H) pk) : KeepsCache (M := M) (H := H) pk := by
  intro st hI b c c' hm ho
  have hO : Total.OptOK c := by
    rcases hm with hm | hm
    · exact hI.2.q.n.inv.inv.mono b c hm
    · exact hI.2.q.n.nary b c hm
  exact optOK_keeps_chk hO (h st hI b c hm) ho

end QRetO
end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.QRetO.keepsCache_of_chk
#print axioms Formalization.SkaModel.Opt.QRetO.keepsCache_of_chk
