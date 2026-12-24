import lemmas.Link.State.OkX
import lemmas.Total.InstanceX

/-!
# A bell with flags has code: the clause where the links are asked (track RING, run two, 2026-12-24)

The model's state keeps the flags `pure`, `total` of the entries of `code.long-ska` in a map of their own
(`JX.flags`, `lemmas/Total/ScanLoop.lean`); the Hoon keeps them INSIDE the entry (`[nomm pure total]`, the SCC loop
of `+ska-poke`, Hoon 1877 to 1910), so there "a bell has flags exactly when it has code" is the shape of the table.
The half "a bell with code has flags" is `FlagsOK`, a clause of the invariant (`InvX.flags`).  The other half is
the clause `OkX.flagsIn` of the states that the frame bridge reads (`OkX.lean`); the invariants `InvXW`, `InvXN`
that the links of `+compiled-mono` / `+compiled-nary` are asked under do not have it.  The links need it: the gate
of `+run` reads the flag of a bell from the code table, the model from `JX.flags`, and the two differ at a bell
with flags and no code (track DRV, run nine, 06:06).

* **`FlagsIn flags code`**: `∀ b p, Treap.get flags b = some p → ∃ e, Treap.get code b = some e`.
* `OkX.flagsInT`: a state with `OkX` has it (the clause `flagsIn`, named).
* **`scanArmX_flagsIn`**: the state behind the scan of a `%full` poke has it, from `OkX` of the state before
  (`Frame.scanX_keysIn`: the scan writes flags at bells of the new code only, and keeps every old entry of `code`).
* `FlagsIn.none_of_code`, `FlagsIn.flagX_none`: the form a user reads: no code, no flag.

WHERE THE LINKS ARE ASKED (`lemmas/Link/State/ColeRingGate.lean`, `pokeLinkCoreR_of`): at a `%dire` at the state
that the bridge read off the core (`OkX` by `bridge.dec_ok`); at a `%full` at the state behind the scan.  The
writers of `jets.flags` and of `long.code` between the core and that state are those of `scanX`: `skaPokeB` (code
only grows, `skaPokeB_old`), the SCC loop (flags at the members of the classes of the new code, `sccLoop_frame`,
`newSccs_ret`, `newGraph_vert`), `coleUpdate` (`call.cole` only).  The compile step writes the cache only.

REFUTATION ATTEMPT for the clause at these two states (by reading, before the proofs): a bell with flags and no
code would need (i) a core that the bridge reads as a state with one: `bridge.dec_ok` gives `OkX`; or (ii) a flag
put by the scan at a bell outside the new code, or an entry of `code` removed by the scan: the SCC loop puts at
vertices of the graph of `new-code` only, and `skaPokeB` keeps every old entry.  No hand-built value escapes.
-/

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

namespace Formalization
namespace SkaModel
namespace Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.SkaModel.QRet
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **A bell with flags has code.** -/
def FlagsIn (flags : M Bell (Bool × Bool)) (code : M Bell (VarEntry M)) : Prop :=
  ∀ (b : Bell) (p : Bool × Bool), Treap.get flags b = some p → ∃ e, Treap.get code b = some e

theorem flagsIn_empty (code : M Bell (VarEntry M)) : FlagsIn (Treap.empty : M Bell (Bool × Bool)) code :=
  fun b p h => by simp [Treap.get_empty] at h

/-- No code, no flags. -/
theorem FlagsIn.none_of_code {flags : M Bell (Bool × Bool)} {code : M Bell (VarEntry M)} (h : FlagsIn flags code)
    {b : Bell} (hb : Treap.get code b = none) : Treap.get flags b = none := by
  cases hf : Treap.get flags b with
  | none => rfl
  | some p =>
    obtain ⟨e, he⟩ := h b p hf
    rw [hb] at he
    cases he

/-- No code, no flag `pure` in the table of the driver (`flagX`, `lemmas/Total/InstanceX.lean`). -/
theorem FlagsIn.flagX_none {R : Type} {j : JX M R} {code : M Bell (VarEntry M)} (h : FlagsIn j.flags code)
    {b : Bell} (hb : Treap.get code b = none) : flagX j b = none := by
  unfold flagX
  rw [h.none_of_code hb]
  rfl

end Total

namespace Frame

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.PokeF Formalization.SkaModel.Total Formalization.SkaModel.TotOpt
open Formalization.SkaModel.QRet
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **A state that the frame bridge reads has the clause** (`OkX.flagsIn`, named). -/
theorem OkX.flagsInT {st : StX M H} (h : OkX st) : FlagsIn st.jets.flags st.long.code := h.flagsIn

/-- **The state behind the scan of a `%full` poke has the clause**, from `OkX` of the state before the scan. -/
theorem scanArmX_flagsIn {env : Env Total.Regs}
    {jet : H → JX M Total.Regs → (Bell → Option Datum) → Total.Regs → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB M → JX M Total.Regs → Nat} {bf : BEnv M → Nat} {X : RegsX Total.Regs}
    {st : StX M H} {s f : Noun} {r : Bell × LongB M × JX M Total.Regs × Noun} (hok : OkX st)
    (h : scanArmX env jet fold frozen fuel bf X s f st.long st.jets st.hot = some r) :
    FlagsIn r.2.2.1.flags r.2.1.code :=
  (scanX_keysIn (scanArmX_some h) hok.flagsIn hok.coleIn).1

end Frame
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Total.FlagsIn.none_of_code
#print axioms Formalization.SkaModel.Total.FlagsIn.flagX_none
#print axioms Formalization.SkaModel.Frame.OkX.flagsInT
#print axioms Formalization.SkaModel.Frame.scanArmX_flagsIn
