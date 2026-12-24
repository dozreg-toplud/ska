import lemmas.Link.State.PokeArm
import lemmas.Compiler.OvumMoldFast

/-!
# `fastCrash`, split: the mold's refusal (a theorem) and the rest (track CC, run one, 2026-12-23)

`PokeOwed.fastCrash` (`lemmas/Link/State/PokeCrash.lean`): where the model's `%fast` poke is `none`, the Nock of
the pill's `+poke` does not return.  The model's `%fast` branch (`Total.fastPokeN`) is `none` in three ways:

* (b) THE LIST IS ILL SHAPED (`Compiler.FastM.fastShape p = false`): the model's roll tests each element
  (`Total.fastRoll`); the Hoon's mold refuses the whole list in `+validate-ovum`.  THEOREM
  `Compiler.FastM.pokeN_fast_shape` (`lemmas/Compiler/OvumMoldFast.lean`): the Nock does not return.
* (c) THE LIST IS WELL SHAPED AND THE ROLL IS `none`: `+register-template` is `none` at an element after the
  elements before it registered (`Compiler.FastM.FailsAt`, `Compiler.FastM.fastRoll_failsAt`).  Stated here as
  **`FastRest`**; a theorem: `Top.fastRest` (`lemmas/Link/State/FastCrash.lean`), so `PokeOwed` is a theorem:
  `Top.pokeOwed` (same file); the top is `Top.fullTopV : PokeLink → Ska.Full` (`fullTopF` is its form with the two walk premises).
* the roll returns and `+ska-cole-restore` (on `reset`) does not: IMPOSSIBLE at the invariant
  (`fastPokeN_of_roll`: `Total.coleUpdate_ret` on the tidy bells of the code table and the cores of registrations
  with `RGN`).

**`fastCrash_of_rest : FastRest → <the text of PokeOwed.fastCrash>`**, and back (`fastRest_of_crash`): the split
loses nothing.  `pokeP_fast_ill`: the model is `none` on an ill shaped list (the two sides refuse the same lists).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option autoImplicit false

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Raw.RawStGenCheck Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.QRet Formalization.SkaModel.PokeF
open Formalization.SkaModel.Raw Formalization.SkaModel.RunSpec Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon Formalization.Compiler Formalization.SkaModel.Comp
open Formalization.Compiler.FastM (fastShape pokeN_fast_shape fastRoll_ill fastRoll_shape)
open Formalization.SkaModel.Total.OptP Formalization.Pill Formalization.SkaModel.Opt Formalization.SkaModel.Opt.QRetO
open Formalization.SkaModel.Glue (libP)
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The library of the section is the pill's, in this file only (as in `GapTop.lean`). -/
local instance libAtPF : LibAt libP := ⟨⟩

/-- The registrations that the roll of a `%fast` poke starts from (Hoon 10033 to 10035): `*regs` on a reset, else
the registrations of the state with `new` emptied. -/
def fastReg0 (st : SX) (r : Bool) : Total.Regs := if r then ⟨A 0, A 0, A 0, A 0, A 0⟩ else XN.fresh st.jets.reg

/-- The model's `%fast` poke is the `%fast` branch `fastPokeN`. -/
theorem pokeP_fast (st : SX) (r : Bool) (p : Noun) :
    pokeP st (Ovum.fast r p) =
      (fastPokeN st r p).map fun q => ((Prod.nil : Prod TM), ({ st with jets := q.1, cache := q.2 } : SX)) := rfl

theorem pokeP_fast_none {st : SX} {r : Bool} {p : Noun} :
    pokeP st (Ovum.fast r p) = none ↔ fastPokeN st r p = none := by
  rw [pokeP_fast]
  cases fastPokeN st r p <;> simp

/-- **Where the roll returns, the `%fast` branch returns**, at the invariant: on a reset `+ska-cole-restore` runs
`+ska-cole-update` on the bells of the code table (tidy socks) with the cores of the new registrations. -/
theorem fastPokeN_of_roll {st : SX} (hI : InvP st) (r : Bool) (p : Noun) {reg : Total.Regs}
    (h : fastRoll p (fastReg0 st r) = some reg) : ∃ q, fastPokeN st r p = some q := by
  have hX := (hI.1.1.at (A 0)).n.inv.inv.inv
  have h' : fastRoll p (if r then ⟨A 0, A 0, A 0, A 0, A 0⟩ else XN.fresh st.jets.reg) = some reg := h
  unfold fastPokeN
  rw [h']
  simp only [Option.bind_some]
  cases r with
  | false => exact ⟨_, rfl⟩
  | true =>
    have hR : RGN reg := fastRoll_keep p _ reg (rgN_empty (A 0)) h
    obtain ⟨cole, hc⟩ := coleUpdate_ret (M := FinMap) (regsOK_N.core _ hR) reg.arms (fun _ _ => false)
      (allSeeks st.long.code) Treap.empty (fun q hq => by
        unfold allSeeks at hq
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
        exact hX.tidy x.1 x.2 ((Treap.mem_rap st.long.code x.1 x.2).mp hx))
    have hc' : coleUpdate reg.core reg.arms (fun _ _ => false) (allSeeks st.long.code)
        (Treap.empty : FinMap Bell Noun) = some cole := hc
    simp only [if_true, hc', Option.map_some]
    exact ⟨_, rfl⟩

/-- **The model is `none` on an ill shaped list.** -/
theorem pokeP_fast_ill (st : SX) (r : Bool) {p : Noun} (h : fastShape p = false) :
    pokeP st (Ovum.fast r p) = none := by
  rw [pokeP_fast_none]
  unfold fastPokeN
  rw [fastRoll_ill h]
  rfl

/-- **THE REST OF `fastCrash`** ((c) of the report of track ST, 8.5): on a WELL SHAPED list on which the model's
roll is `none` (`+register-template` is `none` at an element after the elements before it registered:
`Compiler.FastM.fastRoll_failsAt`), the Nock of the pill's `+poke` does not return.  A theorem: `Top.fastRest`
(`lemmas/Link/State/FastCrash.lean`). -/
def FastRest : Prop :=
  ∀ (cr : Noun) (st : SX) (r : Bool) (p : Noun), CorIn cr → bridge.dec cr = some st → InvP st →
    fastShape p = true → fastRoll p (fastReg0 st r) = none → pokeN cr (Ovum.fast r p).toNoun = none

/-- **`fastCrash` FROM THE REST**: the text of `PokeOwed.fastCrash`.  An ill shaped list: the mold
(`pokeN_fast_shape`).  A well shaped one: the model is `none` only where the roll is (`fastPokeN_of_roll`). -/
theorem fastCrash_of_rest (hR : FastRest) : ∀ (cr : Noun) (st : SX) (r : Bool) (p : Noun), CorIn cr →
    bridge.dec cr = some st → InvP st → pokeP st (Ovum.fast r p) = none →
    pokeN cr (Ovum.fast r p).toNoun = none := by
  intro cr st r p hc hd hI hn
  by_cases hs : fastShape p = true
  · have hroll : fastRoll p (fastReg0 st r) = none := by
      cases e : fastRoll p (fastReg0 st r) with
      | none => rfl
      | some reg =>
        obtain ⟨q, hq⟩ := fastPokeN_of_roll hI r p e
        rw [pokeP_fast_none.mp hn] at hq
        cases hq
    exact hR cr st r p hc hd hI hs hroll
  · exact pokeN_fast_shape hc r (by simpa using hs)

/-- The split loses nothing: the rest follows from the field. -/
theorem fastRest_of_crash
    (h : ∀ (cr : Noun) (st : SX) (r : Bool) (p : Noun), CorIn cr → bridge.dec cr = some st → InvP st →
      pokeP st (Ovum.fast r p) = none → pokeN cr (Ovum.fast r p).toNoun = none) : FastRest := by
  intro cr st r p hc hd hI _ hroll
  refine h cr st r p hc hd hI (pokeP_fast_none.mpr ?_)
  have h' : fastRoll p (if r then ⟨A 0, A 0, A 0, A 0, A 0⟩ else XN.fresh st.jets.reg) = none := hroll
  unfold fastPokeN
  rw [h']
  rfl

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.fastPokeN_of_roll
#print axioms Formalization.SkaModel.Top.pokeP_fast_ill
#print axioms Formalization.SkaModel.Top.fastCrash_of_rest
#print axioms Formalization.SkaModel.Top.fastRest_of_crash
