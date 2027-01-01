import proofs.Total.FastPoke

/-!
# The scan stores the registrations with `new` emptied, as the Hoon does

`+ska-poke` writes `root`, `core`, `batt` and `arms` of the registrations into `jets.lon` (Hoon 2169 to 2175) and
hands `(flop new.regs)` to its caller in the product: the stored state has no `new`.  The scan of the model (`scanX`,
`proofs/Total/ScanLoop.lean`) stored the registrations as the analysis leaves them, `new` included: a value with no
slot in the state's noun.  It was dead (every reader of the stored registrations goes through `RegsX.fresh`), but no
encoder of the state by the mold `long-ska` can be undone on such a state.

This file is the record that the change of the model touches nothing that a poke returns:

* **`scanX_stored_new`**: after the scan the stored `new` is `~` at `XN`.

The field `reg` of a stored `JX` has no other reader in a definition than `scanX` (through `X.fresh j.reg`) and
`fastPokeN` (through `XN.fresh st.jets.reg`).
-/

set_option autoImplicit false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF Formalization.Tarjan
open Formalization.SkaModel.Comp Formalization.Compiler Formalization.SkaModel.TotOpt
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck

variable {M : Type → Type → Type} [Treap M] {R H : Type}

/-- **After the scan the stored `new` is `~`** (at the readers `XN`). -/
theorem scanX_stored_new {env : Env Regs} {jet : H → JX M Regs → (Bell → Option Datum) → Regs → Bell → Bool}
    {fold frozen : Bool} {n : Nat} {bf : BEnv M → Nat} {root : Ident} {L : LongB M} {j : JX M Regs} {hot : H}
    {r : Bell × LongB M × JX M Regs × Noun} (h : scanX env jet fold frozen n bf XN root L j hot = some r) :
    r.2.2.1.reg.new = [] := by
  unfold scanX at h
  simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨x, -, sccs, -, fl, -, cole, -, held, -, rfl⟩ := h
  rfl

end Formalization.SkaModel.Total
