import proofs.Link.Poke.Restore
import proofs.Total.ScanArmRet
import proofs.Total.ColeMatch
import proofs.Total.InstanceXRet
import proofs.Sound.Analysis.AnaFuel
import proofs.Total.PokeFuel

/-!
# The side conditions of the bake of `+ska-poke`, proved from the invariant of the state

The link of the call of `+bake-graph` in the baking half of `+ska-poke` (`BakeLinkAt`, `AnaRest.lean`) and of its
gate leaf `jetted` (`JetLinkAt`) needs facts about the state that the text of (SP-REST) does not name.  All of them
follow from `InvP st` and the analysis of the poke returning; nothing here reads any Nock.

* `invB_state`: `InvP st` gives `InvB` of `long` of the state.
* **`bakeEnv_ok`**: the environment of `+bake-graph` of the poke, with any gate `jetted`, has `BakeEnvOK`
  (the root and every site bell of a datum has a datum; a bell with a datum has a tidy code requirement),
  `VarsTidy` of its `vars` and `NoAx0Dat`: what the old proof of `+bake-graph` asks (`bakeLinkAt_of`), so the
  worklist asks the gate at tidy bells only.
-/

namespace Formalization
namespace Compiler
namespace AnaR

set_option autoImplicit false

open Nock SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Frame
open Formalization.SkaModel.Comp (LibAt)
open Formalization.SkaModel.Glue (libP)

/-- The library of the section is the pill's, in this file only (as in `proofs/Link/State/FastCrash.lean`). -/
local instance libAtBS : LibAt libP := ⟨⟩

/-- `InvP` gives `InvB` of `long` of the state. -/
theorem invB_state {st : SX} (hI : InvP st) : ∃ lib, InvB lib st.long :=
  ⟨_, (hI.1.1.at (A 0)).n.inv.inv.inv.scan.invB⟩

/-- **The environment of `+bake-graph` of a poke**, with any gate `jetted`: what the proof of the worklist asks
of it. -/
theorem bakeEnv_ok {st : SX} (hI : InvP st) {env : Env Regs} {n : Nat} {sub f : Noun} {reg : Regs}
    {ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs}
    (hra : Ana.skaPoke env n (Sock.mk Cape.yes sub, f) st.long.memo reg = some ra) (jt : Bell → Bool) :
    BakeEnvOK (pokeEnv jt true false st.long.vars (Sock.mk Cape.yes sub, f) ra.2.1 ra.2.2.1 ra.2.2.2.1) ∧
    VarsTidy st.long.vars ∧
    NoAx0Dat (pokeEnv jt true false st.long.vars (Sock.mk Cape.yes sub, f) ra.2.1 ra.2.2.1 ra.2.2.2.1) := by
  obtain ⟨pr, dats, memo', rd, reg'⟩ := ra
  obtain ⟨lib, hB⟩ := invB_state hI
  have hcalls := PokeM.poke_calls (jet := fun (_ : Unit) (_ : Unit) (_ : Bell → Option Datum) (_ : Regs) => jt)
    (fold := true) (frozen := false) (j := ()) (hot := ()) hB hra
  have htp := PokeM.poke_bakeTP (jet := fun (_ : Unit) (_ : Unit) (_ : Bell → Option Datum) (_ : Regs) => jt)
    (fold := true) (frozen := false) (j := ()) (hot := ()) hB hra
  have hn := (PokeM.poke_datFacts (jet := fun (_ : Unit) (_ : Unit) (_ : Bell → Option Datum) (_ : Regs) => jt)
    (fold := true) (frozen := false) (j := ()) (hot := ()) hB hra).2.2
  exact ⟨⟨hcalls, htp⟩, hB.varsTidy, hn⟩

end AnaR
end Compiler
end Formalization
