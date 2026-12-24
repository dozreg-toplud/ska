import lemmas.Link.Fast.Restore
import lemmas.Total.JetAsk

/-!
# The side conditions of the bake of `+ska-poke`, paid from the invariant of the state (track BAKE, 2026-12-24)

The link of the call of `+bake-graph` in the baking half of `+ska-poke` (`BakeLinkAt`, `AnaRest.lean`) and of its
gate leaf `jetted` (`JetLinkAt`) needs facts about the state that the text of (SP-REST) does not name.  All of them
follow from `InvP st` and the analysis of the poke returning; nothing here reads any Nock.

* `rgn_state`, `invB_state`: `InvP st` gives `RGN` of the registrations of the state and `InvB` of its `long`.
* **`rgn_ana`**: the registrations that the analysis of the poke leaves (`+register-fast` may have added templates)
  have `RGN` (`Total.skaPoke_rg`, with `Total.fastOK_N`).
* **`jetR_some`** (THE SIDE CONDITION OF `JetLinkAt`): on these registrations the gate `jetted` as the Hoon runs it
  (`Total.jetR`, with `none` where `+cole-match` crashes) returns at every bell with a tidy code requirement, and
  the model's `jetX` (which has no crash channel) is its answer there (`jetX_of_jetR`).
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

/-- The library of the section is the pill's, in this file only (as in `Link/State/FastCrash.lean`). -/
local instance libAtBS : LibAt libP := ⟨⟩

/-- `InvP` gives `RGN` of the registrations of the state. -/
theorem rgn_state {st : SX} (hI : InvP st) : RGN st.jets.reg :=
  (hI.1.1.at (A 0)).n.inv.inv.inv.scan.rg

/-- `InvP` gives `InvB` of `long` of the state. -/
theorem invB_state {st : SX} (hI : InvP st) : ∃ lib, InvB lib st.long :=
  ⟨_, (hI.1.1.at (A 0)).n.inv.inv.inv.scan.invB⟩

/-- **The analysis of a poke keeps `RGN`**: the registrations that `Ana.skaPoke` returns, from those of a state with
the invariant with `new` emptied, at the environment whose `+register-fast` is `registerFastN`. -/
theorem rgn_ana {st : SX} (hI : InvP st) {env : Env Regs} (he : env.registerFast = registerFastN) {n : Nat}
    {root : Ident} {ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs}
    (hra : Ana.skaPoke env n root st.long.memo (XN.fresh st.jets.reg) = some ra) : RGN ra.2.2.2.2 :=
  skaPoke_rg (fastOK_N he).1 (regsOK_N.fresh _ (rgn_state hI)) hra

/-- **The side condition of `JetLinkAt`**: on the registrations after the analysis, the gate `jetted` as the Hoon
runs it returns at every bell with a tidy code requirement. -/
theorem jetR_some {st : SX} (hI : InvP st) {env : Env Regs} (he : env.registerFast = registerFastN) {n : Nat}
    {root : Ident} {ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs}
    (hra : Ana.skaPoke env n root st.long.memo (XN.fresh st.jets.reg) = some ra) (j : JX FinMap Regs)
    (dat : Bell → Option Datum) {c : Bell} (hc : Tidy c.less) : ∃ b, jetR XN j dat ra.2.2.2.2 c = some b :=
  jetR_ret regsOK_N (rgn_ana hI he hra) hc j dat

/-- Where the Hoon's gate returns, the model's gate is its answer. -/
theorem jetX_of_jetR {H : Type} (h : H) (j : JX FinMap Regs) (dat : Bell → Option Datum) (reg : Regs) (c : Bell)
    {b : Bool} (hb : jetR XN j dat reg c = some b) : jetX XN h j dat reg c = b := by
  rw [jetX_eq, hb]
  rfl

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

#print axioms Formalization.Compiler.AnaR.rgn_ana
#print axioms Formalization.Compiler.AnaR.jetR_some
#print axioms Formalization.Compiler.AnaR.bakeEnv_ok
