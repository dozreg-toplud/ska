import proofs.Link.Analysis.AnaBakeGate
import proofs.Link.Analysis.AnaBakeJet
import proofs.Link.Analysis.SkaPokeLink

/-!
# The call of `+bake-graph` in `+ska-poke`, linked at the environment of (SP-REST)

Pushes 2 to 6 of the baking half `spRest` of `+ska-poke` (Hoon 1918 to 1926): the gate `jetted` and
`=^  baked  vars.lon  (bake-graph root-bell dat jetted vars.lon)`.

* `bakeE`: the environment of `+bake-graph` of a `%full` poke, the `E` of `Bake.skaPokeB` inside `Total.scanX`
  (by `rfl`): the gate `jetted` is the model's `jetX` on the registrations after the analysis.
* **`bakeLinkAt`**: `BakeLinkAt` (`AnaRest.lean`, the argument `hB` of `spRest_of_parts`) at that environment and
  the fuel `bakeFuel`, on the subject that the analysis half leaves at a state `st` with `(∃ lib, Formalization.SkaModel.Bake.InvB lib st.long)`.  The only
  hypotheses are `(∃ lib, Formalization.SkaModel.Bake.InvB lib st.long)` and the analysis returning (`hgr`, `hra`).  `JugOK pend` and `OkX st` are not used.
* **`bake_run`**: the one-way form: where the model's `bakeGraph` returns `bg`, the Nock of the call returns
  `[baked vars]`.

From the proof of the gate of `+bake-graph` (`bakeLinkAt_of`, `AnaBakeGate.lean`), the gate leaf `jetted`
(`jetLinkAt`, `AnaBakeJet.lean`, on the generated link of `+cole-match`) and the side conditions proved from the
invariant (`bakeEnv_ok`, `AnaBakeSide.lean`).  The gate leaf `dat` is `datLinkAt` (`AnaRestNew.lean`).
-/

set_option autoImplicit false

namespace Formalization
namespace Compiler
namespace AnaR

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM SkaModel.Total SkaModel.Top SkaModel.Frame

/-- **The environment of `+bake-graph` of a `%full` poke** at the state `st`, once the analysis has returned `ra`:
the `E` of `Bake.skaPokeB` in `Total.scanX envAna (jetX XN) true false ..`. -/
noncomputable abbrev bakeE (st : SX) (sub f₁ f₂ : Noun)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs) : BEnv FinMap :=
  pokeEnv (jetX XN st.hot st.jets (pokeDat ra.2.1 ra.2.2.1) ra.2.2.2.2) true false st.long.vars (fullRoot sub f₁ f₂)
    ra.2.1 ra.2.2.1 ra.2.2.2.1

/-- **`BakeLinkAt` of a `%full` poke** (pushes 2 to 6 of `spRest`): the Nock of the call of `+bake-graph`, on
the subject after the gates `dat` and `jetted` are built, is the noun of the model's `bakeGraph` at `bakeE` and
its fuel `bakeFuel`. -/
theorem bakeLinkAt (st : SX) (pend sub f₁ f₂ codeN callsN seekN : Noun) (n : Nat) (gr : Callgraph FinMap × Regs)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs) (hinv : (∃ lib, Formalization.SkaModel.Bake.InvB lib st.long))
    (hgr : Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr)
    (hra : Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra) :
    BakeLinkAt (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun st.jets.reg.arms.jugNoun
      (jRestN st.jets pend) codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN (A 0)
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)
      (bakeE st sub f₁ f₂ ra) (bakeFuel (bakeE st sub f₁ f₂ ra)) := by
  obtain ⟨hE, hv, hn⟩ := bakeEnv_ok hinv hra (jetX XN st.hot st.jets (pokeDat ra.2.1 ra.2.2.1) ra.2.2.2.2)
  have hj : JetLinkAt (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun st.jets.reg.arms.jugNoun
      (jRestN st.jets pend) codeN callsN ((bakeE st sub f₁ f₂ ra).vars.toNoun FinMap.setNoun) seekN (A 0)
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) (bakeE st sub f₁ f₂ ra).jetted :=
    jetLinkAt st pend (SkaModel.Jug.backNoun st.jets.cole) sub f₁ f₂ codeN callsN
      (st.long.vars.toNoun FinMap.setNoun) seekN n rfl gr ra hgr hra
  exact bakeLinkAt_of (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun st.jets.reg.arms.jugNoun
    (jRestN st.jets pend) codeN callsN seekN (A 0) (gr.1, gr.2.toNoun)
    (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) (bakeE st sub f₁ f₂ ra) rfl rfl rfl rfl hn hE hv hj

end AnaR
end Compiler
end Formalization
