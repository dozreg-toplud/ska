import lemmas.Compiler.AnaBakeGate
import lemmas.Compiler.AnaBakeJet
import lemmas.Compiler.SkaPokeTop

/-!
# The call of `+bake-graph` in `+ska-poke`, linked at the environment of (SP-REST) (track BAKE, 2026-12-24)

Pushes 2 to 6 of the baking half `spRest` of `+ska-poke` (Hoon 1845 to 1853): the gate `jetted` and
`=^  baked  vars.lon  (bake-graph root-bell dat jetted vars.lon)`.

* `bakeE`: the environment of `+bake-graph` of a `%full` poke, the `E` of `Bake.skaPokeB` inside `Total.scanX`
  (by `rfl`): the gate `jetted` is the model's `jetX` on the registrations after the analysis.
* **`bakeLinkAt`**: `BakeLinkAt` (`AnaRest.lean`, the argument `hB` of `spRest_of_parts`) at that environment and
  the fuel `bakeFuel`, on the subject that the analysis half leaves at a state `st` with `InvP st`.  The only
  hypotheses are `InvP st` and the analysis returning (`hgr`, `hra`).  `JugOK pend` and `OkX st` are not used.
* **`bake_run`**: the one-way form: where the model's `bakeGraph` returns `bg`, the Nock of the call returns
  `[baked vars]`.

From the ported proof of the gate of `+bake-graph` (`bakeLinkAt_of`, `AnaBakeGate.lean`), the gate leaf `jetted`
(`jetLinkAt`, `AnaBakeJet.lean`, on the generated link of `+cole-match`) and the side conditions paid from the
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
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs) (hinv : InvP st)
    (hgr : Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr)
    (hra : Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra) :
    BakeLinkAt (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
      (jRestN st.jets pend) codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN (A 0)
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)
      (bakeE st sub f₁ f₂ ra) (bakeFuel (bakeE st sub f₁ f₂ ra)) := by
  obtain ⟨hE, hv, hn⟩ := bakeEnv_ok hinv hra (jetX XN st.hot st.jets (pokeDat ra.2.1 ra.2.2.1) ra.2.2.2.2)
  have hj : JetLinkAt (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
      (jRestN st.jets pend) codeN callsN ((bakeE st sub f₁ f₂ ra).vars.toNoun FinMap.setNoun) seekN (A 0)
      (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) (bakeE st sub f₁ f₂ ra).jetted :=
    jetLinkAt st pend (SkaModel.Jug.backNoun st.jets.cole) sub f₁ f₂ codeN callsN
      (st.long.vars.toNoun FinMap.setNoun) seekN n rfl gr ra hinv hgr hra
  exact bakeLinkAt_of (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
    (jRestN st.jets pend) codeN callsN seekN (A 0) (gr.1, gr.2.toNoun)
    (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun) (bakeE st sub f₁ f₂ ra) rfl rfl rfl rfl hn hE hv hj

/-- **The call of `+bake-graph`, one way**: where the model's `bakeGraph` returns `bg` at the fuel `bakeFuel`, the
Nock of the call returns `[baked vars]`. -/
theorem bake_run (st : SX) (pend sub f₁ f₂ codeN callsN seekN : Noun) (n : Nat) (gr : Callgraph FinMap × Regs)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs)
    (bg : FinMap Bell (VarEntry FinMap) × FinMap Bell (FinMap Bell Unit)) (hinv : InvP st)
    (hgr : Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr)
    (hra : Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra)
    (hbg : bakeGraph (bakeE st sub f₁ f₂ ra) (bakeFuel (bakeE st sub f₁ f₂ ra)) = some bg) :
    nock (srS3 (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt st.jets.reg.arms
        (jRestN st.jets pend) codeN callsN (st.long.vars.toNoun FinMap.setNoun) seekN (A 0)
        (gr.1, gr.2.toNoun) (ra.1, ra.2.1, ra.2.2.1, ra.2.2.2.1, ra.2.2.2.2.toNoun)) srBake =
      some (C (bg.1.toNoun varEntryNoun) (bg.2.toNoun FinMap.setNoun)) := by
  have h := bakeLinkAt st pend sub f₁ f₂ codeN callsN seekN n gr ra hinv hgr hra
  unfold BakeLinkAt at h
  rw [h, hbg]
  rfl

/-- Where the scan of the poke returns, the model's `bakeGraph` returns at `bakeE` (the `hbg` of `bake_run` and of
`spRest_of_parts` under the hypotheses of (SP-REST)). -/
theorem bake_of_scan (st : SX) (sub f₁ f₂ : Noun) (n : Nat)
    (ra : Callgraph FinMap × FinMap Bell (FDatum FinMap) × Memo FinMap × FDatum FinMap × Regs)
    (res : Bell × LongB FinMap × JX FinMap Regs × Noun)
    (hra : Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra)
    (hs : scanX envAna (jetX XN) true false n bakeFuel XN (fullRoot sub f₁ f₂) st.long st.jets st.hot = some res) :
    ∃ bg, bakeGraph (bakeE st sub f₁ f₂ ra) (bakeFuel (bakeE st sub f₁ f₂ ra)) = some bg := by
  unfold scanX at hs
  obtain ⟨rb, hrb, -⟩ := Option.bind_eq_some_iff.1 hs
  unfold skaPokeB at hrb
  obtain ⟨ra', hra', hm⟩ := Option.bind_eq_some_iff.1 hrb
  rw [hra] at hra'
  cases hra'
  obtain ⟨bg, hbg, -⟩ := Option.map_eq_some_iff.1 hm
  exact ⟨bg, hbg⟩

end AnaR
end Compiler
end Formalization

#print axioms Formalization.Compiler.AnaR.bake_of_scan
#print axioms Formalization.Compiler.AnaR.bakeLinkAt
#print axioms Formalization.Compiler.AnaR.bake_run
