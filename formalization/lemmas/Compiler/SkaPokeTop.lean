import lemmas.Compiler.RegisterFastRegs
import lemmas.Compiler.RoadPure
import lemmas.Link.Gate.GateTop
import lemmas.Link.State.RegisterFastPays
import lemmas.Link.Drv.GateEq

/-!
# The link of `+ska-poke` in the form of the gate of `+poke` (track ANA, 2026-12-24)

The text is G2 of `S/gate/CALLEE-TEXTS.md` (agreed with track GATE and the coordinator): in plain `nock`, at the
constant core `ana` of the pill, on the sample `[[&+sub fol] long-ska ~]` whose `long-ska` is the bridge's noun
`Frame.longNoun st.long st.jets pend`; where the model `scanArmX ..` (this is `A.skaPoke` of
`A := armsI a0P (envTop softSpotP) foldP frozenP`, by `rfl`) returns `r`, the gate returns
`[[func new] long']` with `long'` the bridge's noun of the model's new `long` and `jets` at the new `pend`.

`skaPoke_link` and `skaPokeL` (on GATE's definition `Gate.SkaPokeL`) prove it from TWO NAMED PREMISES, neither proved here:

* `Compiler.RegFastPays` (P-RF): the gate `+register-fast` returns where the model `registerFastN` does;
* `SpRestPays` (SP-REST): the one-way link of the baking half `spRest` of the gate (the Hoon of `+ska-poke` after
  `=^  dats  memo.lon`: the gates `dat` and `jetted`, `+bake-graph`, `new-code`, `+tarjan`, the SCC loop over
  `+eval-finalized`, `new-cores`, the edit of `jets.lon`, the writes of `seek.lon` and `calls.lon`,
  `+ska-cole-update`) on the subject that the analysis half leaves.

What IS proved here: the gate is the trap of `road-pure` (`Compiler.ska_poke_iff`, old tree, no hypothesis), and
the analysis half of the trap (`Compiler.ska_poke_ana_top`: `+ska-callgraph` with the mutual block of the
analysis, `+prune-callgraph`, the memo put), and the tie IN of the bridge's noun (`rfl`).
-/

namespace Formalization
namespace SkaModel
namespace Top

open Nock Formalization.SkaModel.Total
open Formalization.SkaModel.PokeM Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.Hoon Formalization.Compiler
open Formalization.Pill
open Formalization.SkaModel.Frame Formalization.SkaModel.Jug Formalization.Link

/-- The environment of the analysis at the top, without the top's own names (`envTop softSpotP`, `rfl`). -/
abbrev envAna : Env Total.Regs := Compiler.heEnv Link.softSpotN Total.registerFastN

/-- The root identity of a `%full` poke, `[&+sub fol]`. -/
abbrev fullRoot (sub f₁ f₂ : Noun) : Ident := (Sock.mk Cape.yes sub, C f₁ f₂)

/-- `[pend cole]:jets` of the bridge's noun. -/
noncomputable def jRestN (j : JX FinMap Total.Regs) (pend : Noun) : Noun :=
  C pend (C (FinMap.toNoun (fun x => x) j.cole) (backNoun j.cole))

/-- `[code calls vars seek]` of the bridge's noun of `long-ska`. -/
noncomputable def lonRestN (L : LongB FinMap) (j : JX FinMap Total.Regs) : Noun :=
  C (codeNoun j.flags L.code) (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code)
    (C (FinMap.toNoun FinMap.setNoun L.vars) (FinMap.toNoun (fun e => e.seek.toNoun) L.code)))

theorem longNoun_ana (L : LongB FinMap) (j : JX FinMap Total.Regs) (pend : Noun) :
    longNoun L j pend
      = C (C j.reg.root (C j.reg.core (C j.reg.batt (C j.reg.arms (jRestN j pend)))))
          (C (memoNoun L.memo) (lonRestN L j)) := rfl

/-- `pend.jets` after a `%full` poke with the registrations `new` (`Jug.pendNext` on a `%full`). -/
noncomputable def pendFull (pend new : Noun) : Noun :=
  jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs new)))

/-- **(SP-REST), a premise, not proved here**: the one-way link of the baking half `spRest` of `+ska-poke`.
On the subject `spAfter` that the analysis half leaves (the graph `gr` of `+ska-callgraph` and the value `ra` of
`Ana.skaPoke` at the fuel `n`), where the scan `scanX` of the model returns `res` at that fuel, `spRest` returns
`[[func new] long']`. -/
def SpRestPays : Prop :=
  ∀ (st : SX) (pend sub f₁ f₂ : Noun) (n : Nat) (gr) (ra) (res),
    JugOK pend → OkX st → InvP st →
    Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr →
    Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra →
    scanX envAna (jetX XN) true false n bakeFuel XN (fullRoot sub f₁ f₂) st.long st.jets st.hot = some res →
    nock (spAfter Total.Regs.toNoun (fullRoot sub f₁ f₂) st.jets.reg.root st.jets.reg.core st.jets.reg.batt
        st.jets.reg.arms (jRestN st.jets pend) (lonRestN st.long st.jets) (A 0) gr ra) spRest
      = some (C (C res.1.toNoun res.2.2.2) (longNoun res.2.1 res.2.2.1 (pendFull pend res.2.2.2)))

/-- **The link of `+ska-poke` in the form of the gate of `+poke`** (G2), from (P-RF) and (SP-REST). -/
theorem skaPoke_link (hp : Compiler.RegFastPays) (hs : SpRestPays) (st : SX) (pend sub f₁ f₂ : Noun) (r)
    (hj : JugOK pend) (hok : OkX st) (hinv : InvP st)
    (h : scanArmX envAna (jetX XN) true false (anaFuel envAna (regX XN)) bakeFuel XN sub (C f₁ f₂)
      st.long st.jets st.hot = some r) :
    nock (C spBat (C (C (C (C (A 0) sub) (C f₁ f₂)) (C (longNoun st.long st.jets pend) (A 0))) ana)) spBat
      = some (C (C r.1.toNoun r.2.2.2) (longNoun r.2.1 r.2.2.1 (pendFull pend r.2.2.2))) := by
  have h' := scanArmX_some h
  have h2 := h'
  unfold scanX at h2
  obtain ⟨rb, hrb, -⟩ := Option.bind_eq_some_iff.1 h2
  unfold skaPokeB at hrb
  obtain ⟨ra, hra, -⟩ := Option.bind_eq_some_iff.1 hrb
  obtain ⟨gr, hgr, hrun⟩ := Compiler.ska_poke_ana_top hp (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg)
    (jRestN st.jets pend) (lonRestN st.long st.jets) (A 0) rfl _ ra hra
  rw [Compiler.ska_poke_iff]
  exact hrun _ (hs st pend sub f₁ f₂ _ gr ra r hj hok hinv hgr hra h')

/-- The formula of the gate that GATE's walk reads is the old tree's battery of the gate. -/
theorem skaFol_eq : Gate.skaFol = Compiler.spBat := by kernel_rfl

/-- **`Gate.SkaPokeL` (G2, a hypothesis of `Gate.fullTopC`) from (P-RF) and (SP-REST).** -/
theorem skaPokeL (hp : Compiler.RegFastPays) (hs : SpRestPays) : Gate.SkaPokeL := by
  intro s pend hj hok hinv sub f₁ f₂ q h
  rw [skaFol_eq]
  exact skaPoke_link hp hs s pend sub f₁ f₂ q hj hok hinv h

/-- (P-RF) is GATE's `Gate.RegisterFastL`, word for word. -/
theorem regFastPays_iff : Compiler.RegFastPays ↔ Gate.RegisterFastL := Iff.rfl

/-- **The second argument of `Gate.fullTopR`**, from (SP-REST). -/
theorem skaPokeR (hs : SpRestPays) : Gate.RegisterFastL → Gate.SkaPokeL :=
  fun hp => skaPokeL (regFastPays_iff.2 hp) hs

/-- **(P-RF) is paid**: the link of the arm `+register-fast` (track k25's table, restated at `ana` by the rows
helper k28, `lemmas/Link/State/RegisterFastPays.lean`). -/
theorem regFastPays : Compiler.RegFastPays := Formalization.Link.registerFast_pays

/-- GATE's `Gate.RegisterFastL`, the first argument of `Gate.fullTopR`, with no hypothesis. -/
theorem registerFastL : Gate.RegisterFastL := Formalization.Link.registerFast_pays

/-- **`Gate.SkaPokeL` from (SP-REST) alone**: the one hypothesis left under the link of `+ska-poke`. -/
theorem skaPokeL_rest (hs : SpRestPays) : Gate.SkaPokeL := skaPokeL regFastPays hs

/-- **THE TOP ON (SP-REST)**: track DRV's `Link.fullTopD` with the link of `+ska-poke` put in.  `Ska.Full` from
(SP-REST) (this track: the one hypothesis left under `Gate.SkaPokeL`), the trap of `+compile-unary` and `BodyLink`
at the call (track DRV) and the link of `+optimize` under `OptOK` (track FAST's text). -/
theorem fullTopE (hR : SpRestPays) (hT : Formalization.Link.MonoTrapL) (hB : Formalization.Link.NaryBodyL)
    (hC : Formalization.Link.Fast.OptCoreOK) : Formalization.Ska.Full :=
  Formalization.Link.fullTopD (skaPokeL_rest hR) hT hB hC

end Top
end SkaModel
end Formalization

#print axioms Formalization.SkaModel.Top.skaPoke_link
#print axioms Formalization.SkaModel.Top.skaPokeL
#print axioms Formalization.SkaModel.Top.skaPokeR
#print axioms Formalization.SkaModel.Top.registerFastL
#print axioms Formalization.SkaModel.Top.skaPokeL_rest
#print axioms Formalization.SkaModel.Top.fullTopE
