import proofs.Link.Analysis.RegisterFastRegs
import proofs.Link.Analysis.RoadPure
import proofs.Link.Poke.GateLink
import proofs.Link.State.RegisterFastPays

/-!
# The link of `+ska-poke` in the form that the gate of `+poke` needs

The statement is `SkaPokeLink` of `proofs/Link/Poke/GateLink.lean`: in plain `nock`, at the
constant core `ana` of the pill, on the sample `[[&+sub fol] long-ska ~]` whose `long-ska` is the bridge's noun
`Frame.longNoun st.long st.jets pend`; where the model `scanArmX ..` (this is `A.skaPoke` of
`A := armsI pillArms (modelEnv pillSoftSpot) pillFold pillFrozen`, by `rfl`) returns `r`, the gate returns
`[[func new] long']` with `long'` the bridge's noun of the model's new `long` and `jets` at the new `pend`.

`skaPoke_link` and `skaPokeLink_of_registerFastLink_and_bakingLink` prove it from two statements:

* `RegisterFastLink`: the gate `+register-fast` returns where the model `Regs.registerFast` does.  It is the
  theorem `registerFastLink` below;
* `SkaPokeBakingLink`, stated here and proved in `SkaPokeLinkProved.lean` (`skaPokeBakingLink`): the one-way
  link of the baking half `spRest` of the gate (the Hoon of `+ska-poke` after
  `=^  dats  memo.lon`: the gates `dat` and `jetted`, `+bake-graph`, `+held-graph`, `new-code`, `+tarjan`, the SCC loop over
  `+eval-finalized`, `new-cores`, the edit of `jets.lon`, the writes of `seek.lon`, `held.lon` and `calls.lon`,
  `+ska-cole-update`) on the subject that the analysis half leaves.

What else is proved here: the gate is the trap of `road-pure` (`Compiler.ska_poke_iff`, no hypothesis), and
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

/-- The environment of the analysis at the top, without the top's own names (`modelEnv pillSoftSpot`, `rfl`). -/
noncomputable abbrev envAna : Env Total.Regs :=
  Compiler.heEnv Link.softSpotN Total.Regs.registerFast evalM evalM_sound

/-- The root identity of a `%full` poke, `[&+sub fol]`. -/
abbrev fullRoot (sub f₁ f₂ : Noun) : Ident := (Sock.mk Cape.yes sub, C f₁ f₂)

/-- `[pend cole]:jets` of the bridge's noun. -/
noncomputable def jRestN (j : JX FinMap Total.Regs) (pend : Noun) : Noun :=
  C pend (C (FinMap.toNoun Ring.toNoun j.cole) (backNoun j.cole))

/-- `[code calls vars held seek]` of the bridge's noun of `long-ska`. -/
noncomputable def lonRestN (L : LongB FinMap) (j : JX FinMap Total.Regs) : Noun :=
  C (codeNoun L.code) (C (FinMap.toNoun (fun e => FinMap.setNoun e.calls) L.code)
    (C (FinMap.toNoun FinMap.setNoun L.vars)
      (C (FinMap.toNoun heldNoun j.held) (FinMap.toNoun (fun e => e.seek.toNoun) L.code))))

/-- `pend.jets` after a `%full` poke with the registrations `new` (`Jug.pendNext` on a `%full`). -/
noncomputable def pendFull (pend new : Noun) : Noun :=
  jugNoun (uniJu (jugOf pend) (gasJu Treap.empty (newPairs new)))

/-- **The link of the baking half `spRest` of `+ska-poke`**, one-way.  Proved by `skaPokeBakingLink`
(`SkaPokeLinkProved.lean`).
On the subject `spAfter` that the analysis half leaves (the graph `gr` of `+ska-callgraph` and the value `ra` of
`Ana.skaPoke` at the fuel `n`), where the scan `scanX` of the model returns `res` at that fuel, `spRest` returns
`[[func new] long']`. -/
def _root_.Formalization.Link.SkaPokeBakingLink : Prop :=
  ∀ (st : SX) (pend sub f₁ f₂ : Noun) (n : Nat) (gr) (ra) (res),
    JugOK pend → OkX st → InvP st →
    Ana.skaCallgraph envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some gr →
    Ana.skaPoke envAna n (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg) = some ra →
    scanX envAna (jetX XN) true false n bakeFuel XN (fullRoot sub f₁ f₂) st.long st.jets st.hot = some res →
    nock (spAfter Total.Regs.toNoun (fullRoot sub f₁ f₂) st.jets.reg.root.jugNoun st.jets.reg.core.jugNoun st.jets.reg.batt.jugNoun
        st.jets.reg.arms.jugNoun (jRestN st.jets pend) (lonRestN st.long st.jets) (C (A 0) (A 200000)) gr ra) spRest
      = some (C (C res.1.toNoun res.2.2.2) (longNoun res.2.1 res.2.2.1 (pendFull pend res.2.2.2)))

/-- **The link of `+ska-poke` in the form of the gate of `+poke`**, from the link of `+register-fast` and the
link of the baking half. -/
theorem skaPoke_link (hp : RegisterFastLink) (hs : SkaPokeBakingLink) (st : SX) (pend sub f₁ f₂ : Noun) (r)
    (hj : JugOK pend) (hok : OkX st) (hinv : InvP st)
    (h : scanArmX envAna (jetX XN) true false (anaFuel envAna (regX XN)) bakeFuel XN sub (C f₁ f₂)
      st.long st.jets st.hot = some r) :
    nock (C spBat (C (C (C (C (A 0) sub) (C f₁ f₂)) (C (longNoun st.long st.jets pend) (C (A 0) (A 200000)))) ana)) spBat
      = some (C (C r.1.toNoun r.2.2.2) (longNoun r.2.1 r.2.2.1 (pendFull pend r.2.2.2))) := by
  have h' := scanArmX_some h
  have h2 := h'
  unfold scanX at h2
  obtain ⟨rb, hrb, -⟩ := Option.bind_eq_some_iff.1 h2
  unfold skaPokeB at hrb
  obtain ⟨ra, hra, -⟩ := Option.bind_eq_some_iff.1 hrb
  obtain ⟨gr, hgr, hrun⟩ := Compiler.ska_poke_ana_top hp (fullRoot sub f₁ f₂) st.long.memo (XN.fresh st.jets.reg)
    (jRestN st.jets pend) (lonRestN st.long st.jets) rfl _ ra hra
  rw [Compiler.ska_poke_iff]
  exact hrun _ (hs st pend sub f₁ f₂ _ gr ra r hj hok hinv hgr hra h')

/-- The formula of the gate that the walk of `+poke` reads (`Gate.skaFol`) is the battery `Compiler.spBat`. -/
theorem skaFol_eq : Gate.skaFol = Compiler.spBat := by kernel_rfl

/-- **`SkaPokeLink` from the link of `+register-fast` and the link of the baking half.** -/
theorem _root_.Formalization.Link.skaPokeLink_of_registerFastLink_and_bakingLink (hp : RegisterFastLink) (hs : SkaPokeBakingLink) : SkaPokeLink := by
  intro s pend hj hok hinv sub f₁ f₂ q h
  rw [skaFol_eq]
  exact skaPoke_link hp hs s pend sub f₁ f₂ q hj hok hinv h

/-- **The link of the arm `+register-fast`**, a generated theorem restated at the core `ana`
(`proofs/Link/State/RegisterFastPays.lean`). -/
theorem _root_.Formalization.Link.registerFastLink : RegisterFastLink := Formalization.Link.registerFast_link

/-- **`SkaPokeLink` from the link of the baking half alone.** -/
theorem _root_.Formalization.Link.skaPokeLink_of_bakingLink (hs : SkaPokeBakingLink) : SkaPokeLink := skaPokeLink_of_registerFastLink_and_bakingLink registerFastLink hs

end Top
end SkaModel
end Formalization
