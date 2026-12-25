import proofs.Sound.Converse.BwdGhostJ
import proofs.Total.GhostKeepsI

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step of the joint ghost table at the instance: the `.fast` clause and the needs of the code

The joint ghost table is one table for EVERY library and EVERY scry gate (`GhostTabJ`,
`proofs/Sound/Converse/BwdGhostJ.lean`).  Its step over a `%dire` or a `%full` poke, and the step over every poke, are
`ghost_pokeL` and `ghostKeepsLT` (`proofs/Sound/Converse/BwdGhostL.lean`).  This file has the facts they take of a
`%fast` poke.

The `.fast` clause comes from the gate-free dichotomy (`Total.fast_needOf`, `Total.fast_shape`) and the
two gated facts `ghost_fast_drop`, `ghost_fast_same`.

`needOf_code`, `needOf_codeJ`: a bell with code has a need under the poke (the input `hNm` of the backward
clause), from `Total.direAnswersN`.

-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace QRet

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.RunSpec.Drv
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.Total Formalization.SkaModel.PokeF Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H : Type}

variable {gul : Noun}

/-! ## The `.fast` clause -/

/-- The empty table is a ghost table of a state whose cache is dropped. -/
theorem ghost_fast_drop {st st' : StX M H} (hc : st'.cache = dropCache st.cache) :
    GhostTab (gul := gul) st' (fun _ => none) := by
  refine ⟨?_, fun b s h => (by cases h), ?_⟩
  · intro b s h
    rw [hc] at h
    simp [dropCache, Treap.get_empty] at h
  · intro b sur h
    rw [hc] at h
    simp [dropCache, Treap.get_empty] at h

/-- A ghost table of a state is a ghost table of a state with the same `long-ska` and the same cache. -/
theorem ghost_fast_same {st st' : StX M H} {Q : Bell → Option (Straight TM)} (hQ : GhostTab (gul := gul) st Q)
    (hl : st'.long = st.long) (hc : st'.cache = st.cache) : GhostTab (gul := gul) st' Q := by
  refine ⟨?_, ?_, ?_⟩
  · intro b s h
    rw [hc] at h
    exact hQ.sub b s h
  · intro b s h
    rw [hl]
    exact hQ.ent b s h
  · intro b sur h
    rw [hc] at h
    rw [hl]
    exact hQ.rd b sur h

/-! ## A bell with code has a need under the poke (`hNm` of the backward clause) -/

/-- **A bell with code has a need under the poke, in either mode**: a `%dire` poke returns at a bell with code
(`Total.direAnswersN`) with a straight (`Total.dire_code`), whose need is the need the poke answers with. -/
theorem needOf_code (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Total.Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st : StX M H} (hI : InvM (gul := gul) libT st) {b : Bell} {nm : Nomm}
    (hb : realOf st.long.code b = some nm) (m : Bool) :
    ∃ nd, SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st b m = some nd := by
  have hbc : ∃ e, Treap.get st.long.code b = some e :=
    Option.isSome_iff_exists.mp (realOf_some_iff.mp (by rw [hb]; rfl))
  obtain ⟨r, hr⟩ := direAnswersN (stepArms_I A0 env fold frozen) hsoft (optInvX_of_walkPre hW hsoft)
    (memberOpt_of hWN hF) hI.n hbc m
  obtain ⟨p', st2⟩ := r
  obtain ⟨-, ⟨c', hc'⟩, -⟩ := dire_code (stepArms_I A0 env fold frozen) hI.n hr
  subst hc'
  exact ⟨c'.need, needOf_of_poke hr⟩

/-- **`hNm` from the joint invariant**: the input of the backward clause in its form: a bell with code has a need by subject. -/
theorem needOf_codeJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st : StX M H} (hI : InvJ st) :
    ∀ b nm, realOf st.long.code b = some nm →
      ∃ nd, SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st b true = some nd := by
  intro b nm hb
  haveI : Comp.LibAt Comp.libRow := ⟨⟩
  exact needOf_code (libS := Comp.libRow) (gul := A 0) A0 (hsoft Comp.libRow) hW hWN hF (hI Comp.libRow (A 0)) hb
    true

end QRet
end SkaModel
end Formalization
