import lemmas.Bwd.BwdGhostJ
import lemmas.Total.GhostKeepsI

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The step of the joint ghost table at the instance (track FIN, run eighteen)

`QRet.GhostKeepsJ pk` (`lemmas/Bwd/BwdGhostJ.lean`) is this track's `GhostKeeps` with the invariant, the ghost
table and the births at EVERY library and EVERY scry gate, and ONE new table.  It does not follow from
`ghostKeepsG` at each library and gate (there the new table is under `∃` per library and gate).  Here it is a
THEOREM at the pokes of the instance, by the split of 2026-12-23:

* the run of the poke and the new table are obtained ONCE, from `Total.ghost_poke_run`
  (`lemmas/Total/GhostKeepsI.lean`), whose conclusion names no library and no gate (it rests on `Total.pokeRunM`
  with the certificate `Total.MonoCert` of an entry by subject, `lemmas/Fin/FinMonoPoke.lean`); it is read at the
  row library and the gate `A 0`;
* the gated facts are read at every `(lib', gul)` from `Total.ghost_poke_same` / `Total.ghost_poke_at`, the run
  GIVEN;
* the side of an entry (old, or made by the run) is a fact of the run's cache, free of library and gate, so the
  disjunction stands outside the quantifier.

`ghost_fastJ`: the `.fast` clause, from the gate-free dichotomy (`Total.fast_needOf`, `Total.fast_shape`) and the
two gated facts `ghost_fast_drop`, `ghost_fast_same`.

`needOf_code`, `needOf_codeJ`: a bell with code has a need under the poke (the input `hNm` of the backward
clause), from `Total.direAnswersN`.

NOT here: `GhostKeepsL` (the births `NaryBornL` / `MonoBornL` of the backward clause: one environment at every
library); it takes the backward track's twin of the birth at a run, at the same split.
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

/-- **The `.fast` clause of the step of the joint ghost table**: the empty table, or the same table with the same
answers. -/
theorem ghost_fastJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) (env : Env Total.Regs) (fold frozen : Bool)
    {st st' : StX M H} {Q : Bell → Option (Straight TM)} {reset : Bool} {p : Noun} {out : Prod TM}
    (hQ : GhostTabJ st Q)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st (Ovum.fast reset p) = some (out, st')) :
    ∃ Q', GhostTabJ st' Q' ∧
      (Q' = (fun _ => none) ∨ (Q' = Q ∧
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' =
          SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st)) := by
  rcases fast_needOf A0 env fold frozen _ hp with hc | ⟨hc, hn⟩
  · refine ⟨fun _ => none, fun lib' gul => ?_, Or.inl rfl⟩
    haveI : Comp.LibAt lib' := ⟨⟩
    exact ghost_fast_drop (libS := lib') (gul := gul) hc
  · obtain ⟨hl, -⟩ := fast_shape A0 env fold frozen _ hp
    refine ⟨Q, fun lib' gul => ?_, Or.inr ⟨rfl, hn⟩⟩
    haveI : Comp.LibAt lib' := ⟨⟩
    exact ghost_fast_same (libS := lib') (gul := gul) (hQ lib' gul) hl hc

/-! ## The `.dire` and `.full` clauses -/

/-- **The step of the joint ghost table over a `%dire` or a `%full` poke**: ONE new table (the cache of the run of
the poke, then the old table), a ghost table of the state behind at every library and gate; the clause on its
needs; an entry of the new table is an entry of the old one or is BORN at the state behind at every library and
gate; the same of an entry of `mono.cache`. -/
theorem ghost_pokeJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) {st st' : StX M H} {o : Ovum} {p : Prod TM}
    {Q : Bell → Option (Straight TM)} (hI : InvJ st)
    (hQ : GhostJ (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st Q)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st')) :
    ∃ Q', GhostTabJ st' Q' ∧
      (∀ a nd, gneed Q' a = some nd → gneed Q a = some nd ∨
        SkaModel.needOf (pokeSF (armsI A0 env fold frozen) (optArm passesH)) st' a false = some nd) ∧
      (∀ a s, Q' a = some s → Q a = some s ∨ NaryBornJ st' Q' a s) ∧
      ∀ a s, Treap.get st'.cache.mono a = some s → Treap.get st.cache.mono a = some s ∨ MonoBornJ st' Q' a s := by
  have hI' : InvJ st' := by
    rcases ho with ⟨b2, m2, rfl⟩ | ⟨s, f, rfl⟩
    · exact (pokeKeepsJ A0 hrf hsoft hW hWN hF _).dire st b2 m2 p st' hI hp
    · exact (pokeKeepsJ A0 hrf hsoft hW hWN hF _).full st s f p st' hI hp
  -- the run and the table, ONCE: at the row library and the gate `A 0` (the conclusion names neither)
  have once := by
    haveI : Comp.LibAt Comp.libRow := ⟨⟩
    exact ghost_poke_run (libS := Comp.libRow) (gul := A 0) A0 hrf (hsoft Comp.libRow) hW hWN hF
      (hI Comp.libRow (A 0)) (hQ Comp.libRow (A 0)) ho hp
  rcases once with ⟨e, hms⟩ | ⟨l2, c2, R2, hnew, hmb, ha, hneed, split, hle⟩
  · refine ⟨Q, fun lib' gul => ?_, fun a nd h => Or.inl h, fun a s h => Or.inl h,
      fun a s h => Or.inl (hms a s h)⟩
    haveI : Comp.LibAt lib' := ⟨⟩
    exact ghost_poke_same (libS := lib') (gul := gul) A0 hrf (hI lib' gul) (hQ lib' gul) (hQ lib' gul).rd ho hp e
  · refine ⟨fun b => (Drv.get c2.nary b).or (Q b), fun lib' gul => ?_, hneed, fun b s hq => ?_, fun a s h => ?_⟩
    · haveI : Comp.LibAt lib' := ⟨⟩
      exact (ghost_poke_at (libS := lib') (gul := gul) A0 hrf (hI lib' gul) (hI' lib' gul) (hQ lib' gul)
        (hQ lib' gul).rd ho hp R2 hnew ha split hle).1
    · rcases split b s hq with h | h
      · exact Or.inl h
      · refine Or.inr (fun lib' gul => ?_)
        haveI : Comp.LibAt lib' := ⟨⟩
        exact (ghost_poke_at (libS := lib') (gul := gul) A0 hrf (hI lib' gul) (hI' lib' gul) (hQ lib' gul)
          (hQ lib' gul).rd ho hp R2 hnew ha split hle).2.1 b s h.1 h.2
    · rcases hmb a s h with h | h
      · exact Or.inl h
      · refine Or.inr (fun lib' gul => ?_)
        haveI : Comp.LibAt lib' := ⟨⟩
        exact (ghost_poke_at (libS := lib') (gul := gul) A0 hrf (hI lib' gul) (hI' lib' gul) (hQ lib' gul)
          (hQ lib' gul).rd ho hp R2 hnew ha split hle).2.2 a s h

/-! ## The top -/

/-- **(GHOST-KEEPS) at the joint forms, at the instance**: a THEOREM.  `hsoft` at every library (`pokeKeepsJ`). -/
theorem ghostKeepsJ (A0 : Arms M TM (JX M Total.Regs) H (CRX M)) {env : Env Total.Regs} {fold frozen : Bool}
    (hrf : env.registerFast = registerFastN) (hsoft : ∀ lib' : Lib, SoftRetX M Total.Regs lib' sccFuelX)
    (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt) :
    GhostKeepsJ (M := M) (H := H) (pokeSF (armsI A0 env fold frozen) (optArm passesH)) where
  dire := fun st Q b m p st' hI hQ hp =>
    ghost_pokeJ A0 hrf hsoft hW hWN hF hI hQ (Or.inl ⟨b, m, rfl⟩) hp
  full := fun st Q s f p st' hI hQ hp =>
    ghost_pokeJ A0 hrf hsoft hW hWN hF hI hQ (Or.inr ⟨s, f, rfl⟩) hp
  fast := fun st Q r q p st' _ hQ hp => ghost_fastJ A0 env fold frozen hQ.tab hp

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

/-- **`hNm` from the joint invariant**: the input of the backward clause (`monoBornL_contractBwd`,
`naryOKBL_contractBwd`, `lemmas/Bwd/BwdGhostJ.lean`) in its form: a bell with code has a need by subject. -/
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

open Formalization.SkaModel.QRet in
#print axioms needOf_codeJ
open Formalization.SkaModel.QRet in
#print axioms ghost_fastJ
open Formalization.SkaModel.QRet in
#print axioms ghost_pokeJ
open Formalization.SkaModel.QRet in
#print axioms ghostKeepsJ
