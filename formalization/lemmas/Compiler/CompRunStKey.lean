import lemmas.Compiler.CompRunStInd
import lemmas.Compiler.CompRunStFive
import lemmas.Compiler.CompRunStSixSoft
import lemmas.Compiler.CompRunHint12
import lemmas.Compiler.CompRunDirectRingN
import lemmas.Compiler.CompKernSoft

/-!
# The block of a memo-keyed call on any run state (track K48, 2026-12-05)

Track K47 found (its A.3) that the model's memo-keyed call ran the plain `+kerf` where the Hoon runs
`+kerf` on the state (lines 4046, 4047, 4049 of the `%2` case of `+run`, under every goal: "Memoized
calls are never TCO'd"); track K48 repaired the model (`keyBlockS`, `Ska/SccLoopSoft.lean`) and
executed the repair.  This file is the PILL LINK of that step, so the repaired text is not only
executed but proved against the pill's Nock:

* `keyBlockM M kf b k subV goal`: `+simple-next`, the model `kf` of `+kerf`, `+emit` of
  `[~ [(call-op ~ pro)]~ %hop ~ out]`, on a run state `M` (`RunSt`).  At `MS` with `kerfS` it is
  `keyBlockS` (`keyBlockM_S`), at `MT` with `kerf` it is `callBlockL b (some k)` (`keyBlockM_T`).
* **`linkM_keyBlk`**: step `7` of the pill's direct call (`crDKc7`) at a memo key `k` is
  `keyBlockM M kf`, from the link of `+kerf` (`KerfAt M kf ctx`), on every goal with the invariant.
  The proof is the key case of `crd_blk_nextR` (`CompRunDirectRingN.lean`) with the state threaded.
* **`crd_blk_keyS`**: the instance at the soft state: at ANY soft map, step `7` at a memo key is
  the model's `keyBlockS` (`kerfS_at`).

Not done here (the report of track K48, section 3): the steps `8` to `14` after the block at a key
(`crd_from7NTS` takes `softBlkS`, which has no key), the call record and the clause of the class.
`crd_blk_nextR` at `some k` is this lemma at `MT` in content; it is not made an instance (its file is
below `CompRunSt*`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun}

/-- **The block of a memo-keyed call on `M`** (lines 4046, 4047, 4049): `+simple-next`, `+kerf`
(the model `kf`), one `+emit` of `[~ [(call-op ~ pro)]~ %hop ~ out]`. -/
noncomputable def keyBlockM (M : RunSt) (kf : NextL CSet → M.M (Nat × Nat)) (b : Bell) (k : Noun) (subV : List Nat)
    (goal : CGoalL CSet) : M.M Nat := do
  let nex ← M.lift (simpleNextL goal)
  let (out, pro) ← kf nex
  M.lift (emit ⟨[], [callOp b (some k) Option.none subV pro], Termin.hop (jmp0 out)⟩)

/-- At the soft state with `kerfS` it is the model's block `keyBlockS`. -/
theorem keyBlockM_S (b : Bell) (k : Noun) (subV : List Nat) (goal : CGoalL CSet) :
    keyBlockM MS kerfS b k subV goal = keyBlockS b k subV goal := rfl

/-- At the plain state with `kerf` it is `callBlockL` at the key. -/
theorem keyBlockM_T (b : Bell) (k : Noun) (subV : List Nat) (goal : CGoalL CSet) :
    keyBlockM MT kerf b k subV goal = callBlockL b (some k) subV goal := by
  unfold keyBlockM callBlockL
  simp only [lift_T]

/-- **Step `7` of a direct call at a memo key, on any run state**: the test
`&(?=(~ key) ?=(%done -.goal))` fails on a key whatever the goal, then `+simple-next`, `+kerf`
(`hKf`), one `+emit` of `[%cam b sub-v pro k]` on an atom key and `[%csm b -.sub-v pro k]` on a
cell key (`CellKeyArgs`: `sub-v` is not empty there). -/
theorem linkM_keyBlk (M : RunSt) (h7 : slot? 7 ctx = some compK) (kf : NextL CSet → M.M (Nat × Nat))
    (hKf : KerfAt M kf ctx) (x : GenRest) (s : M.σ) (hx : M.pre s x) (V5 V2 PV : Noun) (subNed : Need) (p q : Nomm)
    (b : Bell) (rin : Option Noun) (k : Noun) (hck : CellKeyArgs (some k) (flattenNeed subNed)) (region : List Nat)
    (sup : Noun) (goal : CGoalL CSet) (hinv : GInv (M.g s) goal) :
    nock (crdS6mR (A 1) V5 (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
      (crSubj (A 1) (crdN p q b (C (A 0) k)) goal.toNoun (listNoun A region) sup (compCore (M.g s) x ctx))) crDKc7
      = (keyBlockM M kf b k (flattenNeed subNed) goal s).map fun r =>
          C (A r.1) (genNoun (M.g r.2) (M.out r.2 x)) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  have hsn := comp_simple_next hc x (M.g s) goal (A 1) (crdN p q b (C (A 0) k)) (listNoun A region) sup
  simp only [crSubj, compCore] at hsn ⊢
  cases e : simpleNextL (S := CSet) (Map := TreapMap mugF) goal (M.g s) with
  | none =>
    rw [e] at hsn
    simp only [Option.map_none] at hsn
    have hmod : keyBlockM M kf b k (flattenNeed subNed) goal s = Option.none := by
      simp [keyBlockM, bind, StateT.bind, RunSt.lift_apply, e]
    rw [hmod]
    generalize comp.door = Dr at hsn ⊢
    unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0
    simp [nock_exec, crdS6mR, hsn, cr_bat_sn, unitNoun]
  | some r =>
    obtain ⟨nex0, g1⟩ := r
    rw [e] at hsn
    simp only [Option.map_some] at hsn
    obtain ⟨-, -, ⟨⟨lnb, -⟩, d1, -⟩, -⟩ := simpleNextL_res hinv e
    have hkf := hKf x (M.up s g1) nex0 (by rw [M.pre_up]; exact hx) (lall_mono (fun _ hs => hs.1) lnb)
    have hD1 := comp_kerf_at
    have hD3 := comp_emit_at
    rw [cr_next_nounL] at hsn
    simp only [compCore, M.g_up, M.out_up] at hkf
    cases ek : kf nex0 (M.up s g1) with
    | none =>
      rw [ek] at hkf
      simp only [Option.map_none] at hkf
      have hmod : keyBlockM M kf b k (flattenNeed subNed) goal s = Option.none := by
        simp [keyBlockM, bind, StateT.bind, RunSt.lift_apply, e, ek]
      rw [hmod]
      generalize comp.door = Dr at hsn hkf hD1 hD3 ⊢
      unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1
      simp [nock_exec, crdS6mR, hsn, cr_bat_sn, hD1, comp_kerf_arm, hkf, unitNoun]
    | some r2 =>
      obtain ⟨⟨out, pro⟩, s2⟩ := r2
      rw [ek] at hkf
      simp only [Option.map_some] at hkf
      have hmod : keyBlockM M kf b k (flattenNeed subNed) goal s
          = some ((M.g s2).bo, M.up s2 (cfEmitG
              ⟨[], [callOp b (some k) Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ (M.g s2))) := by
        simp [keyBlockM, bind, StateT.bind, RunSt.lift_apply, e, ek, cf_emit_g]
      rw [hmod]
      simp only [Option.map_some, M.g_up, M.out_up]
      rcases k with ka | ⟨kh, kt⟩
      · have he := cf_emit (x := M.out s2 x) hc (M.g s2)
          ⟨[], [callOp b (some (Noun.atom ka)) Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩
        simp only [callOp, Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.cam, Jmp.toNoun,
          jmp0, unitNoun] at he
        generalize comp.door = Dr at hsn hkf hD1 hD3 he ⊢
        unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1 crD7Ne crD7Vr0 crD7Vc0 crD7Vr1
        simp [nock_exec, crdS6mR, hsn, cr_bat_sn, hD1, comp_kerf_arm, hkf, hD3, comp_emit_arm, he, unitNoun, callOp,
          jmp0]
      · obtain ⟨r0, rest, hv⟩ : ∃ r0 rest, flattenNeed subNed = r0 :: rest := by
          cases ev : flattenNeed subNed with
          | nil => exact absurd ev (hck kh kt rfl)
          | cons r0 rest => exact ⟨r0, rest, rfl⟩
        have he := cf_emit (x := M.out s2 x) hc (M.g s2)
          ⟨[], [callOp b (some (Noun.cell kh kt)) Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩
        rw [hv] at he ⊢
        simp only [callOp, List.headD, Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.hop, Tag.csm,
          Jmp.toNoun, jmp0, unitNoun] at he
        generalize comp.door = Dr at hsn hkf hD1 hD3 he ⊢
        unfold crDKc7 crD7 crD7Op crD7Jop crD7T crD7Nr0 crD7Nc0 crD7Nr1 crD7Nc1 crD7Ne crD7Vr0 crD7Vc0 crD7Vr1
        simp [nock_exec, crdS6mR, hsn, cr_bat_sn, hD1, comp_kerf_arm, hkf, hD3, comp_emit_arm, he, unitNoun, listNoun,
          callOp, jmp0, List.headD]

/-- **Step `7` of a direct call at a memo key, at ANY soft map, is the model's `keyBlockS`** (the
pill link of the step track K48 repaired: `+kerf` here is `kerfS`, which asks at a soft block of
the goal's need).  `linkM_keyBlk` at `MS` with `kerfS_at`. -/
theorem crd_blk_keyS (h7 : slot? 7 ctx = some compK) (gs : GenSf (TreapMap mugF)) (x : GenRest)
    (hx : x.soft = softMapNoun gs.soft) (V5 V2 PV : Noun) (subNed : Need) (p q : Nomm) (b : Bell)
    (rin : Option Noun) (k : Noun) (hck : CellKeyArgs (some k) (flattenNeed subNed)) (region : List Nat) (sup : Noun)
    (goal : CGoalL CSet) (hinv : GInv gs.g goal) :
    nock (crdS6mR (A 1) V5 (listNoun A (flattenNeed subNed)) subNed.toNoun V2 (unitNoun id rin) PV
      (crSubj (A 1) (crdN p q b (C (A 0) k)) goal.toNoun (listNoun A region) sup (compCore gs.g x ctx))) crDKc7
      = (keyBlockS b k (flattenNeed subNed) goal gs).map fun r =>
          C (A r.1) (genNoun r.2.g { x with soft := softMapNoun r.2.soft }) :=
  linkM_keyBlk MS h7 kerfS (kerfS_at h7) x gs hx V5 V2 PV subNed p q b rin k hck region sup goal hinv

end Compiler
end Formalization

#check @Formalization.Compiler.keyBlockM
#check @Formalization.Compiler.keyBlockM_S
#check @Formalization.Compiler.keyBlockM_T
#check @Formalization.Compiler.linkM_keyBlk
#check @Formalization.Compiler.crd_blk_keyS
#print axioms Formalization.Compiler.linkM_keyBlk
#print axioms Formalization.Compiler.crd_blk_keyS
#print axioms Formalization.Compiler.keyBlockM_T
