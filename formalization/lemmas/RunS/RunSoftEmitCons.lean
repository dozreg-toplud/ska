import lemmas.RunS.RunSoftEmitCut
import lemmas.RunS.SoftEmitOld

/-! # The law of `+soft-cons` (Hoon line 5807): its ops make the callee's subject

Track RN1, item B of the plan of 2026-12-17 (Fable 5.2, sixteenth run): a piece of (SOFT-EMIT).

`+soft-cons` makes the subject of the subject version of the callee, for the block `fail` of a closed soft
call: at a node of `tom` (a part that was handed on whole or whose try failed) the register of that part; at a
`%this` or a `%both` of the callee's need its register; where the need has nothing an immediate of what the
bell knows; at a pair the `%con` of the two halves.  `subjectOf` of `Run/RunSoft.lean` is the same walk on
nouns, and `soft_cons` says that the ops compute it: run in front of any ops `rest`, they leave the noun
`subjectOf tomV m0 ned axe k` in the register handed back and change no old register.

The store `m0` is the one that `subjectOf` reads, and the ops run from any store `m` that agrees with it below
`N0`, a bound of the registers of the need and of `tom`: the ops of the head run before those of the tail.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

theorem runOps_con_cons (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (h t d : Nat) (rest : List Pole)
    (m : Regs) (a b : Noun) (hh : read h m = some a) (ht : read t m = some b) :
    runOps O scry st m tr (Pole.con h t d :: rest) =
      runOps O scry st (HoonMap.put m d (some (Noun.cell a b))) tr rest := by
  simp [runOps, execPole, localPole, store, hh, ht]

theorem runOps_imm_cons (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (n : Noun) (d : Nat) (rest : List Pole)
    (m : Regs) :
    runOps O scry st m tr (Pole.imm n d :: rest) = runOps O scry st (HoonMap.put m d (some n)) tr rest := by
  simp [runOps, execPole, localPole, store]

/-- The law of one call of `+soft-cons`: only `re-gen` grows; and for a store `m` that agrees below `N0` with
the store `m0` in which every register of `tom` holds the noun of its node (`tomV`), where `subjectOf` gives
`S`: the ops, read through `u` and run in front of `rest`, leave `S` in the register handed back and change no
register below the old `re-gen`. -/
def ConsConc (u : Nat → Nat) (B : Nat) (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock)
    (g g' : Gen TM) (kon : List Pole) (rub : Nat) : Prop :=
  g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m0 m : Regs) (rest : List Pole)
    (tomV : List (Nat × Noun)) (N0 : Nat) (S : Noun),
    B ≤ g.re → N0 ≤ g.re → (∀ r ∈ flattenNeed ned, r < N0 ∧ u r = r) →
    (∀ a r, tom.lookup a = some r → u r < N0 ∧ ∃ v, tomV.lookup a = some v ∧ read (u r) m0 = some v) →
    (∀ a, tom.lookup a = none → tomV.lookup a = none) →
    (∀ y, y < N0 → HoonMap.get m y = HoonMap.get m0 y) →
    subjectOf tomV m0 ned axe k = some S →
    u rub < g'.re ∧ ∃ m', runOps O scry st m tr (kon.map (renPole u) ++ rest) = runOps O scry st m' tr rest ∧
      (∀ y, y < g.re → HoonMap.get m' y = HoonMap.get m y) ∧ read (u rub) m' = some S

/-- At a node of `tom`: no op, the register of the node. -/
theorem soft_cons_hit (u : Nat → Nat) (B : Nat) (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock)
    (g g' : Gen TM) (kon : List Pole) (rub r : Nat) (hl : tom.lookup axe = some r)
    (hk : softConsO tom ned axe k g = some ((kon, rub), g')) : ConsConc u B tom ned axe k g g' kon rub := by
  rw [softConsO.eq_def] at hk; simp only [hl] at hk
  have hk' := Option.some.inj hk
  cases hk'
  refine ⟨rfl, Nat.le_refl _, ?_⟩
  intro σ O scry st tr m0 m rest tomV N0 S _ hN _ htom _ hag hS
  obtain ⟨h1, v, h2, h3⟩ := htom axe _ hl
  rw [subjectOf.eq_def] at hS; simp only [h2] at hS
  have hS' : some v = some S := hS
  cases hS'
  exact ⟨by omega, m, rfl, fun _ _ => rfl, (read_congr (hag _ h1)).trans h3⟩

set_option maxHeartbeats 1600000 in
/-- **The law of `+soft-cons`** (Hoon line 5807), for a renaming `u` that keeps every register from `B` on. -/
theorem soft_cons (u : Nat → Nat) (B : Nat) (hu : ∀ y, B ≤ y → u y = y) (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (kon : List Pole) (rub : Nat),
      softConsO tom ned axe k g = some ((kon, rub), g') → ConsConc u B tom ned axe k g g' kon rub
  | Need.this r, axe, k, g, g', kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B tom _ axe k g g' kon rub r' hl hk
    | none =>
      rw [softConsO.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, ?_⟩
      intro σ O scry st tr m0 m rest tomV N0 S _ hN hned _ htomN hag hS
      obtain ⟨h1, h2⟩ := hned r (by simp [flattenNeed])
      rw [subjectOf.eq_def] at hS; simp only [htomN axe hl] at hS
      have hS' : read r m0 = some S := hS
      rw [h2]
      exact ⟨by omega, m, rfl, fun _ _ => rfl, (read_congr (hag _ h1)).trans hS'⟩
  | Need.both r _ _, axe, k, g, g', kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B tom _ axe k g g' kon rub r' hl hk
    | none =>
      rw [softConsO.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, ?_⟩
      intro σ O scry st tr m0 m rest tomV N0 S _ hN hned _ htomN hag hS
      obtain ⟨h1, h2⟩ := hned r (by simp [flattenNeed])
      rw [subjectOf.eq_def] at hS; simp only [htomN axe hl] at hS
      have hS' : read r m0 = some S := hS
      rw [h2]
      exact ⟨by omega, m, rfl, fun _ _ => rfl, (read_congr (hag _ h1)).trans hS'⟩
  | Need.lax _ _ _ _, axe, k, g, g', kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B tom _ axe k g g' kon rub r' hl hk
    | none =>
      rw [softConsO.eq_def] at hk; simp only [hl] at hk
      simp [crashM] at hk
  | Need.none, axe, k, g, g', kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B tom _ axe k g g' kon rub r' hl hk
    | none =>
      rw [softConsO.eq_def] at hk; simp only [hl] at hk
      obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
      have e1' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := e1
      cases e1'
      cases k with
      | void => simp [crashM] at hk
      | mk c d =>
        have hk' := Option.some.inj hk
        cases hk'
        refine ⟨rfl, Nat.le_succ _, ?_⟩
        intro σ O scry st tr m0 m rest tomV N0 S hB hN _ _ htomN hag hS
        rw [subjectOf.eq_def] at hS; simp only [htomN axe hl] at hS
        have hS' : some d = some S := hS
        cases hS'
        have hur : u g.re = g.re := hu _ hB
        rw [hur]
        refine ⟨Nat.lt_succ_self _, HoonMap.put m g.re (some d), ?_, fun y hy => ?_, read_put _ _ _⟩
        · show runOps O scry st m tr (Pole.imm d (u g.re) :: rest) = _
          rw [hur]
          exact runOps_imm_cons O scry st tr d g.re rest m
        · rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hy)]
  | Need.pair h t, axe, k, g, g', kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B tom _ axe k g g' kon rub r' hl hk
    | none =>
      rw [softConsO.eq_def] at hk; simp only [hl] at hk
      obtain ⟨⟨oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
      obtain ⟨⟨ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
      obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
      have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (r, g3) := e3
      cases e3'
      have hk' := Option.some.inj hk
      cases hk'
      obtain ⟨hg1, hre1, semH⟩ := soft_cons u B hu tom h _ _ g g1 oh rh e1
      obtain ⟨hg2, hre2, semT⟩ := soft_cons u B hu tom t _ _ g1 g2 ot rt e2
      refine ⟨gen_re_trans (gen_re_trans hg1 hg2) rfl, by show g.re ≤ g2.re + 1; omega, ?_⟩
      intro σ O scry st tr m0 m rest tomV N0 S hB hN hned htom htomN hag hS
      rw [subjectOf.eq_def] at hS; simp only [htomN axe hl] at hS
      replace hS : ((subjectOf tomV m0 h (Hoon.pegF axe 2) (So.hed k)).bind fun a =>
          (subjectOf tomV m0 t (Hoon.pegF axe 3) (So.tel k)).map fun b => Noun.cell a b) = some S := hS
      cases ha : subjectOf tomV m0 h (Hoon.pegF axe 2) (So.hed k) with
      | none => rw [ha] at hS; cases hS
      | some a =>
        cases hb : subjectOf tomV m0 t (Hoon.pegF axe 3) (So.tel k) with
        | none => rw [ha, hb] at hS; cases hS
        | some b =>
          rw [ha, hb] at hS
          have hS' : some (Noun.cell a b) = some S := hS
          cases hS'
          obtain ⟨hrh, m1, r1, f1, v1⟩ := semH O scry st tr m0 m
            (ot.map (renPole u) ++ (Pole.con (u rh) (u rt) (u g2.re) :: rest)) tomV N0 a hB hN
            (fun r hr => hned r (by simp [flattenNeed, hr])) htom htomN hag ha
          obtain ⟨hrt, m2, r2, f2, v2⟩ := semT O scry st tr m0 m1
            (Pole.con (u rh) (u rt) (u g2.re) :: rest) tomV N0 b (by omega) (by omega)
            (fun r hr => hned r (by simp [flattenNeed, hr])) htom htomN
            (fun y hy => (f1 y (by omega)).trans (hag y hy)) hb
          have hur : u g2.re = g2.re := hu _ (by omega)
          rw [hur]
          refine ⟨Nat.lt_succ_self _, HoonMap.put m2 g2.re (some (Noun.cell a b)), ?_, fun y hy => ?_,
            read_put _ _ _⟩
          · have e0 : (oh ++ ot ++ [Pole.con rh rt g2.re]).map (renPole u) ++ rest =
                oh.map (renPole u) ++ (ot.map (renPole u) ++ (Pole.con (u rh) (u rt) (u g2.re) :: rest)) := by
              simp [List.map_append, List.append_assoc, renPole]
            rw [e0, r1, r2, hur]
            exact runOps_con_cons O scry st tr (u rh) (u rt) g2.re rest m2 a b
              ((read_congr (f2 _ hrh)).trans v1) v2
          · rw [HoonMap.get_put, if_neg (by omega), f2 y (by omega), f1 y hy]

end Formalization.SkaModel.RunSpec
