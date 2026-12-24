import lemmas.RunS.RunSoftEmitCut

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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

/-! ## The walk on nouns (moved here from `RunSoftWalkN.lean` by track RL2, run two) -/

/-- **The noun of a part handed on, walked along the callee's need there** (the cold path of a soft call after
the Hoon change of section 4.88).  `none`: the sock is `void` where the need has nothing (`subjectOf` is stuck
there too). -/
def walkN : Need → Sock → Noun → Option Noun
  | Need.none, k, _ => (match k with
    | Sock.mk _ d => some d
    | Sock.void => Option.none)
  | Need.pair h t, k, Noun.cell x y =>
    (walkN h (So.hed k) x).bind fun a => (walkN t (So.tel k) y).map fun b => Noun.cell a b
  | _, _, v => some v

/-! `needHasNone` (`+need-has-none`) is the model's since the Hoon round of 2026-12-20
(`lemmas/Run/Model/Ska/CoerceSoft.lean`). -/

/-- **Where the need has no part with nothing in it the walk is the identity**: the part is handed on whole, as
today, and no test is emitted. -/
theorem walkN_whole : ∀ (n : Need) (k : Sock) (v : Noun), needHasNone n = false → walkN n k v = some v := by
  intro n
  induction n with
  | none => intro k v h; simp [needHasNone] at h
  | this r => intro k v _; cases v <;> rfl
  | both r h t _ _ => intro k v _; cases v <;> rfl
  | lax g r h t _ _ => intro k v _; cases v <;> rfl
  | pair h t ih1 ih2 =>
    intro k v hn
    simp only [needHasNone, Bool.or_eq_false_iff] at hn
    cases v with
    | atom m => rfl
    | cell x y => simp [walkN, ih1 (So.hed k) x hn.1, ih2 (So.tel k) y hn.2]

/-- **The subject of the callee on the cold path after the change** (`+soft-cons` with the walks, as a
meaning): `subjectOf` with the noun of every part handed on (`tomV`: node, noun) WALKED along the callee's need
at its node, where `subjectOf` of the closed code of today has the noun whole. -/
def subjectOfW (tomV : List (Nat × Noun)) (m : Regs) : Need → Nat → Sock → Option Noun
  | ned, axe, k => match tomV.lookup axe with
    | some v => walkN ned k v
    | Option.none => match ned with
      | Need.this r => read r m
      | Need.both r _ _ => read r m
      | Need.none => (match k with
        | Sock.mk _ d => some d
        | Sock.void => Option.none)
      | Need.lax _ _ _ _ => Option.none
      | Need.pair h t =>
        (subjectOfW tomV m h (Hoon.pegF axe 2) (So.hed k)).bind fun a =>
          (subjectOfW tomV m t (Hoon.pegF axe 3) (So.tel k)).map fun b => Noun.cell a b

theorem walkN_none_any (k : Sock) (x y : Noun) : walkN Need.none k x = walkN Need.none k y := by
  cases k <;> rfl

theorem runOps_con_cons (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (h t d : Nat) (rest : List Pole)
    (m : Regs) (a b : Noun) (hh : read h m = some a) (ht : read t m = some b) :
    runOps O scry st m tr (Pole.con h t d :: rest) =
      runOps O scry st (HoonMap.put m d (some (Noun.cell a b))) tr rest := by
  simp [runOps, execPole, localPole, store, hh, ht]

theorem runOps_imm_cons (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (n : Noun) (d : Nat) (rest : List Pole)
    (m : Regs) :
    runOps O scry st m tr (Pole.imm n d :: rest) = runOps O scry st (HoonMap.put m d (some n)) tr rest := by
  simp [runOps, execPole, localPole, store]

/-- The law of one call of `+soft-cons` (the text of the round of 2026-12-20, with the walks): only `re-gen`
grows; each walk has a register of `tom` for its source, a new register for its result and a need with a part
that has nothing in it, and no two results are one register; and for a store `m` that agrees below `N0` with
the store `m0` in which every register of `tom` holds the noun of its node (`tomV`), and that has in the result
of every walk `walkN` of the noun of its source, where `subjectOfW` gives `S`: the ops, read through `u` and
run in front of `rest`, leave `S` in the register handed back and write only registers that `+re` gave here. -/
def ConsConc (u : Nat → Nat) (B : Nat) (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (k : Sock)
    (g g' : Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat) : Prop :=
  g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
  (∀ j ∈ wal, g.re ≤ j.2.2.2 ∧ j.2.2.2 < g'.re ∧ needHasNone j.2.1 = true ∧ ∃ a, tom.lookup a = some j.1) ∧
  (wal.map (·.2.2.2)).Nodup ∧
  ∀ {σ : Type} (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m0 m : Regs) (rest : List Pole)
    (tomV : List (Nat × Noun)) (N0 : Nat) (S : Noun),
    B ≤ g.re → N0 ≤ g.re → (∀ r ∈ flattenNeed ned, r < N0 ∧ u r = r) →
    (∀ a r, tom.lookup a = some r → u r < N0 ∧ ∃ v, tomV.lookup a = some v ∧ read (u r) m0 = some v) →
    (∀ a, tom.lookup a = none → tomV.lookup a = none) →
    (∀ y, y < N0 → HoonMap.get m y = HoonMap.get m0 y) →
    (∀ j ∈ wal, ∀ v, read (u j.1) m0 = some v → read j.2.2.2 m = walkN j.2.1 j.2.2.1 v) →
    subjectOfW tomV m0 ned axe k = some S →
    u rub < g'.re ∧ ∃ m', runOps O scry st m tr (kon.map (renPole u) ++ rest) = runOps O scry st m' tr rest ∧
      (∀ y, (y < g.re ∨ g'.re ≤ y) → HoonMap.get m' y = HoonMap.get m y) ∧ read (u rub) m' = some S

/-- At a node of `tom`: no op; the register of the node where the need below has no part with nothing in it,
else the result of a walk of it. -/
theorem soft_cons_hit (u : Nat → Nat) (B : Nat) (hu : ∀ y, B ≤ y → u y = y) (tom : List (Nat × Nat)) (ned : Need)
    (axe : Nat) (k : Sock) (g g' : Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub r : Nat)
    (hl : tom.lookup axe = some r)
    (hk : softConsM tom ned axe k g = some ((wal, kon, rub), g')) :
    ConsConc u B tom ned axe k g g' wal kon rub := by
  rw [softConsM.eq_def] at hk; simp only [hl] at hk
  cases hn : needHasNone ned with
  | false =>
    simp only [hn, Bool.false_eq_true, ↓reduceIte] at hk
    have hk' : some ((([] : List SoftWalk), ([] : List Pole), r), g) = some ((wal, kon, rub), g') := hk
    cases hk'
    refine ⟨rfl, Nat.le_refl _, (fun j hj => by cases hj), List.nodup_nil, ?_⟩
    intro σ O scry st tr m0 m rest tomV N0 S _ hN _ htom _ hag _ hS
    obtain ⟨h1, v, h2, h3⟩ := htom axe _ hl
    rw [subjectOfW.eq_def] at hS; simp only [h2] at hS
    rw [walkN_whole _ _ _ hn] at hS
    cases hS
    exact ⟨by omega, m, rfl, fun _ _ => rfl, (read_congr (hag _ h1)).trans h3⟩
  | true =>
    simp only [hn, ↓reduceIte] at hk
    obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
    have e1' : some (g.re, { g with re := g.re + 1 }) = some (res, g1) := e1
    cases e1'
    have hk' := Option.some.inj hk
    cases hk'
    refine ⟨rfl, Nat.le_succ _, ?_, ?_, ?_⟩
    · intro j hj
      simp only [List.mem_singleton] at hj
      subst hj
      exact ⟨Nat.le_refl _, Nat.lt_succ_self _, hn, axe, hl⟩
    · simp
    intro σ O scry st tr m0 m rest tomV N0 S hB hN _ htom _ hag hw hS
    obtain ⟨h1, v, h2, h3⟩ := htom axe _ hl
    rw [subjectOfW.eq_def] at hS; simp only [h2] at hS
    have hur : u g.re = g.re := hu _ hB
    rw [hur]
    exact ⟨Nat.lt_succ_self _, m, rfl, fun _ _ => rfl, (hw _ List.mem_cons_self v h3).trans hS⟩

set_option maxHeartbeats 1600000 in
/-- **The law of `+soft-cons`** (Hoon line 5818), for a renaming `u` that keeps every register from `B` on. -/
theorem soft_cons (u : Nat → Nat) (B : Nat) (hu : ∀ y, B ≤ y → u y = y) (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat),
      softConsM tom ned axe k g = some ((wal, kon, rub), g') → ConsConc u B tom ned axe k g g' wal kon rub
  | Need.this r, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B hu tom _ axe k g g' wal kon rub r' hl hk
    | none =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, (fun j hj => by cases hj), List.nodup_nil, ?_⟩
      intro σ O scry st tr m0 m rest tomV N0 S _ hN hned _ htomN hag _ hS
      obtain ⟨h1, h2⟩ := hned r (by simp [flattenNeed])
      rw [subjectOfW.eq_def] at hS; simp only [htomN axe hl] at hS
      have hS' : read r m0 = some S := hS
      rw [h2]
      exact ⟨by omega, m, rfl, fun _ _ => rfl, (read_congr (hag _ h1)).trans hS'⟩
  | Need.both r _ _, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B hu tom _ axe k g g' wal kon rub r' hl hk
    | none =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      have hk' := Option.some.inj hk
      cases hk'
      refine ⟨rfl, Nat.le_refl _, (fun j hj => by cases hj), List.nodup_nil, ?_⟩
      intro σ O scry st tr m0 m rest tomV N0 S _ hN hned _ htomN hag _ hS
      obtain ⟨h1, h2⟩ := hned r (by simp [flattenNeed])
      rw [subjectOfW.eq_def] at hS; simp only [htomN axe hl] at hS
      have hS' : read r m0 = some S := hS
      rw [h2]
      exact ⟨by omega, m, rfl, fun _ _ => rfl, (read_congr (hag _ h1)).trans hS'⟩
  | Need.lax _ _ _ _, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B hu tom _ axe k g g' wal kon rub r' hl hk
    | none =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      simp [crashM] at hk
  | Need.none, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B hu tom _ axe k g g' wal kon rub r' hl hk
    | none =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      obtain ⟨r, g1, e1, hk⟩ := bindC_some hk
      have e1' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := e1
      cases e1'
      cases k with
      | void => simp [crashM] at hk
      | mk c d =>
        have hk' := Option.some.inj hk
        cases hk'
        refine ⟨rfl, Nat.le_succ _, (fun j hj => by cases hj), List.nodup_nil, ?_⟩
        intro σ O scry st tr m0 m rest tomV N0 S hB hN _ _ htomN hag _ hS
        rw [subjectOfW.eq_def] at hS; simp only [htomN axe hl] at hS
        have hS' : some d = some S := hS
        cases hS'
        have hur : u g.re = g.re := hu _ hB
        rw [hur]
        refine ⟨Nat.lt_succ_self _, HoonMap.put m g.re (some d), ?_, fun y hy => ?_, read_put _ _ _⟩
        · show runOps O scry st m tr (Pole.imm d (u g.re) :: rest) = _
          rw [hur]
          exact runOps_imm_cons O scry st tr d g.re rest m
        · rw [HoonMap.get_put, if_neg (by
            have hy' : y < g.re ∨ g.re + 1 ≤ y := hy
            omega)]
  | Need.pair h t, axe, k, g, g', wal, kon, rub, hk => by
    cases hl : tom.lookup axe with
    | some r' => exact soft_cons_hit u B hu tom _ axe k g g' wal kon rub r' hl hk
    | none =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
      obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
      obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
      have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (r, g3) := e3
      cases e3'
      have hk' := Option.some.inj hk
      cases hk'
      obtain ⟨hg1, hre1, wH, nH, semH⟩ := soft_cons u B hu tom h _ _ g g1 wh oh rh e1
      obtain ⟨hg2, hre2, wT, nT, semT⟩ := soft_cons u B hu tom t _ _ g1 g2 wt ot rt e2
      refine ⟨gen_re_trans (gen_re_trans hg1 hg2) rfl, by show g.re ≤ g2.re + 1; omega, ?_, ?_, ?_⟩
      · intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · obtain ⟨a, b, c, d⟩ := wH j hj
          exact ⟨a, by show _ < g2.re + 1; omega, c, d⟩
        · obtain ⟨a, b, c, d⟩ := wT j hj
          exact ⟨by omega, by show _ < g2.re + 1; omega, c, d⟩
      · rw [List.map_append]
        refine List.nodup_append.mpr ⟨nH, nT, fun a ha b hb e => ?_⟩
        obtain ⟨j1, hj1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨j2, hj2, rfl⟩ := List.mem_map.mp hb
        have h1 := (wH j1 hj1).2.1
        have h2 := (wT j2 hj2).1
        have e' : j1.2.2.2 = j2.2.2.2 := e
        omega
      intro σ O scry st tr m0 m rest tomV N0 S hB hN hned htom htomN hag hw hS
      rw [subjectOfW.eq_def] at hS; simp only [htomN axe hl] at hS
      replace hS : ((subjectOfW tomV m0 h (Hoon.pegF axe 2) (So.hed k)).bind fun a =>
          (subjectOfW tomV m0 t (Hoon.pegF axe 3) (So.tel k)).map fun b => Noun.cell a b) = some S := hS
      cases ha : subjectOfW tomV m0 h (Hoon.pegF axe 2) (So.hed k) with
      | none => rw [ha] at hS; cases hS
      | some a =>
        cases hb : subjectOfW tomV m0 t (Hoon.pegF axe 3) (So.tel k) with
        | none => rw [ha, hb] at hS; cases hS
        | some b =>
          rw [ha, hb] at hS
          have hS' : some (Noun.cell a b) = some S := hS
          cases hS'
          obtain ⟨hrh, m1, r1, f1, v1⟩ := semH O scry st tr m0 m
            (ot.map (renPole u) ++ (Pole.con (u rh) (u rt) (u g2.re) :: rest)) tomV N0 a hB hN
            (fun r hr => hned r (by simp [flattenNeed, hr])) htom htomN hag
            (fun j hj => hw j (List.mem_append_left _ hj)) ha
          obtain ⟨hrt, m2, r2, f2, v2⟩ := semT O scry st tr m0 m1
            (Pole.con (u rh) (u rt) (u g2.re) :: rest) tomV N0 b (by omega) (by omega)
            (fun r hr => hned r (by simp [flattenNeed, hr])) htom htomN
            (fun y hy => (f1 y (Or.inl (by omega))).trans (hag y hy))
            (fun j hj v hv => by
              rw [read_congr (f1 _ (Or.inr (wT j hj).1))]
              exact hw j (List.mem_append_right _ hj) v hv) hb
          have hur : u g2.re = g2.re := hu _ (by omega)
          rw [hur]
          refine ⟨Nat.lt_succ_self _, HoonMap.put m2 g2.re (some (Noun.cell a b)), ?_, fun y hy => ?_,
            read_put _ _ _⟩
          · have e0 : (oh ++ ot ++ [Pole.con rh rt g2.re]).map (renPole u) ++ rest =
                oh.map (renPole u) ++ (ot.map (renPole u) ++ (Pole.con (u rh) (u rt) (u g2.re) :: rest)) := by
              simp [List.map_append, List.append_assoc, renPole]
            rw [e0, r1, r2, hur]
            exact runOps_con_cons O scry st tr (u rh) (u rt) g2.re rest m2 a b
              ((read_congr (f2 _ (Or.inl hrh))).trans v1) v2
          · have hy' : y < g.re ∨ g2.re + 1 ≤ y := hy
            rw [HoonMap.get_put, if_neg (by omega), f2 y (by omega), f1 y (by omega)]

end Formalization.SkaModel.RunSpec
