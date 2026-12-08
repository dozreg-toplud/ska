import lemmas.Compiler.CompLeapPass
import lemmas.Ska.NommAgree
import lemmas.Ska.CompLeapTwice
import lemmas.Ska.SockFacts

/-!
# `+pass` is sound at `+mink` (track B31)

`+pass` (`passN`, `CompLeap.lean`) lists parts `(p, s)` of a nomm: the product at the axis `p` is
the subject at the axis `s`, as they stand.  `+leap` reads them (through `+pass-both` of a `%6`'s
branches) to fill the need of the product at `p` from the subject at `s`.  Here that meaning is
proved, by induction on the fuel of the nomm's semantics `nommF` (`passN_nommF`), then at `+mink`
through `nomm_fwd` for an annotated nomm (`passN_mink`, `PassMink`):

* the parts of a cons are those of its head under `2` and of its tail under `3`; `[0 a]` is `(1, a)`;
* `[7 p q]`: `+pass-then` joins the parts of `q` at the product of `p` with those of `p`
  (`Compiler.passThen_pos`, the parts `Compiler.ptOne`);
* `[6 c q r]`: `+pass-both` keeps the parts both branches take from one place, or one branch's
  parts when the other crashes at once (`+pass-bomb`, `passBomb_nommF`; `Compiler.passBothW_pos`,
  `Compiler.pbOne`);
* `[10 [a v] q]` (`passEdit`, the largest case): the parts of `v` under `a`, and of `q` those
  beside `a` (`slot_edit_beside`) or, above `a`, the parts beside the edited path (`editLoop`,
  `editLoop_sound`, through `edit_peg`);
* hints are their body; every other nomm has no part.

The parts' axes are not `0` (`passN_posL`, on a nomm with no `%10` at axis `0`, which an annotated
nomm is: `annot_noAx0`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-! ## Axes and edits -/

theorem pegF_half (a : Nat) {b : Nat} (hb : 2 ≤ b) : Hoon.pegF a b = 2 * Hoon.pegF a (b / 2) + b % 2 := by
  have h1 : Hoon.pegF a 1 = a := by rw [Hoon.pegF_eq]; simp
  rw [Hoon.pegF_eq a b]
  rcases (by omega : b = 2 ∨ b = 3 ∨ 4 ≤ b) with rfl | rfl | h4
  · simp only [show (2 : Nat) / 2 = 1 from rfl, h1]; simp; omega
  · simp only [show (3 : Nat) / 2 = 1 from rfl, h1]; simp; omega
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; omega

/-- A `+gep` answer `[~ d]` read through `join`. -/
theorem gep_join_some {a b d : Nat} (h : (gep a b).join = some d) : 1 ≤ a ∧ 1 ≤ d ∧ b = Hoon.pegF a d := by
  cases e : gep a b with
  | none => rw [e] at h; cases h
  | some o =>
    cases o with
    | none => rw [e] at h; cases h
    | some d' =>
      rw [e] at h
      simp only [Option.join_some, Option.some.injEq] at h
      subst h
      obtain ⟨h1, h2, h3, -⟩ := gep_some e
      exact ⟨h1, h2, h3⟩

/-- A `+gep` answer `~` read through `join`: `b` is not under `a`. -/
theorem gep_join_none {a b : Nat} (ha : a ≠ 0) (hb : b ≠ 0) (h : (gep a b).join = Option.none) :
    ∀ k, b / 2 ^ k ≠ a := by
  have e := Compiler.gep_pos ha hb
  rw [h] at e
  exact gep_none e

/-- **Beside the edited axis the edit changes nothing**: an axis `l` neither under `a` nor above it
holds the same noun before and after the edit at `a`. -/
theorem slot_edit_beside {v : Noun} : ∀ (a : Nat) {t r : Noun} (l : Nat), 1 ≤ a → 1 ≤ l →
    (∀ k, l / 2 ^ k ≠ a) → (∀ k, a / 2 ^ k ≠ l) → edit? a v t = some r → slot? l r = slot? l t := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
  intro t r l ha hl hla hal he
  have a2 : 2 ≤ a := by
    refine Decidable.byContradiction fun h => ?_
    obtain ⟨k, hk⟩ := div_pow_one l hl
    exact hla k (by omega)
  have l2 : 2 ≤ l := by
    refine Decidable.byContradiction fun h => ?_
    obtain ⟨k, hk⟩ := div_pow_one a ha
    exact hal k (by omega)
  rw [edit?_cap a2] at he
  rw [slot?_cap l2, slot?_cap l2]
  cases t with
  | atom => simp at he
  | cell h tl =>
    simp only at he
    have hma := mas_lt a a2
    have hmasa := mas_pos a a2
    have hmasl := mas_pos l l2
    rcases cap_cases a a2 with ca | ca <;> rcases cap_cases l l2 with cl | cl
    · rw [if_pos ca] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [cl, if_true]
      exact ih (mas a) hma (mas l) hmasa hmasl
        (fun k hk => hla k (mas_div k l a l2 a2 (cl.trans ca.symm) hk))
        (fun k hk => hal k (mas_div k a l a2 l2 (ca.trans cl.symm) hk)) e1
    · rw [if_pos ca] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp [cl]
    · rw [if_neg (by omega)] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp [cl]
    · rw [if_neg (by omega)] at he
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp he
      simp only [cl, show ¬ ((3 : Nat) = 2) by omega, if_false]
      exact ih (mas a) hma (mas l) hmasa hmasl
        (fun k hk => hla k (mas_div k l a l2 a2 (cl.trans ca.symm) hk))
        (fun k hk => hal k (mas_div k a l a2 l2 (ca.trans cl.symm) hk)) e1

/-- **An edit at `+peg p d` is an edit at `d` inside the noun at `p`.** -/
theorem edit_peg {p : Nat} (hp : 1 ≤ p) {t : Noun} : ∀ (d : Nat) {v r : Noun}, 1 ≤ d →
    edit? (Hoon.pegF p d) v t = some r →
    ∃ tp rp, slot? p t = some tp ∧ edit? d v tp = some rp ∧ slot? p r = some rp := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro v r hd he
  by_cases d1 : d = 1
  · subst d1
    have h1 : Hoon.pegF p 1 = p := by rw [Hoon.pegF_eq]; simp
    rw [h1] at he
    obtain ⟨hs, hi⟩ := slot_edit he
    obtain ⟨tp, etp⟩ := Option.isSome_iff_exists.mp hi
    exact ⟨tp, v, etp, edit?_one v tp, hs⟩
  have d2 : 2 ≤ d := by omega
  rw [pegF_half p d2, edit?_step _ (by have := Hoon.pegF_pos p hp (d / 2) (by omega); omega)] at he
  have e2 : (2 * Hoon.pegF p (d / 2) + d % 2) / 2 = Hoon.pegF p (d / 2) := by omega
  have e3 : (2 * Hoon.pegF p (d / 2) + d % 2) % 2 = d % 2 := by omega
  rw [e2, e3] at he
  obtain ⟨old, hs, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨v', hg, he⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨tp, rp, etp, erp, err⟩ := ih (d / 2) (by omega) (by omega) he
  refine ⟨tp, rp, etp, ?_, err⟩
  rw [Hoon.slot_pegF p hp t (d / 2) (by omega), etp, Option.bind_some] at hs
  rw [edit?_step d d2, hs, Option.bind_some, hg, Option.bind_some, erp]

/-- **The parts `+pass-edit` takes beside the edited path** (`editLoop p s d`, the edit at
`+peg p d`): where the noun at `p` is the subject at `s`, each of them is too. -/
theorem editLoop_sound {v x : Noun} : ∀ (d : Nat) {p s : Nat} {tp rp t r : Noun}, 1 ≤ p → 1 ≤ s →
    slot? p t = some tp → edit? d v tp = some rp → slot? p r = some rp → slot? p t = slot? s x →
    ∀ e ∈ editLoop p s d, slot? e.1 r = slot? e.2 x := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro p s tp rp t r hp hs etp erp err hps e he
  rw [editLoop.eq_def] at he
  split at he
  · cases he
  rename_i hd
  have d2 : 2 ≤ d := by omega
  rw [edit?_cap d2] at erp
  cases tp with
  | atom => simp at erp
  | cell h tl =>
    simp only at erp
    have s2 : ∀ u w : Noun, slot? 2 (C u w) = some u := fun u w => by rw [Hoon.slot_two]; rfl
    have s3 : ∀ u w : Noun, slot? 3 (C u w) = some w := fun u w => by rw [Hoon.slot_three]; rfl
    have hmd := mas_pos d d2
    rcases cap_cases d d2 with cd | cd
    · rw [if_pos cd] at erp
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp erp
      simp only [cd, if_true, List.mem_cons] at he
      rcases he with rfl | he
      · simp only
        rw [Hoon.slot_pegF p hp r 3 (by omega), Hoon.slot_pegF s hs x 3 (by omega), err, ← hps, etp]
        rfl
      · refine ih (mas d) (mas_lt d d2) (tp := h) (rp := w) (t := t) (r := r) (Hoon.pegF_pos p hp 2 (by omega))
          (Hoon.pegF_pos s hs 2 (by omega)) ?_ e1 ?_ ?_ e he
        · rw [Hoon.slot_pegF p hp t 2 (by omega), etp, Option.bind_some, s2]
        · rw [Hoon.slot_pegF p hp r 2 (by omega), err, Option.bind_some, s2]
        · rw [Hoon.slot_pegF p hp t 2 (by omega), Hoon.slot_pegF s hs x 2 (by omega), hps]
    · rw [if_neg (by omega)] at erp
      obtain ⟨w, e1, rfl⟩ := Option.map_eq_some_iff.mp erp
      simp only [cd, show ¬ ((3 : Nat) = 2) by omega, if_false, List.mem_cons] at he
      rcases he with rfl | he
      · simp only
        rw [Hoon.slot_pegF p hp r 2 (by omega), Hoon.slot_pegF s hs x 2 (by omega), err, ← hps, etp]
        rfl
      · refine ih (mas d) (mas_lt d d2) (tp := tl) (rp := w) (t := t) (r := r) (Hoon.pegF_pos p hp 3 (by omega))
          (Hoon.pegF_pos s hs 3 (by omega)) ?_ e1 ?_ ?_ e he
        · rw [Hoon.slot_pegF p hp t 3 (by omega), etp, Option.bind_some, s3]
        · rw [Hoon.slot_pegF p hp r 3 (by omega), err, Option.bind_some, s3]
        · rw [Hoon.slot_pegF p hp t 3 (by omega), Hoon.slot_pegF s hs x 3 (by omega), hps]

/-! ## The parts have no axis `0` -/

/-- **`+pass` gives parts with no axis `0`** on a nomm with no `%10` at axis `0`. -/
theorem passN_posL : ∀ nm : Nomm, Bake.NoAx0 nm → ∃ l, passN nm = some l ∧ Compiler.PosL l
  | Nomm.cons p q, h => by
    obtain ⟨lp, ep, pp⟩ := passN_posL p h.1
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2
    refine ⟨lp.map (fun e => (Hoon.pegF 2 e.1, e.2)) ++ lq.map (fun e => (Hoon.pegF 3 e.1, e.2)),
      by simp only [passN, ep, eq, Option.bind_some, Option.map_some], fun e he => ?_⟩
    simp only [List.mem_append, List.mem_map] at he
    rcases he with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
    · exact ⟨Compiler.pegF_ne (by omega) (pp x hx).1, (pp x hx).2⟩
    · exact ⟨Compiler.pegF_ne (by omega) (pq x hx).1, (pq x hx).2⟩
  | Nomm.n0 a, _ => by
    by_cases a0 : a = 0
    · exact ⟨[], by simp [passN, a0], fun e he => by cases he⟩
    · exact ⟨[(1, a)], by simp [passN, a0], fun e he => by simp at he; subst he; exact ⟨by omega, a0⟩⟩
  | Nomm.n1 _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n2 _ _ _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n3 _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n4 _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n5 _ _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.n6 c q r, h => by
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2.1
    obtain ⟨lr, er, pr⟩ := passN_posL r h.2.2
    refine ⟨_, by simp only [passN, eq, er]; exact Compiler.passBothW_pos pq pr, ?_⟩
    split
    · exact pr
    · split
      · exact pq
      · exact Compiler.pbJoin_posL pq pr
  | Nomm.n7 p q, h => by
    obtain ⟨lp, ep, pp⟩ := passN_posL p h.1
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2
    have e := Compiler.passThen_pos pp pq
    exact ⟨_, by simp only [passN, ep, eq, Option.bind_some]; exact e, Compiler.passThen_posL pp pq e⟩
  | Nomm.n10 a v q, h => by
    obtain ⟨lv, ev, pv⟩ := passN_posL v h.2.1
    obtain ⟨lq, eq, pq⟩ := passN_posL q h.2.2
    have e := Compiler.passEdit_pos (don := lv) h.1 pq
    exact ⟨_, by simp only [passN, ev, eq, Option.bind_some]; exact e, Compiler.passEdit_posL h.1 pv pq e⟩
  | Nomm.n11s _ q _, h => passN_posL q h
  | Nomm.n11d _ _ q _, h => passN_posL q h.2
  | Nomm.n12 _ _, _ => ⟨[], rfl, fun e he => by cases he⟩
  | Nomm.mean _ _ _ _ _, _ => ⟨[], rfl, fun e he => by cases he⟩

/-- **An annotated nomm has no `%10` at axis `0`.** -/
theorem annot_noAx0 {lib : Lib} {code : Bell → Option Nomm} {P : Noun → Prop} {f : Noun} {nm : Nomm}
    (h : Annot lib code P f nm) : Bake.NoAx0 nm := by
  induction h with
  | cons _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n0 => trivial
  | n1 => trivial
  | indirect _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | direct _ _ _ _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | inline _ _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n3 _ ih => exact ih
  | n4 _ ih => exact ih
  | n5 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n6 _ _ _ ihp ihq ihr => exact ⟨ihp, ihq, ihr⟩
  | n7 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n8 _ _ ihp ihq => exact ⟨⟨ihp, trivial⟩, ihq⟩
  | n9 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n10 ha _ _ ihp ihq => exact ⟨ha, ihp, ihq⟩
  | n11s _ ih => exact ih
  | n11d _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n11c _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | mean _ _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | n12 _ _ ihp ihq => exact ⟨ihp, ihq⟩
  | bare _ => exact ⟨trivial, trivial⟩
  | memo _ _ ih => exact ih
  | crash _ => trivial
  | fold _ => trivial
  | six0 _ _ ih => exact ih
  | six1 _ _ ih => exact ih
  | n8g _ _ _ ihp ihr ihq => exact ⟨⟨ihp, ihr⟩, ihq⟩
  | n8l _ _ ihq => exact ⟨trivial, ihq⟩
  | bareLit _ _ => exact ⟨trivial, trivial⟩

/-! ## Soundness -/

/-- **`+pass-bomb` crashes**: a nomm it answers yes for never returns. -/
theorem passBomb_nommF (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) :
    ∀ (n : Nat) (t : Trace) (x : Noun) (nm : Nomm) (y : Noun), passBomb nm = true →
      nommF lib gul code n t x nm ≠ some (Tone.zero y) := by
  intro n
  induction n with
  | zero => intro t x nm y _ h; simp [nommF] at h
  | succ n ih =>
    intro t x nm y hb h
    simp only [nommF] at h
    cases nm with
    | n0 a =>
      simp only [passBomb, beq_iff_eq] at hb
      subst hb
      simp [nommStep, show slot? 0 x = Option.none from rfl] at h
    | n11s tag q body =>
      simp only [passBomb] at hb
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨p, hq, -⟩ | ⟨hq, hz⟩
      · exact ih t x q p hb hq
      · exact hz y rfl
    | n11d tag hh q body =>
      simp only [passBomb] at hb
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨c, -, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨p, hq, -⟩ | ⟨hq, hz⟩
        · exact ih _ x q p hb hq
        · exact hz y rfl
      · exact hz y rfl
    | _ => simp [passBomb] at hb

/-- **`+pass` is sound for `nommF`**: on a nomm with no `%10` at axis `0` that returns `y` on `x`,
every part `(p, s)` of `+pass` has the product at `p` equal to the subject at `s`. -/
theorem passN_nommF (lib : Lib) (gul : Noun) (code : Bell → Option Nomm) :
    ∀ (n : Nat) (t : Trace) (x : Noun) (nm : Nomm) (y : Noun) (l : List (Nat × Nat)), Bake.NoAx0 nm →
      nommF lib gul code n t x nm = some (Tone.zero y) → passN nm = some l →
      ∀ e ∈ l, slot? e.1 y = slot? e.2 x := by
  intro n
  induction n with
  | zero => intro t x nm y l _ h; simp [nommF] at h
  | succ n ih =>
    intro t x nm y l h0 h hl
    simp only [nommF] at h
    cases nm with
    | cons p q =>
      obtain ⟨lp, ep, pp⟩ := passN_posL p h0.1
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2
      simp only [passN, ep, eq, Option.bind_some, Option.map_some, Option.some.injEq] at hl
      subst hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨a, ha, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨b, hb, h⟩ | ⟨-, hz⟩
        · simp only [Option.some.injEq, Tone.zero.injEq] at h
          subst h
          intro e he
          simp only [List.mem_append, List.mem_map] at he
          rcases he with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩
          · simp only
            rw [Hoon.slot_pegF 2 (by omega) _ z.1 (by have := (pp z hz).1; omega), Hoon.slot_two]
            exact ih t x p a lp h0.1 ha ep z hz
          · simp only
            rw [Hoon.slot_pegF 3 (by omega) _ z.1 (by have := (pq z hz).1; omega), Hoon.slot_three]
            exact ih t x q b lq h0.2 hb eq z hz
        · exact absurd rfl (hz y)
      · exact absurd rfl (hz y)
    | n0 a =>
      simp only [nommStep] at h
      split at h
      · cases h
      · rename_i p hs
        simp only [Option.some.injEq, Tone.zero.injEq] at h
        subst h
        by_cases a0 : a = 0
        · simp only [passN, a0, if_true, Option.some.injEq] at hl; subst hl; intro e he; cases he
        · simp only [passN, a0, if_false, Option.some.injEq] at hl
          subst hl
          intro e he
          simp only [List.mem_singleton] at he
          subst he
          simp [hs]
    | n6 c q r =>
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2.1
      obtain ⟨lr, er, pr⟩ := passN_posL r h0.2.2
      simp only [passN, eq, er, Compiler.passBothW_pos pq pr, Option.some.injEq] at hl
      subst hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨tt, -, h⟩ | ⟨-, hz⟩
      · -- the branch that ran
        have br : (nommF lib gul code n t x q = some (Tone.zero y)) ∨
            (nommF lib gul code n t x r = some (Tone.zero y)) := by
          split at h
          · exact Or.inl h
          · exact Or.inr h
          · cases h
        have Sq := fun hq => ih t x q y lq h0.2.1 hq eq
        have Sr := fun hr => ih t x r y lr h0.2.2 hr er
        intro e he
        rcases br with hq | hr
        · have Bq : passBomb q = false := Bool.eq_false_iff.mpr fun hb => passBomb_nommF lib gul code n t x q y hb hq
          rw [Bq] at he
          simp only [Bool.false_eq_true, if_false] at he
          split at he
          · exact Sq hq e he
          · -- both: `pbJoin`
            simp only [Compiler.pbJoin] at he
            split at he
            · cases he
            split at he
            · cases he
            simp only [List.mem_flatten, List.mem_map] at he
            obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := he
            obtain ⟨w, hw, hxy⟩ := List.mem_filterMap.1 he
            unfold Compiler.pbOne at hxy
            split at hxy
            · rename_i d hd
              split at hxy
              · rename_i hs
                obtain rfl := Option.some.inj hxy
                obtain ⟨h1, h2, h3⟩ := gep_join_some hd
                rw [h3, hs, Hoon.slot_pegF _ h1 _ _ h2,
                  Hoon.slot_pegF _ (by have := (pq u hu).2; omega) _ _ h2, Sq hq u hu]
              · cases hxy
            · split at hxy
              · split at hxy
                · obtain rfl := Option.some.inj hxy; exact Sq hq _ hu
                · cases hxy
              · cases hxy
        · have Br : passBomb r = false := Bool.eq_false_iff.mpr fun hb => passBomb_nommF lib gul code n t x r y hb hr
          split at he
          · exact Sr hr e he
          · rw [Br] at he
            simp only [Bool.false_eq_true, if_false] at he
            simp only [Compiler.pbJoin] at he
            split at he
            · cases he
            split at he
            · cases he
            simp only [List.mem_flatten, List.mem_map] at he
            obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := he
            obtain ⟨w, hw, hxy⟩ := List.mem_filterMap.1 he
            unfold Compiler.pbOne at hxy
            split at hxy
            · split at hxy
              · obtain rfl := Option.some.inj hxy; exact Sr hr _ hw
              · cases hxy
            · rename_i hd0
              split at hxy
              · rename_i d hd
                split at hxy
                · rename_i hs
                  obtain rfl := Option.some.inj hxy
                  obtain ⟨h1, h2, h3⟩ := gep_join_some hd
                  rw [h3, hs, Hoon.slot_pegF _ h1 _ _ h2,
                    Hoon.slot_pegF _ (by have := (pr w hw).2; omega) _ _ h2, Sr hr w hw]
                · cases hxy
              · cases hxy
      · exact absurd rfl (hz y)
    | n7 p q =>
      obtain ⟨lp, ep, pp⟩ := passN_posL p h0.1
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2
      simp only [passN, ep, eq, Option.bind_some, Compiler.passThen_pos pp pq, Option.some.injEq] at hl
      subst hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨m, hm, h⟩ | ⟨-, hz⟩
      · have Sp := ih t x p m lp h0.1 hm ep
        have Sq := ih t m q y lq h0.2 h eq
        intro e he
        split at he
        · cases he
        simp only [List.mem_flatten, List.mem_map] at he
        obtain ⟨_, ⟨u, hu, rfl⟩, he⟩ := he
        obtain ⟨w, hw, hxy⟩ := List.mem_filterMap.1 he
        unfold Compiler.ptOne at hxy
        split at hxy
        · rename_i d hd
          obtain rfl := Option.some.inj hxy
          obtain ⟨h1, h2, h3⟩ := gep_join_some hd
          simp only
          rw [Sq u hu, h3, Hoon.slot_pegF _ h1 _ _ h2, Sp w hw,
            Hoon.slot_pegF _ (by have := (pp w hw).2; omega) _ _ h2]
        · split at hxy
          · rename_i d hd
            obtain rfl := Option.some.inj hxy
            obtain ⟨h1, h2, h3⟩ := gep_join_some hd
            simp only
            rw [Hoon.slot_pegF _ (by have := (pq u hu).1; omega) _ _ h2, Sq u hu,
              ← Hoon.slot_pegF _ h1 _ _ h2, ← h3, Sp w hw]
          · cases hxy
      · exact absurd rfl (hz y)
    | n10 a v q =>
      obtain ⟨lv, ev, pv⟩ := passN_posL v h0.2.1
      obtain ⟨lq, eq, pq⟩ := passN_posL q h0.2.2
      have a0 := h0.1
      simp only [passN, ev, eq, Option.bind_some, Compiler.passEdit_pos (don := lv) a0 pq,
        Option.some.injEq] at hl
      subst hl
      simp only [nommStep, a0, if_false] at h
      rcases tbind_eq_some h with ⟨tt, ht, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨vv, hv, h⟩ | ⟨-, hz⟩
        · split at h
          · cases h
          rename_i rr hed
          simp only [Option.some.injEq, Tone.zero.injEq] at h
          subst h
          have Sv := ih t x v vv lv h0.2.1 hv ev
          have Sq := ih t x q tt lq h0.2.2 ht eq
          have a1 : 1 ≤ a := by omega
          intro e he
          simp only [List.mem_append, List.mem_map, List.mem_flatten] at he
          rcases he with ⟨u, hu, rfl⟩ | ⟨_, ⟨u, hu, rfl⟩, he⟩
          · simp only
            rw [Hoon.slot_pegF _ a1 _ _ (by have := (pv u hu).1; omega), (slot_edit hed).1, Option.bind_some,
              Sv u hu]
          · have u1 := (pq u hu).1
            have u2 := (pq u hu).2
            unfold Compiler.peOne at he
            split at he
            · cases he
            · rename_i hd0
              split at he
              · rename_i hd1
                simp only [List.mem_singleton] at he
                subst he
                rw [slot_edit_beside a _ a1 (by omega) (gep_join_none a0 u1 hd0) (gep_join_none u1 a0 hd1) hed,
                  Sq _ hu]
              · rename_i d hd
                obtain ⟨h1, h2, h3⟩ := gep_join_some hd
                rw [h3] at hed
                obtain ⟨tp, rp, etp, erp, err⟩ := edit_peg h1 d h2 hed
                exact editLoop_sound d h1 (by omega) etp erp err (Sq u hu) _ he
        · exact absurd rfl (hz y)
      · exact absurd rfl (hz y)
    | n11s tag q body =>
      simp only [passN] at hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨p, hq, h⟩ | ⟨-, hz⟩
      · simp only [Option.some.injEq, Tone.zero.injEq] at h
        subst h
        exact ih t x q p l h0 hq hl
      · exact absurd rfl (hz y)
    | n11d tag hh q body =>
      simp only [passN] at hl
      simp only [nommStep] at h
      rcases tbind_eq_some h with ⟨c, -, h⟩ | ⟨-, hz⟩
      · rcases tbind_eq_some h with ⟨p, hq, h⟩ | ⟨-, hz⟩
        · simp only [Option.some.injEq, Tone.zero.injEq] at h
          subst h
          exact ih _ x q p l h0.2 hq hl
        · exact absurd rfl (hz y)
      · exact absurd rfl (hz y)
    | n1 _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n2 _ _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n3 _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n4 _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n5 _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | n12 _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he
    | mean _ _ _ _ _ => simp only [passN, Option.some.injEq] at hl; subst hl; intro e he; cases he

/-- **The parts `l` hold at `+mink` on `f` over `P`**: on every subject `x` of `P` where `+mink`
returns `y`, the product at `e.1` is the subject at `e.2`, for every part `e` of `l`. -/
def PassMink (lib : Lib) (P : Noun → Prop) (f : Noun) (l : List (Nat × Nat)) : Prop :=
  ∀ (x gul : Noun) (tm : Trace) (y : Noun), P x → Mink lib gul tm x f (Tone.zero y) →
    ∀ e ∈ l, slot? e.1 y = slot? e.2 x

/-- **`+pass` is sound at `+mink`** (B30's notes 7.1): on an annotated nomm, the parts of `+pass`
hold of `+mink` on its formula (`nomm_fwd`, then `passN_nommF`). -/
theorem passN_mink {lib : Lib} {code : Bell → Option Nomm} (hc : CodeOK lib code) {P : Noun → Prop} {f : Noun}
    {nm : Nomm} (hA : Annot lib code P f nm) {l : List (Nat × Nat)} (hl : passN nm = some l) :
    PassMink lib P f l := by
  intro x gul tm y hx ⟨n, hn⟩
  obtain ⟨m, hm⟩ := (nomm_fwd lib gul code hc n P f nm tm x _ hA hx hn).exists
  exact passN_nommF lib gul code m tm x nm y l (annot_noAx0 hA) hm hl

/-- **`+pass-both` of a `%6`'s branches is sound at `+mink`** on the annotated `%6`: the parts both
branches take from one place hold of the `%6`'s product. -/
theorem passBoth_mink {lib : Lib} {code : Bell → Option Nomm} (hc : CodeOK lib code) {P : Noun → Prop} {f : Noun}
    {c a b : Nomm} (hA : Annot lib code P f (Nomm.n6 c a b)) {l : List (Nat × Nat)} (hl : passBoth a b = some l) :
    PassMink lib P f l :=
  passN_mink hc hA hl

#check @pegF_half
#check @gep_join_some
#check @gep_join_none
#check @slot_edit_beside
#check @edit_peg
#check @editLoop_sound
#check @passN_posL
#check @annot_noAx0
#check @passBomb_nommF
#check @passN_nommF
#check @PassMink
#check @passN_mink
#check @passBoth_mink
#print axioms passN_mink
#print axioms passBoth_mink

end Comp
end SkaModel
end Formalization
