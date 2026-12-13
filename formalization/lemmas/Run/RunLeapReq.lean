import lemmas.Run.RunMerge
import lemmas.Run.RunPass

/-! # `+lazy-leap` on requests (track RN1, 2026-12-13)

`+lazy-leap` (Hoon 6278; the model `lazyLeap`, `Model/Ska/CompLeap.lean`) takes a need of a noun `v` and a part
`(p, s)`: the noun at the axis `p` of `v` is the noun at the axis `s` of another noun `subj`.  It hands back `by`,
what the need wants of that part as a need of `subj`, and `rec`, the need without it.

1. `+need-cut` and `+need-from` on one need: the registers split, and filling the need from `v` is filling `rec`
   from `v`, then `by` from `subj`, when `slot? p v = slot? s subj` as options and the need holds no `%pair` of two
   `%none`s (`needCut_spec`).  WHY the clause: `+cons-need` makes `%none` of two `%none`s, so the cut of
   `[%pair %none %none]` at `2` is `%none`, and the request that `v` be a cell is lost.
2. The looked-at axes (`leapLok_spec`).
3. `LeapR A R B`: the requests `A` are the requests `R` and `B`: the same registers, at the same blocks, without a
   `%pair` of two `%none`s, and they do the same to every store at every block.
4. `lazyLeap_R`: the requests of a need about `v` are those of `rec` about `v` and of `by` about `subj`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `+need-cut`, `+need-from` -/

theorem flatten_consNeed (a b : Need) : flattenNeed (consNeed a b) = flattenNeed a ++ flattenNeed b := by
  unfold consNeed; split
  · rename_i h; rw [h.1, h.2]; rfl
  · rfl

theorem consNeed_none {a b : Need} (h : consNeed a b = Need.none) : a = Need.none ∧ b = Need.none := by
  unfold consNeed at h; split at h
  · assumption
  · cases h

theorem noPNN_consNeed {a b : Need} (ha : NoPNN a) (hb : NoPNN b) : NoPNN (consNeed a b) := by
  unfold consNeed; split
  · trivial
  · rename_i h; exact ⟨h, ha, hb⟩

theorem bind_fill_none (x : Option Regs) (b : Noun) : x.bind (fillNeed Need.none b) = x := by
  cases x with
  | none => rfl
  | some m => exact fillNeed_none b m

theorem fill_consNeed (a b : Need) (x y : Noun) (m : Regs) :
    fillNeed (consNeed a b) (Noun.cell x y) m = (fillNeed a x m).bind (fillNeed b y) := by
  unfold consNeed; split
  · rename_i h; rw [h.1, h.2, fillNeed_none, fillNeed_none]; exact (fillNeed_none y m).symm
  · rfl

theorem fromPath_one (d : Need) {s : Nat} (h : s ≤ 1) : fromPath d s = d := by
  rw [fromPath]; simp [h]

theorem fromPath_step (d : Need) {s : Nat} (h : 2 ≤ s) :
    fromPath d s = if cap s = 2 then Need.pair (fromPath d (mas s)) Need.none
      else Need.pair Need.none (fromPath d (mas s)) := by
  rw [fromPath]; simp [show ¬ s ≤ 1 by omega]

theorem flatten_fromPath (d : Need) : ∀ (s : Nat), flattenNeed (fromPath d s) = flattenNeed d := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h1 : s ≤ 1
    · rw [fromPath_one d h1]
    · have h2 : 2 ≤ s := by omega
      rw [fromPath_step d h2]
      split <;> simp [flattenNeed, ih (mas s) (mas_lt s h2)]

theorem fromPath_ne (d : Need) (hd : d ≠ Need.none) (s : Nat) : fromPath d s ≠ Need.none := by
  by_cases h1 : s ≤ 1
  · rw [fromPath_one d h1]; exact hd
  · rw [fromPath_step d (by omega)]
    split <;> exact fun h => by cases h

theorem noPNN_fromPath (d : Need) (hd : d ≠ Need.none) (hn : NoPNN d) : ∀ (s : Nat), NoPNN (fromPath d s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h1 : s ≤ 1
    · rw [fromPath_one d h1]; exact hn
    · have h2 : 2 ≤ s := by omega
      rw [fromPath_step d h2]
      split
      · exact ⟨fun h => fromPath_ne d hd _ h.1, ih (mas s) (mas_lt s h2), trivial⟩
      · exact ⟨fun h => fromPath_ne d hd _ h.2, trivial, ih (mas s) (mas_lt s h2)⟩

/-- Filling a need at the end of a path is filling it from the noun there. -/
theorem fill_fromPath (d : Need) : ∀ (s : Nat), 1 ≤ s → ∀ (x : Noun) (m : Regs),
    fillNeed (fromPath d s) x m = (slot? s x).bind fun y => fillNeed d y m := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs x m
    by_cases h1 : s = 1
    · subst h1; rw [fromPath_one d (Nat.le_refl _), slot?_one]; rfl
    · have h2 : 2 ≤ s := by omega
      rw [fromPath_step d h2, slot?_cap h2]
      cases x with
      | atom a => split <;> rfl
      | cell a b =>
        rcases cap_cases s h2 with hc | hc
        · rw [if_pos hc]
          show (fillNeed (fromPath d (mas s)) a m).bind (fillNeed Need.none b) =
            (slot? (mas s) (if cap s = 2 then a else b)).bind fun y => fillNeed d y m
          rw [if_pos hc, bind_fill_none, ih (mas s) (mas_lt s h2) (mas_pos s h2) a m]
        · have hc' : ¬ cap s = 2 := by omega
          rw [if_neg hc']
          show (fillNeed Need.none a m).bind (fillNeed (fromPath d (mas s)) b) =
            (slot? (mas s) (if cap s = 2 then a else b)).bind fun y => fillNeed d y m
          rw [if_neg hc', fillNeed_none]
          exact ih (mas s) (mas_lt s h2) (mas_pos s h2) b m

theorem needFrom_spec {s : Nat} {don nf : Need} (h : needFrom s don = some nf) :
    flattenNeed nf = flattenNeed don ∧ (NoPNN don → NoPNN nf) ∧ (don = Need.none → nf = Need.none) ∧
    ∀ (x : Noun) (m : Regs), fillNeed nf x m =
      if don = Need.none then some m else (slot? s x).bind fun y => fillNeed don y m := by
  unfold needFrom at h
  by_cases hd : don = Need.none
  · rw [if_pos hd] at h
    obtain rfl := Option.some.inj h
    refine ⟨rfl, fun h => h, fun h => h, fun x m => ?_⟩
    rw [if_pos hd, hd]; exact fillNeed_none x m
  · rw [if_neg hd] at h
    have hs : 1 ≤ s := by
      refine Nat.pos_of_ne_zero (fun h0 => ?_)
      rw [if_pos h0] at h; cases h
    rw [if_neg (by omega)] at h
    obtain rfl := Option.some.inj h
    refine ⟨flatten_fromPath don s, fun h => noPNN_fromPath don hd h s, fun h => (hd h).elim, fun x m => ?_⟩
    rw [if_neg hd]; exact fill_fromPath don s hs x m

theorem needCut_one (n : Need) : needCut 1 n = some (some (n, Need.none)) := by
  cases n <;> simp [needCut]

/-- **`+need-cut`**: the registers of the need are those of the part and of the rest; no `%pair` of two `%none`s
is made; and filling the need from `v` is filling the rest from `v`, then the part (as a need of `subj` by
`+need-from`) from `subj`, when the noun at `p` of `v` is the noun at `s` of `subj`. -/
theorem needCut_spec : ∀ (n : Need) (p : Nat) (don rec : Need), needCut p n = some (some (don, rec)) →
    (flattenNeed n).Perm (flattenNeed rec ++ flattenNeed don) ∧
    (NoPNN n → NoPNN rec ∧ NoPNN don ∧ (don = Need.none → rec = Need.none → n = Need.none)) ∧
    (NoPNN n → (flattenNeed n).Nodup → ∀ (s : Nat) (v subj : Noun) (m : Regs) (nf : Need), 1 ≤ s →
      needFrom s don = some nf → slot? p v = slot? s subj →
      fillNeed n v m = (fillNeed rec v m).bind (fillNeed nf subj)) := by
  intro n
  induction n with
  | none =>
    intro p don rec h
    have h' : some (some (Need.none, Need.none)) = some (some (don, rec)) := by
      simpa [needCut] using h
    cases h'
    refine ⟨List.Perm.refl _, fun _ => ⟨trivial, trivial, fun _ _ => rfl⟩, fun _ _ s v subj m nf hs hnf _ => ?_⟩
    obtain ⟨_, _, hn, _⟩ := needFrom_spec hnf
    rw [hn rfl, fillNeed_none, Option.bind_some, fillNeed_none]
  | this r =>
    intro p don rec h
    by_cases h1 : p = 1
    · subst h1; rw [needCut_one] at h; cases h
      refine ⟨by simp [flattenNeed], fun hn => ⟨trivial, hn, fun h _ => h⟩,
        fun _ _ s v subj m nf hs hnf hps => ?_⟩
      obtain ⟨_, _, _, hf⟩ := needFrom_spec hnf
      rw [fillNeed_none, Option.bind_some, hf, if_neg (by intro h; cases h), ← hps, slot?_one]; rfl
    · simp [needCut, h1] at h
  | both r a b _ _ =>
    intro p don rec h
    by_cases h1 : p = 1
    · subst h1; rw [needCut_one] at h; cases h
      refine ⟨by simp [flattenNeed], fun hn => ⟨trivial, hn, fun h _ => h⟩,
        fun _ _ s v subj m nf hs hnf hps => ?_⟩
      obtain ⟨_, _, _, hf⟩ := needFrom_spec hnf
      rw [fillNeed_none, Option.bind_some, hf, if_neg (by intro h; cases h), ← hps, slot?_one]; rfl
    · simp [needCut, h1] at h
  | pair a b iha ihb =>
    intro p don rec h
    by_cases h1 : p = 1
    · subst h1; rw [needCut_one] at h; cases h
      refine ⟨by simp [flattenNeed], fun hn => ⟨trivial, hn, fun h _ => h⟩,
        fun _ _ s v subj m nf hs hnf hps => ?_⟩
      obtain ⟨_, _, _, hf⟩ := needFrom_spec hnf
      rw [fillNeed_none, Option.bind_some, hf, if_neg (by intro h; cases h), ← hps, slot?_one]; rfl
    · by_cases h0 : p = 0
      · simp [needCut, h1, h0] at h
      · have h2 : 2 ≤ p := by omega
        rcases cap_cases p h2 with hc | hc
        · -- the part is in the head
          have h' : (needCut (mas p) a).map (fun k => k.map fun e => (e.1, consNeed e.2 b)) =
              some (some (don, rec)) := by simpa [needCut, h1, h0, hc] using h
          obtain ⟨k, hk, hk2⟩ := Option.map_eq_some_iff.1 h'
          obtain ⟨⟨e1, e2⟩, rfl, he⟩ := Option.map_eq_some_iff.1 hk2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          obtain ⟨P, N, F⟩ := iha (mas p) e1 e2 hk
          refine ⟨?_, fun hn => ?_, fun hn hnd s v subj m nf hs hnf hps => ?_⟩
          · show (flattenNeed a ++ flattenNeed b).Perm _
            rw [flatten_consNeed]
            exact (P.append_right _).trans (by
              rw [List.append_assoc, List.append_assoc]
              exact List.Perm.append_left _ List.perm_append_comm)
          · obtain ⟨hnn, hna, hnb⟩ := hn
            obtain ⟨n2, n1, n3⟩ := N hna
            exact ⟨noPNN_consNeed n2 hnb, n1, fun hd hr => by
              obtain ⟨hr1, hr2⟩ := consNeed_none hr
              exact (hnn ⟨n3 hd hr1, hr2⟩).elim⟩
          · obtain ⟨hnn, hna, hnb⟩ := hn
            obtain ⟨n2, n1, n3⟩ := N hna
            obtain ⟨hfl, _, hnone, hf⟩ := needFrom_spec hnf
            have hnd' : (flattenNeed a ++ flattenNeed b).Nodup := hnd
            obtain ⟨hnda, _, hdis⟩ := List.nodup_append.1 hnd'
            cases v with
            | atom x =>
              have hsl : slot? s subj = none := by rw [← hps, slot?_cap h2]
              show none = _
              by_cases hcn : consNeed e2 b = Need.none
              · obtain ⟨hr1, hr2⟩ := consNeed_none hcn
                have hd : e1 ≠ Need.none := fun hd => hnn ⟨n3 hd hr1, hr2⟩
                rw [hcn, fillNeed_none, Option.bind_some, hf, if_neg hd, hsl]; rfl
              · have : consNeed e2 b = Need.pair e2 b := by
                  unfold consNeed; split
                  · rename_i h; exact (hcn (by unfold consNeed; rw [if_pos h])).elim
                  · rfl
                rw [this]; rfl
            | cell x y =>
              have hps' : slot? (mas p) x = slot? s subj := by
                rw [← hps, slot?_cap h2]
                show _ = slot? (mas p) (if cap p = 2 then x else y)
                rw [if_pos hc]
              show (fillNeed a x m).bind (fillNeed b y) = _
              rw [F hna hnda s x subj m nf hs hnf hps', fill_consNeed, Option.bind_assoc, Option.bind_assoc]
              congr 1; funext m'
              refine (fillNeed_comm (fillNeed nf subj) b y m' (fun r hr x0 m0 => ?_)).symm
              refine fillNeed_put r x0 nf subj m0 (fun hr' => ?_)
              rw [hfl] at hr'
              exact hdis r (P.mem_iff.2 (List.mem_append.2 (Or.inr hr'))) r hr rfl
        · -- the part is in the tail
          have hc' : ¬ cap p = 2 := by omega
          have h' : (needCut (mas p) b).map (fun k => k.map fun e => (e.1, consNeed a e.2)) =
              some (some (don, rec)) := by simpa [needCut, h1, h0, hc'] using h
          obtain ⟨k, hk, hk2⟩ := Option.map_eq_some_iff.1 h'
          obtain ⟨⟨e1, e2⟩, rfl, he⟩ := Option.map_eq_some_iff.1 hk2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          obtain ⟨P, N, F⟩ := ihb (mas p) e1 e2 hk
          refine ⟨?_, fun hn => ?_, fun hn hnd s v subj m nf hs hnf hps => ?_⟩
          · show (flattenNeed a ++ flattenNeed b).Perm _
            rw [flatten_consNeed, List.append_assoc]
            exact P.append_left _
          · obtain ⟨hnn, hna, hnb⟩ := hn
            obtain ⟨n2, n1, n3⟩ := N hnb
            exact ⟨noPNN_consNeed hna n2, n1, fun hd hr => by
              obtain ⟨hr1, hr2⟩ := consNeed_none hr
              exact (hnn ⟨hr1, n3 hd hr2⟩).elim⟩
          · obtain ⟨hnn, hna, hnb⟩ := hn
            obtain ⟨n2, n1, n3⟩ := N hnb
            obtain ⟨hfl, _, hnone, hf⟩ := needFrom_spec hnf
            have hnd' : (flattenNeed a ++ flattenNeed b).Nodup := hnd
            obtain ⟨_, hndb, _⟩ := List.nodup_append.1 hnd'
            cases v with
            | atom x =>
              have hsl : slot? s subj = none := by rw [← hps, slot?_cap h2]
              show none = _
              by_cases hcn : consNeed a e2 = Need.none
              · obtain ⟨hr1, hr2⟩ := consNeed_none hcn
                have hd : e1 ≠ Need.none := fun hd => hnn ⟨hr1, n3 hd hr2⟩
                rw [hcn, fillNeed_none, Option.bind_some, hf, if_neg hd, hsl]; rfl
              · have : consNeed a e2 = Need.pair a e2 := by
                  unfold consNeed; split
                  · rename_i h; exact (hcn (by unfold consNeed; rw [if_pos h])).elim
                  · rfl
                rw [this]; rfl
            | cell x y =>
              have hps' : slot? (mas p) y = slot? s subj := by
                rw [← hps, slot?_cap h2]
                show _ = slot? (mas p) (if cap p = 2 then x else y)
                rw [if_neg hc']
              show (fillNeed a x m).bind (fillNeed b y) = _
              rw [fill_consNeed, Option.bind_assoc]
              congr 1; funext m'
              exact F hnb hndb s y subj m' nf hs hnf hps'

/-! ## 2. The looked-at axes -/

theorem toList_empty : HoonSet.toList (HoonSet.empty : LS) = [] :=
  List.eq_nil_iff_forall_not_mem.2 (fun x => HoonSet.mem_empty x)

theorem all_put (S0 : LS) (x : Nat) (P : Nat → Prop) :
    (∀ y ∈ HoonSet.toList (HoonSet.put S0 x), P y) ↔ (P x ∧ ∀ y ∈ HoonSet.toList S0, P y) := by
  constructor
  · intro h
    exact ⟨h x ((HoonSet.mem_put S0 x x).2 (Or.inl rfl)), fun y hy => h y ((HoonSet.mem_put S0 x y).2 (Or.inr hy))⟩
  · rintro ⟨h1, h2⟩ y hy
    rcases (HoonSet.mem_put S0 x y).1 hy with rfl | hy
    · exact h1
    · exact h2 y hy

/-- The `rep` of `+lazy-leap` over the looked-at axes, from any pair of sets. -/
theorem leapLok_fold {p s : Nat} (hs : 1 ≤ s) {v subj : Noun} (hps : slot? p v = slot? s subj)
    (f : Option (LS × LS) → Nat → Option (LS × LS))
    (hf : ∀ acc a, f acc a = acc.bind fun x => (gep p a).map fun d => match d with
      | Option.none => (x.1, HoonSet.put x.2 a)
      | some d => (HoonSet.put x.1 (Hoon.pegF s d), x.2)) :
    ∀ (L : List Nat) (acc : Option (LS × LS)) (lb lr : LS), L.foldl f acc = some (lb, lr) →
      ∃ lb0 lr0, acc = some (lb0, lr0) ∧
        (((∀ a ∈ HoonSet.toList lr, (slot? a v).isSome = true) ∧
            (∀ a ∈ HoonSet.toList lb, (slot? a subj).isSome = true)) ↔
          ((∀ a ∈ HoonSet.toList lr0, (slot? a v).isSome = true) ∧
            (∀ a ∈ HoonSet.toList lb0, (slot? a subj).isSome = true) ∧ ∀ a ∈ L, (slot? a v).isSome = true))
  | [], acc, lb, lr, h => ⟨lb, lr, h, ⟨fun ⟨h1, h2⟩ => ⟨h1, h2, fun a ha => by cases ha⟩, fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩⟩⟩
  | a :: L, acc, lb, lr, h => by
    obtain ⟨lb1, lr1, h1, iff1⟩ := leapLok_fold hs hps f hf L (f acc a) lb lr h
    rw [hf] at h1
    obtain ⟨⟨lb0, lr0⟩, rfl, h1⟩ := Option.bind_eq_some_iff.1 h1
    obtain ⟨d, hd, h1⟩ := Option.map_eq_some_iff.1 h1
    refine ⟨lb0, lr0, rfl, ?_⟩
    cases d with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      refine iff1.trans ⟨fun ⟨g1, g2, g3⟩ => ⟨((all_put lr0 a _).1 g1).2, g2, fun x hx => ?_⟩,
        fun ⟨g1, g2, g3⟩ => ⟨(all_put lr0 a _).2 ⟨g3 a (List.mem_cons_self), g1⟩, g2,
          fun x hx => g3 x (List.mem_cons_of_mem _ hx)⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ((all_put lr0 x _).1 g1).1
      · exact g3 x hx
    | some d =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨hp1, hd1, rfl, _⟩ := gep_some hd
      have e : (slot? (Hoon.pegF s d) subj).isSome = (slot? (Hoon.pegF p d) v).isSome := by
        rw [Hoon.slot_pegF s hs subj d hd1, Hoon.slot_pegF p hp1 v d hd1, hps]
      refine iff1.trans ⟨fun ⟨g1, g2, g3⟩ => ⟨g1, ((all_put lb0 _ _).1 g2).2, fun x hx => ?_⟩,
        fun ⟨g1, g2, g3⟩ => ⟨g1, (all_put lb0 _ _).2 ⟨by rw [e]; exact g3 _ (List.mem_cons_self), g2⟩,
          fun x hx => g3 x (List.mem_cons_of_mem _ hx)⟩⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · rw [← e]; exact ((all_put lb0 _ _).1 g2).1
      · exact g3 x hx

theorem leapLok_step (p s : Nat) (acc : Option (LS × LS)) (a : Nat) :
    (acc.bind fun ((lb, lr) : LS × LS) => (gep p a).map fun d => match d with
      | Option.none => (lb, HoonSet.put lr a)
      | some d => (HoonSet.put lb (Hoon.pegF s d), lr)) =
    acc.bind fun x => (gep p a).map fun d => match d with
      | Option.none => (x.1, HoonSet.put x.2 a)
      | some d => (HoonSet.put x.1 (Hoon.pegF s d), x.2) := by
  rcases acc with _ | ⟨lb, lr⟩ <;> rfl

/-- **The looked-at axes after `+lazy-leap`**: the axes of the need are in `v` exactly when those left are in
`v` and those moved are in `subj`. -/
theorem leapLok_spec {p s : Nat} (hs : 1 ≤ s) {lok lb lr : LS} (h : leapLok p s lok = some (lb, lr))
    {v subj : Noun} (hps : slot? p v = slot? s subj) :
    ((∀ a ∈ HoonSet.toList lr, (slot? a v).isSome = true) ∧ (∀ a ∈ HoonSet.toList lb, (slot? a subj).isSome = true)) ↔
      ∀ a ∈ HoonSet.toList lok, (slot? a v).isSome = true := by
  unfold leapLok at h
  obtain ⟨lb0, lr0, h0, iff⟩ := leapLok_fold hs hps _ (leapLok_step p s) _ _ lb lr h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h0)
  refine iff.trans ⟨fun g => g.2.2, fun g => ⟨fun a ha => ?_, fun a ha => ?_, g⟩⟩
  · rw [toList_empty] at ha; cases ha
  · rw [toList_empty] at ha; cases ha

theorem leapLok_nil {p s : Nat} {lok lb lr : LS} (h : leapLok p s lok = some (lb, lr))
    (he : HoonSet.toList lok = []) : HoonSet.toList lb = [] ∧ HoonSet.toList lr = [] := by
  unfold leapLok at h
  rw [he] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨toList_empty, toList_empty⟩

/-! ## 3. The sure part -/

/-- The sure part of `+lazy-leap`: what it does to `[ned lok]`. -/
def leapSure (p s : Nat) (sur : Sure LS) : Option (Sure LS × Sure LS) :=
  (needCut p sur.ned).bind fun cut =>
    match cut with
    | Option.none => some ((Sure.bunt : Sure LS), sur)
    | some (don, rec) => (leapLok p s sur.lok).bind fun (lb, lr) =>
        (needFrom s don).map fun nf => ((⟨nf, lb⟩ : Sure LS), (⟨rec, lr⟩ : Sure LS))

theorem lazyLeap_eq (p s : Nat) (sur : Sure LS) (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS)))
    (bd : List (Nat × Lazy LS)) :
    lazyLeap p s (mk sur fk bd) =
      (leapSure p s sur).bind fun (sb, sr) => (leapForks p s fk).bind fun fs => (leapBonds p s bd).map fun bs =>
        (lazyPrune (mk sb (fs.map Prod.fst) (bs.map Prod.fst)), lazyPrune (mk sr (fs.map Prod.snd) (bs.map Prod.snd))) := by
  rw [lazyLeap, leapSure, Option.bind_assoc]
  congr 1

/-- A sure part that asks nothing: `*sure` up to the representation of the empty set. -/
structure Triv (s : Sure LS) : Prop where
  ned : s.ned = Need.none
  lok : HoonSet.toList s.lok = []

theorem triv_bunt : Triv (Sure.bunt : Sure LS) := ⟨rfl, toList_empty⟩

theorem fillReq_triv {s : Sure LS} (h : Triv s) (m : Regs) (o : Nat) (v : Noun) : fillReq m ⟨o, s, v⟩ = some m := by
  unfold fillReq
  show (if (HoonSet.toList s.lok).all (fun a => (slot? a v).isSome) = true then fillNeed s.ned v m else none) = _
  rw [h.lok, h.ned]
  exact fillNeed_none v m

theorem leapSure_spec {p s : Nat} {sur sb sr : Sure LS} (h : leapSure p s sur = some (sb, sr)) :
    (flattenNeed sur.ned).Perm (flattenNeed sr.ned ++ flattenNeed sb.ned) ∧
    (NoPNN sur.ned → NoPNN sr.ned ∧ NoPNN sb.ned) ∧
    (Triv sur → Triv sb ∧ Triv sr) ∧
    (NoPNN sur.ned → (flattenNeed sur.ned).Nodup → ∀ (v subj : Noun), 1 ≤ s → slot? p v = slot? s subj →
      ∀ (o : Nat) (m : Regs),
        fillReq m ⟨o, sur, v⟩ = (fillReq m ⟨o, sr, v⟩).bind (fillReq · ⟨o, sb, subj⟩)) := by
  unfold leapSure at h
  obtain ⟨cut, hcut, h⟩ := Option.bind_eq_some_iff.1 h
  cases cut with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine ⟨by simp [Sure.bunt, flattenNeed], fun hn => ⟨hn, trivial⟩, fun ht => ⟨triv_bunt, ht⟩,
      fun _ _ v subj _ _ o m => ?_⟩
    cases e : fillReq m ⟨o, sur, v⟩ with
    | none => rfl
    | some m' => exact (fillReq_bunt m' o subj).symm
  | some dr =>
    obtain ⟨don, rec⟩ := dr
    obtain ⟨⟨lb, lr⟩, hlok, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨nf, hnf, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    obtain ⟨P, N, F⟩ := needCut_spec sur.ned p don rec hcut
    obtain ⟨hfl, hnn, hnone, hf⟩ := needFrom_spec hnf
    refine ⟨by show List.Perm _ (flattenNeed rec ++ flattenNeed nf); rw [hfl]; exact P,
      fun hn => ⟨(N hn).1, hnn (N hn).2.1⟩, fun ht => ?_, fun hn hnd v subj hs hps o m => ?_⟩
    · have hc : some (some (Need.none, Need.none)) = some (some (don, rec)) := by
        rw [← hcut, ht.ned]; simp [needCut]
      cases hc
      obtain ⟨e1, e2⟩ := leapLok_nil hlok ht.lok
      exact ⟨⟨hnone rfl, e1⟩, ⟨rfl, e2⟩⟩
    · have iff := leapLok_spec hs hlok hps
      have hb : (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) =
          ((HoonSet.toList lr).all (fun a => (slot? a v).isSome) &&
            (HoonSet.toList lb).all (fun a => (slot? a subj).isSome)) := by
        rw [Bool.eq_iff_iff]
        simp only [Bool.and_eq_true, List.all_eq_true]
        exact iff.symm
      have F' := F hn hnd s v subj m nf hs hnf hps
      show (if (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) = true then fillNeed sur.ned v m else none) =
        (if (HoonSet.toList lr).all (fun a => (slot? a v).isSome) = true then fillNeed rec v m else none).bind
          (fun m' => if (HoonSet.toList lb).all (fun a => (slot? a subj).isSome) = true then fillNeed nf subj m'
            else none)
      rw [hb]
      cases (HoonSet.toList lr).all (fun a => (slot? a v).isSome) with
      | false => rfl
      | true =>
        cases (HoonSet.toList lb).all (fun a => (slot? a subj).isSome) with
        | false =>
          show none = (fillNeed rec v m).bind (fun _ => none)
          cases fillNeed rec v m <;> rfl
        | true => exact F'

/-! ## 4. Requests that split -/

/-- **The requests `A` are the requests `R` and `B`**: the same registers, at the same blocks, no `%pair` of two
`%none`s made, and, when `H` holds (the nouns of `B` have the parts of the nouns of `A` that `+pass` says), the
same effect on every store at every block. -/
structure LeapR (H : Prop) (A R B : List Req) : Prop where
  perm : (regsOf A).Perm (regsOf R ++ regsOf B)
  blk : ∀ q ∈ R ++ B, ∃ e ∈ A, e.o = q.o
  norm : (∀ q ∈ A, NoPNN q.sur.ned) → ∀ q ∈ R ++ B, NoPNN q.sur.ned
  eq : H → (regsOf A).Nodup → (∀ q ∈ A, NoPNN q.sur.ned) → ReqEq A (R ++ B)

theorem LeapR.nil (H : Prop) : LeapR H [] [] [] :=
  ⟨List.Perm.refl _, (fun q h => by cases h), (fun _ q h => by cases h), fun _ _ _ => ReqEq.refl _⟩

theorem LeapR.refl (H : Prop) (A : List Req) : LeapR H A A [] :=
  ⟨by rw [show regsOf ([] : List Req) = [] from rfl, List.append_nil],
    (fun q hq => ⟨q, by simpa using hq, rfl⟩), (fun hn q hq => hn q (by simpa using hq)),
    fun _ _ _ => by rw [List.append_nil]; exact ReqEq.refl A⟩

theorem LeapR.imp {H H' : Prop} {A R B : List Req} (h : LeapR H A R B) (hh : H' → H) : LeapR H' A R B :=
  ⟨h.perm, h.blk, h.norm, fun h' => h.eq (hh h')⟩

theorem apart_of_nodup {A1 A2 B1 R2 : List Req} (hnd : (regsOf A1 ++ regsOf A2).Nodup)
    (h1 : ∀ x ∈ regsOf B1, x ∈ regsOf A1) (h2 : ∀ x ∈ regsOf R2, x ∈ regsOf A2) : Apart B1 R2 := by
  intro q hq e he r hr hr'
  exact (List.nodup_append.1 hnd).2.2 r (h1 r (mem_regsOf.2 ⟨q, hq, hr⟩)) r (h2 r (mem_regsOf.2 ⟨e, he, hr'⟩)) rfl

theorem mem_split4 {α : Type} {q : α} {R1 R2 B1 B2 : List α} (hq : q ∈ (R1 ++ R2) ++ (B1 ++ B2)) :
    q ∈ R1 ++ B1 ∨ q ∈ R2 ++ B2 := by
  simp only [List.mem_append] at hq ⊢
  rcases hq with (h | h) | (h | h)
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

theorem LeapR.append {H : Prop} {A1 R1 B1 A2 R2 B2 : List Req} (h1 : LeapR H A1 R1 B1) (h2 : LeapR H A2 R2 B2) :
    LeapR H (A1 ++ A2) (R1 ++ R2) (B1 ++ B2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [regsOf_append, regsOf_append, regsOf_append]
    exact (h1.perm.append h2.perm).trans (perm_4 _ _ _ _)
  · intro q hq
    rcases mem_split4 hq with h | h
    · obtain ⟨e, he, heo⟩ := h1.blk q h; exact ⟨e, List.mem_append_left _ he, heo⟩
    · obtain ⟨e, he, heo⟩ := h2.blk q h; exact ⟨e, List.mem_append_right _ he, heo⟩
  · intro hn q hq
    rcases mem_split4 hq with h | h
    · exact h1.norm (fun q hq => hn q (List.mem_append_left _ hq)) q h
    · exact h2.norm (fun q hq => hn q (List.mem_append_right _ hq)) q h
  · intro hH hnd hn
    rw [regsOf_append] at hnd
    obtain ⟨hnd1, hnd2, _⟩ := List.nodup_append.1 hnd
    have e1 := h1.eq hH hnd1 (fun q hq => hn q (List.mem_append_left _ hq))
    have e2 := h2.eq hH hnd2 (fun q hq => hn q (List.mem_append_right _ hq))
    have hap : Apart B1 R2 := apart_of_nodup hnd
      (fun x hx => h1.perm.mem_iff.2 (List.mem_append.2 (Or.inr hx)))
      (fun x hx => h2.perm.mem_iff.2 (List.mem_append.2 (Or.inl hx)))
    have e3 : ReqEq (A1 ++ A2) (R1 ++ (R2 ++ (B1 ++ B2))) := (e1.append e2).trans (by
      rw [List.append_assoc]
      exact (ReqEq.refl R1).append (ReqEq.swap3 B2 hap))
    rw [List.append_assoc]
    exact e3

theorem LeapR.trans {H : Prop} {A R B R' B' : List Req} (h1 : LeapR H A R B) (h2 : LeapR H R R' B') :
    LeapR H A R' (B' ++ B) := by
  have hnR : (∀ q ∈ A, NoPNN q.sur.ned) → ∀ q ∈ R, NoPNN q.sur.ned :=
    fun hn q hq => h1.norm hn q (List.mem_append_left _ hq)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [regsOf_append, ← List.append_assoc]; exact h1.perm.trans (h2.perm.append_right _)
  · intro q hq
    rw [← List.append_assoc] at hq
    rcases List.mem_append.1 hq with h | h
    · obtain ⟨e, he, heo⟩ := h2.blk q h
      obtain ⟨e', he', heo'⟩ := h1.blk e (List.mem_append_left _ he)
      exact ⟨e', he', heo'.trans heo⟩
    · exact h1.blk q (List.mem_append_right _ h)
  · intro hn q hq
    rw [← List.append_assoc] at hq
    rcases List.mem_append.1 hq with h | h
    · exact h2.norm (hnR hn) q h
    · exact h1.norm hn q (List.mem_append_right _ h)
  · intro hH hnd hn
    have hndR : (regsOf R).Nodup := (List.nodup_append.1 (h1.perm.nodup_iff.1 hnd)).1
    rw [← List.append_assoc]
    exact (h1.eq hH hnd hn).trans ((h2.eq hH hndR (hnR hn)).append (ReqEq.refl B))

/-- `R'` is `R` without some requests that name no register and do nothing. -/
structure SubR (R' R : List Req) : Prop where
  regs : regsOf R' = regsOf R
  mem : ∀ q ∈ R', q ∈ R
  eq : ReqEq R' R

theorem SubR.refl (R : List Req) : SubR R R := ⟨rfl, fun _ h => h, ReqEq.refl R⟩

theorem SubR.append {R1' R1 R2' R2 : List Req} (h1 : SubR R1' R1) (h2 : SubR R2' R2) :
    SubR (R1' ++ R2') (R1 ++ R2) :=
  ⟨by rw [regsOf_append, regsOf_append, h1.regs, h2.regs], fun q hq => by
    rcases List.mem_append.1 hq with h | h
    · exact List.mem_append_left _ (h1.mem q h)
    · exact List.mem_append_right _ (h2.mem q h), h1.eq.append h2.eq⟩

theorem SubR.drop {R' R pre : List Req} (h : SubR R' R) (hr : regsOf pre = [])
    (hn : ∀ q ∈ pre, ∀ m, fillReq m q = some m) : SubR R' (pre ++ R) :=
  ⟨by rw [regsOf_append, hr, h.regs]; rfl, fun q hq => List.mem_append_right _ (h.mem q hq),
    h.eq.trans (fun x m => by
      rw [List.filter_append]
      exact (fills_noop _ _ m (fun q hq => hn q (List.mem_filter.1 hq).1)).symm)⟩

theorem LeapR.sub {H : Prop} {A R B R' B' : List Req} (h : LeapR H A R B) (hR : SubR R' R) (hB : SubR B' B) :
    LeapR H A R' B' :=
  have hm : ∀ q ∈ R' ++ B', q ∈ R ++ B := fun q hq => by
    rcases List.mem_append.1 hq with h | h
    · exact List.mem_append_left _ (hR.mem q h)
    · exact List.mem_append_right _ (hB.mem q h)
  ⟨by rw [hR.regs, hB.regs]; exact h.perm, fun q hq => h.blk q (hm q hq), fun hn q hq => h.norm hn q (hm q hq),
    fun hH hnd hn => (h.eq hH hnd hn).trans (hR.eq.append hB.eq).symm⟩

theorem LeapR.one {p s : Nat} {sur sb sr : Sure LS} (h : leapSure p s sur = some (sb, sr))
    (v subj : Noun) (o : Nat) :
    LeapR (1 ≤ s ∧ slot? p v = slot? s subj) [⟨o, sur, v⟩] [⟨o, sr, v⟩] [⟨o, sb, subj⟩] := by
  obtain ⟨P, N, _, F⟩ := leapSure_spec h
  refine ⟨by simpa [regsOf] using P, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨_, List.mem_singleton.2 rfl, ?_⟩
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | rfl <;> rfl
  · intro hn q hq
    have := N (hn _ (List.mem_singleton.2 rfl))
    simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact this.1
    · exact this.2
  · intro hps hnd hn x m
    have hnd' : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hnd
    have F' := F (hn _ (List.mem_singleton.2 rfl)) hnd' v subj hps.1 hps.2 o m
    by_cases hx : o = x
    · subst hx
      have e1 : ([⟨o, sur, v⟩] : List Req).filter (·.o == o) = [⟨o, sur, v⟩] := by simp
      have e2 : (([⟨o, sr, v⟩] : List Req) ++ ([⟨o, sb, subj⟩] : List Req)).filter (·.o == o) =
          ([⟨o, sr, v⟩, ⟨o, sb, subj⟩] : List Req) := by
        simp
      rw [e1, e2, fills_cons, fills_cons, F', Option.bind_assoc]
      congr 1
    · have e1 : ([⟨o, sur, v⟩] : List Req).filter (·.o == x) = [] := by simp [hx]
      have e2 : (([⟨o, sr, v⟩] : List Req) ++ ([⟨o, sb, subj⟩] : List Req)).filter (·.o == x) = [] := by simp [hx]
      rw [e1, e2]

/-! ## 5. `+lazy-prune` drops requests that do nothing -/

theorem lazyEmpty_about {l : Lazy LS} (h : lazyEmpty l = true) (v : Noun) (o : Nat) :
    regsOf (about v o l) = [] ∧ ∀ q ∈ about v o l, ∀ m, fillReq m q = some m := by
  cases l with
  | mk sur fk bd =>
    simp only [lazyEmpty, Lazy.sure, Lazy.fork, Lazy.bond, Bool.and_eq_true, decide_eq_true_eq,
      List.isEmpty_iff] at h
    obtain ⟨⟨⟨hn0, hsm⟩, rfl⟩, rfl⟩ := h
    have hn : sur.ned = Need.none := of_decide_eq_true hn0
    have e : about v o (mk sur [] []) = [⟨o, sur, v⟩] := by simp [about, aboutForks, aboutBonds]
    rw [e]
    refine ⟨by simp [regsOf, hn, flattenNeed], fun q hq m => ?_⟩
    obtain rfl := List.mem_singleton.1 hq
    unfold fillReq
    show (if (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) = true then fillNeed sur.ned v m else none) = _
    have hall : (HoonSet.toList sur.lok).all (fun a => (slot? a v).isSome) = true := by
      rw [List.all_eq_true]
      intro a ha
      rw [(HoonSet.small_iff sur.lok).1 hsm a ha, slot?_one]; rfl
    rw [if_pos hall, hn]
    exact fillNeed_none v m

theorem subR_forks (v : Noun) : ∀ (F : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
    SubR (aboutForks v (F.filter fun e => !(lazyEmpty e.1.2 && lazyEmpty e.2.2))) (aboutForks v F)
  | [] => SubR.refl _
  | ((oy, y), (on, n)) :: rest => by
    have ih := subR_forks v rest
    by_cases hk : (lazyEmpty y && lazyEmpty n) = true
    · rw [List.filter_cons_of_neg (by simp [hk])]
      have e : aboutForks v (((oy, y), (on, n)) :: rest) = (about v oy y ++ about v on n) ++ aboutForks v rest := by
        simp [aboutForks]
      rw [e]
      obtain ⟨hy, hn⟩ := Bool.and_eq_true_iff.1 hk
      obtain ⟨r1, n1⟩ := lazyEmpty_about hy v oy
      obtain ⟨r2, n2⟩ := lazyEmpty_about hn v on
      refine SubR.drop ih (by rw [regsOf_append, r1, r2]; rfl) (fun q hq m => ?_)
      rcases List.mem_append.1 hq with h | h
      · exact n1 q h m
      · exact n2 q h m
    · rw [List.filter_cons_of_pos (by simp [hk])]
      have e : ∀ rest', aboutForks v (((oy, y), (on, n)) :: rest') =
          (about v oy y ++ about v on n) ++ aboutForks v rest' := fun _ => by simp [aboutForks]
      rw [e, e]
      exact (SubR.refl _).append ih

theorem subR_bonds (v : Noun) : ∀ (B : List (Nat × Lazy LS)),
    SubR (aboutBonds v (B.filter fun e => !(lazyEmpty e.2))) (aboutBonds v B)
  | [] => SubR.refl _
  | (o, l) :: rest => by
    have ih := subR_bonds v rest
    have e : ∀ rest', aboutBonds v ((o, l) :: rest') = about v o l ++ aboutBonds v rest' := fun _ => by
      simp [aboutBonds]
    by_cases hk : lazyEmpty l = true
    · rw [List.filter_cons_of_neg (by simp [hk]), e]
      obtain ⟨r1, n1⟩ := lazyEmpty_about hk v o
      exact SubR.drop ih r1 n1
    · rw [List.filter_cons_of_pos (by simp [hk]), e, e]
      exact (SubR.refl _).append ih

theorem subR_prune (v : Noun) (t : Nat) (l : Lazy LS) : SubR (about v t (lazyPrune l)) (about v t l) := by
  cases l with
  | mk sur fk bd =>
    have e : ∀ (fk' : List ((Nat × Lazy LS) × (Nat × Lazy LS))) (bd' : List (Nat × Lazy LS)),
        about v t (mk sur fk' bd') = [⟨t, sur, v⟩] ++ (aboutForks v fk' ++ aboutBonds v bd') := fun _ _ => by
      simp [about]
    show SubR (about v t (mk sur _ _)) _
    rw [e, e]
    exact (SubR.refl _).append ((subR_forks v fk).append (subR_bonds v bd))

/-! ## 6. `+lazy-leap` on requests -/

mutual
/-- **`+lazy-leap` on requests**: when the noun at `p` of `v` is the noun at `s` of `subj`, the requests of a
need about `v` are those of `rec` about `v` and those of `by` about `subj`. -/
theorem lazyLeap_R {p s : Nat} (v subj : Noun) :
    ∀ (l b r : Lazy LS) (t : Nat), lazyLeap p s l = some (b, r) →
      LeapR (1 ≤ s ∧ slot? p v = slot? s subj) (about v t l) (about v t r) (about subj t b)
  | mk sur fk bd, b, r, t, h => by
    rw [lazyLeap_eq] at h
    obtain ⟨⟨sb, sr⟩, hsure, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨fs, hfs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h4 := (LeapR.one hsure v subj t).append
      ((leapForks_R v subj fk fs hfs).append (leapBonds_R v subj bd bs hbs))
    have e : ∀ (u : Noun) (su : Sure LS) (fk' : List ((Nat × Lazy LS) × (Nat × Lazy LS)))
        (bd' : List (Nat × Lazy LS)),
        about u t (mk su fk' bd') = [⟨t, su, u⟩] ++ (aboutForks u fk' ++ aboutBonds u bd') := fun _ _ _ _ => by
      simp [about]
    rw [e]
    refine LeapR.sub h4 ?_ ?_
    · rw [← e]; exact subR_prune v t _
    · rw [← e]; exact subR_prune subj t _
theorem leapForks_R {p s : Nat} (v subj : Noun) :
    ∀ (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS)))
      (fs : List (((Nat × Lazy LS) × (Nat × Lazy LS)) × ((Nat × Lazy LS) × (Nat × Lazy LS)))),
      leapForks p s fk = some fs →
      LeapR (1 ≤ s ∧ slot? p v = slot? s subj) (aboutForks v fk) (aboutForks v (fs.map Prod.snd))
        (aboutForks subj (fs.map Prod.fst))
  | [], fs, h => by
    rw [leapForks] at h
    obtain rfl := Option.some.inj h
    simpa [aboutForks] using LeapR.nil _
  | ((oy, y), (on, n)) :: rest, fs, h => by
    rw [leapForks] at h
    obtain ⟨⟨yb, yr⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨nb, nr⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    have h3 := ((lazyLeap_R v subj y yb yr oy hy).append (lazyLeap_R v subj n nb nr on hn)).append
      (leapForks_R v subj rest r hr)
    have e : ∀ (u : Noun) (a b : Nat × Lazy LS) (rest' : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
        aboutForks u ((a, b) :: rest') = (about u a.1 a.2 ++ about u b.1 b.2) ++ aboutForks u rest' :=
      fun _ _ _ _ => by simp [aboutForks]
    rw [List.map_cons, List.map_cons, e, e, e]
    exact h3
theorem leapBonds_R {p s : Nat} (v subj : Noun) :
    ∀ (bd : List (Nat × Lazy LS)) (bs : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
      leapBonds p s bd = some bs →
      LeapR (1 ≤ s ∧ slot? p v = slot? s subj) (aboutBonds v bd) (aboutBonds v (bs.map Prod.snd))
        (aboutBonds subj (bs.map Prod.fst))
  | [], bs, h => by
    rw [leapBonds] at h
    obtain rfl := Option.some.inj h
    simpa [aboutBonds] using LeapR.nil _
  | (o, l) :: rest, bs, h => by
    rw [leapBonds] at h
    obtain ⟨⟨b, r⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 h
    have h3 := (lazyLeap_R v subj l b r o hl).append (leapBonds_R v subj rest rs hrs)
    have e : ∀ (u : Noun) (a : Nat × Lazy LS) (rest' : List (Nat × Lazy LS)),
        aboutBonds u (a :: rest') = about u a.1 a.2 ++ aboutBonds u rest' := fun _ _ _ => by simp [aboutBonds]
    rw [List.map_cons, List.map_cons, e, e, e]
    exact h3
end

/-- The same for the entries, without the sure parts. -/
theorem lazyLeap_E {p s : Nat} (v subj : Noun) {l b r : Lazy LS} (h : lazyLeap p s l = some (b, r)) :
    LeapR (1 ≤ s ∧ slot? p v = slot? s subj) (entries v l) (entries v r) (entries subj b) := by
  cases l with
  | mk sur fk bd =>
    rw [lazyLeap_eq] at h
    obtain ⟨⟨sb, sr⟩, hsure, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨fs, hfs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ((leapForks_R v subj fk fs hfs).append (leapBonds_R v subj bd bs hbs)).sub
      ((subR_forks v _).append (subR_bonds v _)) ((subR_forks subj _).append (subR_bonds subj _))

/-- The sure parts after `+lazy-leap` of a need whose sure part asks nothing. -/
theorem lazyLeap_sure {p s : Nat} {l b r : Lazy LS} (h : lazyLeap p s l = some (b, r))
    (ht : Triv l.sure) : Triv b.sure ∧ Triv r.sure := by
  cases l with
  | mk sur fk bd =>
    rw [lazyLeap_eq] at h
    obtain ⟨⟨sb, sr⟩, hsure, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨fs, hfs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact (leapSure_spec hsure).2.2.1 ht

/-! ## 7. The keys -/

theorem keysOK_prune {l : Lazy LS} (h : KeysOK l) : KeysOK (lazyPrune l) := by
  cases h with
  | mk _ kf kb ky kn kbd =>
    refine KeysOK.mk _ ?_ ?_ (fun e he => ky e (List.mem_filter.1 he).1) (fun e he => kn e (List.mem_filter.1 he).1)
      (fun e he => kbd e (List.mem_filter.1 he).1)
    · exact kf.sublist (List.Sublist.map _ (List.filter_sublist ..))
    · exact kb.sublist (List.Sublist.map _ (List.filter_sublist ..))

theorem keysOK_resure {l : Lazy LS} (h : KeysOK l) (s : Sure LS) : KeysOK (mk s l.fork l.bond) := by
  cases h with
  | mk _ kf kb ky kn kbd => exact KeysOK.mk _ kf kb ky kn kbd

mutual
/-- `+lazy-leap` keeps the keys of every list. -/
theorem lazyLeap_keys {p s : Nat} : ∀ (l b r : Lazy LS), lazyLeap p s l = some (b, r) → KeysOK l →
    KeysOK b ∧ KeysOK r
  | mk sur fk bd, b, r, h, hk => by
    rw [lazyLeap_eq] at h
    obtain ⟨⟨sb, sr⟩, hsure, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨fs, hfs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨bs, hbs, h⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases hk with
    | mk _ kf kb ky kn kbd =>
      obtain ⟨f1, f2, f3⟩ := leapForks_keys fk fs hfs
      obtain ⟨b1, b2, b3⟩ := leapBonds_keys bd bs hbs
      have F := f3 (fun e he => ⟨ky e he, kn e he⟩)
      have B := b3 kbd
      constructor
      · refine keysOK_prune (KeysOK.mk _ ?_ ?_ ?_ ?_ ?_)
        · show ((fs.map Prod.fst).map fun e => e.1.1).Nodup
          rw [f1]; exact kf
        · show ((bs.map Prod.fst).map fun e => e.1).Nodup
          rw [b1]; exact kb
        · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (F x hx).1.1
        · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (F x hx).1.2
        · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (B x hx).1
      · refine keysOK_prune (KeysOK.mk _ ?_ ?_ ?_ ?_ ?_)
        · show ((fs.map Prod.snd).map fun e => e.1.1).Nodup
          rw [f2]; exact kf
        · show ((bs.map Prod.snd).map fun e => e.1).Nodup
          rw [b2]; exact kb
        · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (F x hx).2.1
        · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (F x hx).2.2
        · intro e he; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 he; exact (B x hx).2
theorem leapForks_keys {p s : Nat} : ∀ (fk : List ((Nat × Lazy LS) × (Nat × Lazy LS)))
    (fs : List (((Nat × Lazy LS) × (Nat × Lazy LS)) × ((Nat × Lazy LS) × (Nat × Lazy LS)))),
    leapForks p s fk = some fs →
    (fs.map Prod.fst).map (fun e => e.1.1) = fk.map (fun e => e.1.1) ∧
    (fs.map Prod.snd).map (fun e => e.1.1) = fk.map (fun e => e.1.1) ∧
    ((∀ e ∈ fk, KeysOK e.1.2 ∧ KeysOK e.2.2) →
      ∀ e ∈ fs, (KeysOK e.1.1.2 ∧ KeysOK e.1.2.2) ∧ (KeysOK e.2.1.2 ∧ KeysOK e.2.2.2))
  | [], fs, h => by
    rw [leapForks] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, fun _ e he => by cases he⟩
  | ((oy, y), (on, n)) :: rest, fs, h => by
    rw [leapForks] at h
    obtain ⟨⟨yb, yr⟩, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨⟨nb, nr⟩, hn, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i1, i2, i3⟩ := leapForks_keys rest r hr
    refine ⟨by rw [List.map_cons, List.map_cons, List.map_cons, i1],
      by rw [List.map_cons, List.map_cons, List.map_cons, i2], fun hk e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · obtain ⟨ky, kn⟩ := hk _ (List.mem_cons_self)
      exact ⟨⟨(lazyLeap_keys y yb yr hy ky).1, (lazyLeap_keys n nb nr hn kn).1⟩,
        ⟨(lazyLeap_keys y yb yr hy ky).2, (lazyLeap_keys n nb nr hn kn).2⟩⟩
    · exact i3 (fun e he => hk e (List.mem_cons_of_mem _ he)) e he
theorem leapBonds_keys {p s : Nat} : ∀ (bd : List (Nat × Lazy LS)) (bs : List ((Nat × Lazy LS) × (Nat × Lazy LS))),
    leapBonds p s bd = some bs →
    (bs.map Prod.fst).map (fun e => e.1) = bd.map (fun e => e.1) ∧
    (bs.map Prod.snd).map (fun e => e.1) = bd.map (fun e => e.1) ∧
    ((∀ e ∈ bd, KeysOK e.2) → ∀ e ∈ bs, KeysOK e.1.2 ∧ KeysOK e.2.2)
  | [], bs, h => by
    rw [leapBonds] at h
    obtain rfl := Option.some.inj h
    exact ⟨rfl, rfl, fun _ e he => by cases he⟩
  | (o, l) :: rest, bs, h => by
    rw [leapBonds] at h
    obtain ⟨⟨b, r⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨rs, hrs, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨i1, i2, i3⟩ := leapBonds_keys rest rs hrs
    refine ⟨by rw [List.map_cons, List.map_cons, List.map_cons, i1],
      by rw [List.map_cons, List.map_cons, List.map_cons, i2], fun hk e he => ?_⟩
    rcases List.mem_cons.1 he with rfl | he
    · exact lazyLeap_keys l b r hl (hk _ (List.mem_cons_self))
    · exact i3 (fun e he => hk e (List.mem_cons_of_mem _ he)) e he
end

/-! ## 8. `+leap` -/

/-- What the loop of `+leap` keeps, from the need `lab0` to `lab` with the needs `bys` of the subject. -/
structure LoopInv (H : Prop) (v subj : Noun) (lab0 lab : Lazy LS) (bys : List (Lazy LS)) : Prop where
  req : LeapR H (entries v lab0) (entries v lab) (ridersE (bys.map fun b => (b, subj)))
  sure : Triv lab.sure
  bsure : ∀ b ∈ bys, Triv b.sure
  keys : KeysOK lab0 → KeysOK lab ∧ ∀ b ∈ bys, KeysOK b

/-- What `+leap` hands back, for the nouns `v` and `subj`. -/
structure LeapOut (H : Prop) (v subj : Noun) (sur : Sure LS) (lab0 : Lazy LS) (res : Lazy LS × List (Lazy LS)) :
    Prop where
  req : LeapR H (entries v lab0) (entries v res.1) (ridersE (res.2.map fun b => (b, subj)))
  sure : res.1.sure = sur
  bsure : ∀ b ∈ res.2, Triv b.sure
  keys : KeysOK lab0 → KeysOK res.1 ∧ ∀ b ∈ res.2, KeysOK b

theorem leapLoop_spec {H : Prop} {v subj : Noun} (sur : Sure LS) (lab0 : Lazy LS) :
    ∀ (pas : List (Nat × Nat)) (lab : Lazy LS) (bys : List (Lazy LS)) (res : Lazy LS × List (Lazy LS)),
      (∀ e ∈ pas, H → 1 ≤ e.2 ∧ slot? e.1 v = slot? e.2 subj) →
      leapLoop sur pas lab bys = some (some res) → LoopInv H v subj lab0 lab bys →
      LeapOut H v subj sur lab0 res
  | [], lab, bys, res, _, h, I => by
    rw [leapLoop] at h
    split at h
    · cases h
    · obtain rfl := Option.some.inj (Option.some.inj h)
      exact ⟨I.req, rfl, I.bsure, fun hk => ⟨keysOK_resure (I.keys hk).1 sur, (I.keys hk).2⟩⟩
  | (p, s) :: rest, lab, bys, res, hp, h, I => by
    rw [leapLoop] at h
    obtain ⟨⟨b, r⟩, hl, h⟩ := Option.bind_eq_some_iff.1 h
    have h : (if lazyEmpty b = true then leapLoop sur rest lab bys else leapLoop sur rest r (b :: bys)) =
        some (some res) := h
    have hH := hp _ (List.mem_cons_self)
    have hp' : ∀ e ∈ rest, H → 1 ≤ e.2 ∧ slot? e.1 v = slot? e.2 subj :=
      fun e he => hp e (List.mem_cons_of_mem _ he)
    by_cases he : lazyEmpty b = true
    · rw [if_pos he] at h
      exact leapLoop_spec sur lab0 rest lab bys res hp' h I
    · rw [if_neg he] at h
      refine leapLoop_spec sur lab0 rest r (b :: bys) res hp' h ⟨?_, ?_, ?_, ?_⟩
      · have T := I.req.trans ((lazyLeap_E v subj hl).imp hH)
        rw [List.map_cons, ridersE_cons]
        exact T
      · exact (lazyLeap_sure hl I.sure).2
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact (lazyLeap_sure hl I.sure).1
        · exact I.bsure x hx
      · intro hk
        obtain ⟨k1, k2⟩ := I.keys hk
        obtain ⟨k3, k4⟩ := lazyLeap_keys lab b r hl k1
        refine ⟨k4, fun x hx => ?_⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · exact k3
        · exact k2 x hx

/-- **`+leap`** (Hoon 6258): the need `rest` has the sure part of the goal's need, the needs `bys` ask nothing
in their sure parts, the keys stay, and the entries of the goal's need about the product `v` are the entries of
`rest` about `v` and those of the `bys` about the subject, when every part `(p, s)` of `+pass-both` has the noun
at `p` of `v` equal to the noun at `s` of the subject. -/
theorem leap_spec {laz : Lazy LS} {q r : Nomm} {rest : Lazy LS} {bys : List (Lazy LS)}
    (h : leap laz q r = some (some (rest, bys))) :
    ∃ pas, passBoth q r = some pas ∧ rest.sure = laz.sure ∧ (∀ b ∈ bys, Triv b.sure) ∧
      (KeysOK laz → KeysOK rest ∧ ∀ b ∈ bys, KeysOK b) ∧
      ∀ (v subj : Noun),
        LeapR (∀ e ∈ pas, 1 ≤ e.2 ∧ slot? e.1 v = slot? e.2 subj) (entries v laz) (entries v rest)
          (ridersE (bys.map fun b => (b, subj))) := by
  unfold leap at h
  split at h
  · cases h
  · obtain ⟨pas, hpas, h⟩ := Option.bind_eq_some_iff.1 h
    have key : ∀ (v subj : Noun), LeapOut (∀ e ∈ pas, 1 ≤ e.2 ∧ slot? e.1 v = slot? e.2 subj) v subj laz.sure
        (mk Sure.bunt laz.fork laz.bond) (rest, bys) := fun v subj =>
      leapLoop_spec laz.sure _ pas _ [] (rest, bys) (fun e he hH => hH e he) h
        ⟨LeapR.refl _ _, triv_bunt, (fun b hb => by cases hb), fun hk => ⟨hk, fun b hb => by cases hb⟩⟩
    have k0 := key (A 0) (A 0)
    exact ⟨pas, hpas, k0.sure, k0.bsure, fun hk => k0.keys (keysOK_resure hk _), fun v subj => (key v subj).req⟩

end Formalization.SkaModel.RunSpec
