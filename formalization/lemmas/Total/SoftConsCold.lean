import lemmas.Total.PesWalk
import lemmas.Total.SoftCutStatic
import lemmas.RunS.RunSoftWalkN
import lemmas.RunS.RunSoftEmitStatic
import lemmas.RunS.RunSoftEmitFree1

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The static of `+soft-cons` with the parts handed on (track TOT, run twenty-four, task 1)

`softCons_cold`: what `softConsM tom ned axe k` (`lemmas/Run/Model/Ska/CoerceSoft.lean`, Hoon line 5818) gives the
cold path of `+soft-emit`.  Only `re-gen` moves.  Its ops `kon` define new registers, each once, and read (`ConsS`)
a register of `tom` (the noun of a part handed on), a register of the callee's need at a place with no part
handed on at or above it (`nonTop`), the result of a walk, or what the ops before define.  A walk reads a
register of `tom`, has a need with a part with nothing in it, and puts its result into a new register; the
results are distinct and none is defined by an op of `kon`.

`cover_nonTop`: under RN1's (COVER) (`coverAtS`, `lemmas/RunS/RunSoftWalkN.lean`) a register at such a place is
of the need of no try.  `nonTop_mem`: it is a register of the callee's need.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs)

/-- **A register of the need at a place with no part handed on at or above it** (the walk of `+soft-cons` from
`axe`). -/
def nonTop (tom : List (Nat × Nat)) : Need → Nat → Nat → Prop
  | Need.this x, axe, r => tom.lookup axe = none ∧ r = x
  | Need.both x _ _, axe, r => tom.lookup axe = none ∧ r = x
  | Need.pair h t, axe, r =>
    tom.lookup axe = none ∧ (nonTop tom h (Hoon.pegF axe 2) r ∨ nonTop tom t (Hoon.pegF axe 3) r)
  | Need.none, _, _ => False
  | Need.lax _ _ _ _, _, _ => False

theorem nonTop_this {tom : List (Nat × Nat)} {x axe r : Nat} :
    nonTop tom (Need.this x) axe r ↔ (tom.lookup axe = none ∧ r = x) := by rw [nonTop]

theorem nonTop_both {tom : List (Nat × Nat)} {x axe r : Nat} {h t : Need} :
    nonTop tom (Need.both x h t) axe r ↔ (tom.lookup axe = none ∧ r = x) := by rw [nonTop]

theorem nonTop_pair {tom : List (Nat × Nat)} {axe r : Nat} {h t : Need} :
    nonTop tom (Need.pair h t) axe r ↔
      (tom.lookup axe = none ∧ (nonTop tom h (Hoon.pegF axe 2) r ∨ nonTop tom t (Hoon.pegF axe 3) r)) := by
  rw [nonTop]

theorem nonTop_mem (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe r : Nat), nonTop tom ned axe r →
    r ∈ flattenNeed ned
  | Need.this x, axe, r, h => by
    rw [(nonTop_this.1 h).2]
    simp [flattenNeed]
  | Need.both x _ _, axe, r, h => by
    rw [(nonTop_both.1 h).2]
    simp [flattenNeed]
  | Need.pair h' t, axe, r, h => by
    rcases (nonTop_pair.1 h).2 with c | c
    · have := nonTop_mem tom h' _ r c
      simp [flattenNeed, this]
    · have := nonTop_mem tom t _ r c
      simp [flattenNeed, this]
  | Need.none, _, _, h => by rw [nonTop] at h; exact h.elim
  | Need.lax _ _ _ _, _, _, h => by rw [nonTop] at h; exact h.elim

/-- **(COVER) at a place with no part handed on**: the register there is of the need of no try. -/
theorem cover_nonTop {topsN : List (Nat × Need)} {tom : List (Nat × Nat)} {dfn : List Nat}
    (hl : ∀ a, tom.lookup a = none → topsN.lookup a = none) :
    ∀ (ned : Need) (axe r : Nat), coverAtS topsN dfn ned axe = true → nonTop tom ned axe r → r ∉ dfn
  | Need.this x, axe, r, hc, h => by
    obtain ⟨h1, h2⟩ := nonTop_this.1 h
    rw [coverAtS.eq_def] at hc
    simp only [hl axe h1] at hc
    rw [h2]
    simpa using hc
  | Need.both x _ _, axe, r, hc, h => by
    obtain ⟨h1, h2⟩ := nonTop_both.1 h
    rw [coverAtS.eq_def] at hc
    simp only [hl axe h1] at hc
    rw [h2]
    simpa using hc
  | Need.pair h' t, axe, r, hc, h => by
    obtain ⟨h1, h2⟩ := nonTop_pair.1 h
    rw [coverAtS.eq_def] at hc
    simp only [hl axe h1, Bool.and_eq_true] at hc
    rcases h2 with c | c
    · exact cover_nonTop hl h' _ r hc.1 c
    · exact cover_nonTop hl t _ r hc.2 c
  | Need.none, _, _, _, h => by rw [nonTop] at h; exact h.elim
  | Need.lax _ _ _ _, _, _, _, h => by rw [nonTop] at h; exact h.elim

/-- Two lists made from one with the same keys have a key together. -/
theorem lookup_none_map {α β γ : Type} (f1 : α → Nat × β) (f2 : α → Nat × γ) (hf : ∀ a, (f1 a).1 = (f2 a).1) :
    ∀ (l : List α) (a : Nat), (l.map f1).lookup a = none → (l.map f2).lookup a = none
  | [], a, _ => rfl
  | x :: l, a, h => by
    rw [List.map_cons] at h ⊢
    have hk := hf x
    cases h1 : f1 x with
    | mk k1 v1 =>
      cases h2 : f2 x with
      | mk k2 v2 =>
        rw [h1, h2] at hk
        have hk : k1 = k2 := hk
        subst hk
        rw [h1] at h
        by_cases hak : a = k1
        · subst hak
          rw [List.lookup_cons] at h
          simp at h
        · have hb : (a == k1) = false := by simpa using hak
          rw [List.lookup_cons, hb] at h
          try rw [h2]
          rw [List.lookup_cons, hb]
          exact lookup_none_map f1 f2 hf l a h

/-- The sources of the ops of `+soft-cons`. -/
def ConsS (tom : List (Nat × Nat)) (ned : Need) (axe : Nat) (wal : List SoftWalk) (r : Nat) : Prop :=
  (∃ p ∈ tom, r = p.2) ∨ nonTop tom ned axe r ∨ ∃ w ∈ wal, r = w.2.2.2

set_option maxHeartbeats 1600000 in
/-- **The static of `+soft-cons`** (see the head of the file). -/
theorem softCons_cold (tom : List (Nat × Nat)) :
    ∀ (ned : Need) (axe : Nat) (k : Sock) (g g' : Comp.Gen TM) (wal : List SoftWalk) (kon : List Pole) (rub : Nat),
      softConsM tom ned axe k g = some ((wal, kon, rub), g') →
      (∀ r ∈ flattenNeed ned, r < g.re) → (∀ p ∈ tom, p.2 < g.re) →
      (g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.drop = g.drop) ∧ g.re ≤ g'.re ∧
      (∀ w ∈ wal, (∃ p ∈ tom, w.1 = p.2) ∧ needHasNone w.2.1 = true ∧ g.re ≤ w.2.2.2 ∧ w.2.2.2 < g'.re) ∧
      (wal.map (·.2.2.2)).Nodup ∧ (kon.filterMap aliasDst).Nodup ∧
      (∀ w ∈ wal, w.2.2.2 ∉ kon.filterMap aliasDst) ∧
      (∀ d ∈ kon.filterMap aliasDst, g.re ≤ d ∧ d < g'.re) ∧
      KonOK (ConsS tom ned axe wal) kon ∧
      (ConsS tom ned axe wal rub ∨ rub ∈ kon.filterMap aliasDst)
  | ned, axe, k, g, g', wal, kon, rub, hk, hn, ht => by
    cases hl : tom.lookup axe with
    | some r' =>
      rw [softConsM.eq_def] at hk; simp only [hl] at hk
      have hmem : ∃ p ∈ tom, r' = p.2 := ⟨(axe, r'), lookup_mem_pair hl, rfl⟩
      cases hnn : needHasNone ned with
      | false =>
        simp only [hnn, Bool.false_eq_true, ↓reduceIte] at hk
        have hk' : some ((([] : List SoftWalk), ([] : List Pole), r'), g) = some ((wal, kon, rub), g') := hk
        cases hk'
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl _, fun w hw => absurd hw List.not_mem_nil, List.nodup_nil,
          List.nodup_nil, fun w hw => absurd hw List.not_mem_nil, fun d hd => absurd hd List.not_mem_nil, trivial,
          Or.inl (Or.inl hmem)⟩
      | true =>
        simp only [hnn, ↓reduceIte] at hk
        obtain ⟨res, g1, e1, hk⟩ := bindC_some hk
        have e1' : some (g.re, { g with re := g.re + 1 }) = some (res, g1) := e1
        cases e1'
        have hk' := Option.some.inj hk
        cases hk'
        refine ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_succ _, fun w hw => ?_, nodup_single _, List.nodup_nil,
          fun w hw hd => absurd hd List.not_mem_nil, fun d hd => absurd hd List.not_mem_nil, trivial,
          Or.inl (Or.inr (Or.inr ⟨_, List.mem_singleton.2 rfl, rfl⟩))⟩
        rw [List.mem_singleton.1 hw]
        exact ⟨hmem, hnn, Nat.le_refl _, Nat.lt_succ_self _⟩
    | none =>
      cases ned with
      | this r =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl _, fun w hw => absurd hw List.not_mem_nil, List.nodup_nil,
          List.nodup_nil, fun w hw => absurd hw List.not_mem_nil, fun d hd => absurd hd List.not_mem_nil, trivial,
          Or.inl (Or.inr (Or.inl (nonTop_this.2 ⟨hl, rfl⟩)))⟩
      | both r h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        have hk' := Option.some.inj hk
        cases hk'
        exact ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_refl _, fun w hw => absurd hw List.not_mem_nil, List.nodup_nil,
          List.nodup_nil, fun w hw => absurd hw List.not_mem_nil, fun d hd => absurd hd List.not_mem_nil, trivial,
          Or.inl (Or.inr (Or.inl (nonTop_both.2 ⟨hl, rfl⟩)))⟩
      | lax a b c d =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        simp [crashM] at hk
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
          refine ⟨⟨rfl, rfl, rfl, rfl⟩, Nat.le_succ _, fun w hw => absurd hw List.not_mem_nil, List.nodup_nil,
            nodup_single _, fun w hw => absurd hw List.not_mem_nil, fun x hx => ?_,
            ⟨(fun x hx => by rw [reads_imm] at hx; cases hx), trivial⟩, Or.inr (List.mem_singleton.2 rfl)⟩
          have hx : x ∈ [g.re] := hx
          rw [List.mem_singleton.1 hx]
          exact ⟨Nat.le_refl _, Nat.lt_succ_self _⟩
      | pair h t =>
        rw [softConsM.eq_def] at hk; simp only [hl] at hk
        obtain ⟨⟨wh, oh, rh⟩, g1, e1, hk⟩ := bindC_some hk
        obtain ⟨⟨wt, ot, rt⟩, g2, e2, hk⟩ := bindC_some hk
        obtain ⟨r, g3, e3, hk⟩ := bindC_some hk
        have e3' : some (g2.re, { g2 with re := g2.re + 1 }) = some (r, g3) := e3
        cases e3'
        have hk' := Option.some.inj hk
        cases hk'
        have hnh : ∀ x ∈ flattenNeed h, x < g.re := fun x hx => hn x (by simp [flattenNeed, hx])
        have hnt : ∀ x ∈ flattenNeed t, x < g.re := fun x hx => hn x (by simp [flattenNeed, hx])
        obtain ⟨⟨a1, a2, a3, a4⟩, l1, w1, n1, m1, c1, d1, k1, u1⟩ := softCons_cold tom h _ _ g g1 wh oh rh e1 hnh ht
        have hnt1 : ∀ x ∈ flattenNeed t, x < g1.re := fun x hx => by have := hnt x hx; omega
        have ht1 : ∀ p ∈ tom, p.2 < g1.re := fun p hp => by have := ht p hp; omega
        obtain ⟨⟨b1, b2, b3, b4⟩, l2, w2, n2, m2, c2, d2, k2, u2⟩ :=
          softCons_cold tom t _ _ g1 g2 wt ot rt e2 hnt1 ht1
        obtain ⟨_, rh1, _⟩ := softConsM_static tom h _ _ g g1 wh oh rh e1 hnh ht
        obtain ⟨_, rt1, _⟩ := softConsM_static tom t _ _ g1 g2 wt ot rt e2 hnt1 ht1
        have S1 : ∀ x, ConsS tom h (Hoon.pegF axe 2) wh x → ConsS tom (Need.pair h t) axe (wh ++ wt) x := by
          rintro x (c | c | ⟨w, hw, c⟩)
          · exact Or.inl c
          · exact Or.inr (Or.inl (nonTop_pair.2 ⟨hl, Or.inl c⟩))
          · exact Or.inr (Or.inr ⟨w, List.mem_append_left _ hw, c⟩)
        have S2 : ∀ x, ConsS tom t (Hoon.pegF axe 3) wt x → ConsS tom (Need.pair h t) axe (wh ++ wt) x := by
          rintro x (c | c | ⟨w, hw, c⟩)
          · exact Or.inl c
          · exact Or.inr (Or.inl (nonTop_pair.2 ⟨hl, Or.inr c⟩))
          · exact Or.inr (Or.inr ⟨w, List.mem_append_right _ hw, c⟩)
        have hlast : ∀ x, x ∈ [Pole.con rh rt g2.re].filterMap aliasDst → x = g2.re := by
          intro x hx
          have hx : x ∈ [g2.re] := hx
          exact List.mem_singleton.1 hx
        refine ⟨⟨by show g2.bo = g.bo; rw [b1, a1], by show g2.blocks = g.blocks; rw [b2, a2],
            by show g2.cond = g.cond; rw [b3, a3], by show g2.drop = g.drop; rw [b4, a4]⟩,
          by show g.re ≤ g2.re + 1; omega, fun w hw => ?_, ?_, ?_, fun w hw hd => ?_, fun x hx => ?_, ?_, ?_⟩
        · rcases List.mem_append.1 hw with hw | hw
          · obtain ⟨p1, p2, p3, p4⟩ := w1 w hw
            exact ⟨p1, p2, p3, by show _ < g2.re + 1; omega⟩
          · obtain ⟨p1, p2, p3, p4⟩ := w2 w hw
            exact ⟨p1, p2, by omega, by show _ < g2.re + 1; omega⟩
        · rw [List.map_append]
          refine nodup_app n1 n2 fun a ha hb => ?_
          obtain ⟨w, hw, e⟩ := List.mem_map.1 ha
          obtain ⟨w', hw', e'⟩ := List.mem_map.1 hb
          have := (w1 w hw).2.2
          have := (w2 w' hw').2.2
          omega
        · rw [List.filterMap_append, List.filterMap_append]
          refine nodup_app (nodup_app m1 m2 fun a ha hb => ?_) (nodup_single _) fun a ha hb => ?_
          · have := d1 a ha
            have := d2 a hb
            omega
          · rw [hlast a hb] at ha
            rcases List.mem_append.1 ha with ha | ha
            · have := d1 _ ha; omega
            · have := d2 _ ha; omega
        · rw [List.filterMap_append, List.filterMap_append] at hd
          simp only [List.mem_append] at hd
          rcases List.mem_append.1 hw with hw | hw
          · have hr := (w1 w hw).2.2
            rcases hd with (hd | hd) | hd
            · exact c1 w hw hd
            · have := d2 _ hd; omega
            · have := hlast _ hd; omega
          · have hr := (w2 w hw).2.2
            rcases hd with (hd | hd) | hd
            · have := d1 _ hd; omega
            · exact c2 w hw hd
            · have := hlast _ hd; omega
        · show g.re ≤ x ∧ x < g2.re + 1
          rw [List.filterMap_append, List.filterMap_append] at hx
          simp only [List.mem_append] at hx
          rcases hx with (hx | hx) | hx
          · have := d1 x hx; omega
          · have := d2 x hx; omega
          · have := hlast x hx; omega
        · refine KonOK.append (KonOK.append (KonOK.mono S1 k1) (KonOK.mono (fun x hx => Or.inl (S2 x hx)) k2))
            ⟨fun x hx => ?_, trivial⟩
          have hx : x ∈ [rh, rt, g2.re].erase g2.re := hx
          rcases mem_erase_triple (by omega) (by omega) hx with e | e
          · rw [e]
            rcases u1 with c | c
            · exact Or.inl (S1 _ c)
            · exact Or.inr (by rw [List.filterMap_append]; exact List.mem_append_left _ c)
          · rw [e]
            rcases u2 with c | c
            · exact Or.inl (S2 _ c)
            · exact Or.inr (by rw [List.filterMap_append]; exact List.mem_append_right _ c)
        · right
          rw [List.filterMap_append]
          exact List.mem_append_right _ (List.mem_singleton.2 rfl)

#print axioms softCons_cold
#print axioms cover_nonTop

end Formalization.SkaModel.Total
