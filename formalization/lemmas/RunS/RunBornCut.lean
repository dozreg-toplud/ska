import lemmas.RunS.RunMonoCall
import lemmas.Exec
import lemmas.Ska.SockFacts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The cut of the noun of a soft call that is born (track RN1, Opus 5.5, 2026-12-16)

At the block of the bond of a soft call that `+soft-bond` has just made, one noun is cut: the product of the
subject part, against the need of the callee, from the node 1 of the callee's subject (the label `[o 1 1]`).
This file has what the law (BORN) of `RunBorn.lean` takes of that cut.

1. From a node, with the prefix 1, every try of the cut is an atom against a pair (`softCut_tries_atom`), so
   every try fails; a cut with no try is a noun that fits the need (`softCut_nil_fits`).
2. Each try is at the axis of its node in the noun at the node 1 (`softCut_slot`).  The registers that receive
   a noun are named once (`softCut_own_nodup`) and are not registers of a try (`softCut_own_tries`).
3. **The subject of the callee** (`subjectOf`, the meaning of `+soft-cons`) after the cut is the noun up to the
   parts where the need has nothing: `sameOn` the callee's need (`subjectOf_same`).  This is what (BLIND) of the
   oracle takes. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-! ## 1. Tries -/

/-- Every try of a cut is an atom against a pair. -/
theorem softCut_tries_atom (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c → ∀ t ∈ c.tries, ∃ n h tt, t.2.1 = Noun.atom n ∧ t.2.2 = Need.pair h tt
  | Need.none, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact fun _ ht => (by cases ht)
  | Need.lax _ _ _ _, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact fun _ ht => (by cases ht)
  | Need.this r, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact fun _ ht => (by cases ht)
  | Need.pair hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro t ht
      rw [List.mem_singleton.1 ht]
      exact ⟨n, hh, tt, rfl, rfl⟩
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact softCut_tries_atom sur k hh a _ _ x hx t ht
        · exact softCut_tries_atom sur k tt b _ _ y hy t ht
  | Need.both r hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro t ht
      rw [List.mem_singleton.1 ht]
      exact ⟨n, hh, tt, rfl, rfl⟩
    · cases h
  | Need.both r hh tt, Noun.cell a b, node, pre, c, h => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact softCut_tries_atom sur k hh a _ _ x hx t ht
        · exact softCut_tries_atom sur k tt b _ _ y hy t ht

/-- An atom against a pair is a failed try. -/
theorem tryFails_atom (z n : Nat) (h tt : Need) : tryFails (z, Noun.atom n, Need.pair h tt) = true := rfl

/-- Every try of a cut fails. -/
theorem softCut_tries_fail {sur : NeedOrd} {k : Sock} {ned : Need} {v : Noun} {node pre : Nat} {c : Cut}
    (h : softCut sur k ned v node pre = some c) : ∀ t ∈ c.tries, tryFails t = true := by
  intro t ht
  obtain ⟨n, hh, tt, e1, e2⟩ := softCut_tries_atom sur k ned v node pre c h t ht
  obtain ⟨z, u, nd⟩ := t
  simp only at e1 e2
  subst e1; subst e2
  rfl

theorem filter_tryFails {sur : NeedOrd} {k : Sock} {ned : Need} {v : Noun} {node pre : Nat} {c : Cut}
    (h : softCut sur k ned v node pre = some c) : c.tries.filter tryFails = c.tries :=
  List.filter_eq_self.2 (softCut_tries_fail h)

/-- A cut with no try is a noun that fits the need. -/
theorem softCut_nil_fits (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c → c.tries = [] → fits ned v = true
  | Need.none, _, _, _, _, _, _ => rfl
  | Need.lax _ _ _ _, _, _, _, _, _, _ => rfl
  | Need.this _, _, _, _, _, _, _ => rfl
  | Need.pair hh tt, Noun.atom n, node, pre, c, h, hn => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; cases hn
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h, hn => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have hn' : x.tries ++ y.tries = [] := hn
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hn'
        simp only [fits, softCut_nil_fits sur k hh a _ _ x hx h1, softCut_nil_fits sur k tt b _ _ y hy h2,
          Bool.and_self]
  | Need.both r hh tt, Noun.atom n, node, pre, c, h, hn => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; cases hn
    · cases h
  | Need.both r hh tt, Noun.cell a b, node, pre, c, h, hn => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have hn' : x.tries ++ y.tries = [] := hn
        obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.1 hn'
        simp only [fits, softCut_nil_fits sur k hh a _ _ x hx h1, softCut_nil_fits sur k tt b _ _ y hy h2,
          Bool.and_self]

/-! ## 2. Where the tries are, and the registers that receive a noun -/

theorem softHalves_one {node : Nat} (h : node ≠ 0) :
    (softHalves node 1).getD ((0, 1), (0, 1)) = ((2 * node, 1), (2 * node + 1, 1)) := by
  unfold softHalves
  rw [if_neg h, if_pos rfl]
  have e2 : Hoon.pegF node 2 = 2 * node := by rw [Hoon.pegF]; simp; omega
  have e3 : Hoon.pegF node 3 = 2 * node + 1 := by rw [Hoon.pegF]; simp; omega
  simp only [Option.getD_some, e2, e3]

/-- **Each try is at the axis of its node** in the noun `X` at the node 1, for a cut from a node with the prefix
1. -/
theorem softCut_slot (sur : NeedOrd) (k : Sock) (X : Noun) : ∀ (ned : Need) (v : Noun) (node : Nat) (c : Cut),
    node ≠ 0 → slot? node X = some v → softCut sur k ned v node 1 = some c →
      ∀ t ∈ c.tries, slot? t.1 X = some t.2.1
  | Need.none, v, node, c, _, _, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact fun _ ht => (by cases ht)
  | Need.lax _ _ _ _, v, node, c, _, _, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact fun _ ht => (by cases ht)
  | Need.this r, v, node, c, _, _, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact fun _ ht => (by cases ht)
  | Need.pair hh tt, Noun.atom n, node, c, _, hs, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro t ht
      rw [List.mem_singleton.1 ht]
      exact hs
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, c, hn, hs, h => by
    unfold softCut at h
    simp only [softHalves_one hn] at h
    cases hx : softCut sur k hh a (2 * node) 1 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b (2 * node + 1) 1 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact softCut_slot sur k X hh a _ x (by omega) (slot?_left hs) hx t ht
        · exact softCut_slot sur k X tt b _ y (by omega) (slot?_right hs) hy t ht
  | Need.both r hh tt, Noun.atom n, node, c, _, hs, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro t ht
      rw [List.mem_singleton.1 ht]
      exact hs
    · cases h
  | Need.both r hh tt, Noun.cell a b, node, c, hn, hs, h => by
    unfold softCut at h
    simp only [softHalves_one hn] at h
    cases hx : softCut sur k hh a (2 * node) 1 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b (2 * node + 1) 1 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        intro t ht
        rcases List.mem_append.1 ht with ht | ht
        · exact softCut_slot sur k X hh a _ x (by omega) (slot?_left hs) hx t ht
        · exact softCut_slot sur k X tt b _ y (by omega) (slot?_right hs) hy t ht

/-- The registers that receive a noun are named once, when the need names each register once. -/
theorem softCut_own_nodup (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c → (flattenNeed ned).Nodup → (c.own.map (·.1)).Nodup
  | Need.none, v, node, pre, c, h, _ => by
    simp only [softCut, Option.some.injEq] at h; subst h; exact List.nodup_nil
  | Need.lax _ _ _ _, v, node, pre, c, h, _ => by
    simp only [softCut, Option.some.injEq] at h; subst h; exact List.nodup_nil
  | Need.this r, v, node, pre, c, h, _ => by
    simp only [softCut, Option.some.injEq] at h; subst h; exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
  | Need.pair hh tt, Noun.atom n, node, pre, c, h, _ => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact List.nodup_nil
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h, hnd => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have hnd' : (flattenNeed hh ++ flattenNeed tt).Nodup := hnd
        obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
        show ((x.own ++ y.own).map (·.1)).Nodup
        rw [List.map_append]
        refine List.nodup_append.2 ⟨softCut_own_nodup sur k hh a _ _ x hx n1,
          softCut_own_nodup sur k tt b _ _ y hy n2, fun p hp q hq e => ?_⟩
        obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
        obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
        exact n3 _ ((softCut_regs sur k hh a _ _ x hx).1 p' hp') _
          ((softCut_regs sur k tt b _ _ y hy).1 q' hq') e
  | Need.both r hh tt, Noun.atom n, node, pre, c, h, _ => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩
    · cases h
  | Need.both r hh tt, Noun.cell a b, node, pre, c, h, hnd => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have hnd' : (r :: (flattenNeed hh ++ flattenNeed tt)).Nodup := hnd
        obtain ⟨hr, hnd2⟩ := List.nodup_cons.1 hnd'
        obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd2
        show (((r, Noun.cell a b) :: (x.own ++ y.own)).map (·.1)).Nodup
        rw [List.map_cons, List.map_append]
        refine List.nodup_cons.2 ⟨fun hm => ?_, List.nodup_append.2 ⟨softCut_own_nodup sur k hh a _ _ x hx n1,
          softCut_own_nodup sur k tt b _ _ y hy n2, fun p hp q hq e => ?_⟩⟩
        · rcases List.mem_append.1 hm with hm | hm
          · obtain ⟨p', hp', e⟩ := List.mem_map.1 hm
            have e' : p'.1 = r := e
            exact hr (List.mem_append_left _ (by rw [← e']; exact (softCut_regs sur k hh a _ _ x hx).1 p' hp'))
          · obtain ⟨p', hp', e⟩ := List.mem_map.1 hm
            have e' : p'.1 = r := e
            exact hr (List.mem_append_right _ (by rw [← e']; exact (softCut_regs sur k tt b _ _ y hy).1 p' hp'))
        · obtain ⟨p', hp', rfl⟩ := List.mem_map.1 hp
          obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
          exact n3 _ ((softCut_regs sur k hh a _ _ x hx).1 p' hp') _
            ((softCut_regs sur k tt b _ _ y hy).1 q' hq') e

/-- A register that receives a noun is no register of a try, when the need names each register once. -/
theorem softCut_own_tries (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c → (flattenNeed ned).Nodup →
      ∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2
  | Need.none, v, node, pre, c, h, _ => by
    simp only [softCut, Option.some.injEq] at h; subst h; exact fun _ ho => (by cases ho)
  | Need.lax _ _ _ _, v, node, pre, c, h, _ => by
    simp only [softCut, Option.some.injEq] at h; subst h; exact fun _ ho => (by cases ho)
  | Need.this r, v, node, pre, c, h, _ => by
    simp only [softCut, Option.some.injEq] at h; subst h; exact fun _ _ _ ht => (by cases ht)
  | Need.pair hh tt, Noun.atom n, node, pre, c, h, _ => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact fun _ ho => (by cases ho)
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h, hnd => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have hnd' : (flattenNeed hh ++ flattenNeed tt).Nodup := hnd
        obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd'
        intro o ho t ht hin
        rcases List.mem_append.1 ho with ho | ho <;> rcases List.mem_append.1 ht with ht | ht
        · exact softCut_own_tries sur k hh a _ _ x hx n1 o ho t ht hin
        · exact n3 _ ((softCut_regs sur k hh a _ _ x hx).1 o ho) _
            ((softCut_regs sur k tt b _ _ y hy).2 t ht _ hin) rfl
        · exact n3 _ ((softCut_regs sur k hh a _ _ x hx).2 t ht _ hin) _
            ((softCut_regs sur k tt b _ _ y hy).1 o ho) rfl
        · exact softCut_own_tries sur k tt b _ _ y hy n2 o ho t ht hin
  | Need.both r hh tt, Noun.atom n, node, pre, c, h, hnd => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      intro o ho t ht hin
      rw [List.mem_singleton.1 ho] at hin
      rw [List.mem_singleton.1 ht] at hin
      exact (List.nodup_cons.1 hnd).1 hin
    · cases h
  | Need.both r hh tt, Noun.cell a b, node, pre, c, h, hnd => by
    unfold softCut at h
    simp only at h
    cases hx : softCut sur k hh a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2 with
    | none => rw [hx] at h; cases h
    | some x =>
      cases hy : softCut sur k tt b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2 with
      | none => rw [hx, hy] at h; cases h
      | some y =>
        rw [hx, hy] at h
        simp only [Option.bind_some, Option.map_some, Option.some.injEq] at h
        subst h
        have hnd' : (r :: (flattenNeed hh ++ flattenNeed tt)).Nodup := hnd
        obtain ⟨hr, hnd2⟩ := List.nodup_cons.1 hnd'
        obtain ⟨n1, n2, n3⟩ := List.nodup_append.1 hnd2
        intro o ho t ht hin
        have htr : ∀ z ∈ flattenNeed t.2.2, z ∈ flattenNeed hh ++ flattenNeed tt := fun z hz => by
          rcases List.mem_append.1 ht with ht | ht
          · exact List.mem_append_left _ ((softCut_regs sur k hh a _ _ x hx).2 t ht z hz)
          · exact List.mem_append_right _ ((softCut_regs sur k tt b _ _ y hy).2 t ht z hz)
        rcases List.mem_cons.1 ho with rfl | ho
        · exact hr (htr _ hin)
        rcases List.mem_append.1 ho with ho | ho <;> rcases List.mem_append.1 ht with ht | ht
        · exact softCut_own_tries sur k hh a _ _ x hx n1 o ho t ht hin
        · exact n3 _ ((softCut_regs sur k hh a _ _ x hx).1 o ho) _
            ((softCut_regs sur k tt b _ _ y hy).2 t ht _ hin) rfl
        · exact n3 _ ((softCut_regs sur k hh a _ _ x hx).2 t ht _ hin) _
            ((softCut_regs sur k tt b _ _ y hy).1 o ho) rfl
        · exact softCut_own_tries sur k tt b _ _ y hy n2 o ho t ht hin

/-- A register named once in `own` holds its noun after `fillOwn`. -/
theorem fillOwn_get_mem : ∀ (own : List (Nat × Noun)) (m : Regs) (o : Nat × Noun), o ∈ own →
    (own.map (·.1)).Nodup → HoonMap.get (fillOwn own m) o.1 = some (some o.2)
  | [], _, _, ho, _ => by cases ho
  | y :: own, m, o, ho, hnd => by
    show HoonMap.get (fillOwn own (HoonMap.put m y.1 (some y.2))) o.1 = _
    obtain ⟨hy, hnd'⟩ := List.nodup_cons.1 (by simpa only [List.map_cons] using hnd)
    rcases List.mem_cons.1 ho with rfl | ho
    · rw [fillOwn_get_out own _ _ (fun z hz e => hy (List.mem_map.2 ⟨z, hz, e⟩)), HoonMap.get_put, if_pos rfl]
    · exact fillOwn_get_mem own _ o ho hnd'

/-! ## 3. The subject of the callee -/

theorem sameOn_refl : ∀ (nd : NeedOrd) (x : Noun), sameOn nd x x = true
  | NeedOrd.none, _ => rfl
  | NeedOrd.this, x => by simp [sameOn]
  | NeedOrd.pair p q, Noun.cell a b => by simp [sameOn, sameOn_refl p a, sameOn_refl q b]
  | NeedOrd.pair _ _, Noun.atom _ => by simp [sameOn]
  | NeedOrd.both p q, Noun.cell a b => by simp [sameOn, sameOn_refl p a, sameOn_refl q b]
  | NeedOrd.both _ _, Noun.atom _ => by simp [sameOn]
  | NeedOrd.lax _ _, x => by simp [sameOn]

theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] : ∀ (l : List (α × β)) (a : α) (b : β),
    l.lookup a = some b → (a, b) ∈ l
  | [], _, _, h => by cases h
  | (a', b') :: l, a, b, h => by
    by_cases e : a = a'
    · subst e
      simp only [List.lookup, beq_self_eq_true] at h
      cases h
      exact List.mem_cons_self ..
    · have : (a == a') = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (lookup_mem l a b h)

theorem lookup_ne_none {α β : Type} [BEq α] [LawfulBEq α] : ∀ (l : List (α × β)) (a : α) (b : β),
    (a, b) ∈ l → l.lookup a ≠ none
  | [], _, _, h => by cases h
  | (a', b') :: l, a, b, h => by
    by_cases e : a = a'
    · subst e
      simp [List.lookup]
    · have : (a == a') = false := by simpa using e
      simp only [List.lookup, this]
      rcases List.mem_cons.1 h with h | h
      · cases h; exact (e rfl).elim
      · exact lookup_ne_none l a b h

theorem fits_not_void {k : Sock} {v : Noun} (h : SkaModel.Fits k v) : ∃ c d, k = Sock.mk c d := by
  cases k with
  | void => exact h.elim
  | mk c d => exact ⟨c, d, rfl⟩

/-- **The subject of the callee after the cut** (`+soft-cons` as `subjectOf`) is the noun at the node up to the
parts where the need has nothing.  `X` is the noun at the node 1; `tom` holds the failed tries of the cut, each
the atom at its axis in `X`; the registers that receive a noun hold it. -/
theorem subjectOf_same (sur : NeedOrd) (k0 : Sock) (X : Noun) (tom : List (Nat × Noun)) (m : Regs)
    (htom : ∀ p ∈ tom, slot? p.1 X = some p.2) :
    ∀ (ned : Need) (v : Noun) (node : Nat) (k : Sock) (c : Cut), node ≠ 0 → slot? node X = some v →
      softCut sur k0 ned v node 1 = some c → noLax ned = true → SkaModel.Fits k v →
      (∀ t ∈ c.tries, (t.1, t.2.1) ∈ tom) → (∀ o ∈ c.own, HoonMap.get m o.1 = some (some o.2)) →
      ∃ S, subjectOf tom m ned node k = some S ∧ sameOn (needToOrd ned) v S = true := by
  have hlk : ∀ (node : Nat) (v : Noun), slot? node X = some v → ∀ u, tom.lookup node = some u → u = v := by
    intro node v hs u hu
    have := htom _ (lookup_mem tom node u hu)
    rw [hs] at this
    exact (Option.some.inj this).symm
  intro ned
  induction ned with
  | none =>
    intro v node k c _ hs _ _ hk _ _
    unfold subjectOf
    cases hl : tom.lookup node with
    | some u => exact ⟨u, rfl, rfl⟩
    | none =>
      obtain ⟨cp, d, rfl⟩ := fits_not_void hk
      exact ⟨d, rfl, rfl⟩
  | lax g r h t _ _ => intro _ _ _ _ _ _ _ hnl; exact absurd hnl (by simp [noLax])
  | this r =>
    intro v node k c _ hs hc _ _ _ hown
    simp only [softCut, Option.some.injEq] at hc
    subst hc
    unfold subjectOf
    cases hl : tom.lookup node with
    | some u => exact ⟨u, rfl, by rw [hlk node v hs u hl]; exact sameOn_refl _ _⟩
    | none =>
      have hg := hown (r, v) (List.mem_singleton_self _)
      refine ⟨v, ?_, sameOn_refl _ _⟩
      show read r m = some v
      unfold read
      rw [hg]
  | pair h t ih1 ih2 =>
    intro v node k c hn hs hc hnl hk htr hown
    have hnl' : noLax h = true ∧ noLax t = true := by simpa [noLax] using hnl
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        have hm := htr _ (List.mem_singleton_self _)
        have hl := lookup_ne_none tom node _ hm
        unfold subjectOf
        cases hl' : tom.lookup node with
        | none => exact (hl hl').elim
        | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl']; exact sameOn_refl _ _⟩
      · cases hc
    | cell a b =>
      unfold softCut at hc
      simp only [softHalves_one hn] at hc
      cases hx : softCut sur k0 h a (2 * node) 1 with
      | none => rw [hx] at hc; cases hc
      | some x =>
        cases hy : softCut sur k0 t b (2 * node + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some y =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          unfold subjectOf
          cases hl : tom.lookup node with
          | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl]; exact sameOn_refl _ _⟩
          | none =>
            simp only
            obtain ⟨Sa, ea, sa⟩ := ih1 a (2 * node) (So.hed k) x (by omega) (slot?_left hs) hx hnl'.1
              (hed_fits hk) (fun t' ht' => htr t' (List.mem_append_left _ ht'))
              (fun o ho => hown o (List.mem_append_left _ ho))
            obtain ⟨Sb, eb, sb⟩ := ih2 b (2 * node + 1) (So.tel k) y (by omega) (slot?_right hs) hy hnl'.2
              (tel_fits hk) (fun t' ht' => htr t' (List.mem_append_right _ ht'))
              (fun o ho => hown o (List.mem_append_right _ ho))
            have e2 : Hoon.pegF node 2 = 2 * node := by rw [Hoon.pegF]; simp; omega
            have e3 : Hoon.pegF node 3 = 2 * node + 1 := by rw [Hoon.pegF]; simp; omega
            rw [e2, e3, ea, eb]
            refine ⟨Noun.cell Sa Sb, rfl, ?_⟩
            simp [sameOn, needToOrd, sa, sb]
  | both r h t ih1 ih2 =>
    intro v node k c hn hs hc hnl hk htr hown
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        have hm := htr _ (List.mem_singleton_self _)
        have hl := lookup_ne_none tom node _ hm
        unfold subjectOf
        cases hl' : tom.lookup node with
        | none => exact (hl hl').elim
        | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl']; exact sameOn_refl _ _⟩
      · cases hc
    | cell a b =>
      unfold softCut at hc
      simp only [softHalves_one hn] at hc
      cases hx : softCut sur k0 h a (2 * node) 1 with
      | none => rw [hx] at hc; cases hc
      | some x =>
        cases hy : softCut sur k0 t b (2 * node + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some y =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          unfold subjectOf
          cases hl : tom.lookup node with
          | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl]; exact sameOn_refl _ _⟩
          | none =>
            have hg := hown (r, Noun.cell a b) (List.mem_cons_self ..)
            refine ⟨Noun.cell a b, ?_, sameOn_refl _ _⟩
            show read r m = some (Noun.cell a b)
            unfold read
            rw [hg]

/-- **The subject of the callee after the cut is the noun at the node rebuilt** (`Reb`, `lemmas/Run/OracleAt.lean`;
track FIN, run seven, 2026-12-20: the statement of `subjectOf_same` with `Reb` for `sameOn`, by the same
induction).  With it a try of a soft call at its birth is the clause `soft` of `OracleAt`.  `X` is the noun at the node 1; `tom` holds the failed tries of the cut, each
the atom at its axis in `X`; the registers that receive a noun hold it. -/
theorem subjectOf_reb (sur : NeedOrd) (k0 : Sock) (X : Noun) (tom : List (Nat × Noun)) (m : Regs)
    (htom : ∀ p ∈ tom, slot? p.1 X = some p.2) :
    ∀ (ned : Need) (v : Noun) (node : Nat) (k : Sock) (c : Cut), node ≠ 0 → slot? node X = some v →
      softCut sur k0 ned v node 1 = some c → noLax ned = true → SkaModel.Fits k v →
      (∀ t ∈ c.tries, (t.1, t.2.1) ∈ tom) → (∀ o ∈ c.own, HoonMap.get m o.1 = some (some o.2)) →
      ∃ S, subjectOf tom m ned node k = some S ∧ Reb (needToOrd ned) k v S := by
  have hlk : ∀ (node : Nat) (v : Noun), slot? node X = some v → ∀ u, tom.lookup node = some u → u = v := by
    intro node v hs u hu
    have := htom _ (lookup_mem tom node u hu)
    rw [hs] at this
    exact (Option.some.inj this).symm
  intro ned
  induction ned with
  | none =>
    intro v node k c _ hs _ _ hk _ _
    unfold subjectOf
    cases hl : tom.lookup node with
    | some u => exact ⟨u, rfl, Or.inl (hlk node v hs u hl)⟩
    | none =>
      obtain ⟨cp, d, rfl⟩ := fits_not_void hk
      exact ⟨d, rfl, Or.inr ⟨cp, d, rfl, rfl⟩⟩
  | lax g r h t _ _ => intro _ _ _ _ _ _ _ hnl; exact absurd hnl (by simp [noLax])
  | this r =>
    intro v node k c _ hs hc _ _ _ hown
    simp only [softCut, Option.some.injEq] at hc
    subst hc
    unfold subjectOf
    cases hl : tom.lookup node with
    | some u => exact ⟨u, rfl, by rw [hlk node v hs u hl]; exact Reb.refl _ _ _⟩
    | none =>
      have hg := hown (r, v) (List.mem_singleton_self _)
      refine ⟨v, ?_, Reb.refl _ _ _⟩
      show read r m = some v
      unfold read
      rw [hg]
  | pair h t ih1 ih2 =>
    intro v node k c hn hs hc hnl hk htr hown
    have hnl' : noLax h = true ∧ noLax t = true := by simpa [noLax] using hnl
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        have hm := htr _ (List.mem_singleton_self _)
        have hl := lookup_ne_none tom node _ hm
        unfold subjectOf
        cases hl' : tom.lookup node with
        | none => exact (hl hl').elim
        | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl']; exact Reb.refl _ _ _⟩
      · cases hc
    | cell a b =>
      unfold softCut at hc
      simp only [softHalves_one hn] at hc
      cases hx : softCut sur k0 h a (2 * node) 1 with
      | none => rw [hx] at hc; cases hc
      | some x =>
        cases hy : softCut sur k0 t b (2 * node + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some y =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          unfold subjectOf
          cases hl : tom.lookup node with
          | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl]; exact Reb.refl _ _ _⟩
          | none =>
            simp only
            obtain ⟨Sa, ea, sa⟩ := ih1 a (2 * node) (So.hed k) x (by omega) (slot?_left hs) hx hnl'.1
              (hed_fits hk) (fun t' ht' => htr t' (List.mem_append_left _ ht'))
              (fun o ho => hown o (List.mem_append_left _ ho))
            obtain ⟨Sb, eb, sb⟩ := ih2 b (2 * node + 1) (So.tel k) y (by omega) (slot?_right hs) hy hnl'.2
              (tel_fits hk) (fun t' ht' => htr t' (List.mem_append_right _ ht'))
              (fun o ho => hown o (List.mem_append_right _ ho))
            have e2 : Hoon.pegF node 2 = 2 * node := by rw [Hoon.pegF]; simp; omega
            have e3 : Hoon.pegF node 3 = 2 * node + 1 := by rw [Hoon.pegF]; simp; omega
            rw [e2, e3, ea, eb]
            exact ⟨Noun.cell Sa Sb, rfl, Or.inr ⟨Sa, Sb, rfl, sa, sb⟩⟩
  | both r h t ih1 ih2 =>
    intro v node k c hn hs hc hnl hk htr hown
    cases v with
    | atom n =>
      unfold softCut at hc
      split at hc
      · simp only [Option.some.injEq] at hc; subst hc
        have hm := htr _ (List.mem_singleton_self _)
        have hl := lookup_ne_none tom node _ hm
        unfold subjectOf
        cases hl' : tom.lookup node with
        | none => exact (hl hl').elim
        | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl']; exact Reb.refl _ _ _⟩
      · cases hc
    | cell a b =>
      unfold softCut at hc
      simp only [softHalves_one hn] at hc
      cases hx : softCut sur k0 h a (2 * node) 1 with
      | none => rw [hx] at hc; cases hc
      | some x =>
        cases hy : softCut sur k0 t b (2 * node + 1) 1 with
        | none => rw [hx, hy] at hc; cases hc
        | some y =>
          rw [hx, hy] at hc
          simp only [Option.bind_some, Option.map_some, Option.some.injEq] at hc
          subst hc
          unfold subjectOf
          cases hl : tom.lookup node with
          | some u => exact ⟨u, rfl, by rw [hlk node _ hs u hl]; exact Reb.refl _ _ _⟩
          | none =>
            have hg := hown (r, Noun.cell a b) (List.mem_cons_self ..)
            refine ⟨Noun.cell a b, ?_, Reb.refl _ _ _⟩
            show read r m = some (Noun.cell a b)
            unfold read
            rw [hg]

/-- **A cut that crashes fetches a missing cell that the callee reads first thing**: from a node with the prefix
1, the cut is `none` only at an atom against a pair at a node where `+sure-at` holds. -/
theorem softCut_none_sure (sur : NeedOrd) (k : Sock) (X : Noun) : ∀ (ned : Need) (v : Noun) (node : Nat),
    node ≠ 0 → slot? node X = some v → softCut sur k ned v node 1 = none →
      ∃ z a, sureAt z sur k = some true ∧ slot? z X = some (Noun.atom a)
  | Need.none, _, _, _, _, h => by simp [softCut] at h
  | Need.lax _ _ _ _, _, _, _, _, h => by simp [softCut] at h
  | Need.this _, _, _, _, _, h => by simp [softCut] at h
  | Need.pair hh tt, Noun.atom n, node, hn, hs, h => by
    unfold softCut at h
    split at h
    · cases h
    · rename_i hc
      refine ⟨node, n, ?_, hs⟩
      by_cases e : sureAt node sur k = some true
      · exact e
      · exact (hc ⟨hn, rfl, e⟩).elim
  | Need.pair hh tt, Noun.cell a b, node, hn, hs, h => by
    unfold softCut at h
    simp only [softHalves_one hn] at h
    cases hx : softCut sur k hh a (2 * node) 1 with
    | none => exact softCut_none_sure sur k X hh a _ (by omega) (slot?_left hs) hx
    | some x =>
      cases hy : softCut sur k tt b (2 * node + 1) 1 with
      | none => exact softCut_none_sure sur k X tt b _ (by omega) (slot?_right hs) hy
      | some y => rw [hx, hy] at h; cases h
  | Need.both r hh tt, Noun.atom n, node, hn, hs, h => by
    unfold softCut at h
    split at h
    · cases h
    · rename_i hc
      refine ⟨node, n, ?_, hs⟩
      by_cases e : sureAt node sur k = some true
      · exact e
      · exact (hc ⟨hn, rfl, e⟩).elim
  | Need.both r hh tt, Noun.cell a b, node, hn, hs, h => by
    unfold softCut at h
    simp only [softHalves_one hn] at h
    cases hx : softCut sur k hh a (2 * node) 1 with
    | none => exact softCut_none_sure sur k X hh a _ (by omega) (slot?_left hs) hx
    | some x =>
      cases hy : softCut sur k tt b (2 * node + 1) 1 with
      | none => exact softCut_none_sure sur k X tt b _ (by omega) (slot?_right hs) hy
      | some y => rw [hx, hy] at h; cases h

end Formalization.SkaModel.RunSpec
