import lemmas.RunS.RunMedeSoft
import lemmas.RunS.RunBornCut
import lemmas.RunS.RunMeet

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # RUN-S: the block of a bond when a soft entry is taken apart (track RN1, Fable 5.2, 2026-12-16)

`+soft-split` (Hoon line 5356) and `+soft-into` (line 5372) retire the label of a soft entry, put the ops of
`+split-sure` or `+into-sure` in front of the body of the block of the bond of its call, and name the pieces
anew.  So at the block of the bond one state takes apart the noun of the entry (`G`), and the other takes apart
the nouns of the pieces (`G'`) and then runs the ops `K`.

This is the place of the finding F-H (SPEC-CASES-2026-12-16 section 7.5): for an entry whose need is a register
`r` the op is `con h t r` with two NEW registers, which are the needs of the pieces.  Until 2026-12-16 17:53 `RunS`
gave a noun only to the registers of the callee's need, so `h` and `t` got none and the statement below was
false.  Under repair (A) (`fillOwn` gives a noun to every register of a cut) it is proved.

1. `fill_get_own`, `fill_get_rest`: the store that the cut of the nouns of a block of a bond fills, at a register
   of one of the nouns and at a register of none.
2. `SplitRel`, `SplitCut`: the ops `K` after the cut of `G'` do what the cut of `G` does: the two cuts crash
   together and have the same tries, and on a store where the registers of the cut of `G'` hold their nouns `K`
   returns with the registers of the cut of `G` below `N` holding theirs and no other register below `N` changed.
3. `softX_respKS`: **the hooks of the two states at the block of the bond** (`Hook.RespK`), from `SplitCut`.
4. `splitCut_this`: `SplitCut` for a register: `G` is the noun `[x y]` for the need `r`, `G'` are `x` for `h`
   and `y` for `t`, and `K` is `con h t r`, the registers `h` and `t` new.  This is F-H itself.
5. `softX_respKS_this`: the hooks of the two states for that case.

Not here: the gate of `+soft-split` in the model (that the state it leaves has these nouns and ops, with the
places that `+soft-rel` gives, and that the looks of the halves are those of `+split-sure`), the cases `%pair`
(no op: the cut of a cell goes into both halves) and `%both` (`+must-at`), `+soft-into`, and the laws (SPLIT) and
(INTO).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 0. The registers, the tries and the nodes of a cut -/

theorem softCut_both_cell (sur : NeedOrd) (k : Sock) (r : Nat) (h t : Need) (a b : Noun) (node pre : Nat) :
    softCut sur k (Need.both r h t) (Noun.cell a b) node pre =
      (softCut sur k h a ((softHalves node pre).getD ((0, 1), (0, 1))).1.1
        ((softHalves node pre).getD ((0, 1), (0, 1))).1.2).bind fun x =>
        (softCut sur k t b ((softHalves node pre).getD ((0, 1), (0, 1))).2.1
          ((softHalves node pre).getD ((0, 1), (0, 1))).2.2).map fun y =>
          ⟨(r, Noun.cell a b) :: (x.own ++ y.own), x.tries ++ y.tries⟩ := rfl

/-- A failed try, as a cut makes it: an atom against a cell of the need. -/
def FailT (t : Nat × Noun × Need) : Prop := ∃ n h' t', t.2.1 = Noun.atom n ∧ t.2.2 = Need.pair h' t'

/-- What a cut is against its need: the registers that receive a noun are named in the order of the need, the
registers of the failed tries are registers of the need, every try is an atom against a cell of the need, and
when the need names no register twice no register that receives a noun is in the need of a failed try. -/
structure CutOK (ned : Need) (c : Cut) : Prop where
  sub : (c.own.map (·.1)).Sublist (flattenNeed ned)
  tries : ∀ t ∈ c.tries, ∀ r ∈ flattenNeed t.2.2, r ∈ flattenNeed ned
  fail : ∀ t ∈ c.tries, FailT t
  apart : (flattenNeed ned).Nodup → ∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2

theorem CutOK.mem {ned : Need} {c : Cut} (h : CutOK ned c) {o : Nat × Noun} (ho : o ∈ c.own) :
    o.1 ∈ flattenNeed ned := h.sub.subset (List.mem_map_of_mem ho)

theorem CutOK.nodup {ned : Need} {c : Cut} (h : CutOK ned c) (hnd : (flattenNeed ned).Nodup) :
    (c.own.map (·.1)).Nodup := h.sub.nodup hnd

/-- Two cuts side by side. -/
theorem CutOK.pair {p q : Need} {x y : Cut} (hx : CutOK p x) (hy : CutOK q y) :
    CutOK (Need.pair p q) ⟨x.own ++ y.own, x.tries ++ y.tries⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [List.map_append, flattenNeed]
    exact hx.sub.append hy.sub
  · intro t ht r hr
    simp only [flattenNeed, List.mem_append] at ht ⊢
    rcases ht with ht | ht
    · exact Or.inl (hx.tries t ht r hr)
    · exact Or.inr (hy.tries t ht r hr)
  · intro t ht
    rcases List.mem_append.1 ht with ht | ht
    · exact hx.fail t ht
    · exact hy.fail t ht
  · intro hnd o ho t ht hin
    simp only [flattenNeed] at hnd
    obtain ⟨n1, n2, hd⟩ := List.nodup_append.1 hnd
    simp only [List.mem_append] at ho ht
    rcases ho with ho | ho <;> rcases ht with ht | ht
    · exact hx.apart n1 o ho t ht hin
    · exact hd _ (hx.mem ho) _ (hy.tries t ht _ hin) rfl
    · exact hd _ (hx.tries t ht _ hin) _ (hy.mem ho) rfl
    · exact hy.apart n2 o ho t ht hin

theorem softCut_ok (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c → CutOK ned c
  | Need.none, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨List.Sublist.refl _, fun _ ht => (by cases ht), fun _ ht => (by cases ht), fun _ _ ho => (by cases ho)⟩
  | Need.lax _ _ _ _, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨List.nil_sublist _, fun _ ht => (by cases ht), fun _ ht => (by cases ht), fun _ _ ho => (by cases ho)⟩
  | Need.this r, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨List.Sublist.refl _, fun _ ht => (by cases ht), fun _ ht => (by cases ht),
      fun _ _ _ _ ht => (by cases ht)⟩
  | Need.pair hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      exact ⟨List.nil_sublist _, fun t ht r hr => (by rw [List.mem_singleton.1 ht] at hr; exact hr),
        fun t ht => (by rw [List.mem_singleton.1 ht]; exact ⟨n, hh, tt, rfl, rfl⟩), fun _ _ ho => (by cases ho)⟩
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h => by
    rw [softCut_pair_cell] at h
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
        exact (softCut_ok sur k hh a _ _ x hx).pair (softCut_ok sur k tt b _ _ y hy)
  | Need.both rr hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · simp only [Option.some.injEq] at h; subst h
      refine ⟨?_, fun t ht r hr => ?_, fun t ht => ?_, fun hnd o ho t ht hin => ?_⟩
      · simp only [List.map_cons, List.map_nil, flattenNeed]
        exact List.Sublist.cons_cons _ (List.nil_sublist _)
      · rw [List.mem_singleton.1 ht] at hr
        simp only [flattenNeed, List.mem_cons, List.mem_append] at hr ⊢
        exact Or.inr hr
      · rw [List.mem_singleton.1 ht]; exact ⟨n, hh, tt, rfl, rfl⟩
      · rw [List.mem_singleton.1 ho, List.mem_singleton.1 ht] at hin
        simp only [flattenNeed] at hnd hin
        exact (List.nodup_cons.1 hnd).1 hin
    · cases h
  | Need.both rr hh tt, Noun.cell a b, node, pre, c, h => by
    rw [softCut_both_cell] at h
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
        have P := (softCut_ok sur k hh a _ _ x hx).pair (softCut_ok sur k tt b _ _ y hy)
        refine ⟨?_, fun t ht r hr => ?_, P.fail, fun hnd o ho t ht hin => ?_⟩
        · simp only [List.map_cons, flattenNeed]
          exact List.Sublist.cons_cons _ P.sub
        · simp only [flattenNeed, List.mem_cons]
          exact Or.inr (P.tries t ht r hr)
        · simp only [flattenNeed] at hnd
          obtain ⟨hr1, hnd'⟩ := List.nodup_cons.1 hnd
          rcases List.mem_cons.1 ho with rfl | ho
          · exact hr1 (P.tries t ht _ hin)
          · exact P.apart hnd' o ho t ht hin

/-- Every try of the cut of a list of nouns is an atom against a cell of a need. -/
theorem cutAll_fail {sur : NeedOrd} {k : Sock} {ts : List Taken} {c : Cut} (h : cutAll sur k ts = some c) :
    ∀ t ∈ c.tries, FailT t := by
  unfold cutAll at h
  cases hm : ts.mapM (cutOne sur k) with
  | none => rw [hm] at h; cases h
  | some cs =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    intro t ht
    simp only [List.mem_flatMap] at ht
    obtain ⟨c0, hc0, ht⟩ := ht
    obtain ⟨tk, _, hcut⟩ := mapM_mem hm c0 hc0
    unfold cutOne at hcut
    split at hcut
    · exact (softCut_ok sur k _ _ _ _ c0 hcut).fail t ht
    · cases hcut

/-- **The store after failed tries**: a register of the need of a try holds 0, any other is as it was.  So the
order of the tries does not matter. -/
theorem fillTries_fail : ∀ (T : List (Nat × Noun × Need)) (m : Regs) (x : Nat), (∀ t ∈ T, FailT t) →
    HoonMap.get (fillTries T m) x =
      if ∃ t ∈ T, x ∈ flattenNeed t.2.2 then some (some (A 0)) else HoonMap.get m x
  | [], m, x, _ => by simp [fillTries]
  | t :: T, m, x, h => by
    rw [fillTries_cons, fillTries_fail T _ x (fun t' ht' => h t' (List.mem_cons_of_mem _ ht'))]
    obtain ⟨n, h', t', e1, e2⟩ := h t (List.mem_cons_self ..)
    have hs : tryStep t m = rests (fun _ => A 0) (flattenNeed t.2.2) m := by
      unfold tryStep
      rw [e1, e2]
      rfl
    by_cases hT : ∃ t' ∈ T, x ∈ flattenNeed t'.2.2
    · obtain ⟨t0, ht0, hx0⟩ := hT
      rw [if_pos ⟨t0, ht0, hx0⟩, if_pos ⟨t0, List.mem_cons_of_mem _ ht0, hx0⟩]
    · rw [if_neg hT, hs]
      by_cases hx : x ∈ flattenNeed t.2.2
      · rw [rests_get_mem _ _ _ _ hx, if_pos ⟨t, List.mem_cons_self .., hx⟩]
      · rw [rests_get _ _ _ _ hx, if_neg]
        rintro ⟨t0, ht0, hx0⟩
        rcases List.mem_cons.1 ht0 with rfl | ht0
        · exact hx hx0
        · exact hT ⟨t0, ht0, hx0⟩

theorem fillTries_perm {T T' : List (Nat × Noun × Need)} (hp : T'.Perm T) (hf : ∀ t ∈ T, FailT t) (m : Regs)
    (x : Nat) : HoonMap.get (fillTries T' m) x = HoonMap.get (fillTries T m) x := by
  rw [fillTries_fail T' m x (fun t ht => hf t (hp.mem_iff.1 ht)), fillTries_fail T m x hf]
  by_cases h : ∃ t ∈ T, x ∈ flattenNeed t.2.2
  · obtain ⟨t, ht, hx⟩ := h
    rw [if_pos ⟨t, hp.mem_iff.2 ht, hx⟩, if_pos ⟨t, ht, hx⟩]
  · rw [if_neg (fun ⟨t, ht, hx⟩ => h ⟨t, hp.mem_iff.1 ht, hx⟩), if_neg h]

/-- With different keys, a pair is looked up exactly when it is in the list. -/
theorem lookup_iff_mem : ∀ (l : List (Nat × Noun)), (l.map (·.1)).Nodup → ∀ (a : Nat) (b : Noun),
    l.lookup a = some b ↔ (a, b) ∈ l
  | [], _, a, b => by simp
  | (a', b') :: l, hnd, a, b => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hnd
    by_cases e : a = a'
    · subst e
      simp only [List.lookup, beq_self_eq_true, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      constructor
      · intro h; exact Or.inl h.symm
      · rintro (h | h)
        · exact h.symm
        · exact absurd (List.mem_map_of_mem (f := (·.1)) h) h1
    · have hb : (a == a') = false := by simpa using e
      simp only [List.lookup, hb, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]
      exact lookup_iff_mem l h2 a b

/-- With different keys, the order of the list does not matter to a lookup. -/
theorem lookup_perm {l l' : List (Nat × Noun)} (hp : l'.Perm l) (hnd : (l.map (·.1)).Nodup) (a : Nat) :
    l'.lookup a = l.lookup a := by
  have hnd' : (l'.map (·.1)).Nodup := (hp.map _).nodup_iff.2 hnd
  apply Option.ext
  intro b
  rw [lookup_iff_mem l' hnd', lookup_iff_mem l hnd, hp.mem_iff]

theorem subjectOf_congr {tom tom' : List (Nat × Noun)} (h : ∀ a, tom'.lookup a = tom.lookup a) (m : Regs) :
    ∀ (ned : Need) (axe : Nat) (k : Sock), subjectOf tom' m ned axe k = subjectOf tom m ned axe k
  | Need.none, axe, k => by unfold subjectOf; rw [h axe]
  | Need.lax _ _ _ _, axe, k => by unfold subjectOf; rw [h axe]
  | Need.this r, axe, k => by unfold subjectOf; rw [h axe]
  | Need.both r _ _, axe, k => by unfold subjectOf; rw [h axe]
  | Need.pair hh tt, axe, k => by
    unfold subjectOf
    rw [h axe]
    dsimp only
    rw [subjectOf_congr h m hh _ _, subjectOf_congr h m tt _ _]

theorem jumpTom_congr (O : Oracle σ) (scry : Noun) (e : SoftCall) (st : σ) (m : Regs) (tr : Trace)
    {tom tom' : List (Nat × Noun)} (h : ∀ a, tom'.lookup a = tom.lookup a) (hn : tom' = [] ↔ tom = []) :
    jumpTom O scry e st m tr tom' = jumpTom O scry e st m tr tom := by
  unfold jumpTom
  rw [subjectOf_congr h]
  by_cases h0 : tom = []
  · rw [if_pos h0, if_pos (hn.2 h0)]
  · rw [if_neg h0, if_neg (fun h1 => h0 (hn.1 h1))]

/-- The nodes of the two halves of a place: both none of the callee's, the two nodes below the node, or the node
on one side and none on the other. -/
theorem halves_cases (node pre : Nat) :
    (((softHalves node pre).getD ((0, 1), (0, 1))).1.1 = 0 ∧ ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 = 0) ∨
    (node ≠ 0 ∧ ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 = 2 * node + 0 ∧
      ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 = 2 * node + 1) ∨
    (node ≠ 0 ∧ ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 = node ∧
      ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 = 0) ∨
    (node ≠ 0 ∧ ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 = 0 ∧
      ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 = node) := by
  unfold softHalves
  by_cases hn : node = 0
  · rw [if_pos hn]; exact Or.inl ⟨rfl, rfl⟩
  rw [if_neg hn]
  by_cases hp1 : pre = 1
  · rw [if_pos hp1]
    exact Or.inr (Or.inl ⟨hn, pegF_two node (by omega), pegF_three node (by omega)⟩)
  rw [if_neg hp1]
  by_cases hp0 : pre = 0
  · rw [if_pos hp0]; exact Or.inl ⟨rfl, rfl⟩
  rw [if_neg hp0]
  by_cases hc : cap pre = 2
  · rw [if_pos hc]; exact Or.inr (Or.inr (Or.inl ⟨hn, rfl, rfl⟩))
  · rw [if_neg hc]; exact Or.inr (Or.inr (Or.inr ⟨hn, rfl, rfl⟩))

/-- The tries of the two halves of a cell, each at nodes under its own and different, are at nodes under the
node and different. -/
theorem nodes_halves {node pre : Nat} {X Y : List (Nat × Noun × Need)}
    (hx : (∀ t ∈ X, ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 ≠ 0 ∧
      under ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 t.1) ∧ (X.map (·.1)).Nodup)
    (hy : (∀ t ∈ Y, ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 ≠ 0 ∧
      under ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 t.1) ∧ (Y.map (·.1)).Nodup) :
    (∀ t ∈ X ++ Y, node ≠ 0 ∧ under node t.1) ∧ ((X ++ Y).map (·.1)).Nodup := by
  have nilX : ((softHalves node pre).getD ((0, 1), (0, 1))).1.1 = 0 → X = [] := fun e =>
    List.eq_nil_iff_forall_not_mem.2 fun t ht => (hx.1 t ht).1 e
  have nilY : ((softHalves node pre).getD ((0, 1), (0, 1))).2.1 = 0 → Y = [] := fun e =>
    List.eq_nil_iff_forall_not_mem.2 fun t ht => (hy.1 t ht).1 e
  rcases halves_cases node pre with ⟨e1, e2⟩ | ⟨hn, e1, e2⟩ | ⟨hn, e1, e2⟩ | ⟨hn, e1, e2⟩
  · rw [nilX e1, nilY e2]; exact ⟨fun _ ht => (by cases ht), List.nodup_nil⟩
  · rw [e1] at hx; rw [e2] at hy
    have hn1 : 1 ≤ node := by omega
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases List.mem_append.1 ht with ht | ht
      · exact ⟨hn, under_of_child hn1 (by omega) (hx.1 t ht).2⟩
      · exact ⟨hn, under_of_child hn1 (by omega) (hy.1 t ht).2⟩
    · rw [List.map_append]
      refine List.nodup_append.2 ⟨hx.2, hy.2, fun a ha b hb e => ?_⟩
      obtain ⟨t1, ht1, rfl⟩ := List.mem_map.1 ha
      obtain ⟨t2, ht2, rfl⟩ := List.mem_map.1 hb
      have h2 := (hy.1 t2 ht2).2
      rw [← e] at h2
      have := under_sib hn1 t1.1 (by omega) (by omega) (hx.1 t1 ht1).2 h2
      omega
  · rw [e1] at hx
    rw [nilY e2, List.append_nil]
    exact ⟨fun t ht => ⟨hn, (hx.1 t ht).2⟩, hx.2⟩
  · rw [e2] at hy
    rw [nilX e1, List.nil_append]
    exact ⟨fun t ht => ⟨hn, (hy.1 t ht).2⟩, hy.2⟩

/-- **The failed tries of one cut are at different nodes**, all under the node of the noun. -/
theorem softCut_nodes (sur : NeedOrd) (k : Sock) : ∀ (ned : Need) (v : Noun) (node pre : Nat) (c : Cut),
    softCut sur k ned v node pre = some c →
      (∀ t ∈ c.tries, node ≠ 0 ∧ under node t.1) ∧ (c.tries.map (·.1)).Nodup
  | Need.none, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨fun _ ht => (by cases ht), List.nodup_nil⟩
  | Need.lax _ _ _ _, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨fun _ ht => (by cases ht), List.nodup_nil⟩
  | Need.this r, v, node, pre, c, h => by
    simp only [softCut, Option.some.injEq] at h; subst h
    exact ⟨fun _ ht => (by cases ht), List.nodup_nil⟩
  | Need.pair hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨fun t ht => (by rw [List.mem_singleton.1 ht]; exact ⟨hc.1, under_refl _⟩), by simp⟩
    · cases h
  | Need.pair hh tt, Noun.cell a b, node, pre, c, h => by
    rw [softCut_pair_cell] at h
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
        exact nodes_halves (softCut_nodes sur k hh a _ _ x hx) (softCut_nodes sur k tt b _ _ y hy)
  | Need.both rr hh tt, Noun.atom n, node, pre, c, h => by
    unfold softCut at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h; subst h
      exact ⟨fun t ht => (by rw [List.mem_singleton.1 ht]; exact ⟨hc.1, under_refl _⟩), by simp⟩
    · cases h
  | Need.both rr hh tt, Noun.cell a b, node, pre, c, h => by
    rw [softCut_both_cell] at h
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
        exact nodes_halves (softCut_nodes sur k hh a _ _ x hx) (softCut_nodes sur k tt b _ _ y hy)

/-! ## 1. The store that a cut fills -/

/-- A register of the cut `OG`, named once in it, in no later cut and in no try, holds its noun. -/
theorem fill_get_own (O1 OG O2 : List (Nat × Noun)) (T : List (Nat × Noun × Need)) (m : Regs) (y : Nat × Noun)
    (hy : y ∈ OG) (hnd : (OG.map (·.1)).Nodup) (h2 : ∀ z ∈ O2, z.1 ≠ y.1)
    (ht : ∀ t ∈ T, y.1 ∉ flattenNeed t.2.2) :
    HoonMap.get (fillTries T (fillOwn (O1 ++ (OG ++ O2)) m)) y.1 = some (some y.2) := by
  rw [fillTries_get_out T _ y.1 ht, fillOwn_append, fillOwn_append, fillOwn_get_out O2 _ y.1 h2]
  exact fillOwn_get_mem OG _ y hy hnd

/-- At a register below `N` that neither `OG` nor `OG'` names, the stores that two cuts fill are the same when
the cuts differ in `OG` and `OG'` only and the stores before agree below `N`. -/
theorem fill_get_rest {N : Nat} (O1 OG OG' O2 : List (Nat × Noun)) (T : List (Nat × Noun × Need)) {m m' : Regs}
    (hA : Agree N m m') (x : Nat) (hx : x < N) (h : ∀ y ∈ OG, y.1 ≠ x) (h' : ∀ y ∈ OG', y.1 ≠ x) :
    HoonMap.get (fillTries T (fillOwn (O1 ++ (OG' ++ O2)) m')) x =
      HoonMap.get (fillTries T (fillOwn (O1 ++ (OG ++ O2)) m)) x := by
  have e1 : ∀ (OX : List (Nat × Noun)) (m0 : Regs), (∀ y ∈ OX, y.1 ≠ x) →
      HoonMap.get (fillTries T (fillOwn (O1 ++ (OX ++ O2)) m0)) x =
        HoonMap.get (fillTries T (fillOwn (O1 ++ O2) m0)) x := by
    intro OX m0 hX
    refine (fillTries_loc T).loc _ _ x ?_
    rw [fillOwn_append, fillOwn_append, fillOwn_append]
    exact (fillOwn_loc O2).loc _ _ x (fillOwn_get_out OX _ x hX)
  rw [e1 OG' m' h', e1 OG m h]
  exact fillTries_agree _ _ _ (fillOwn_agree _ _ _ hA) x hx

/-! ## 2. Ops after the cut of the pieces that do what the cut of the whole does -/

/-- Two cuts, of the whole (`c`) and of its pieces (`c'`), and the ops `K`: both crash, or they have the same
tries, IN ANY ORDER (`+soft-into` hands the piece of the new part back first, so its tries come first: harness
H17, row `igCut`, 2026-12-16), the tries of `c` are at different nodes, each cut names its registers once and
none of them in a try, a register of `c'` below `N` is one of `c`, and
on a store that meets `P` where the registers of `c'` hold their nouns the ops return, with a store that meets
`P`, where the registers of `c` below `N` hold their nouns and no other register below `N` has changed. -/
def SplitRel (O : Oracle σ) (scry : Noun) (N : Nat) (P : Regs → Prop) (K : List Pole) :
    Option Cut → Option Cut → Prop
  | Option.none, Option.none => True
  | some c, some c' => c'.tries.Perm c.tries ∧ (c.tries.map (·.1)).Nodup ∧
      (c.own.map (·.1)).Nodup ∧ (c'.own.map (·.1)).Nodup ∧
      (∀ o ∈ c.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2) ∧
      (∀ o ∈ c'.own, ∀ t ∈ c.tries, o.1 ∉ flattenNeed t.2.2) ∧
      (∀ y ∈ c'.own, y.1 < N → ∃ z ∈ c.own, z.1 = y.1) ∧
      ∀ (st : σ) (tr : Trace) (m' : Regs), P m' → (∀ y ∈ c'.own, HoonMap.get m' y.1 = some (some y.2)) →
        ∃ m3' u, runOps O scry st m' tr K = some (Tone.zero u, m3', tr, st) ∧ P m3' ∧
          (∀ y ∈ c.own, y.1 < N → HoonMap.get m3' y.1 = some (some y.2)) ∧
          ∀ x, x < N → (∀ y ∈ c.own, y.1 ≠ x) → HoonMap.get m3' x = HoonMap.get m' x
  | _, _ => False

/-- **The ops `K` after the cut of the nouns `G'` do what the cut of the nouns `G` does.** -/
def SplitCut (O : Oracle σ) (scry : Noun) (N : Nat) (P : Regs → Prop) (sur : NeedOrd) (k : Sock) (K : List Pole)
    (G G' : List Taken) : Prop :=
  SplitRel O scry N P K (cutAll sur k G) (cutAll sur k G')

/-! ## 3. The hooks of the two states -/

set_option maxHeartbeats 800000 in
/-- **The hooks of two states at the block of the bond of a soft call that both have**, the first with the nouns
`G` in front of the other requests at its labels, the second with the nouns `G'` in their place and the ops `K`
in front of the body of the block, when `K` after the cut of `G'` does what the cut of `G` does (`SplitCut`), the
registers of `G` are below `N`, those of `G` and of `G'` are apart from those of the recorded requests and of the
other requests at the labels, and a write into a register of `G'` keeps `P`. -/
theorem softX_respKS {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall} {K : List Pole} {G G' : List Taken}
    (Rs : Option (List Taken))
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e)
    (hu : ∀ x ∈ e.req, unproxy s'.g.cond x.1 = unproxy s.g.cond x.1)
    (hp : pend s rq o = Rs.map fun R => G ++ R) (hp' : pend s' rq' o = Rs.map fun R => G' ++ R)
    (hsrc : ∀ x ∈ e.req, unproxy s.g.cond x.1 < N)
    (hned : ∀ r ∈ flattenNeed e.ned, r < N) (hpro : e.kin = 0 → e.pro < N)
    (hreq : ∀ x ∈ e.req, ∀ r ∈ flattenNeed x.2.1, r < N)
    (hpend : ∀ R, Rs = some R → ∀ t ∈ R, ∀ r ∈ flattenNeed t.ned, r < N)
    (hGN : ∀ x, TReg G x → x < N)
    (hK : SplitCut O scry N P e.sur e.b.less K G G')
    (hPw : ∀ m y v, P m → TReg G' y → P (HoonMap.put m y (some v)))
    (hGr : ∀ x, TReg G x ∨ TReg G' x → ∀ y ∈ e.req, x ∉ flattenNeed y.2.1)
    (hGp : ∀ R, Rs = some R → ∀ x, TReg G x ∨ TReg G' x → ¬ TReg R x)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.RespK O scry N P J K (softX O scry s rq) (softX O scry s' rq') o := by
  have hrec : ∀ a a', Agree N a a' → e.req.reverse.mapM (takeRec (unproxy s'.g.cond) a') =
      e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) := by
    intro a a' hA
    refine mapM_congr_mem (fun x hx => ?_)
    unfold takeRec
    rw [hu x (List.mem_reverse.1 hx), read_agree hA (hsrc x (List.mem_reverse.1 hx))]
  unfold SplitCut at hK
  constructor
  · intro st tr a a' hA hPa
    simp only [softX, he, he', softFill]
    rw [takenAt_eq, takenAt_eq, hrec a a' hA, hp, hp']
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases Rs with
      | none => trivial
      | some R =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, cutAll_append]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcG : cutAll e.sur e.b.less G with
          | none =>
            rw [hcG] at hK
            cases hcG' : cutAll e.sur e.b.less G' with
            | none => trivial
            | some _ => rw [hcG'] at hK; exact hK.elim
          | some cG =>
            rw [hcG] at hK
            cases hcG' : cutAll e.sur e.b.less G' with
            | none => rw [hcG'] at hK; exact hK.elim
            | some cG' =>
              rw [hcG'] at hK
              obtain ⟨ht, _, hndG, hndG', hotG, hotG', hlow, hsem⟩ := hK
              cases hcR : cutAll e.sur e.b.less R with
              | none => trivial
              | some cR =>
                simp only [Option.map_some, Option.bind_some]
                -- the tries of the two sides are the same in another order, and every one has failed
                have hTP : (cA.tries ++ (cG'.tries ++ cR.tries)).Perm (cA.tries ++ (cG.tries ++ cR.tries)) :=
                  (ht.append_right _).append_left _
                have hTF : ∀ t ∈ cA.tries ++ (cG.tries ++ cR.tries), FailT t := by
                  intro t htt
                  rcases List.mem_append.1 htt with htt | htt
                  · exact cutAll_fail hcA t htt
                  · rcases List.mem_append.1 htt with htt | htt
                    · exact cutAll_fail hcG t htt
                    · exact cutAll_fail hcR t htt
                have hAr : ∀ x, TReg A1 x → x < N ∧ ¬ TReg G x ∧ ¬ TReg G' x := by
                  intro x ⟨t, htt, hx⟩
                  obtain ⟨y, hy, hn⟩ := takeRec_regs hA1 t htt
                  rw [hn] at hx
                  exact ⟨hreq y (List.mem_reverse.1 hy) x hx,
                    fun hg => hGr x (Or.inl hg) y (List.mem_reverse.1 hy) hx,
                    fun hg => hGr x (Or.inr hg) y (List.mem_reverse.1 hy) hx⟩
                have hRr : ∀ x, TReg R x → x < N ∧ ¬ TReg G x ∧ ¬ TReg G' x := by
                  intro x ⟨t, htt, hx⟩
                  exact ⟨hpend R rfl t htt x hx, fun hg => hGp R rfl x (Or.inl hg) ⟨t, htt, hx⟩,
                    fun hg => hGp R rfl x (Or.inr hg) ⟨t, htt, hx⟩⟩
                -- a register of the tries of the two sides
                have hT : ∀ t ∈ cA.tries ++ (cG.tries ++ cR.tries), ∀ r ∈ flattenNeed t.2.2,
                    r < N ∧ (TReg A1 r ∨ TReg R r ∨ t ∈ cG.tries) := by
                  intro t htt r hr
                  rcases List.mem_append.1 htt with htt | htt
                  · have := cutAll_regs hcA t htt r hr
                    exact ⟨(hAr r this).1, Or.inl this⟩
                  · rcases List.mem_append.1 htt with htt | htt
                    · exact ⟨hGN r (cutAll_regs hcG t htt r hr), Or.inr (Or.inr htt)⟩
                    · have := cutAll_regs hcR t htt r hr
                      exact ⟨(hRr r this).1, Or.inr (Or.inl this)⟩
                -- the code side's store after the cut: the registers of the pieces hold their nouns
                have hF1 : ∀ y ∈ cG'.own, HoonMap.get (fillTries (cA.tries ++ (cG'.tries ++ cR.tries))
                    (fillOwn (cA.own ++ (cG'.own ++ cR.own)) a')) y.1 = some (some y.2) := by
                  intro y hy
                  rw [fillTries_perm hTP hTF]
                  have hyG : TReg G' y.1 := cutAll_own_regs hcG' y hy
                  refine fill_get_own _ _ _ _ a' y hy hndG' (fun z hz e => ?_) (fun t htt hin => ?_)
                  · exact (hRr z.1 (cutAll_own_regs hcR z hz)).2.2 (e ▸ hyG)
                  · rcases (hT t htt y.1 hin).2 with h1 | h1 | h1
                    · exact (hAr _ h1).2.2 hyG
                    · exact (hRr _ h1).2.2 hyG
                    · exact hotG' y hy t h1 hin
                have hPm : P (fillTries (cA.tries ++ (cG'.tries ++ cR.tries))
                    (fillOwn (cA.own ++ (cG'.own ++ cR.own)) a')) := by
                  refine hP _ _ ?_ (fillTries_above _ _ (fun t htt r hr => (hT t (hTP.mem_iff.1 htt) r hr).1))
                  refine fillOwn_keeps (D := fun y => y < N ∨ TReg G' y) (fun m y v hm hy => ?_) _ a'
                    (fun y hy => ?_) hPa
                  · rcases hy with hy | hy
                    · exact hP _ _ hm (Above.put N m y _ hy)
                    · exact hPw m y v hm hy
                  · rcases List.mem_append.1 hy with hy | hy
                    · exact Or.inl (hAr _ (cutAll_own_regs hcA y hy)).1
                    · rcases List.mem_append.1 hy with hy | hy
                      · exact Or.inr (cutAll_own_regs hcG' y hy)
                      · exact Or.inl (hRr _ (cutAll_own_regs hcR y hy)).1
                obtain ⟨m3', u, el, hP3, hown, hrest⟩ := hsem st tr _ hPm hF1
                refine ⟨m3', u, el, ?_, hP3⟩
                intro x hx
                by_cases hx' : ∃ y ∈ cG.own, y.1 = x
                · obtain ⟨y, hy, rfl⟩ := hx'
                  have hyG : TReg G y.1 := cutAll_own_regs hcG y hy
                  rw [hown y hy hx]
                  symm
                  refine fill_get_own _ _ _ _ a y hy hndG (fun z hz e => ?_) (fun t htt hin => ?_)
                  · exact (hRr z.1 (cutAll_own_regs hcR z hz)).2.1 (e ▸ hyG)
                  · rcases (hT t htt y.1 hin).2 with h1 | h1 | h1
                    · exact (hAr _ h1).2.1 hyG
                    · exact (hRr _ h1).2.1 hyG
                    · exact hotG y hy t h1 hin
                · have hne : ∀ y ∈ cG.own, y.1 ≠ x := fun y hy e => hx' ⟨y, hy, e⟩
                  have hne' : ∀ y ∈ cG'.own, y.1 ≠ x := fun y hy e => by
                    obtain ⟨z, hz, e'⟩ := hlow y hy (e ▸ hx)
                    exact hne z hz (e'.trans e)
                  rw [hrest x hx hne, fillTries_perm hTP hTF]
                  exact fill_get_rest _ _ _ _ _ hA x hx hne hne'
  · intro st tr a a' hA hPa
    simp only [softX, he, he']
    rw [softJump_eq, softJump_eq, takenAt_eq, takenAt_eq, hrec a a' hA, hp, hp']
    cases hA1 : e.req.reverse.mapM (takeRec (unproxy s.g.cond) a) with
    | none => trivial
    | some A1 =>
      cases Rs with
      | none => trivial
      | some R =>
        simp only [Option.map_some, Option.bind_some]
        rw [cutAll_append, cutAll_append, cutAll_append, cutAll_append]
        cases hcA : cutAll e.sur e.b.less A1 with
        | none => trivial
        | some cA =>
          cases hcG : cutAll e.sur e.b.less G with
          | none =>
            rw [hcG] at hK
            cases hcG' : cutAll e.sur e.b.less G' with
            | none => trivial
            | some _ => rw [hcG'] at hK; exact hK.elim
          | some cG =>
            rw [hcG] at hK
            cases hcG' : cutAll e.sur e.b.less G' with
            | none => rw [hcG'] at hK; exact hK.elim
            | some cG' =>
              rw [hcG'] at hK
              cases hcR : cutAll e.sur e.b.less R with
              | none => trivial
              | some cR =>
                simp only [Option.map_some, Option.bind_some]
                -- the failed tries of the two sides are looked up the same: those of `G` are at different nodes
                have hpm : (((cA.tries ++ (cG'.tries ++ cR.tries)).filter tryFails).map fun t => (t.1, t.2.1)).Perm
                    (((cA.tries ++ (cG.tries ++ cR.tries)).filter tryFails).map fun t => (t.1, t.2.1)) :=
                  ((((hK.1.append_right _).append_left _).filter _).map _)
                have hlk : ∀ x, List.lookup x
                    (((cA.tries ++ (cG'.tries ++ cR.tries)).filter tryFails).map fun t => (t.1, t.2.1)) =
                    List.lookup x
                      (((cA.tries ++ (cG.tries ++ cR.tries)).filter tryFails).map fun t => (t.1, t.2.1)) := by
                  intro x
                  simp only [List.filter_append, List.map_append, List.lookup_append]
                  rw [lookup_perm (((hK.1.filter _).map _)) ?_ x]
                  rw [List.map_map]
                  exact (List.Sublist.map _ List.filter_sublist).nodup hK.2.1
                rw [jumpTom_congr O scry e st a' tr hlk
                  ⟨fun h => (h ▸ hpm).symm.eq_nil, fun h => (h ▸ hpm).eq_nil⟩]
                exact jumpTom_rel hP O scry e hned hpro J hJ st tr a a' hA hPa _

/-! ## 4. A register taken apart: `con h t r` (finding F-H) -/

/-- **`SplitCut` for a register** (`+split-need` at `%this`, Hoon lines 6461 to 6465, through `+soft-split`, line 5356):
the whole is the noun `[x y]` for the register `r`, the pieces are `x` for `h` and `y` for `t`, the op is
`con h t r`.  The register `r` is below `N`, the registers `h` and `t` are new and differ, and the looks of the
whole are there exactly when those of the pieces are. -/
theorem splitCut_thisW {N : Nat} {P : Regs → Prop} (O : Oracle σ) (scry : Noun) (sur : NeedOrd)
    (k : Sock) (x y : Noun) (r h t : Nat) (lok lh lt : List Nat) (nd pr nh ph nt pt : Nat)
    (hr : r < N) (hh : N ≤ h) (ht : N ≤ t) (hne : h ≠ t)
    (hlok : lok.all (fun a => (slot? a (Noun.cell x y)).isSome) =
      (lh.all (fun a => (slot? a x).isSome) && lt.all (fun a => (slot? a y).isSome)))
    (hW : ∀ (m : Regs) (v : Noun), P m → P (HoonMap.put m r (some v))) :
    SplitCut O scry N P sur k [Pole.con h t r] [⟨Noun.cell x y, Need.this r, lok, nd, pr⟩]
      [⟨x, Need.this h, lh, nh, ph⟩, ⟨y, Need.this t, lt, nt, pt⟩] := by
  unfold SplitCut
  have e2 : cutAll sur k [⟨x, Need.this h, lh, nh, ph⟩, ⟨y, Need.this t, lt, nt, pt⟩] =
      (cutAll sur k [⟨x, Need.this h, lh, nh, ph⟩]).bind fun a =>
        (cutAll sur k [⟨y, Need.this t, lt, nt, pt⟩]).map fun b => ⟨a.own ++ b.own, a.tries ++ b.tries⟩ :=
    cutAll_append sur k [_] [_]
  rw [e2, cutAll_one, cutAll_one, cutAll_one]
  simp only [cutOne, softCut, hlok]
  cases h1 : lh.all (fun a => (slot? a x).isSome) with
  | false => simp [SplitRel]
  | true =>
    cases h2 : lt.all (fun a => (slot? a y).isSome) with
    | false => simp [SplitRel]
    | true =>
      simp only [Bool.and_self, if_true, Option.map_some, Option.bind_some, List.append_nil, List.nil_append,
        List.cons_append, SplitRel]
      refine ⟨List.Perm.refl _, List.nodup_nil, by simp, by simp [hne], fun _ _ _ ht' => (by cases ht'),
        fun _ _ _ ht' => (by cases ht'), ?_, ?_⟩
      · intro z hz hlt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact absurd hlt (Nat.not_lt.2 hh)
        · exact absurd hlt (Nat.not_lt.2 ht)
      · intro st tr m' hPm hown
        have gh := hown (h, x) (by simp)
        have gt := hown (t, y) (by simp)
        have rh : read h m' = some x := by simp only [read, gh]
        have rt : read t m' = some y := by simp only [read, gt]
        refine ⟨HoonMap.put m' r (some (Noun.cell x y)), A 0, runOps_con O scry st tr h t r m' x y rh rt,
          hW _ _ hPm, ?_, ?_⟩
        · intro z hz _
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
          subst hz
          rw [HoonMap.get_put, if_pos rfl]
        · intro z _ hz
          rw [HoonMap.get_put, if_neg (fun e => hz (r, Noun.cell x y) (by simp) e.symm)]

/-- `splitCut_thisW` for a `P` that every write below `N` keeps.  (`splitCut_thisW` asks only that a write into
`r` keeps `P`: so it can be used at a register at or above `N`, as the steps of `+into-need` below the first
need it.) -/
theorem splitCut_this {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun) (sur : NeedOrd)
    (k : Sock) (x y : Noun) (r h t : Nat) (lok lh lt : List Nat) (nd pr nh ph nt pt : Nat)
    (hr : r < N) (hh : N ≤ h) (ht : N ≤ t) (hne : h ≠ t)
    (hlok : lok.all (fun a => (slot? a (Noun.cell x y)).isSome) =
      (lh.all (fun a => (slot? a x).isSome) && lt.all (fun a => (slot? a y).isSome))) :
    SplitCut O scry N P sur k [Pole.con h t r] [⟨Noun.cell x y, Need.this r, lok, nd, pr⟩]
      [⟨x, Need.this h, lh, nh, ph⟩, ⟨y, Need.this t, lt, nt, pt⟩] :=
  splitCut_thisW O scry sur k x y r h t lok lh lt nd pr nh ph nt pt hr hh ht hne hlok
    (fun m v hm => hP _ _ hm (Above.put N m r _ hr))

/-! ## 5. The hooks for a register taken apart -/

/-- **The hooks of two states at the block of the bond when a soft entry with a register is taken apart**: the
first state has the noun `[x y]` for the register `r` in front of the other requests at the labels of the call,
the second has `x` for `h` and `y` for `t` there and `con h t r` in front of the body of the block.  Before the
repair (A) of 2026-12-16 this was false: `h` and `t` received no noun (finding F-H). -/
theorem softX_respKS_this {N : Nat} {P : Regs → Prop} (hP : Stable N P) (O : Oracle σ) (scry : Noun)
    {s s' : GenSf TM} {rq rq' : List Req} {o : Nat} {e : SoftCall}
    (x y : Noun) (r h t : Nat) (lok lh lt : List Nat) (nd pr nh ph nt pt : Nat)
    (Rs : Option (List Taken))
    (he : HoonMap.get s.soft o = some e) (he' : HoonMap.get s'.soft o = some e)
    (hu : ∀ z ∈ e.req, unproxy s'.g.cond z.1 = unproxy s.g.cond z.1)
    (hp : pend s rq o = Rs.map fun R => [⟨Noun.cell x y, Need.this r, lok, nd, pr⟩] ++ R)
    (hp' : pend s' rq' o =
      Rs.map fun R => [⟨x, Need.this h, lh, nh, ph⟩, ⟨y, Need.this t, lt, nt, pt⟩] ++ R)
    (hsrc : ∀ z ∈ e.req, unproxy s.g.cond z.1 < N)
    (hned : ∀ z ∈ flattenNeed e.ned, z < N) (hpro : e.kin = 0 → e.pro < N)
    (hreq : ∀ z ∈ e.req, ∀ z' ∈ flattenNeed z.2.1, z' < N)
    (hpend : ∀ R, Rs = some R → ∀ z ∈ R, ∀ z' ∈ flattenNeed z.ned, z' < N)
    (hr : r < N) (hh : N ≤ h) (ht : N ≤ t) (hne : h ≠ t)
    (hlok : lok.all (fun a => (slot? a (Noun.cell x y)).isSome) =
      (lh.all (fun a => (slot? a x).isSome) && lt.all (fun a => (slot? a y).isSome)))
    (hPw : ∀ m v, P m → P (HoonMap.put m h (some v)) ∧ P (HoonMap.put m t (some v)))
    (hrr : ∀ z ∈ e.req, r ∉ flattenNeed z.2.1)
    (hrp : ∀ R, Rs = some R → ¬ TReg R r)
    (J : Jmp → Prop) (hJ : e.kin ≠ 1 → J (jmp0 e.out)) :
    Hook.RespK O scry N P J [Pole.con h t r] (softX O scry s rq) (softX O scry s' rq') o := by
  have treg : ∀ z, TReg [(⟨Noun.cell x y, Need.this r, lok, nd, pr⟩ : Taken)] z → z = r := by
    intro z ⟨q, hq, hz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    simpa [flattenNeed] using hz
  have treg' : ∀ z, TReg [(⟨x, Need.this h, lh, nh, ph⟩ : Taken), ⟨y, Need.this t, lt, nt, pt⟩] z →
      z = h ∨ z = t := by
    intro z ⟨q, hq, hz⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact Or.inl (by simpa [flattenNeed] using hz)
    · exact Or.inr (by simpa [flattenNeed] using hz)
  refine softX_respKS hP O scry Rs he he' hu hp hp' hsrc hned hpro hreq hpend
    (fun z hz => treg z hz ▸ hr)
    (splitCut_this hP O scry e.sur e.b.less x y r h t lok lh lt nd pr nh ph nt pt hr hh ht hne hlok)
    (fun m z v hm hz => ?_) (fun z hz q hq hin => ?_) (fun R hR z hz hzR => ?_) J hJ
  · rcases treg' z hz with rfl | rfl
    · exact (hPw m v hm).1
    · exact (hPw m v hm).2
  · rcases hz with hz | hz
    · exact hrr q hq (treg z hz ▸ hin)
    · have := hreq q hq z hin
      rcases treg' z hz with rfl | rfl <;> omega
  · rcases hz with hz | hz
    · exact hrp R hR (treg z hz ▸ hzR)
    · obtain ⟨q, hq, hin⟩ := hzR
      have := hpend R hR q hq z hin
      rcases treg' z hz with rfl | rfl <;> omega

end Formalization.SkaModel.RunSpec
