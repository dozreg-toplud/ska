import lemmas.Glue.SoftContractFallRun
import lemmas.Ska.DefFirstRunStraight

/-! # F1, step (d): entering what `+to-straight` makes on the map path (track S8)

`toStraightF_entryU` (`Ska/CompUnproxyEntry.lean`) enters a straight whose inputs are a run of
registers (the renaming path).  The entry need `+coerce-soft` returns has fresh registers beside the
code's (`coerceSoftW`), so its inputs are in general not a run and `+to-straight` takes the map path:
`+rewrite-input` numbers the inputs `0, 1, ..` in order (`rewriteInputGo_num`), and the map path is a
renaming by its final map `G`, which names the inputs so (`mapBlocks_ren`).

* `regsAt`, `holds_of_splitAt`: registers that hold the arguments `split` takes out of a subject at the
  need's own registers hold the subject as the need asks (`holds_of_split` is the instance at a run).
* **`toStraightF_entryMap`**: `toStraightF_entryU` on the map path, for distinct inputs that are not
  proxies.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Comp

section
variable {Map : Type → Type} [HoonMap Map]

theorem nodup_flatten : ∀ (ned : Need), NDist ned → (flattenNeed ned).Nodup
  | Need.none, _ => List.nodup_nil
  | Need.this _, _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | Need.pair p q, ⟨dp, dq, d⟩ => List.nodup_append.mpr ⟨nodup_flatten p dp, nodup_flatten q dq,
      fun a ha b hb e => by subst e; exact d a ((mem_flatten p a).mp ha) ((mem_flatten q a).mp hb)⟩
  | Need.both r p q, ⟨dp, dq, d, dr1, dr2⟩ => by
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨nodup_flatten p dp, nodup_flatten q dq,
      fun a ha b hb e => by subst e; exact d a ((mem_flatten p a).mp ha) ((mem_flatten q a).mp hb)⟩⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact dr1 ((mem_flatten p r).mp hm)
    · exact dr2 ((mem_flatten q r).mp hm)

/-- The registers `rs` holding the values `vs`, in order. -/
def regsAt : List Nat → List Noun → Map (Option Noun)
  | r :: rs, v :: vs => HoonMap.put (regsAt rs vs) r (some v)
  | _, _ => HoonMap.empty

theorem get_regsAt_not : ∀ (rs : List Nat) (vs : List Noun) (r : Nat), r ∉ rs →
    HoonMap.get (regsAt (Map := Map) rs vs) r = none
  | [], _, r, _ => HoonMap.get_empty r
  | _ :: _, [], r, _ => HoonMap.get_empty r
  | a :: rs, v :: vs, r, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [regsAt, HoonMap.get_put, if_neg h.1]
    exact get_regsAt_not rs vs r h.2

theorem get_regsAt_mem : ∀ (rs : List Nat) (vs : List Noun), rs.Nodup → rs.length = vs.length →
    ∀ (i r : Nat), rs[i]? = some r → HoonMap.get (regsAt (Map := Map) rs vs) r = vs[i]?.map some
  | [], _, _, _, i, r, h => by simp at h
  | _ :: _, [], _, hl, _, _, _ => by simp at hl
  | a :: rs, v :: vs, hn, hl, i, r, h => by
    obtain ⟨hn1, hn2⟩ := List.nodup_cons.mp hn
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      simp [regsAt, HoonMap.get_put]
    | succ i =>
      simp only [List.getElem?_cons_succ] at h ⊢
      have hr : r ≠ a := fun e => by subst e; exact hn1 (List.mem_of_getElem? h)
      simp only [regsAt, HoonMap.get_put, if_neg hr]
      exact get_regsAt_mem rs vs hn2 (by simpa using hl) i r h

/-- **Registers that hold the arguments at the need's own registers hold the subject** as the need
asks (`holds_of_split`, `Ska/CompEntry.lean`, is the instance at a run of registers). -/
theorem holds_of_splitAt : ∀ (ned : Need) (s : Noun) (a : List Noun) (R : Map (Option Noun)),
    SkaModel.split (needToOrd ned) s = some a →
    a.length = (flattenNeed ned).length ∧
      ((∀ (i r : Nat), (flattenNeed ned)[i]? = some r → SkaModel.read r R = a[i]?) → HoldsN ned R s)
  | Need.none, s, a, R, h => by
    simp [needToOrd, SkaModel.split] at h; subst h; simp [flattenNeed, HoldsN]
  | Need.this r, s, a, R, h => by
    simp [needToOrd, SkaModel.split] at h; subst h
    refine ⟨rfl, fun hr => ?_⟩
    have := hr 0 r rfl; simpa [HoldsN] using this
  | Need.pair p q, s, a, R, h => by
    cases s with
    | atom _ => simp [needToOrd, SkaModel.split] at h
    | cell u v =>
      simp only [needToOrd, SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a1, h1, a2, h2, rfl⟩ := h
      obtain ⟨l1, hp⟩ := holds_of_splitAt p u a1 R h1
      obtain ⟨l2, hq⟩ := holds_of_splitAt q v a2 R h2
      refine ⟨by simp [flattenNeed, l1, l2], fun hr => ⟨hp fun i r hi => ?_, hq fun i r hi => ?_⟩⟩
      · have hlt : i < (flattenNeed p).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr i r (by simp only [flattenNeed]; rw [List.getElem?_append_left hlt]; exact hi)
        rw [this, List.getElem?_append_left (by omega)]
      · have hlt : i < (flattenNeed q).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr ((flattenNeed p).length + i) r (by
          simp only [flattenNeed]; rw [List.getElem?_append_right (by omega)]; simpa using hi)
        rw [this, List.getElem?_append_right (by omega)]; simp [l1]
  | Need.both x p q, s, a, R, h => by
    cases s with
    | atom _ => simp [needToOrd, SkaModel.split] at h
    | cell u v =>
      simp only [needToOrd, SkaModel.split, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨a1, h1, a2, h2, rfl⟩ := h
      obtain ⟨l1, hp⟩ := holds_of_splitAt p u a1 R h1
      obtain ⟨l2, hq⟩ := holds_of_splitAt q v a2 R h2
      refine ⟨by simp [flattenNeed, l1, l2], fun hr => ⟨by simpa using hr 0 x rfl, hp fun i r hi => ?_,
        hq fun i r hi => ?_⟩⟩
      · have hlt : i < (flattenNeed p).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr (i + 1) r (by
          simp only [flattenNeed, List.getElem?_cons_succ]; rw [List.getElem?_append_left hlt]; exact hi)
        rw [this, List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
      · have hlt : i < (flattenNeed q).length := (List.getElem?_eq_some_iff.mp hi).1
        have := hr ((flattenNeed p).length + i + 1) r (by
          simp only [flattenNeed, List.getElem?_cons_succ]; rw [List.getElem?_append_right (by omega)]
          simpa using hi)
        rw [this, List.getElem?_cons_succ, List.getElem?_append_right (by omega)]; simp [l1]

/-- **`+rewrite-input` numbers the inputs in order** (map path, inputs distinct, not proxies, not
numbered yet): input `i` gets `st.1 + i`; nothing else changes. -/
theorem rewriteInputGo_num {cond : Map (Nat × List Nat)} {proxies : Bool} {ren : Nat → Nat} :
    ∀ (ned : Need) (st st' : Nat × Map Nat) (x : NeedOrd),
    rewriteInputGo (rer cond proxies false ren) ned st = some (x, st') → NDist ned →
    (∀ y, NMem ned y → HoonMap.get cond y = none) → (∀ y, NMem ned y → HoonMap.get st.2 y = none) →
    st'.1 = st.1 + (flattenNeed ned).length ∧
    (∀ (i r : Nat), (flattenNeed ned)[i]? = some r → HoonMap.get st'.2 r = some (st.1 + i)) ∧
    (∀ a, ¬ NMem ned a → HoonMap.get st'.2 a = HoonMap.get st.2 a)
  | Need.none, st, st', x, h, _, _, _ => by
    simp only [rewriteInputGo, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact ⟨by simp [flattenNeed], fun i r h => by simp [flattenNeed] at h, fun _ _ => rfl⟩
  | Need.this r, st, st', x, h, _, hc, hs => by
    have hu : (if proxies then unproxy cond r else r) = r := by
      split <;> simp [unproxy_none (hc r rfl)]
    simp only [rewriteInputGo, bind, StateT.bind, pure, StateT.pure, rer, hu, Bool.false_eq_true, if_false,
      hs r rfl, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨by simp [flattenNeed], fun i r' hi => ?_, fun a ha => ?_⟩
    · simp only [flattenNeed] at hi
      cases i with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; simp [HoonMap.get_put]
      | succ i => simp at hi
    · simp only [NMem] at ha; simp [HoonMap.get_put, ha]
  | Need.pair p q, st, st', x, h, ⟨dp, dq, d⟩, hc, hs => by
    simp only [rewriteInputGo, bind, StateT.bind, pure, StateT.pure] at h
    obtain ⟨⟨x1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    obtain ⟨e1, n1, f1⟩ := rewriteInputGo_num p st st1 x1 h1 dp (fun y hy => hc y (Or.inl hy))
      (fun y hy => hs y (Or.inl hy))
    obtain ⟨e2, n2, f2⟩ := rewriteInputGo_num q st1 st2 x2 h2 dq (fun y hy => hc y (Or.inr hy))
      (fun y hy => by rw [f1 y (fun hp => d y hp hy)]; exact hs y (Or.inr hy))
    refine ⟨by simp [flattenNeed, e2, e1]; omega, fun i r hi => ?_, fun a ha => ?_⟩
    · simp only [flattenNeed] at hi
      by_cases hl : i < (flattenNeed p).length
      · rw [List.getElem?_append_left hl] at hi
        have hm : NMem p r := (mem_flatten p r).mp (List.mem_of_getElem? hi)
        rw [f2 r (d r hm), n1 i r hi]
      · rw [List.getElem?_append_right (by omega)] at hi
        rw [n2 _ r hi, e1]; congr 1; omega
    · simp only [NMem, not_or] at ha
      rw [f2 a ha.2, f1 a ha.1]
  | Need.both r p q, st, st', x, h, ⟨dp, dq, d, dr1, dr2⟩, hc, hs => by
    have hu : (if proxies then unproxy cond r else r) = r := by
      split <;> simp [unproxy_none (hc r (Or.inl rfl))]
    simp only [rewriteInputGo, bind, StateT.bind, pure, StateT.pure, rer, hu, Bool.false_eq_true, if_false,
      hs r (Or.inl rfl), Option.bind_some] at h
    obtain ⟨⟨x1, st1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨x2, st2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    obtain ⟨e1, n1, f1⟩ := rewriteInputGo_num p _ st1 x1 h1 dp (fun y hy => hc y (Or.inr (Or.inl hy)))
      (fun y hy => by
        simp only [HoonMap.get_put, if_neg (show y ≠ r from fun e => dr1 (e ▸ hy))]
        exact hs y (Or.inr (Or.inl hy)))
    obtain ⟨e2, n2, f2⟩ := rewriteInputGo_num q st1 st2 x2 h2 dq (fun y hy => hc y (Or.inr (Or.inr hy)))
      (fun y hy => by
        rw [f1 y (fun hp => d y hp hy)]
        simp only [HoonMap.get_put, if_neg (show y ≠ r from fun e => dr2 (e ▸ hy))]
        exact hs y (Or.inr (Or.inr hy)))
    simp only at e1
    refine ⟨by simp [flattenNeed, e2, e1]; omega, fun i r' hi => ?_, fun a ha => ?_⟩
    · simp only [flattenNeed] at hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
        rw [f2 r dr2, f1 r dr1]; simp [HoonMap.get_put]
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        by_cases hl : i < (flattenNeed p).length
        · rw [List.getElem?_append_left hl] at hi
          have hm : NMem p r' := (mem_flatten p r').mp (List.mem_of_getElem? hi)
          rw [f2 r' (d r' hm), n1 i r' hi]; congr 1; omega
        · rw [List.getElem?_append_right (by omega)] at hi
          rw [n2 _ r' hi, e1]; congr 1; omega
    · simp only [NMem, not_or] at ha
      rw [f2 a ha.2.2, f1 a ha.2.1]
      simp [HoonMap.get_put, ha.1]

end

#check @nodup_flatten
#check @regsAt
#check @get_regsAt_not
#check @get_regsAt_mem
#check @holds_of_splitAt
#check @rewriteInputGo_num

end Glue
end SkaModel
end Formalization
