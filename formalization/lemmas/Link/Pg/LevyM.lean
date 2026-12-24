import lemmas.Link.Lib.Lists
import lemmas.Link.Pg.LevyLoop

/-!
# `+levy` with a gate whose model may fail, in the form of the generated layer two (track PG)

`levyM_l2` is `levy_l2` of `lemmas/Link/Lib/Lists.lean` for a partial test: where the model's fold `allOpt g L`
returns, with the gate's link asked at an item only where the gate's model returns.  The row `levyM_l2` of FOLDS in
`tools/linkgen/l2gen.py` names it; the first consumer is `+laze-soft-ok` (Hoon 4965).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+levy`** with a gate whose test is the partial `g`, where `allOpt g L` returns. -/
theorem levyM_l2 (lib : Lib) {α : Type} (pn : α → Noun) (g : α → Option Bool) {L : List α} {r : Bool}
    {xl bp bs bc c : Noun} (hr : allOpt g L = some r) (hl : xl = listNoun pn L)
    (hf : ∀ x ∈ L, ∀ y, g x = some y → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (pn x) bc)) bp = some (Tone.zero (flag y)))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C levy.battery (C (C xl (C bp (C bs bc))) c)) levy.battery
      = some (Tone.zero (flag r)) := by
  subst hl
  -- the test on a noun: the model's test at the item it encodes, read off the gate's Nock where that returns
  let G : Noun → Option Bool := fun y =>
    match nock (C bp (C y bc)) bp with
    | some (Noun.atom 0) => some true
    | some (Noun.atom 1) => some false
    | _ => Option.none
  have hn : ∀ x ∈ L, ∀ y, g x = some y → nock (C bp (C (pn x) bc)) bp = some (loob y) := by
    intro x hx y hy
    have h := nock_of_minkR (hf x hx y hy (A 0) [])
    rw [h]; cases y <;> rfl
  have hG : allOpt G (L.map pn) = some r := by
    -- along the fold only items where `g` returns are reached
    clear hf
    induction L generalizing r with
    | nil => exact hr
    | cons x xs ih =>
      simp only [allOpt, Option.bind_eq_some_iff] at hr
      obtain ⟨b, hb, hr⟩ := hr
      have hx := hn x (by simp) b hb
      have hGx : G (pn x) = some b := by
        show (match nock (C bp (C (pn x) bc)) bp with
          | some (Noun.atom 0) => some true | some (Noun.atom 1) => some false | _ => Option.none) = some b
        rw [hx]; cases b <;> rfl
      simp only [List.map_cons, allOpt, hGx, Option.bind_some]
      cases b with
      | true =>
        simp only [if_true] at hr ⊢
        exact ih hr (fun y hy z hz => hn y (by simp [hy]) z hz)
      | false => simpa using hr
  have h := levyM_gate c bp bs bc G (L.map pn) r hG (by
    intro y hy b hb
    show nock (C bp (C y bc)) bp = some (loob b)
    have : (match nock (C bp (C y bc)) bp with
      | some (Noun.atom 0) => some true | some (Noun.atom 1) => some false | _ => Option.none) = some b := hb
    split at this
    · injection this with this; subst this; assumption
    · injection this with this; subst this; assumption
    · cases this)
  rw [listNoun_listN]
  rw [show loob r = flag r from by cases r <;> rfl] at h
  exact minkR_of_nock lib gul tr h

#print axioms levyM_l2

end Link
end Formalization
