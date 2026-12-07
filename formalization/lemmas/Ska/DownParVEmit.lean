import lemmas.Ska.DownParVSoft
import lemmas.Ska.RawStSoftEmit
import lemmas.Ska.CoerceOKOf

/-!
# `DPV` through `+soft-done` (track C6)

C5's state fact `DS` (`Ska/DownParVSoft.lean`) carried through one `+soft-emit` (`ds_softEmit`, its
four paths: no tries, the flag path, the free path, `%mean`), then through `+soft-done`'s loop, to
`SoftDoneDP` (`softDoneDP_of`).

* **`softCutM_sub`**, `softCutsM_sub`, `softTriesP_sub`: every need `+soft-cut` hands on (and every
  try) is a part of a need of `req`, for ANY predicate of needs closed under sub-needs (a need whose
  registers are a sublist of another's).  `softTries_mem` is the membership instance (the tries'
  registers are registers of `req`); O45's `softCutsM_nd` (`TotInvSoftDone.lean`) is the `NdLt`
  instance.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map]

/-! ## The tries' needs are parts of the req needs -/

/-- **Every need `+soft-cut` hands on is a part of its own**, for a predicate `P` of needs closed
under sub-needs. -/
theorem softCutM_sub {P : Need → Prop} (hP : ∀ a b, (flattenNeed a).Sublist (flattenNeed b) → P b → P a)
    (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need) (g : Comp.Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutM axs sur k src ned : CM Map _) g = some (x, g') → P ned → ∀ t ∈ x.2, P t.2.2
  | _, Need.none, g, x, g', e, hn => by
    unfold softCutM at e
    simp only [pure_apply] at e; cases e
    intro t ht; exact absurd ht List.not_mem_nil
  | src, Need.this r, g, x, g', e, hn => by
    unfold softCutM at e
    rcases hl : axs.lookup r with _ | q
    · simp only [hl] at e
      split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        intro t ht; exact absurd ht List.not_mem_nil
    · simp only [hl] at e
      simp only [pure_apply] at e; cases e
      intro t ht; rw [List.mem_singleton.mp ht]; exact hn
  | src, Need.pair a b, g, x, g', e, hn => by
    have go : ∀ g x g', ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → ∀ t ∈ x.2, P t.2.2 := by
      intro g x g' e
      obtain ⟨rh, g1, -, e⟩ := bind_some e
      obtain ⟨rt, g2, -, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact softCutM_sub hP axs sur k rh a _ (oh, th) _ e3 (hP _ _ (List.sublist_append_left _ _) hn) t ht
      · exact softCutM_sub hP axs sur k rt b _ (ot, tt) _ e4 (hP _ _ (List.sublist_append_right _ _) hn) t ht
    unfold softCutM at e
    split at e
    · simp only [pure_apply] at e; cases e
      intro t ht; exact absurd ht List.not_mem_nil
    · split at e
      · cases e
      · simp only [pure_apply] at e; cases e
        intro t ht; rw [List.mem_singleton.mp ht]; exact hn
      · exact go g x g' e
    · exact go g x g' e
  | src, Need.both r a b, g, x, g', e, hn => by
    have go : ∀ g x g', ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → ∀ t ∈ x.2, P t.2.2 := by
      intro g x g' e
      split at e
      · cases e
      obtain ⟨rh, g1, -, e⟩ := bind_some e
      obtain ⟨rt, g2, -, e⟩ := bind_some e
      obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
      obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
      simp only [pure_apply] at e; cases e
      intro t ht
      rcases List.mem_append.mp ht with ht | ht
      · exact softCutM_sub hP axs sur k rh a _ (oh, th) _ e3
          (hP _ _ ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)) hn) t ht
      · exact softCutM_sub hP axs sur k rt b _ (ot, tt) _ e4
          (hP _ _ ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _)) hn) t ht
    unfold softCutM at e
    rcases hs : softAxis axs (Need.both r a b) with _ | _ | q
    · simp only [hs] at e; simp only [pure_apply] at e; cases e
      intro t ht; exact absurd ht List.not_mem_nil
    · simp only [hs] at e; exact go g x g' e
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq] at e; cases e
      · simp only [hs, hq] at e; simp only [pure_apply] at e; cases e
        intro t ht; rw [List.mem_singleton.mp ht]; exact hn
      · simp only [hs, hq] at e; exact go g x g' e

/-- **The loop over `req`**: every need it hands on is a part of a need of `req` (or of `acc`), for a
predicate `P` of needs closed under sub-needs. -/
theorem softCutsM_sub {P : Need → Prop} (hP : ∀ a b, (flattenNeed a).Sublist (flattenNeed b) → P b → P a)
    (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Comp.Gen Map)
      (x : List Pole × List (Nat × Nat × Need)) (g' : Comp.Gen Map),
      (softCutsM axs sur k req acc : CM Map _) g = some (x, g') → (∀ p ∈ req, P p.2) →
        (∀ t ∈ acc.2, P t.2.2) → ∀ t ∈ x.2, P t.2.2
  | [], acc, g, x, g', e, _, ha => by
    unfold softCutsM at e
    simp only [pure_apply] at e; cases e; exact ha
  | (src, ned) :: rest, acc, g, x, g', e, hr, ha => by
    unfold softCutsM at e
    obtain ⟨⟨o, t⟩, g1, e1, e⟩ := bind_some e
    exact softCutsM_sub hP axs sur k rest _ g1 x g' e (fun p hp => hr p (List.mem_cons_of_mem _ hp))
      fun p hp => (List.mem_append.mp hp).elim
        (softCutM_sub hP axs sur k src ned g (o, t) g1 e1 (hr _ List.mem_cons_self) p) (ha p)

/-- **The tries** are parts of the needs `+soft-cut` hands on, for `P` closed under sub-needs. -/
theorem softTriesP_sub {P : Need → Prop} (hP : ∀ a b, (flattenNeed a).Sublist (flattenNeed b) → P b → P a)
    {tops : List (Nat × Nat × Need)} (h : ∀ t ∈ tops, P t.2.2) : ∀ t ∈ softTriesP tops, P t.2.2 := by
  intro t ht
  unfold softTriesP at ht
  obtain ⟨⟨q, r, n⟩, ha, e⟩ := List.mem_filterMap.mp ht
  have hn := h _ ha
  cases n with
  | none => cases e
  | this _ => cases e
  | pair a b => cases e; exact hn
  | both _ a b => cases e; exact hP _ _ (List.sublist_cons_self _ _) hn

/-- **The membership instance**: every register of a try's need is a register of a need of `req`. -/
theorem softTries_mem {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {req : List (Nat × Need)}
    {g g' : Comp.Gen Map} {x : List Pole × List (Nat × Nat × Need)}
    (e : (softCutsM axs sur k req ([], []) : CM Map _) g = some (x, g')) :
    ∀ t ∈ softTriesP x.2, ∀ y ∈ flattenNeed t.2.2, ∃ p ∈ req, y ∈ flattenNeed p.2 :=
  softTriesP_sub (P := fun n => ∀ y ∈ flattenNeed n, ∃ p ∈ req, y ∈ flattenNeed p.2)
    (fun a b hs hb y hy => hb y (hs.subset hy))
    (softCutsM_sub (P := fun n => ∀ y ∈ flattenNeed n, ∃ p ∈ req, y ∈ flattenNeed p.2)
      (fun a b hs hb y hy => hb y (hs.subset hy)) axs sur k req ([], []) g x g' e
      (fun p hp y hy => ⟨p, hp, hy⟩) (fun t ht => absurd ht List.not_mem_nil))

#check @softCutM_sub
#check @softCutsM_sub
#check @softTriesP_sub
#check @softTries_mem

variable [HoonMapKeys Map]

end Raw
end SkaModel
end Formalization
