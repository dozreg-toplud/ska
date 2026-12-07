import lemmas.Ska.SccLoopSoftTry
import lemmas.Ska.CompRun

/-!
# What `+soft-cut` hands on (track W28h)

One recursion over `+soft-cut` (`softCutM`, line 5610) and its loop over `req` (`softCutsM`): every
top it hands on is the source with the whole need, or a register the cut took (in `[re, re')`) with a
part of the need (a need whose registers are a sublist of the need's).  The facts the tracks use are
its instances: O45's `softCutM_nd` / `softCutsM_nd` (`TotInvSoftDone.lean`, `NdLt`), W28g's
`softCutM_reg` / `softCutsM_reg` (`SoftDonePreOf.lean`, the registers), and C6's `softCutM_sub` /
`softCutsM_sub` (`DownParVEmit.lean`, any predicate closed under sub-needs).

* **`softCutM_tops`**, **`softCutsM_tops`**.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]

private theorem re_eq' {g g' : Gen Map} {r : Nat} (e : (re : CM Map Nat) g = some (r, g')) :
    r = g.re ∧ g' = { g with re := g.re + 1 } := by
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e; exact ⟨e.1.symm, e.2.symm⟩

/-- The two fetches of `+soft-cut`'s cell case: tops of the head's cut and the tail's cut, each at a
register taken here. -/
private theorem softCutM_go {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {src : Nat} {ned a b : Need}
    (ha : (flattenNeed a).Sublist (flattenNeed ned)) (hb : (flattenNeed b).Sublist (flattenNeed ned))
    (IHa : ∀ (src : Nat) (g : Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Gen Map),
      (softCutM axs sur k src a : CM Map _) g = some (x, g') → g.re ≤ g'.re ∧ ∀ t ∈ x.2,
        (t.2.1 = src ∧ t.2.2 = a) ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed a)))
    (IHb : ∀ (src : Nat) (g : Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Gen Map),
      (softCutM axs sur k src b : CM Map _) g = some (x, g') → g.re ≤ g'.re ∧ ∀ t ∈ x.2,
        (t.2.1 = src ∧ t.2.2 = b) ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed b)))
    {g g' : Gen Map} {x : List Pole × List (Nat × Nat × Need)} {pre : List Pole → List Pole → List Pole}
    (e : ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (pre (softSide (Pole.hed src rh) oh th) (softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g')) :
    g.re ≤ g'.re ∧ ∀ t ∈ x.2, g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed ned) := by
  obtain ⟨rh, g1, e1, e⟩ := bind_some e
  obtain ⟨rt, g2, e2, e⟩ := bind_some e
  obtain ⟨⟨oh, th⟩, g3, e3, e⟩ := bind_some e
  obtain ⟨⟨ot, tt⟩, g4, e4, e⟩ := bind_some e
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  obtain ⟨rfl, rfl⟩ := re_eq' e1
  obtain ⟨rfl, rfl⟩ := re_eq' e2
  obtain ⟨m3, t3⟩ := IHa _ _ _ _ e3
  obtain ⟨m4, t4⟩ := IHb _ _ _ _ e4
  simp only at m3 t3 m4 t4 ⊢
  refine ⟨by omega, fun t ht => ?_⟩
  rcases List.mem_append.mp ht with ht | ht
  · rcases t3 t ht with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨by omega, by omega, h2 ▸ ha⟩
    · exact ⟨by omega, by omega, h3.trans ha⟩
  · rcases t4 t ht with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
    · exact ⟨by omega, by omega, h2 ▸ hb⟩
    · exact ⟨by omega, by omega, h3.trans hb⟩

/-- **A top of `+soft-cut`** is the source with the whole need, or a register the cut took with a
part of the need (track W28h: the one recursion; `softCutM_nd`, `softCutM_reg`, `softCutM_sub` are
its instances). -/
theorem softCutM_tops (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (src : Nat) (ned : Need) (g : Gen Map) (x : List Pole × List (Nat × Nat × Need)) (g' : Gen Map),
      (softCutM axs sur k src ned : CM Map _) g = some (x, g') → g.re ≤ g'.re ∧ ∀ t ∈ x.2,
        (t.2.1 = src ∧ t.2.2 = ned) ∨ (g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed ned))
  | _, Need.none, g, x, g', e => by
    unfold softCutM at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
  | src, Need.this r, g, x, g', e => by
    unfold softCutM at e
    rcases hl : axs.lookup r with _ | q
    · simp only [hl] at e
      split at e
      · cases e
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
    · simp only [hl, pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨Nat.le_refl _, fun t ht => Or.inl (by rw [List.mem_singleton.mp ht]; exact ⟨rfl, rfl⟩)⟩
  | src, Need.pair a b, g, x, g', e => by
    have go : ∀ g x g', ((do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → g.re ≤ g'.re ∧ ∀ t ∈ x.2,
          (t.2.1 = src ∧ t.2.2 = Need.pair a b) ∨
            (g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed (Need.pair a b))) := by
      intro g x g' e
      obtain ⟨m, h⟩ := softCutM_go (ned := Need.pair a b) (pre := fun o1 o2 => Pole.cel src :: (o1 ++ o2))
        (List.sublist_append_left _ _) (List.sublist_append_right _ _)
        (fun s g x g' e => softCutM_tops axs sur k s a g x g' e) (fun s g x g' e => softCutM_tops axs sur k s b g x g' e) e
      exact ⟨m, fun t ht => Or.inr (h t ht)⟩
    unfold softCutM at e
    split at e
    · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
    · split at e
      · cases e
      · simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact ⟨Nat.le_refl _, fun t ht => Or.inl (by rw [List.mem_singleton.mp ht]; exact ⟨rfl, rfl⟩)⟩
      · exact go g x g' e
    · exact go g x g' e
  | src, Need.both r a b, g, x, g', e => by
    have go : ∀ g x g', ((if src = r then crashM else do
        let rh ← re
        let rt ← re
        let (oh, th) ← softCutM axs sur k rh a
        let (ot, tt) ← softCutM axs sur k rt b
        pure (Pole.mov src r :: Pole.cel src ::
          (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)) :
          CM Map (List Pole × List (Nat × Nat × Need))) g = some (x, g') → g.re ≤ g'.re ∧ ∀ t ∈ x.2,
          (t.2.1 = src ∧ t.2.2 = Need.both r a b) ∨
            (g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed (Need.both r a b))) := by
      intro g x g' e
      split at e
      · cases e
      obtain ⟨m, h⟩ := softCutM_go (ned := Need.both r a b) (pre := fun o1 o2 => Pole.mov src r :: Pole.cel src :: (o1 ++ o2))
        ((List.sublist_append_left _ _).trans (List.sublist_cons_self _ _))
        ((List.sublist_append_right _ _).trans (List.sublist_cons_self _ _))
        (fun s g x g' e => softCutM_tops axs sur k s a g x g' e) (fun s g x g' e => softCutM_tops axs sur k s b g x g' e) e
      exact ⟨m, fun t ht => Or.inr (h t ht)⟩
    unfold softCutM at e
    rcases hs : softAxis axs (Need.both r a b) with _ | _ | q
    · simp only [hs, pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
      exact ⟨Nat.le_refl _, fun t ht => absurd ht List.not_mem_nil⟩
    · simp only [hs] at e; exact go g x g' e
    · rcases hq : sureAt q sur k with _ | _ | _
      · simp only [hs, hq] at e; cases e
      · simp only [hs, hq, pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
        exact ⟨Nat.le_refl _, fun t ht => Or.inl (by rw [List.mem_singleton.mp ht]; exact ⟨rfl, rfl⟩)⟩
      · simp only [hs, hq] at e; exact go g x g' e

/-- **A top of the loop over `req`** is one of the accumulator, or a source of `req` with its whole
need, or a register the loop took with a part of a need of `req` (track W28h). -/
theorem softCutsM_tops (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (req : List (Nat × Need)) (acc : List Pole × List (Nat × Nat × Need)) (g : Gen Map)
      (x : List Pole × List (Nat × Nat × Need)) (g' : Gen Map),
      (softCutsM axs sur k req acc : CM Map _) g = some (x, g') → g.re ≤ g'.re ∧ ∀ t ∈ x.2, t ∈ acc.2 ∨
        ∃ p ∈ req, (t.2.1 = p.1 ∧ t.2.2 = p.2) ∨
          (g.re ≤ t.2.1 ∧ t.2.1 < g'.re ∧ (flattenNeed t.2.2).Sublist (flattenNeed p.2))
  | [], acc, g, x, g', e => by
    unfold softCutsM at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e
    exact ⟨Nat.le_refl _, fun t ht => Or.inl ht⟩
  | (src, ned) :: rest, acc, g, x, g', e => by
    unfold softCutsM at e
    obtain ⟨⟨o, tp⟩, g1, e1, e⟩ := bind_some e
    obtain ⟨m1, t1⟩ := softCutM_tops axs sur k src ned g (o, tp) g1 e1
    obtain ⟨m2, t2⟩ := softCutsM_tops axs sur k rest _ g1 x g' e
    refine ⟨Nat.le_trans m1 m2, fun t ht => ?_⟩
    rcases t2 t ht with h | ⟨p, hp, h⟩
    · rcases List.mem_append.mp h with h | h
      · refine Or.inr ⟨_, List.mem_cons_self, ?_⟩
        rcases t1 t h with h | ⟨h1, h2, h3⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega, h3⟩
      · exact Or.inl h
    · refine Or.inr ⟨p, List.mem_cons_of_mem _ hp, ?_⟩
      rcases h with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨by omega, h2, h3⟩

#check @softCutM_tops
#check @softCutsM_tops

end Comp
end SkaModel
end Formalization
