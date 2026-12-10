import lemmas.Run.RunSim
import lemmas.Ska.SockFacts

/-! # `+sure-require-look` (track RN1, 2026-12-10)

`+sure-require-look` (Hoon line 6146) gives the need of a sure part a register at each looked-at axis that the
need does not reach.  A request for the sure part checks that the noun has every looked-at axis and fills the
need.  The law: **filling the need that `+sure-require-look` returns does what the request does**, on every noun:
both fail, or both give stores that agree below the old `re-gen` (the new registers are at or above it).

* `FRel B`: two results of a fill, both absent or agreeing below `B`.
* `lookPath_sem`: one axis.  `lookFold`, `sureRequireLook_eq`: the fold over the looked-at axes as a recursion.
* `sureRequireLook_sem`: the law, with what the arm does to the state (only `re-gen` grows) and to the registers
  of the need (the old ones and new ones, none twice).

Imports `lemmas/Ska/SockFacts.lean` for `slot?_cap` (an axis below a cell) and `lemmas/Ska/Sock.lean` for
`mas_pos`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- Two results of a fill: both absent, or both there and agreeing below `B`. -/
def FRel (B : Nat) : Option Regs → Option Regs → Prop
  | none, none => True
  | some a, some a' => Agree B a a'
  | _, _ => False

theorem FRel.trans {B : Nat} {x y z : Option Regs} (h1 : FRel B x y) (h2 : FRel B y z) : FRel B x z := by
  cases x <;> cases y <;> cases z <;> first | trivial | exact h1.elim | exact h2.elim | exact Agree.trans h1 h2

theorem FRel.fillNeed {B : Nat} (n : Need) (v : Noun) {m m' : Regs} (h : Agree B m m') :
    FRel B (fillNeed n v m) (fillNeed n v m') := by
  have := fillNeed_agree n v m m' h
  cases e1 : RunSpec.fillNeed n v m <;> cases e2 : RunSpec.fillNeed n v m' <;> rw [e1, e2] at this <;> exact this

theorem FRel.bind {B : Nat} (n : Need) (v : Noun) {x y : Option Regs} (h : FRel B x y) :
    FRel B (x.bind (RunSpec.fillNeed n v)) (y.bind (RunSpec.fillNeed n v)) := by
  cases x <;> cases y <;> first | trivial | exact h.elim | exact FRel.fillNeed n v h

theorem FRel.none_left {B : Nat} {y : Option Regs} (h : FRel B none y) : y = none := by
  cases y with
  | none => rfl
  | some _ => exact h.elim

theorem ite_bind_none (c : Prop) [Decidable c] (x : Option Regs) (f : Regs → Option Regs) :
    (if c then x else none).bind f = if c then x.bind f else none := by
  split <;> rfl

/-- Filling `n'` on a noun does what filling `n` does when the noun has the axis `axe`, and fails otherwise. -/
def LookS (B : Nat) (axe : Nat) (n n' : Need) : Prop :=
  ∀ (v : Noun) (m m' : Regs), Agree B m m' →
    FRel B (if (slot? axe v).isSome then fillNeed n v m else none) (fillNeed n' v m')

theorem permA {α : Type} {x h t F : List α} (hx : x.Perm (h ++ F)) : (x ++ t).Perm ((h ++ t) ++ F) :=
  (hx.append_right t).trans (by
    rw [List.append_assoc, List.append_assoc]; exact List.Perm.append_left h List.perm_append_comm)

theorem permB {α : Type} {x h t F : List α} (hx : x.Perm (t ++ F)) : (h ++ x).Perm ((h ++ t) ++ F) := by
  rw [List.append_assoc]; exact List.Perm.append_left h hx

/-- **One looked-at axis.**  `+sure-require-look`'s loop for the axis `axe` on the need `n`: only `re-gen` grows,
the result is not `%none`, its registers are those of `n` and at most new ones, and filling it does what filling
`n` does on a noun that has the axis. -/
theorem lookPath_sem : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (g g' : Gen TM) (n' : Need),
    lookPath n axe g = some (n', g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ n' ≠ Need.none ∧
    (∃ F : List Nat, (flattenNeed n').Perm (flattenNeed n ++ F) ∧ F.Nodup ∧ ∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧
    ∀ B, B ≤ g.re → LookS B axe n n'
  | axe, hax, n, g, g', n', h => by
    unfold lookPath at h
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨rfl, Nat.le_succ _, by simp, ⟨[g.re], by simp [flattenNeed], by simp, by simp⟩, ?_⟩
        intro B hB v m m' hA
        simp only [slot?_one, Option.isSome_some, if_true, fillNeed]
        exact hA.put_right _ _ hB
      | this r =>
        cases h
        refine ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp, by simp, by simp⟩, ?_⟩
        intro B hB v m m' hA
        simp only [slot?_one, Option.isSome_some, if_true]
        exact FRel.fillNeed _ v hA
      | pair p q =>
        cases h
        refine ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp, by simp, by simp⟩, ?_⟩
        intro B hB v m m' hA
        simp only [slot?_one, Option.isSome_some, if_true]
        exact FRel.fillNeed _ v hA
      | both r p q =>
        cases h
        refine ⟨rfl, Nat.le_refl _, by simp, ⟨[], by simp, by simp, by simp⟩, ?_⟩
        intro B hB v m m' hA
        simp only [slot?_one, Option.isSome_some, if_true]
        exact FRel.fillNeed _ v hA
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hlt := mas_lt axe h2
      simp only [h1, dite_false] at h
      by_cases hc : cap axe = 2
      · simp only [hc, if_true, bind, StateT.bind, pure, StateT.pure] at h
        cases hx : lookPath (split3 n).2.1 (mas axe) g with
        | none => rw [hx] at h; cases h
        | some y =>
          obtain ⟨x, g1⟩ := y
          rw [hx] at h
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hg, hre, hne, ⟨F, hperm, hF, hFr⟩, hS⟩ := lookPath_sem (mas axe) hm _ g g1 x hx
          have hcons : ∀ t, consNeed x t = Need.pair x t := fun t => by simp [consNeed, hne]
          refine ⟨hg, hre, ?_, ⟨F, ?_, hF, hFr⟩, ?_⟩
          · cases n <;> simp [split3, hcons, wrapN]
          · cases n with
            | none => simpa [split3, hcons, wrapN, flattenNeed] using hperm
            | this r => simpa [split3, hcons, wrapN, flattenNeed] using hperm
            | pair p q =>
              simp only [split3, hcons, wrapN, flattenNeed] at hperm ⊢
              exact permA hperm
            | both r p q =>
              simp only [split3, hcons, wrapN, flattenNeed] at hperm ⊢
              simp only [reduceCtorEq, if_false, List.cons_append]
              exact (permA hperm).cons r
          · intro B hB v m m' hA
            have hS' := hS B hB
            cases v with
            | atom a =>
              rw [slot?_cap h2]
              cases n <;> simp [split3, hcons, wrapN, fillNeed, FRel]
            | cell a b =>
              rw [slot?_cap h2]
              simp only [hc, if_true]
              cases n with
              | none =>
                have := hS' a m m' hA
                simp only [split3, hcons, wrapN, fillNeed] at this ⊢
                cases e : fillNeed x a m' <;> rw [e] at this <;> exact this
              | this r =>
                have := hS' a _ _ (hA.put r (some (Noun.cell a b)))
                simp only [split3, hcons, wrapN, fillNeed, reduceCtorEq, if_false] at this ⊢
                cases e : fillNeed x a (HoonMap.put m' r (some (Noun.cell a b))) <;> rw [e] at this <;> exact this
              | pair p q =>
                have := FRel.bind q b (hS' a m m' hA)
                simp only [split3, hcons, wrapN, fillNeed] at this ⊢
                rw [ite_bind_none] at this
                exact this
              | both r p q =>
                have := FRel.bind q b (hS' a _ _ (hA.put r (some (Noun.cell a b))))
                simp only [split3, hcons, wrapN, fillNeed, reduceCtorEq, if_false] at this ⊢
                rw [ite_bind_none] at this
                exact this
      · have hc3 : cap axe = 3 := by rcases cap_cases axe h2 with e | e <;> simp_all
        simp only [hc, if_false, bind, StateT.bind, pure, StateT.pure] at h
        cases hx : lookPath (split3 n).2.2 (mas axe) g with
        | none => rw [hx] at h; cases h
        | some y =>
          obtain ⟨x, g1⟩ := y
          rw [hx] at h
          simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hg, hre, hne, ⟨F, hperm, hF, hFr⟩, hS⟩ := lookPath_sem (mas axe) hm _ g g1 x hx
          have hcons : ∀ t, consNeed t x = Need.pair t x := fun t => by simp [consNeed, hne]
          refine ⟨hg, hre, ?_, ⟨F, ?_, hF, hFr⟩, ?_⟩
          · cases n <;> simp [split3, hcons, wrapN]
          · cases n with
            | none => simpa [split3, hcons, wrapN, flattenNeed] using hperm
            | this r => simpa [split3, hcons, wrapN, flattenNeed] using hperm
            | pair p q =>
              simp only [split3, hcons, wrapN, flattenNeed] at hperm ⊢
              exact permB hperm
            | both r p q =>
              simp only [split3, hcons, wrapN, flattenNeed] at hperm ⊢
              simp only [reduceCtorEq, if_false, List.cons_append]
              exact (permB hperm).cons r
          · intro B hB v m m' hA
            have hS' := hS B hB
            cases v with
            | atom a =>
              rw [slot?_cap h2]
              cases n <;> simp [split3, hcons, wrapN, fillNeed, FRel]
            | cell a b =>
              rw [slot?_cap h2]
              simp only [hc, if_false]
              cases n with
              | none =>
                have := hS' b m m' hA
                simp only [split3, hcons, wrapN, fillNeed, Option.bind_some] at this ⊢
                exact this
              | this r =>
                have := hS' b _ _ (hA.put r (some (Noun.cell a b)))
                simp only [split3, hcons, wrapN, fillNeed, reduceCtorEq, if_false,
                  Option.bind_some] at this ⊢
                exact this
              | pair p q =>
                simp only [split3, hcons, wrapN, fillNeed]
                have hp := FRel.fillNeed p a hA
                cases e1 : fillNeed p a m with
                | none =>
                  rw [e1] at hp
                  rw [FRel.none_left hp]
                  simp [FRel]
                | some m1 =>
                  cases e2 : fillNeed p a m' with
                  | none => rw [e1, e2] at hp; exact hp.elim
                  | some m1' =>
                    rw [e1, e2] at hp
                    have := hS' b m1 m1' hp
                    simp only [split3] at this
                    simpa using this
              | both r p q =>
                simp only [split3, hcons, wrapN, fillNeed, reduceCtorEq, if_false]
                have hp := FRel.fillNeed p a (hA.put r (some (Noun.cell a b)))
                cases e1 : fillNeed p a (HoonMap.put m r (some (Noun.cell a b))) with
                | none =>
                  rw [e1] at hp
                  rw [FRel.none_left hp]
                  simp [FRel]
                | some m1 =>
                  cases e2 : fillNeed p a (HoonMap.put m' r (some (Noun.cell a b))) with
                  | none => rw [e1, e2] at hp; exact hp.elim
                  | some m1' =>
                    rw [e1, e2] at hp
                    have := hS' b m1 m1' hp
                    simp only [split3] at this
                    simpa using this
termination_by axe => axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- One step of the fold of `+sure-require-look`. -/
def lookStep (ned : Need) (axe : Nat) : CM TM Need :=
  if axe = 1 then pure ned else if axe = 0 then fun _ => Option.none else lookPath ned axe

/-- The fold of `+sure-require-look` as a recursion. -/
def lookFold : List Nat → Need → CM TM Need
  | [], n => pure n
  | a :: l, n => do
    let n1 ← lookStep n a
    lookFold l n1

theorem lookFold_foldl : ∀ (l : List Nat) (acc : CM TM Need),
    l.foldl (fun acc axe => do
      let ned ← acc
      if axe = 1 then pure ned else if axe = 0 then fun _ => Option.none else lookPath ned axe) acc =
    (do let n ← acc; lookFold l n)
  | [], acc => by simp [lookFold]
  | a :: l, acc => by
    rw [List.foldl_cons, lookFold_foldl l]
    simp only [lookFold, lookStep, bind_assoc]

theorem sureRequireLook_eq (sur : Sure LS) :
    (sureRequireLook sur : CM TM Need) = lookFold (HoonSet.toList sur.lok) sur.ned := by
  unfold sureRequireLook
  rw [lookFold_foldl]
  simp

theorem lookFold_sem : ∀ (l : List Nat) (n : Need) (g g' : Gen TM) (n' : Need),
    lookFold l n g = some (n', g') →
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧
    (∃ F : List Nat, (flattenNeed n').Perm (flattenNeed n ++ F) ∧ F.Nodup ∧ ∀ x ∈ F, g.re ≤ x ∧ x < g'.re) ∧
    ∀ B, B ≤ g.re → ∀ (v : Noun) (m m' : Regs), Agree B m m' →
      FRel B (if l.all (fun a => (slot? a v).isSome) then fillNeed n v m else none) (fillNeed n' v m')
  | [], n, g, g', n', h => by
    cases h
    refine ⟨rfl, Nat.le_refl _, ⟨[], by simp, by simp, by simp⟩, ?_⟩
    intro B _ v m m' hA
    simp only [List.all_nil, if_true]
    exact FRel.fillNeed _ v hA
  | a :: l, n, g, g', n', h => by
    simp only [lookFold, bind, StateT.bind] at h
    cases hs : lookStep n a g with
    | none => rw [hs] at h; cases h
    | some y =>
      obtain ⟨n1, g1⟩ := y
      rw [hs] at h
      simp only [Option.bind_some] at h
      obtain ⟨hg2, hre2, ⟨F2, hperm2, hF2, hFr2⟩, hS2⟩ := lookFold_sem l n1 g1 g' n' h
      have step : g1 = { g with re := g1.re } ∧ g.re ≤ g1.re ∧
          (∃ F : List Nat, (flattenNeed n1).Perm (flattenNeed n ++ F) ∧ F.Nodup ∧ ∀ x ∈ F, g.re ≤ x ∧ x < g1.re) ∧
          ∀ B, B ≤ g.re → LookS B a n n1 := by
        unfold lookStep at hs
        by_cases ha1 : a = 1
        · subst ha1
          simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
          obtain ⟨rfl, rfl⟩ := hs
          refine ⟨rfl, Nat.le_refl _, ⟨[], by simp, by simp, by simp⟩, ?_⟩
          intro B _ v m m' hA
          simp only [slot?_one, Option.isSome_some, if_true]
          exact FRel.fillNeed _ v hA
        · by_cases ha0 : a = 0
          · simp [ha0] at hs
          · simp only [ha1, ha0, if_false] at hs
            obtain ⟨e1, e2, _, e4, e5⟩ := lookPath_sem a (by omega) n g g1 n1 hs
            exact ⟨e1, e2, e4, e5⟩
      obtain ⟨hg1, hre1, ⟨F1, hperm1, hF1, hFr1⟩, hS1⟩ := step
      refine ⟨by rw [hg2, hg1], Nat.le_trans hre1 hre2, ⟨F1 ++ F2, ?_, ?_, ?_⟩, ?_⟩
      · refine hperm2.trans ?_
        rw [← List.append_assoc]
        exact hperm1.append_right F2
      · rw [List.nodup_append]
        refine ⟨hF1, hF2, fun x hx y hy e => ?_⟩
        have := (hFr1 x hx).2
        have := (hFr2 y hy).1
        omega
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · exact ⟨(hFr1 x hx).1, Nat.lt_of_lt_of_le (hFr1 x hx).2 hre2⟩
        · exact ⟨Nat.le_trans hre1 (hFr2 x hx).1, (hFr2 x hx).2⟩
      · intro B hB v m m' hA
        have s1 := hS1 B hB v m m (Agree.refl _ _)
        have s2 := hS2 B (Nat.le_trans hB hre1) v m m' hA
        simp only [List.all_cons]
        by_cases hsl : (slot? a v).isSome = true
        · simp only [hsl, if_true, Bool.true_and] at s1 ⊢
          by_cases hall : (l.all fun a => (slot? a v).isSome) = true
          · simp only [hall, if_true] at s2 ⊢
            exact s1.trans s2
          · simp only [hall, Bool.false_eq_true, if_false] at s2 ⊢
            exact s2
        · simp only [hsl, Bool.false_eq_true, if_false, Bool.false_and] at s1 ⊢
          rw [FRel.none_left s1] at s2
          simpa using s2

/-- **The law of `+sure-require-look`.**  Only `re-gen` grows.  The registers of the need returned are those of
the sure part's need and new ones, none twice.  Filling the need returned does what the request for the sure
part does: both fail, or the stores agree below the old `re-gen`. -/
theorem sureRequireLook_sem (sur : Sure LS) (g g' : Gen TM) (ned' : Need)
    (h : sureRequireLook sur g = some (ned', g')) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    g' = { g with re := g'.re } ∧ g.re ≤ g'.re ∧ (flattenNeed ned').Nodup ∧
    (∀ x ∈ flattenNeed ned', x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re)) ∧
    ∀ B, B ≤ g.re → ∀ (o : Nat) (v : Noun) (m m' : Regs), Agree B m m' →
      FRel B (fillReq m ⟨o, sur, v⟩) (fillNeed ned' v m') := by
  rw [sureRequireLook_eq] at h
  obtain ⟨hg, hre, ⟨F, hperm, hF, hFr⟩, hS⟩ := lookFold_sem _ _ g g' ned' h
  refine ⟨hg, hre, ?_, ?_, ?_⟩
  · rw [hperm.nodup_iff, List.nodup_append]
    refine ⟨hnd, hF, fun x hx y hy e => ?_⟩
    have := hlt x hx
    have := (hFr y hy).1
    omega
  · intro x hx
    rcases List.mem_append.1 (hperm.mem_iff.1 hx) with hx | hx
    · exact Or.inl hx
    · exact Or.inr (hFr x hx)
  · intro B hB o v m m' hA
    exact hS B hB v m m' hA

end Formalization.SkaModel.RunSpec
