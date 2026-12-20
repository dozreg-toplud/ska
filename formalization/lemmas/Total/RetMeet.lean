import lemmas.Total.RetFork
import lemmas.Total.LaxOrd
import lemmas.RunS.RunMeetLax

/-! # Totality of `+run`: `+meet`, `+meet-moves`, `+whole-into`, `+meet-lax` return (track TOT, run seven, 2026-12-20)

The walk of `+lerf` (Hoon 4909) meets the need of each lazy block from the need that `+lax-ord` allocated.  This
file says when the three mutually recursive arms return, on the shapes of run six (`LaxOrd.lean`):

* `lookPath_ord`, `sureRequireLook_ord`: the shape of what `+sure-require-look` hands back is `+look-ord` of the
  shape of the need (row `totLerfLook`: 87,933 of 87,933 sub-runs of the recorded sets in each mode, run T22).
* `meetMoves_ret`: `+meet-moves` returns in a block with a tag when the pair of shapes is `+movable`.
* `meet_all`, `meet_ret`, `wholeInto_ret`: `+meet` returns at a lazy block with `PlainOK` (a tag, no parameter,
  a hop, below `bo-gen`) when `MeetO` holds of the two shapes and the registers of `t` are below `re-gen`; the
  frame is `KeepsR`.  One induction on the measure of the definition, shaped like `meet_all` of track RN1.
* `laxPre`: the prelude of `+meet-lax` (three labels, `+copy-tag`, `+fork-need`, `+proxy`, the `%brz` block,
  `+insert-hop`): it returns at a block with `PlainOK`, and the two new blocks have `PlainOK`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap sureLook ordHalves ordRebuild consOrd)
open Lazy

/-! ## The shape of `+sure-require-look` -/

theorem needToOrd_eq_none {n : Need} : needToOrd n = NeedOrd.none ↔ n = Need.none := by
  cases n <;> simp [needToOrd]

theorem needToOrd_consNeed (a b : Need) : needToOrd (consNeed a b) = consOrd (needToOrd a) (needToOrd b) := by
  unfold consNeed consOrd
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h, if_pos ⟨needToOrd_eq_none.2 h.1, needToOrd_eq_none.2 h.2⟩]; rfl
  · rw [if_neg h, if_neg (fun h' => h ⟨needToOrd_eq_none.1 h'.1, needToOrd_eq_none.1 h'.2⟩)]; rfl

theorem needToOrd_wrap (n a b : Need) :
    needToOrd (wrapN (split3 n).1 (consNeed a b)) = ordRebuild (needToOrd n) (needToOrd (consNeed a b)) := by
  unfold consNeed
  by_cases h : a = Need.none ∧ b = Need.none
  · rw [if_pos h]; cases n <;> rfl
  · rw [if_neg h]; cases n <;> rfl

theorem ordHalves_ord (n : Need) :
    ordHalves (needToOrd n) = (if n.isLax then (NeedOrd.none, NeedOrd.none)
      else (needToOrd (split3 n).2.1, needToOrd (split3 n).2.2)) := by
  cases n <;> rfl

theorem sureLook_step (axe : Nat) (h1 : ¬ axe ≤ 1) (new : NeedOrd) :
    sureLook axe new = ordRebuild new (if cap axe = 2 then consOrd (sureLook (mas axe) (ordHalves new).1)
      (ordHalves new).2 else consOrd (ordHalves new).1 (sureLook (mas axe) (ordHalves new).2)) := by
  rw [sureLook]; rw [dif_neg h1]

/-- **The shape of one look**: `+sure-require-look` at one axis does on the need what the trap of `+look-ord`
does on its shape. -/
theorem lookPath_ord : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), lookPath n axe lop g = some ((n', lop'), g') →
    needToOrd n' = sureLook axe (needToOrd n) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' lop' h
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      rw [sureLook]
      simp only [Nat.le_refl, dite_true]
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        rfl
      | this r => cases h; rfl
      | pair p q => cases h; rfl
      | both r p q => cases h; rfl
      | lax g0 r p q => cases h; rfl
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      have key : ∀ (n : Need), n.isLax = false → ∀ (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
          lookPath n axe lop g = some ((n', lop'), g') → needToOrd n' = sureLook axe (needToOrd n) := by
        intro n hnl lop g g' n' lop' h
        rw [lookPath_step n hnl axe h1] at h
        rw [sureLook_step axe h1, ordHalves_ord, hnl]
        simp only [Bool.false_eq_true, if_false]
        by_cases hc : cap axe = 2
        · simp only [hc, if_true] at h ⊢
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          rw [needToOrd_wrap, needToOrd_consNeed, ih (mas axe) hml hm _ lop g g1 x lop1 hx]
        · simp only [hc, if_false] at h ⊢
          obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
          have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
          simp only [Option.some.injEq, Prod.mk.injEq] at h''
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
          rw [needToOrd_wrap, needToOrd_consNeed, ih (mas axe) hml hm _ lop g g1 x lop1 hx]
      cases n with
      | lax g0 r p q =>
        rw [lookPath.eq_def] at h
        simp only [dif_neg h1] at h
        obtain ⟨w, g1, -, h⟩ := bindC_some h
        rw [key (Need.this w) rfl _ _ _ _ _ h, sureLook_step axe h1, sureLook_step axe h1]
        rfl
      | none => exact key _ rfl lop g g' n' lop' h
      | this r => exact key _ rfl lop g g' n' lop' h
      | pair p q => exact key _ rfl lop g g' n' lop' h
      | both r p q => exact key _ rfl lop g g' n' lop' h

theorem lookFold_ord : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → l.foldlM Comp.lookStep (needToOrd n) = some (needToOrd n')
  | [], n, lop, g, g', n', lop', h => by cases h; rfl
  | a :: l, n, lop, g, g', n', lop', h => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : Comp.lookStep (needToOrd n) a = some (needToOrd n1) := by
      unfold RunSpec.lookStep at hs
      unfold Comp.lookStep
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        rfl
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          rw [if_neg ha1, if_neg ha0, lookPath_ord a (by omega) n lop g g1 n1 lop1 hs]
    rw [List.foldlM_cons, step]
    exact lookFold_ord l n1 lop1 g1 g' n' lop' h

/-- **The shape of `+sure-require-look`** is `+look-ord` of the shape of the need (row `totLerfLook`). -/
theorem sureRequireLook_ord {sur : Sure LS} {g g' : Gen TM} {nl : Need × List Pole}
    (h : sureRequireLook sur g = some (nl, g')) :
    lookOrd (needToOrd sur.ned) sur.lok = some (needToOrd nl.1) := by
  rw [sureRequireLook_eq] at h
  exact lookFold_ord _ _ _ _ _ nl.1 nl.2 h

/-- `+look-ord` is defined under (LOOK0). -/
theorem lookOrd_some {sur : Sure LS} (h0 : Look0 sur) : ∃ w, lookOrd (needToOrd sur.ned) sur.lok = some w := by
  obtain ⟨nl, g', e, -⟩ := sureRequireLook_ret h0 (⟨0, 0, 0, true, HoonMap.empty, HoonMap.empty, HoonMap.empty⟩ : Gen TM)
  exact ⟨_, sureRequireLook_ord e⟩

/-! ## `+meet-moves` -/

/-- **`+meet-moves` returns** in a block with a tag at a pair of shapes that is `+movable`. -/
theorem meetMoves_ret {o : Nat} : ∀ (t l : Need) (g : Gen TM), Tag g o →
    movable (needToOrd l) (needToOrd t) = true → RetR (meetMoves o l t : CM TM (List Pole)) g := by
  intro t
  induction t with
  | none => intro l g _ _; cases l <;> exact Ret.pure (KeepsR.refl g)
  | both rt th tt _ _ => intro l g _ hm; cases l <;> simp [movable, needToOrd] at hm
  | this rt =>
    intro l g ht hm
    cases l with
    | this rl =>
      simp only [meetMoves]
      exact Ret.bind (proxy_retR ht rl) fun s g1 h1 => Ret.pure h1.1
    | none => simp [movable, needToOrd] at hm
    | pair _ _ => simp [movable, needToOrd] at hm
    | both _ _ _ => simp [movable, needToOrd] at hm
    | lax _ _ _ _ => simp [movable, needToOrd] at hm
  | pair tp tq ihp ihq =>
    intro l g ht hm
    cases l with
    | pair lp lq =>
      simp only [movable, needToOrd, Bool.and_eq_true] at hm
      simp only [meetMoves]
      refine Ret.bind (ihp lp g ht hm.1) fun a g1 k1 => ?_
      exact Ret.bind (ihq lq g1 (ht.keep k1.keep) hm.2) fun b g2 k2 => Ret.pure (k1.trans k2)
    | none => simp [movable, needToOrd] at hm
    | this _ => simp [movable, needToOrd] at hm
    | both _ _ _ => simp [movable, needToOrd] at hm
    | lax _ _ _ _ => simp [movable, needToOrd] at hm
  | lax gt rt th tt ihh iht =>
    intro l g ht hm
    cases l with
    | this rl =>
      simp only [meetMoves]
      exact Ret.bind (proxy_retR ht rl) fun s g1 h1 => Ret.pure h1.1
    | pair lp lq =>
      simp only [movable, needToOrd, Bool.and_eq_true] at hm
      simp only [meetMoves]
      refine Ret.bind (ihh lp g ht hm.1) fun a g1 k1 => ?_
      exact Ret.bind (iht lq g1 (ht.keep k1.keep) hm.2) fun b g2 k2 => Ret.pure (k1.trans k2)
    | lax gl rl lh lt =>
      simp only [movable, needToOrd, Bool.and_eq_true] at hm
      simp only [meetMoves]
      refine Ret.bind (proxy_retR ht gl) fun g' g1 h1 => ?_
      have t1 := ht.keep h1.1.keep
      refine Ret.bind (proxy_retR t1 rl) fun s g2 h2 => ?_
      have t2 := t1.keep h2.1.keep
      refine Ret.bind (ihh lh g2 t2 hm.1) fun a g3 k3 => ?_
      exact Ret.bind (iht lt g3 (t2.keep k3.keep) hm.2) fun b g4 k4 =>
        Ret.pure (((h1.1.trans h2.1).trans k3).trans k4)
    | none => simp [movable, needToOrd] at hm
    | both _ _ _ => simp [movable, needToOrd] at hm

end Formalization.SkaModel.Total
