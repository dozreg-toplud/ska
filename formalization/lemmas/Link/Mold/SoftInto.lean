import lemmas.Link.Mold.SoftSplit
import lemmas.Link.Mold.IntoNeed
import lemmas.Hoon.Axis

/-!
# `+soft-into` (helper k20)

`softIntoH` is `+soft-into` with the steps of the Hoon: the assertion `?>  (soft-sane o.e sure.e)`, then `+got:by`, and
the loop `softIntoLoopH`, which stops at `=(1 rut)` alone (the model's loop at `rut ≤ 1`: its axis is never 0) and has
the test of `+cap` outside the values (`fun_induction` does not split a test inside an argument).  At the axes 0 of `rut`
and `s`, where the Hoon's `+cap` and `+peg` crash, it crashes; `+soft-into` never comes there (`softInto_eqH`).
The mode of `gen` through `+into-need`, `+into-sure` and the two (`KeepsDrop`, `KeepsDropS`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

theorem pegF_ne (s c : Nat) (hs : s ≠ 0) (hc : c ≠ 0) : Hoon.pegF s c ≠ 0 := by
  have := Hoon.pegF_pos s (by omega) c (by omega); omega

/-- The loop of `+soft-into` as the Hoon goes round. -/
def softIntoLoopH (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt S)) (ned : Need) (s rut : Nat)
    (out : List (LazyEnt S)) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) :=
  if _h1 : rut = 1 then pure (bd, out) else
  match ned with
  | Need.none => pure (bd, out)
  | Need.pair pn qn =>
    if _h0 : rut = 0 then crashS else
    if _hs : s = 0 then crashS else
    if _hc : cap rut = 2 then
      match needFrom (Hoon.pegF s 3) qn with
      | Option.none => crashS
      | some nf => do
        let b ← softMake p (Hoon.pegF s 3) (Hoon.pegF s 3) way (⟨nf, HoonSet.empty⟩ : Sure S)
        softIntoLoopH p way bd pn (Hoon.pegF s 2) (mas rut) (b ++ out)
    else
      match needFrom (Hoon.pegF s 2) pn with
      | Option.none => crashS
      | some nf => do
        let b ← softMake p (Hoon.pegF s 2) (Hoon.pegF s 2) way (⟨nf, HoonSet.empty⟩ : Sure S)
        softIntoLoopH p way bd qn (Hoon.pegF s 3) (mas rut) (b ++ out)
  | _ => crashS
termination_by rut
decreasing_by all_goals exact mas_lt rut (by omega)

theorem softIntoLoop_eqH (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt S)) : ∀ (rut : Nat) (ned : Need) (s : Nat)
    (out : List (LazyEnt S)), rut ≠ 0 → s ≠ 0 →
    (softIntoLoop p way bd ned s rut out : CMS Map _) = softIntoLoopH p way bd ned s rut out := by
  intro rut
  induction rut using Nat.strongRecOn with
  | _ rut ih =>
    intro ned s out h0 hs
    by_cases h1 : rut = 1
    · subst h1; rw [softIntoLoop.eq_def, softIntoLoopH.eq_def]; simp
    · have h2 : 2 ≤ rut := by omega
      have hl : ¬ rut ≤ 1 := by omega
      have hm := mas_lt rut h2
      have hm0 : mas rut ≠ 0 := by have := masK9_pos rut h2; omega
      have hp : ∀ c, 1 ≤ c → Hoon.pegF s c ≠ 0 := fun c hc => by
        have := Hoon.pegF_pos s (by omega) c hc; omega
      rw [softIntoLoop.eq_def, softIntoLoopH.eq_def]
      cases ned with
      | none => simp [hl, h1]
      | this r => simp [hl, h1]
      | both r a b => simp [hl, h1]
      | lax g r a b => simp [hl, h1]
      | pair pn qn =>
        by_cases hc : cap rut = 2
        · simp only [hl, h1, h0, hs, hc, dite_false, dite_true, if_true]
          cases needFrom (Hoon.pegF s 3) qn with
          | none => rfl
          | some nf => simp only []; congr 1; funext b; exact ih _ hm _ _ _ hm0 (hp 2 (by omega))
        · have h3 : cap rut = 3 := (Compiler.cap_cases rut h2).resolve_left hc
          simp only [hl, h1, h0, hs, h3, dite_false, if_false, show ¬ (3 : Nat) = 2 by decide]
          cases needFrom (Hoon.pegF s 2) pn with
          | none => rfl
          | some nf => simp only []; congr 1; funext b; exact ih _ hm _ _ _ hm0 (hp 3 (by omega))

/-- `+soft-into` with the steps of the Hoon. -/
def softIntoH (e : LazyEnt S) (axe : Nat) : CMS Map (List (LazyEnt S) × List (LazyEnt S)) := do
  let b ← softSane e.o e.sure
  if b then do
    let p ← sofpGot e.o
    softEnd e.o
    let (don, rec) ← liftS (intoSure axe e.sure p.o)
    let bd ← softMake p axe 1 e.way don
    let bl ← softMake ⟨p.o, 0, p.pre⟩ 1 1 e.way (⟨Need.none, rec.lok⟩ : Sure S)
    softIntoLoopH p e.way bd rec.ned 1 axe bl
  else crashS

theorem intoSure_zero (sur : Sure S) (o : Nat) (g : Gen Map) : intoSure 0 sur o g = none := by
  unfold intoSure
  cases intoLok 0 sur.lok <;> simp [intoNeed]

theorem softInto_eqH (e : LazyEnt S) (axe : Nat) : (softInto e axe : CMS Map _) = softIntoH e axe := by
  by_cases h0 : axe = 0
  · subst h0
    funext s
    unfold softInto softIntoH softSaneGot softSane sofpGot
    simp only [bind, StateT.bind]
    rcases hg : HoonMap.get s.sofp e.o with _ | p
    · simp only [Option.bind_none, Option.map_none]
    · simp only [Option.bind_some, Option.map_some]
      rcases hl : softLook p e.sure.lok with _ | _ | _ <;>
        simp [crashS, StateT.bind, bind, hg, hl, pure, StateT.pure, liftS, intoSure_zero, softEnd]
  · funext s
    unfold softInto softIntoH softSaneGot softSane sofpGot
    simp only [bind, StateT.bind, softIntoLoop_eqH _ _ _ axe _ 1 _ h0 Nat.one_ne_zero]
    rcases hg : HoonMap.get s.sofp e.o with _ | p
    · simp only [Option.bind_none, Option.map_none]
    · simp only [Option.bind_some, Option.map_some]
      rcases hl : softLook p e.sure.lok with _ | _ | _ <;>
        simp [crashS, StateT.bind, bind, hg, hl, pure, StateT.pure]

/-! ## The mode of `gen` -/

theorem keepsDrop_intoLoop (o : Nat) (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole) :
    KeepsDrop (intoLoop o axe ned tack ops : CM Map (Need × Need)) := by
  induction axe using Nat.strongRecOn generalizing ned tack ops with
  | _ axe ih =>
    rw [intoLoop.eq_def]
    by_cases h1 : axe ≤ 1
    · simp only [h1, dite_true]; infer_instance
    · have := fun n t p => ih _ (mas_lt axe (by omega)) n t p
      simp only [h1, dite_false]
      cases ned <;> keeps_drop

instance keepsDrop_intoNeedK (axe : Nat) (ned : Need) (o : Nat) : KeepsDrop (intoNeed axe ned o : CM Map (Need × Need)) := by
  unfold intoNeed
  have := fun n t p => keepsDrop_intoLoop (Map := Map) o axe n t p
  keeps_drop

instance keepsDrop_intoSureK (axe : Nat) (sur : Sure S) (o : Nat) : KeepsDrop (intoSure axe sur o : CM Map (Sure S × Sure S)) :=
  ⟨fun g r h => by
    unfold intoSure at h
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨_, _, ⟨w, h1, rfl⟩⟩ := h
    exact drop_of (m := intoNeed axe sur.ned o) h1⟩

instance keepsDropS_softIntoLoopH (p : SoftPart) (way : LazyWay) (bd : List (LazyEnt S)) (ned : Need) (s rut : Nat)
    (out : List (LazyEnt S)) : KeepsDropS (softIntoLoopH p way bd ned s rut out : CMS Map _) := by
  fun_induction softIntoLoopH (Map := Map) p way bd ned s rut out <;> first
    | infer_instance
    | (apply keepsDropS_bind' inferInstance; intro b; first | assumption | (rename_i ih; exact ih b))

instance keepsDropS_softIntoH (e : LazyEnt S) (axe : Nat) : KeepsDropS (softIntoH e axe : CMS Map _) := by
  unfold softIntoH; keeps_dropS

instance keepsDropS_softInto (e : LazyEnt S) (axe : Nat) : KeepsDropS (softInto e axe : CMS Map _) := by
  rw [softInto_eqH]; infer_instance

end Link
end Formalization

#print axioms Formalization.Link.softInto_eqH
#print axioms Formalization.Link.keepsDropS_softInto
