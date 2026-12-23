import lemmas.Link.Drv.Closing
import lemmas.Link.Drv.RunForm

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The binders of the links of `+run` / `+run-shape` at the closing induction (track DRV, run three)

`RunForm.lean` states what the link of the trap of `+run` (and of the gate of `+run-shape`) takes of the
environments: `RunLaws Le P E env e0` (`ShapeLaws` for the shape walk).  This file gives the instance at which the
closing induction uses those links, inside the compile of the class of `x` (`Closing.lean`):

* the environments are caches, `Le := CacheLe (S x).1`, `E := viewX co S x`, `P := PX co T S c0 U x`;
* `env C := Drv.envOf T scc ml top (over run C)`: the environment of the member step under the cache `C` with
  the RUNNING sure needs `run` of the class (`Class.lean`);
* `e0 := V`, the driving cache of `class_drive`: below the plan's cache `U`, with no sure need of a member.

The clause `drv` (the environment of a Nock cache with `PX` reads as the driving one) holds through `U`: a bell
with a need in both caches is a member (its sure need is the running one in both) or has a straight in both, and a
cache below `U` has the sure need of `U` at a bell with a straight.  So the form handed to track PIL has the
instance that `BodyLink` needs.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total

section Drive

variable {T : Drv.Tab} {scc : List Bell} {ml top run : Drv.Tbl NeedOrd} {A D U : Drv.Cache}

/-- **The sure need read at a bell with a need in two caches below `U`**, under the same running sure needs: a
member has none in either cache; another bell has a straight in both, so the sure need of `U`. -/
theorem sureGet_drive (hA : CacheLe [] A U) (hD : CacheLe [] D U)
    (hAs : ∀ a ∈ scc, Drv.get A.sure a = Option.none) (hDs : ∀ a ∈ scc, Drv.get D.sure a = Option.none)
    {b : Bell} {nd : NeedOrd} (hh : T.hot b = Option.none)
    (h1 : Drv.needOf T scc ml top (over run A) b = some nd)
    (h0 : Drv.needOf T scc ml top (over run D) b = some nd) :
    Drv.get (over run A).sure b = Drv.get (over run D).sure b := by
  show Drv.get (run ++ A.sure) b = Drv.get (run ++ D.sure) b
  rw [Total.get_append, Total.get_append]
  by_cases hb : b ∈ scc
  · rw [hAs b hb, hDs b hb]
  · unfold Drv.needOf at h1 h0
    rw [hh] at h1 h0
    simp only [if_neg hb] at h1 h0
    have a1 : (Drv.get A.nary b).isSome = true := by
      have h1' : (Drv.get A.nary b).map (·.need) = some nd := h1
      cases hg : Drv.get A.nary b with
      | none => rw [hg] at h1'; cases h1'
      | some s => rfl
    have d1 : (Drv.get D.nary b).isSome = true := by
      have h0' : (Drv.get D.nary b).map (·.need) = some nd := h0
      cases hg : Drv.get D.nary b with
      | none => rw [hg] at h0'; cases h0'
      | some s => rfl
    rw [← hA.2 b (Or.inl a1), ← hD.2 b (Or.inl d1)]

theorem sureOf_drive (hA : CacheLe [] A U) (hD : CacheLe [] D U)
    (hAs : ∀ a ∈ scc, Drv.get A.sure a = Option.none) (hDs : ∀ a ∈ scc, Drv.get D.sure a = Option.none)
    {b : Bell} {nd : NeedOrd} (h1 : Drv.needOf T scc ml top (over run A) b = some nd)
    (h0 : Drv.needOf T scc ml top (over run D) b = some nd) :
    Drv.sureOf T (over run A) b = Drv.sureOf T (over run D) b := by
  unfold Drv.sureOf
  cases hh : T.hot b with
  | some x => rfl
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, if_false]
    rw [sureGet_drive hA hD hAs hDs hh h1 h0]

/-- **The environment of `+run` under a cache below `U` reads as the one under another cache below `U`.** -/
theorem callAgree_drive (hA : CacheLe [] A U) (hD : CacheLe [] D U)
    (hAs : ∀ a ∈ scc, Drv.get A.sure a = Option.none) (hDs : ∀ a ∈ scc, Drv.get D.sure a = Option.none) :
    CallAgree (Drv.envOf T scc ml top (over run A)) (Drv.envOf T scc ml top (over run D)) where
  pure := rfl
  ring := rfl
  cod := rfl
  konst := rfl
  sure := fun b nd h1 h0 => sureOf_drive hA hD hAs hDs h1 h0
  sof := fun m p q b nd nd' h1 h0 => by
    show Drv.sofTestS (sndOf T.code) T.flag (Drv.sureOf T (over run A)) m p q b nd =
      Drv.sofTestS (sndOf T.code) T.flag (Drv.sureOf T (over run D)) m p q b nd
    unfold Drv.sofTestS
    rw [sureOf_drive hA hD hAs hDs h1 h0]
  sofThis := fun m p q b => Drv.sofTestS_this _ _ _ m p q b

/-- The same for the environment of `+run-shape`. -/
theorem shapeAgree_drive (hA : CacheLe [] A U) (hD : CacheLe [] D U)
    (hAs : ∀ a ∈ scc, Drv.get A.sure a = Option.none) (hDs : ∀ a ∈ scc, Drv.get D.sure a = Option.none) :
    ShapeAgree (Drv.senvOf T scc ml top (over run A)) (Drv.senvOf T scc ml top (over run D)) where
  jet := rfl
  pure := rfl
  cod := rfl
  konst := rfl
  sure := fun b nd h1 h0 hj => by
    have hh : T.hot b = Option.none := by
      have hj' : (T.hot b).isSome = false := hj
      cases e : T.hot b with
      | none => rfl
      | some x => rw [e] at hj'; cases hj'
    show (Drv.get (over run A).sure b).getD NeedOrd.none = (Drv.get (over run D).sure b).getD NeedOrd.none
    rw [sureGet_drive hA hD hAs hDs hh h1 h0]

end Drive

section Inst

variable {κ : Type} {co : κ → Drv.Cache} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U : Drv.Cache}

/-- **The binder of the link of `+run` at mono `|`, inside the compile of the class of `x`**: for the member
step under the running sure needs `run`, driven by the cache `V` of `class_drive`. -/
theorem runLaws_X {x : Bell} {scc : List Bell} (ml top run : Drv.Tbl NeedOrd) (hsub : ∀ b ∈ scc, b ∈ (S x).1)
    {V : Drv.Cache} (hVU : CacheLe [] V U) (hVX : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) :
    RunLaws (CacheLe (S x).1) (PX co T S c0 U x) (viewX co S x)
      (fun C => Drv.envOf T scc ml top (over run C)) V where
  le := fun C C' h => envOf_le (over_le h run) hsub
  drv := fun c hP => callAgree_drive hP.1.le hVU (fun a ha => stripS_sure_in (hsub a ha))
    (fun a ha => hVX a (hsub a ha))

/-- **The binder of the link of `+run-shape`**, at the same instance. -/
theorem shapeLaws_X {x : Bell} {scc : List Bell} (ml top run : Drv.Tbl NeedOrd) (hsub : ∀ b ∈ scc, b ∈ (S x).1)
    {V : Drv.Cache} (hVU : CacheLe [] V U) (hVX : ∀ a ∈ (S x).1, Drv.get V.sure a = Option.none) :
    ShapeLaws (CacheLe (S x).1) (PX co T S c0 U x) (viewX co S x)
      (fun C => Drv.senvOf T scc ml top (over run C)) V where
  le := fun C C' h => senvOf_le (over_le h run) hsub
  drv := fun c hP => shapeAgree_drive hP.1.le hVU (fun a ha => stripS_sure_in (hsub a ha))
    (fun a ha => hVX a (hsub a ha))

end Inst

end Formalization.Link

#print axioms Formalization.Link.callAgree_drive
#print axioms Formalization.Link.shapeAgree_drive
#print axioms Formalization.Link.runLaws_X
#print axioms Formalization.Link.shapeLaws_X
