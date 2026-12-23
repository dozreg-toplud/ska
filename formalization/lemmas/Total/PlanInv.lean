import lemmas.Total.DemKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The invariant of the plan's cache (track TOT, run twenty-eight, task 1)

The driver of the model compiles the plan of a root class by class (`Drv.compileAll` along `plan`), from the cache
`c0` of the poke.  `PlanInv T S c0 C` is what every cache `C` of that walk has:

* `whole`: every class of `S` is wholly in `C` or wholly out (`WholeS`);
* `dom`: a bell with a sure need in `C` has a straight in `C` (`SureDom`);
* `canon`: a bell with a straight in `C` has one in the start cache `c0`, or its class WAS COMPILED: there is a
  cache `C0` below `C` (`CacheLe [] C0 C`) with nothing of the class (no straight, no sure need) under which the
  model's compile of the class returns, and `C` reads at the class as that result (straights and sure needs).

Rows first (executed 2026-12-23, native with the mug memo, the 20 streams of run twenty-three, harness
`T/t28/rows`: `PlanIns.lean.txt`, `gall.sh`): the Bool mirror of the three fields at every step of the plan of
every compile of the streams, 0 false.

* `ClsS S`: the table of classes: a bell is in its class, `S` is constant on a class, the two orders of a class have
  the same members.  (At the instance: `SccIs` through `sccOrd`.)  `ClsS.partS : PartS S`.
* `planInv_start` (THEOREM): the start cache has it, from `WholeS S c0` and `SureDom c0`.
* `planInv_step` (THEOREM): a compile of a class of `S` keeps it, and the cache behind is above the cache in front.
* `planInv_all` (THEOREM): so does `Drv.compileAll` along a list of classes of `S`.
* `clsS_sccOrd` (THEOREM): `ClsS` at the instance (`sccOrd` of what `+scc-of` computes, `SccIs`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- **The table of classes**: a bell is in its class, `S` is constant on a class, and the two orders of a class
have the same members. -/
structure ClsS (S : Bell → List Bell × List Bell) : Prop where
  self : ∀ b, b ∈ (S b).1
  same : ∀ k a, a ∈ (S k).1 → S a = S k
  ord : ∀ k, ∀ b ∈ (S k).2, b ∈ (S k).1
  mem : ∀ k, ∀ b ∈ (S k).1, b ∈ (S k).2

theorem ClsS.partS {S : Bell → List Bell × List Bell} (h : ClsS S) : PartS S where
  ord := h.ord
  part := fun k k' a ha ha' x hx => by
    have e : S k = S k' := (h.same k a ha).symm.trans (h.same k' a ha')
    rw [e]
    exact hx

/-- **The invariant of the plan's cache**, from the start cache `c0`. -/
structure PlanInv (T : Drv.Tab) (S : Bell → List Bell × List Bell) (c0 C : Drv.Cache) : Prop where
  whole : WholeS S C
  dom : SureDom C
  canon : ∀ k, (Drv.get C.nary k).isSome = true → (Drv.get c0.nary k).isSome = true ∨
    ∃ (fuel : Nat) (C0 : Drv.Cache) (log0 : List Drv.Ev) (r0 : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev),
      CacheLe [] C0 C ∧ (∀ x ∈ (S k).1, Drv.get C0.nary x = Option.none) ∧
      (∀ x ∈ (S k).1, Drv.get C0.sure x = Option.none) ∧
      Drv.compileScc T fuel (S k).1 (S k).2 C0 log0 = some r0 ∧
      ∀ x ∈ (S k).1, Drv.get C.nary x = Drv.get r0.1 x ∧ Drv.get C.sure x = Drv.get r0.2.1.sure x

/-- The start cache has the invariant. -/
theorem planInv_start {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 : Drv.Cache} (hw : WholeS S c0)
    (hd : SureDom c0) : PlanInv T S c0 c0 :=
  ⟨hw, hd, fun _ hk => Or.inl hk⟩

/-- **A compile of a class keeps the invariant**, and the cache behind it is above the cache in front. -/
theorem planInv_step {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 C : Drv.Cache} (hS : ClsS S)
    (hI : PlanInv T S c0 C) {n : Nat} {k : Bell} {log : List Drv.Ev}
    {r : Drv.Tbl (Straight TM) × Drv.Cache × List Drv.Ev}
    (h : Drv.compileScc T n (S k).1 (S k).2 C log = some r) : PlanInv T S c0 r.2.1 ∧ CacheLe [] C r.2.1 := by
  have hle : CacheLe [] C r.2.1 := compileScc_cacheLe (hS.ord k) (hI.whole k) h
  refine ⟨⟨fun k' => compileScc_whole h (hI.whole k') (hS.partS.part k k'),
    compileScc_sureDom (hS.ord k) h hI.dom, fun a ha => ?_⟩, hle⟩
  by_cases hall : ((S k).1.all fun b => (Drv.get C.nary b).isSome) = true
  · have e : r.2.1 = C := by
      unfold Drv.compileScc at h
      rw [if_pos hall] at h
      cases h
      rfl
    rw [e] at ha ⊢
    exact hI.canon a ha
  · have hnot := all_false_of_not hall
    cases hCa : Drv.get C.nary a with
    | some s =>
      rcases hI.canon a (by rw [hCa]; rfl) with h0 | ⟨f, C0, l0, r0, hle0, hn0, hs0, hc0, hrd⟩
      · exact Or.inl h0
      · refine Or.inr ⟨f, C0, l0, r0, hle0.trans hle, hn0, hs0, hc0, fun x hx => ?_⟩
        have hx' : (Drv.get C.nary x).isSome = true := hI.whole a a (hS.self a) (by rw [hCa]; rfl) x hx
        obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.mp hx'
        obtain ⟨k1, k2⟩ := compileScc_keepS (hS.ord k) (hI.whole k) h x s' hs'
        obtain ⟨g1, g2⟩ := hrd x hx
        exact ⟨by rw [k1, ← g1, hs'], by rw [k2, g2]⟩
    | none =>
      obtain ⟨fin, c', log'⟩ := r
      obtain ⟨h1, h2, h3⟩ := compileScc_fin hnot h
      have ha' : (Drv.get c'.nary a).isSome = true := ha
      rw [h1, get_append, hCa] at ha'
      have hmem : a ∈ (S k).1 := by
        cases hf : Drv.get fin a with
        | none => rw [hf] at ha'; cases ha'
        | some v => exact h2 a v hf
      have e : S a = S k := hS.same k a hmem
      obtain ⟨hn, hs⟩ := members_none (hI.whole k) hnot
      refine Or.inr ?_
      rw [e]
      refine ⟨n, C, log, (fin, c', log'), hle, hn, hs hI.dom, h, fun x hx => ⟨?_, rfl⟩⟩
      show Drv.get c'.nary x = Drv.get fin x
      rw [h1, get_append]
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (h3 x hx)
      rw [hw]
      rfl

/-- **`Drv.compileAll` along a list of classes keeps the invariant**, and its cache is above the cache in front. -/
theorem planInv_all {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 : Drv.Cache} (hS : ClsS S) {n : Nat} :
    ∀ (l : List (List Bell × List Bell)), (∀ so ∈ l, ∃ k, so = S k) → ∀ (C : Drv.Cache) (log : List Drv.Ev)
      (r : Drv.Cache × List Drv.Ev), PlanInv T S c0 C → Drv.compileAll T n l C log = some r →
      PlanInv T S c0 r.1 ∧ CacheLe [] C r.1
  | [], _, C, log, r, hI, h => by
    have e : some (C, log) = some r := h
    cases e
    exact ⟨hI, CacheLe.refl [] C⟩
  | (scc, order) :: l, hl, C, log, r, hI, h => by
    rw [Drv.compileAll] at h
    obtain ⟨r1, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k, hk⟩ := hl (scc, order) List.mem_cons_self
    have h1' : Drv.compileScc T n (S k).1 (S k).2 C log = some r1 := by rw [← hk]; exact h1
    obtain ⟨hI1, hle1⟩ := planInv_step hS hI h1'
    obtain ⟨hI2, hle2⟩ := planInv_all hS l (fun so hso => hl so (List.mem_cons_of_mem _ hso)) _ _ _ hI1 h2
    exact ⟨hI2, hle1.trans hle2⟩

/-! ## The instance -/

section Inst
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake
variable {M : Type → Type → Type} [Treap M]

/-- **The table of classes of the instance**: `ClsS` of `sccOrd`, from `SccIs` (what `+scc-of` computes). -/
theorem clsS_sccOrd {code : M Bell (VarEntry M)} {scc : Bell → List Bell} (hs : SccIs code scc) (T : Drv.Tab) :
    ClsS (sccOrd T scc) where
  self := fun b => sccIs_self hs b
  same := fun k a ha => by
    have e : scc a = scc k := sccIs_cls hs k a ha
    unfold sccOrd
    rw [e]
  ord := fun k b hb => (sccOrd_mem T scc k b).mp hb
  mem := fun k b hb => (sccOrd_mem T scc k b).mpr hb

end Inst

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.clsS_sccOrd
#print axioms Formalization.SkaModel.Total.planInv_step
#print axioms Formalization.SkaModel.Total.planInv_all
