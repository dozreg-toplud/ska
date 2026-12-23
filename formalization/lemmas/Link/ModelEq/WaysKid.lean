import lemmas.Link.ModelEq.SoftTab
import lemmas.Run.Model.Ska.ShapeCollapse

/-!
# `+ways-to-inter1` with its table `kid` as a map (track L2M)

The model `waysToI1` (`lemmas/Run/Model/Ska/ShapeCollapse.lean`) keeps the map `kid` of the arm (Hoon line 7985:
by the block of a fork, the entries of its two sides) as an association list `WayKid`, read by `kidGut`, `kidHas`
and written by `kidPut`.  The table is INSIDE the arm (it is neither in the sample nor in the product), but the
Nock run holds a treap where the model holds the list, so a link needs the model on a map.

* `waysScanT`: the trap over the entries with `kid` a map of atom keys (`HoonMap`).  `waysScanT_rel`: from related
  tables it returns the same need, looks and order as `waysScan`, and related tables.
* `waysToI1T`: the arm on `waysScanT`.  `waysToI1T_eq`: it is EQUAL to `waysToI1` (the table does not leave it).

The relation `KidOf m kid`: the map answers every key as the first entry of the list with that key.  NOTHING is
asked of the list (`kidPut` overwrites every entry of a key, so duplicates would not matter).
-/

set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The value type of `kid`: the entries of the yes side and of the no side. -/
abbrev KidVal (S : Type) := List (WayEnt S) × List (WayEnt S)

/-- The map `m` holds what the association list `kid` holds. -/
def KidOf (m : Map (KidVal S)) (kid : WayKid S) : Prop :=
  ∀ f, HoonMap.get m f = (kid.find? (fun x => x.1 == f)).map (·.2)

theorem KidOf.empty : KidOf (HoonMap.empty : Map (KidVal S)) ([] : WayKid S) := by
  intro f; simp [HoonMap.get_empty]

theorem KidOf.gut {m : Map (KidVal S)} {kid : WayKid S} (h : KidOf m kid) (f : Nat) :
    (HoonMap.get m f).getD ([], []) = kidGut kid f := by
  rw [h f, kidGut]; cases kid.find? (fun x => x.1 == f) <;> rfl

theorem any_eq_find {α : Type} (l : List α) (p : α → Bool) : l.any p = (l.find? p).isSome := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.any_cons, List.find?_cons]; cases p a <;> simp [ih]

theorem KidOf.has {m : Map (KidVal S)} {kid : WayKid S} (h : KidOf m kid) (f : Nat) :
    (HoonMap.get m f).isSome = kidHas kid f := by
  rw [h f, kidHas, any_eq_find]; cases kid.find? (fun x => x.1 == f) <;> rfl

theorem find_map_same (kid : WayKid S) (f : Nat) (v : KidVal S) (hh : kidHas kid f = true) :
    (kid.map (fun x => if x.1 == f then (f, v) else x)).find? (fun x => x.1 == f) = some (f, v) := by
  induction kid with
  | nil => simp [kidHas] at hh
  | cons a t ih =>
    by_cases ha : (a.1 == f) = true
    · simp only [List.map_cons, List.find?_cons, ha, if_true, beq_self_eq_true]
    · have ha' : (a.1 == f) = false := by simpa using ha
      have ht : kidHas t f = true := by simpa [kidHas, ha'] using hh
      simp only [List.map_cons, List.find?_cons, ha', Bool.false_eq_true, if_false]
      exact ih ht

theorem find_map_other (kid : WayKid S) (f f' : Nat) (v : KidVal S) (hf : f' ≠ f) :
    (kid.map (fun x => if x.1 == f then (f, v) else x)).find? (fun x => x.1 == f') =
      kid.find? (fun x => x.1 == f') := by
  induction kid with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : (a.1 == f) = true
    · have e : a.1 = f := by simpa using ha
      have h1 : (f == f') = false := by simpa using (fun h : f = f' => hf h.symm)
      have h2 : (a.1 == f') = false := by rw [e]; exact h1
      simp only [List.map_cons, ha, if_true, List.find?_cons, h1, h2]
      exact ih
    · have ha' : (a.1 == f) = false := by simpa using ha
      simp only [List.map_cons, List.find?_cons, ha', Bool.false_eq_true, if_false]
      cases (a.1 == f') with
      | false => exact ih
      | true => rfl

/-- `+put:by` is `kidPut`. -/
theorem KidOf.put {m : Map (KidVal S)} {kid : WayKid S} (h : KidOf m kid) (f : Nat) (v : KidVal S) :
    KidOf (HoonMap.put m f v) (kidPut kid f v) := by
  intro f'
  rw [HoonMap.get_put, h f']
  unfold kidPut
  by_cases hf : f' = f
  · subst hf
    by_cases hh : kidHas kid f' = true
    · simp only [hh, if_true, find_map_same kid f' v hh, Option.map_some]
    · have hh' : kidHas kid f' = false := by simpa using hh
      simp [hh', List.find?_cons]
  · by_cases hh : kidHas kid f = true
    · simp only [hf, hh, if_true, if_false, find_map_other kid f f' v hf]
    · have hh' : kidHas kid f = false := by simpa using hh
      have h1 : (f == f') = false := by simpa using (fun e : f = f' => hf e.symm)
      simp [hf, hh', List.find?_cons, h1]

/-- The trap of `+ways-to-inter1` over the entries, with `kid` a map. -/
def waysScanT : List (WayEnt S) → NeedOrd → S → List Nat → Map (KidVal S) →
    NeedOrd × S × List Nat × Map (KidVal S)
  | [], ned, lok, ord, kid => (ned, lok, ord, kid)
  | (way, eNed, eLok) :: rest, ned, lok, ord, kid =>
    match way with
    | [] => waysScanT rest (uniOrd eNed ned) (HoonSet.uni lok eLok) ord kid
    | (f, y) :: tw =>
      let k := (HoonMap.get kid f).getD ([], [])
      let new : WayEnt S := (tw, eNed, eLok)
      waysScanT rest ned lok (if (HoonMap.get kid f).isSome then ord else f :: ord)
        (HoonMap.put kid f (if y then (new :: k.1, k.2) else (k.1, new :: k.2)))

/-- The trap on a map against the trap on the list: the same need, looks and order, related tables. -/
theorem waysScanT_rel : ∀ (ents : List (WayEnt S)) (ned : NeedOrd) (lok : S) (ord : List Nat)
    (m : Map (KidVal S)) (kid : WayKid S), KidOf m kid →
    (waysScanT ents ned lok ord m).1 = (waysScan ents ned lok ord kid).1 ∧
    (waysScanT ents ned lok ord m).2.1 = (waysScan ents ned lok ord kid).2.1 ∧
    (waysScanT ents ned lok ord m).2.2.1 = (waysScan ents ned lok ord kid).2.2.1 ∧
    KidOf (waysScanT ents ned lok ord m).2.2.2 (waysScan ents ned lok ord kid).2.2.2
  | [], ned, lok, ord, m, kid, h => ⟨rfl, rfl, rfl, h⟩
  | ([], eNed, eLok) :: rest, ned, lok, ord, m, kid, h => by
      rw [waysScanT, waysScan]; exact waysScanT_rel rest _ _ _ m kid h
  | ((f, y) :: tw, eNed, eLok) :: rest, ned, lok, ord, m, kid, h => by
      rw [waysScanT, waysScan]
      simp only [h.gut f, h.has f]
      exact waysScanT_rel rest _ _ _ _ _ (h.put f _)

/-- **`+ways-to-inter1`** on the map. -/
def waysToI1T : Nat → NeedOrd → S → List (WayEnt S) → Option (I1 S)
  | 0, _, _, _ => Option.none
  | fuel + 1, ned, lok, ents =>
    let r := waysScanT (Map := Map) ents ned lok [] HoonMap.empty
    (r.2.2.1.reverse.mapM fun f =>
      let k := (HoonMap.get r.2.2.2 f).getD ([], [])
      (waysToI1T fuel NeedOrd.none HoonSet.empty k.1.reverse).bind fun y =>
        (waysToI1T fuel NeedOrd.none HoonSet.empty k.2.reverse).map fun n => (y, n)).map fun fk =>
      I1.mk r.1 r.2.1 fk

/-- The arm on the map IS the model (the table does not leave the arm). -/
theorem waysToI1T_eq : ∀ (fuel : Nat) (ned : NeedOrd) (lok : S) (ents : List (WayEnt S)),
    waysToI1T (Map := Map) fuel ned lok ents = waysToI1 fuel ned lok ents
  | 0, _, _, _ => rfl
  | fuel + 1, ned, lok, ents => by
      obtain ⟨h1, h2, h3, h4⟩ := waysScanT_rel (Map := Map) ents ned lok [] HoonMap.empty [] KidOf.empty
      rw [waysToI1T, waysToI1]
      simp only [h1, h2, h3, h4.gut, waysToI1T_eq fuel]

end Link
end Formalization

#print axioms Formalization.Link.waysScanT_rel
#print axioms Formalization.Link.waysToI1T_eq
