import proofs.Total.Scc
import proofs.Total.SccLoopRet
import proofs.Total.UnaryStable
import proofs.Total.Glue
import proofs.Sound.Analysis.TarjanSccOfSem
import proofs.Sound.Analysis.PokeAna

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The nouns of the call graph, a fuel by choice, and the write-back of `nary`

What the instance of the arms `+scc-of` and `+compile-unary` in the poke model is made from (`InstanceX.lean` has the
instance, `armsX`):

* `setN`, `jugN`, `callsN`, `sccsN`: the nouns of `calls.long-ska` and `sccs.cache`, built from the treaps of the state
  by the model's own `+put:by` and `+put:in`; `scoOK_enc`: they are maps of sets by construction.
* `fuelOf`, `fuelOf_spec`: a fuel at which a property holds, when there is one, chosen classically.
* `get_foldr_put`, `tbl_get_mem`, `tbl_get_of_mem`, `naryOK_write`: the write-back of the driver's `nary` into the
  treap of the state keeps `NaryOK`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {J H CR R : Type}

/-! ## The nouns of `calls` and `sccs` -/

/-- The set noun of a list of bells: `+put:in` from `~`. -/
def setN (l : List Bell) : Noun := (scoSetN (l.map Bell.toNoun)).getD (A 0)

theorem setN_isSet (l : List Bell) : IsSet mugF (setN l) := by
  obtain ⟨S, h, hs, -⟩ := scoSetN_spec (l.map Bell.toNoun)
  simp [setN, h, hs]

/-- `+put:by` of a list of pairs into a map noun. -/
def jugFold (l : List (Noun × Noun)) (acc : Noun) : Option Noun := l.foldlM (fun a p => putF mugF p.1 p.2 a) acc

theorem jugFold_ok : ∀ (l : List (Noun × Noun)) (acc : Noun), IsMap mugF acc → (∀ p ∈ l, IsSet mugF p.2) →
    (∀ k v, Get acc k v → IsSet mugF v) →
    ∃ out, jugFold l acc = some out ∧ IsMap mugF out ∧ ∀ k v, Get out k v → IsSet mugF v
  | [], acc, h, _, hv => ⟨acc, rfl, h, hv⟩
  | p :: l, acc, h, hl, hv => by
    obtain ⟨o, ho, hom, hog⟩ := putF_spec mugF acc p.1 p.2 h
    obtain ⟨out, h1, h2, h3⟩ := jugFold_ok l o hom (fun q hq => hl q (List.mem_cons_of_mem _ hq)) (fun k v hg => by
      rcases (hog k v).mp hg with ⟨-, rfl⟩ | ⟨-, hg'⟩
      · exact hl p List.mem_cons_self
      · exact hv k v hg')
    refine ⟨out, ?_, h2, h3⟩
    unfold jugFold at h1 ⊢
    simp [List.foldlM_cons, ho, h1]

/-- The jug noun (a map of sets) of a list of bells with their lists. -/
def jugN (l : List (Bell × List Bell)) : Noun :=
  (jugFold (l.map fun p => (p.1.toNoun, setN p.2)) (A 0)).getD (A 0)

theorem jugN_ok (l : List (Bell × List Bell)) : IsMap mugF (jugN l) ∧ ∀ k v, Get (jugN l) k v → IsSet mugF v := by
  obtain ⟨out, h1, h2, h3⟩ := jugFold_ok (l.map fun p => (p.1.toNoun, setN p.2)) (A 0) IsMap.nil
    (fun p hp => by obtain ⟨q, -, rfl⟩ := List.mem_map.mp hp; exact setN_isSet q.2) (fun k v h => absurd h Get_atom)
  simp only [jugN, h1, Option.getD_some]
  exact ⟨h2, h3⟩

/-- The noun of `calls.long-ska`, from the entries of the code table. -/
def callsN (code : M Bell (VarEntry M)) : Noun :=
  jugN ((Treap.tap code).map fun p => (p.1, (Treap.tap p.2.calls).map Prod.fst))

/-- The noun of `sccs.cache`. -/
def sccsN (sccs : M Bell (M Bell Unit)) : Noun :=
  jugN ((Treap.tap sccs).map fun p => (p.1, (Treap.tap p.2).map Prod.fst))

/-- The two nouns are maps of sets: the hypothesis of `scoMiss_total` and `scoMiss_spec`. -/
theorem scoOK_enc (code : M Bell (VarEntry M)) (sccs : M Bell (M Bell Unit)) : ScoOK (callsN code) (sccsN sccs) :=
  ⟨(jugN_ok _).1, (jugN_ok _).2, (jugN_ok _).1⟩

/-! ## `+compile-unary` -/

open Classical in
/-- A fuel at which `P` holds, when there is one. -/
noncomputable def fuelOf (P : Nat → Prop) : Nat := if h : ∃ n, P n then Classical.choose h else 0

theorem fuelOf_spec {P : Nat → Prop} (h : ∃ n, P n) : P (fuelOf P) := by
  unfold fuelOf
  rw [dite_eq_left h]
  exact Classical.choose_spec h

/-! ## The write-back keeps `NaryOK` -/

theorem get_foldr_put {α : Type} (m : M Bell α) : ∀ (l : Drv.Tbl α) (k : Bell),
    Treap.get (l.foldr (fun p acc => Treap.put acc p.1 p.2) m) k = (Drv.get l k).or (Treap.get m k)
  | [], _ => rfl
  | (k0, v) :: l, k => by
    simp only [List.foldr_cons, Treap.get_put, Drv.get]
    by_cases e : k = k0
    · subst e
      simp
    · have e' : ¬ k0 = k := fun h => e h.symm
      simp only [ite_eq_right e, ite_eq_right e']
      exact get_foldr_put m l k

theorem tbl_get_mem {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), Drv.get l k = some v → (k, v) ∈ l
  | [], _, _, h => by cases h
  | (k0, v0) :: l, k, v, h => by
    simp only [Drv.get] at h
    by_cases e : k0 = k
    · rw [ite_eq_left e] at h
      cases h
      subst e
      exact List.mem_cons_self ..
    · rw [ite_eq_right e] at h
      exact List.mem_cons_of_mem _ (tbl_get_mem l k v h)

theorem tbl_get_of_mem {α : Type} : ∀ (l : Drv.Tbl α) (k : Bell) (v : α), (k, v) ∈ l →
    (∀ v', (k, v') ∈ l → v' = v) → Drv.get l k = some v
  | [], _, _, h, _ => by cases h
  | (k0, v0) :: l, k, v, h, hu => by
    simp only [Drv.get]
    by_cases e : k0 = k
    · subst e
      rw [ite_eq_left rfl, hu v0 (List.mem_cons_self ..)]
    · rw [ite_eq_right e]
      rcases List.mem_cons.mp h with h | h
      · cases h
        exact absurd rfl e
      · exact tbl_get_of_mem l k v h (fun v' hv' => hu v' (List.mem_cons_of_mem _ hv'))

/-- **The write-back of the driver's `nary` into the treap of the state keeps `NaryOK`.** -/
theorem naryOK_write {m : M Bell (Straight TM)} {l : Drv.Tbl (Straight TM)} (hm : NaryOK (Treap.tap m))
    (hl : NaryOK l) : NaryOK (Treap.tap (l.foldr (fun p acc => Treap.put acc p.1 p.2) m)) := by
  intro k s hk
  have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
  rw [get_foldr_put] at h1
  cases hg : Drv.get l k with
  | some v =>
    rw [hg] at h1
    cases h1
    exact hl k _ hg
  | none =>
    rw [hg] at h1
    have h2 : Treap.get m k = some s := h1
    exact hm k s (tbl_get_of_mem _ k s ((Treap.mem_tap m k s).mpr h2) (fun v' hv' => by
      have h3 := (Treap.mem_tap m k v').mp hv'
      rw [h2] at h3
      cases h3
      rfl))

end Formalization.SkaModel.Total
