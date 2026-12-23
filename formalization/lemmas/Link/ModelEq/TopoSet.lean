import lemmas.Link.ModelEq.SoftTab
import lemmas.Ska.OptTopo

/-!
# `+bb-topo` with `saw` as a set (track L2M)

```hoon
++  bb-topo
  |=  blocks=(map @uwoo blob)
  =|  saw=(set @uwoo)
  ..
  =.  saw  (~(put in saw) o)
  ..
  ?:  (~(has in saw) o1)  [out saw]
```

The model `dfs` / `bbTopo` (`lemmas/Ska/OptTopo.lean`) keeps `saw` as a LIST (`o :: saw`, `j.there ∈ saw`); the
Nock run holds a treap.  The twin `dfsT` / `bbTopoT` is on the set class of the model (`HoonSet S`: `put`, and
membership in `toList`, which is what `has:in` answers), with ONE refinement theorem:

* `dfsT_rel`: from a set and a list with the same members, the walk on the set and the walk on the list crash
  together, or return the same order `out` and again a set and a list with the same members.
* `bbTopoT_eq`: the arm on the set IS the model, `bbTopoT fuel bl = bbTopo fuel bl` (`saw` does not leave it).

The relation `SawOf s l` is "the same members".  NOTHING is asked of the list (the model's list can repeat a
label; membership is all that is read).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt

variable {Map : Type → Type} [HoonMap Map] {S : Type} [HoonSet S]

/-- The set `s` and the list `l` have the same members. -/
def SawOf (s : S) (l : List Nat) : Prop := ∀ x, x ∈ HoonSet.toList s ↔ x ∈ l

theorem SawOf.empty : SawOf (HoonSet.empty : S) [] := by
  intro x; simp [HoonSet.mem_empty]

theorem SawOf.put {s : S} {l : List Nat} (h : SawOf s l) (o : Nat) : SawOf (HoonSet.put s o) (o :: l) := by
  intro x; rw [HoonSet.mem_put, List.mem_cons, h x]

/-- A fold of two partial steps that keep a relation keeps it. -/
theorem foldlM_rel {α β γ : Type} {R : α → β → Prop} {f : α → γ → Option α} {g : β → γ → Option β}
    (h : ∀ a b x, R a b → OptRel R (f a x) (g b x)) :
    ∀ (l : List γ) (a : α) (b : β), R a b → OptRel R (l.foldlM f a) (l.foldlM g b)
  | [], a, b, r => by simpa [OptRel] using r
  | x :: l, a, b, r => by
      simp only [List.foldlM_cons, Option.bind_eq_bind]
      exact (h a b x r).bind fun a' b' r' => foldlM_rel h l a' b' r'

/-- The walk of `+bb-topo` with `saw` a set: `dfsT bl n o (out, saw)` is `dfs-buc` at `o`. -/
def dfsT (bl : Map Blob) : Nat → Nat → List Nat × S → Option (List Nat × S)
  | 0, _, _ => none
  | n + 1, o, (out, saw) =>
    (HoonMap.get bl o).bind fun b =>
      ((getJmps b.fin).foldlM (fun (acc : List Nat × S) j =>
          if j.there ∈ HoonSet.toList acc.2 then some acc else dfsT bl n j.there acc)
        (out, HoonSet.put saw o)).map
        fun r => (o :: r.1, r.2)

/-- `+bb-topo` with `saw` a set, with fuel. -/
def bbTopoT (S : Type) [HoonSet S] (fuel : Nat) (bl : Map Blob) : Option (List Nat) :=
  (dfsT (S := S) bl fuel 0 ([], HoonSet.empty)).map Prod.fst

/-- The same order, and the same members seen. -/
def TopoR (a : List Nat × S) (b : List Nat × List Nat) : Prop := a.1 = b.1 ∧ SawOf a.2 b.2

/-- **The walk on the set against the walk on the list.** -/
theorem dfsT_rel (bl : Map Blob) : ∀ (n o : Nat) (a : List Nat × S) (b : List Nat × List Nat), TopoR a b →
    OptRel TopoR (dfsT bl n o a) (dfs bl n o b)
  | 0, _, _, _, _ => by simp [dfsT, dfs, OptRel]
  | n + 1, o, (out, saw), (out', sawL), ⟨e, hs⟩ => by
      simp only at e
      subst e
      rw [dfsT, dfs]
      cases HoonMap.get bl o with
      | none => simp [OptRel]
      | some blk =>
        simp only [Option.bind_some]
        have hf := foldlM_rel (R := TopoR (S := S))
          (f := fun (acc : List Nat × S) (j : Jmp) =>
            if j.there ∈ HoonSet.toList acc.2 then some acc else dfsT bl n j.there acc)
          (g := fun (acc : List Nat × List Nat) (j : Jmp) =>
            if j.there ∈ acc.2 then some acc else dfs bl n j.there acc)
          (fun a b j r => by
            by_cases hm : j.there ∈ b.2
            · have hm' : j.there ∈ HoonSet.toList a.2 := (r.2 _).2 hm
              simpa [hm, hm', OptRel] using r
            · have hm' : j.there ∉ HoonSet.toList a.2 := fun h => hm ((r.2 _).1 h)
              simpa [hm, hm'] using dfsT_rel bl n j.there a b r)
          (getJmps blk.fin) (out, HoonSet.put saw o) (out, o :: sawL) ⟨rfl, hs.put o⟩
        revert hf
        cases (getJmps blk.fin).foldlM (fun (acc : List Nat × S) (j : Jmp) =>
            if j.there ∈ HoonSet.toList acc.2 then some acc else dfsT bl n j.there acc)
            (out, HoonSet.put saw o) <;>
          cases (getJmps blk.fin).foldlM (fun (acc : List Nat × List Nat) (j : Jmp) =>
            if j.there ∈ acc.2 then some acc else dfs bl n j.there acc) (out, o :: sawL) <;>
          simp [OptRel, TopoR]

/-- **`+bb-topo` on the set IS the model.** -/
theorem bbTopoT_eq (fuel : Nat) (bl : Map Blob) : bbTopoT S fuel bl = bbTopo fuel bl := by
  have h := dfsT_rel (S := S) bl fuel 0 ([], HoonSet.empty) ([], []) ⟨rfl, SawOf.empty⟩
  unfold bbTopoT bbTopo
  revert h
  cases dfsT (S := S) bl fuel 0 ([], HoonSet.empty) <;> cases dfs bl fuel 0 ([], []) <;> simp [OptRel, TopoR]
  intro h _
  exact h

end Link
end Formalization

#print axioms Formalization.Link.dfsT_rel
#print axioms Formalization.Link.bbTopoT_eq
