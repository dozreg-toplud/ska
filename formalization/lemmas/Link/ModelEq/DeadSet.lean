import lemmas.Link.ModelEq.TopoSet
import lemmas.Link.Lib.CSet
import lemmas.Ska.AnaInv
import lemmas.Ska.OptDead

/-!
# `+remove-dead-code` with `saw` as a set (track OPB)

```hoon
++  remove-dead-code
  |=  [blocks=(map @uwoo blob) rev-topo=(list @uwoo)]
  =|  new=(map @uwoo blob)
  =|  saw=(set @uvre)
  ..
  =.  saw  (~(gas in saw) (get-regs fin.b))
  ..
  ?:  &(?=(^ dest) !(~(has in saw) u.dest))  $(old-body t.old-body)
  ..  saw  (~(gas in saw) (get-regs i.old-body))
```

The model `Opt.deadBody` / `Opt.removeDeadCode` (`lemmas/Ska/OptDead.lean`) keeps `saw` as a LIST (`poleRegs op ++
saw`, `d ∈ saw`); the Nock run holds a treap.  The twin `deadBodyT` / `removeDeadCodeT` keeps a set of the driver
(`FinMap Nat Unit`, the type the mold `(set @uvre)` has in the link tables; `+gas:in` is `l.foldl Treap.ins s`,
`+has:in` is `Treap.has`), and differs from the model in that one type only.

* `deadBodyT_rel`: from a set and a list with the same members, the same new body and again the same members.
* **`removeDeadCodeT_eq`**: the arm on the set IS the model, with NO side condition (`saw` does not leave it).

The walk takes the registers of a terminator as a parameter `regs` (`deadStepT`): the model's `finRegs` here; the
Nock of `+get-regs` answers `~` at `%lti` (`finRegsH`, `lemmas/Link/Mold/Op.lean`), which is the instance of
`lemmas/Link/Mold/OptDead.lean`.  Nothing here is a link; the statements are about the model only.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.Opt SkaModel.Ana Compiler

variable {Map : Type → Type} [HoonMap Map]

/-- The set `s` of the driver and the list `l` have the same members. -/
def SeenOf (s : FinMap Nat Unit) (l : List Nat) : Prop := ∀ x, Treap.has s x = true ↔ x ∈ l

theorem SeenOf.empty : SeenOf (Treap.empty : FinMap Nat Unit) [] := by
  intro x; simp [Treap.has, Treap.get_empty]

/-- `+gas:in` on the set, `++` on the list. -/
theorem SeenOf.gas {s : FinMap Nat Unit} {l : List Nat} (h : SeenOf s l) (r : List Nat) :
    SeenOf (r.foldl Treap.ins s) (r ++ l) := by
  intro x; rw [Treap.has_silt_aux, List.mem_append, h x]

/-- The inner loop over the reversed body, with `saw` a set. -/
noncomputable def deadBodyT : List Pole → List Pole → FinMap Nat Unit → List Pole × FinMap Nat Unit
  | [], nb, saw => (nb, saw)
  | op :: rest, nb, saw =>
    match safeAssign op with
    | some d =>
      if Treap.has saw d = true then deadBodyT rest (op :: nb) ((poleRegs op).foldl Treap.ins saw)
      else deadBodyT rest nb saw
    | none => deadBodyT rest (op :: nb) ((poleRegs op).foldl Treap.ins saw)

/-- One block of the walk over `rev-topo`, with `saw` a set; `regs` gives the registers of the terminator. -/
noncomputable def deadStepT (regs : Termin → List Nat) (bl : Map Blob) (acc : Map Blob × FinMap Nat Unit) (o : Nat) :
    Option (Map Blob × FinMap Nat Unit) :=
  (HoonMap.get bl o).map fun b =>
    (HoonMap.put acc.1 o { b with body := (deadBodyT b.body.reverse [] ((regs b.fin).foldl Treap.ins acc.2)).1 },
      (deadBodyT b.body.reverse [] ((regs b.fin).foldl Treap.ins acc.2)).2)

/-- `+remove-dead-code` with `saw` a set. -/
noncomputable def removeDeadCodeT (bl : Map Blob) (revTopo : List Nat) : Option (Map Blob) :=
  (revTopo.foldlM (deadStepT finRegs bl) (HoonMap.empty, Treap.empty)).map Prod.fst

/-- The same first part, and the same members seen. -/
def SeenR {α : Type} (a : α × FinMap Nat Unit) (b : α × List Nat) : Prop := a.1 = b.1 ∧ SeenOf a.2 b.2

/-- **The inner loop on the set against the inner loop on the list.** -/
theorem deadBodyT_rel : ∀ (rest nb : List Pole) (s : FinMap Nat Unit) (l : List Nat), SeenOf s l →
    SeenR (deadBodyT rest nb s) (deadBody rest nb l)
  | [], _, _, _, h => ⟨rfl, h⟩
  | op :: rest, nb, s, l, h => by
    rw [deadBodyT, deadBody]
    cases safeAssign op with
    | none => exact deadBodyT_rel rest _ _ _ (h.gas _)
    | some d =>
      by_cases hm : d ∈ l
      · have hm' : Treap.has s d = true := (h d).2 hm
        simp only [hm, hm', if_true]
        exact deadBodyT_rel rest _ _ _ (h.gas _)
      · have hm' : ¬ Treap.has s d = true := fun x => hm ((h d).1 x)
        simp only [hm, hm', if_false]
        exact deadBodyT_rel rest _ _ _ h

theorem deadStepT_rel (bl : Map Blob) (a : Map Blob × FinMap Nat Unit) (b : Map Blob × List Nat) (o : Nat)
    (r : SeenR a b) :
    OptRel SeenR (deadStepT finRegs bl a o)
      ((HoonMap.get bl o).map fun blk =>
        let q := deadBody blk.body.reverse [] (finRegs blk.fin ++ b.2)
        (HoonMap.put b.1 o { blk with body := q.1 }, q.2)) := by
  unfold deadStepT
  cases HoonMap.get bl o with
  | none => simp [OptRel]
  | some blk =>
    have q := deadBodyT_rel blk.body.reverse [] _ _ (r.2.gas (finRegs blk.fin))
    simp only [Option.map_some, OptRel]
    exact ⟨by rw [r.1, q.1], q.2⟩

/-- **`+remove-dead-code` on the set IS the model.** -/
theorem removeDeadCodeT_eq (bl : Map Blob) (revTopo : List Nat) :
    removeDeadCodeT bl revTopo = removeDeadCode bl revTopo := by
  have h := foldlM_rel (R := SeenR (α := Map Blob))
    (f := deadStepT finRegs bl)
    (g := fun (acc : Map Blob × List Nat) o =>
      (HoonMap.get bl o).map fun b =>
        let r := deadBody b.body.reverse [] (finRegs b.fin ++ acc.2)
        (HoonMap.put acc.1 o { b with body := r.1 }, r.2))
    (fun a b x r => deadStepT_rel bl a b x r) revTopo
    (HoonMap.empty, Treap.empty) (HoonMap.empty, []) ⟨rfl, SeenOf.empty⟩
  unfold removeDeadCodeT removeDeadCode
  revert h
  cases revTopo.foldlM (deadStepT finRegs bl) (HoonMap.empty, Treap.empty) <;>
    cases revTopo.foldlM (fun (acc : Map Blob × List Nat) o =>
      (HoonMap.get bl o).map fun b =>
        let r := deadBody b.body.reverse [] (finRegs b.fin ++ acc.2)
        (HoonMap.put acc.1 o { b with body := r.1 }, r.2)) (HoonMap.empty, []) <;>
    simp [OptRel, SeenR]
  intro h _
  exact h

end Link
end Formalization

#print axioms Formalization.Link.deadBodyT_rel
#print axioms Formalization.Link.removeDeadCodeT_eq
