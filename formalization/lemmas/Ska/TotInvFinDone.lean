import lemmas.Ska.TotInvFinCoerce
import lemmas.Ska.BakeNeed

/-!
# `DefUniq` at the `FinState` (track O46)

The last steps of `FinState` past `du_coerced` (`TotInvFinCoerce.lean`): `+soft-done` and the baked
immediates.

* **`DAx.bakedImm`**: `+add-ops` of the immediates `(bake n).2` counts the need's registers out, when
  `bake` meets `BakeRegs` (each baked register is a register of the need, at most as often;
  `bakeRegs_bakeNeed`, `BakeNeed.lean`: `+bake-need` meets it at every sock).
* **`du_bakedImm`**: `DefUniq` after the immediates from the potential of the need's registers.
-/

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {S : Type} [HoonSet S]

/-! ## The baked immediates -/

theorem defsOf_immL : ∀ l : List (Nat × Noun), defsOf (l.map fun (r, v) => Pole.imm v r) = l.map Prod.fst
  | [] => rfl
  | (r, v) :: l => by
    simp only [List.map_cons, defsOf, List.filterMap_cons, aliasDst]; exact congrArg _ (defsOf_immL l)

/-- **The baked immediates at a measure**: `+add-ops` of `(bake n).2` from the need's registers to none,
when `bake` meets `BakeRegs`. -/
theorem DAx.bakedImm {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D)
    {bake : Need → Need × List (Nat × Noun)} (hB : BakeRegs bake) (n : Need) (o : Nat) :
    kurT id (fun _ => True) (fun _ => True) (flattenNeed n)
      (Comp.addOps o ((bake n).2.map fun (r, v) => Pole.imm v r) : CM Map Unit) (fun _ _ => True) (fun _ => []) D :=
  Dx.addOps o _ _ [] fun y => by rw [defsOf_immL]; have := hB n y; simp only [List.count_nil]; omega

/-- **`DefUniq` after the baked immediates** from the potential of the need's registers at most one. -/
theorem du_bakedImm [MapKeys Map] {bake : Need → Need × List (Nat × Noun)} (hB : BakeRegs bake) {n : Need} {o : Nat}
    {g g' : Comp.Gen Map} (hg : GXD defD g (flattenNeed n))
    (e : (addOps o ((bake n).2.map fun (r, v) => Pole.imm v r) : CM Map Unit) g = some ((), g')) :
    DefUniq g'.blocks :=
  (du_of_kurT (dAx_defD.bakedImm hB n o) trivial e hg).1

#check @defsOf_immL
#check @DAx.bakedImm
#check @du_bakedImm
#print axioms du_bakedImm

end Raw
end SkaModel
end Formalization
