import proofs.Model.Ska.CompModel

/-! # `+axe-in-less-cape`, `+axe-in-need`

The arms `+axe-in-less-cape` and `+axe-in-need` of `desk/lib/nock-compilation.hoon`, read by
`+coerce-sure` (`CoerceLazy.lean`) and by `+inter1-to-inter2` (`ShapeCollapse.lean`).

Crash sites (each is `none` here, at the same place):
* `+axe-in-less-cape`: `?<  =(0 axe)`: `axeInLessCape`.
* `+axe-in-need`: `?<  =(0 axe)`: its one reader `coerceLok` (`CoerceLazy.lean`) tests the axis before
  `axeInNeedL`, which is the loop; `%lax-in-a-shape` (7976): `axeInNeedL`. -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The loop of `+axe-in-less-cape`. -/
def axeInCape (axe : Nat) (less : Cape) : Bool :=
  if _h : axe ≤ 1 then true else
  match less with
  | Cape.cell h t => if cap axe = 2 then axeInCape (mas axe) h else axeInCape (mas axe) t
  | _ => false
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- `+axe-in-less-cape`: `?<  =(0 axe)`. -/
def axeInLessCape (axe : Nat) (less : Cape) : Option Bool :=
  if axe = 0 then Option.none else some (axeInCape axe less)

/-- The loop of `+axe-in-need`.  `none` is the crash `%lax-in-a-shape`: the need a function
is entered with holds no `%lax`. -/
def axeInNeedL (axe : Nat) (ned : Need) : Option Bool :=
  if _h : axe ≤ 1 then some true else
  match ned with
  | Need.lax _ _ _ _ => Option.none
  | Need.pair p q => if cap axe = 2 then axeInNeedL (mas axe) p else axeInNeedL (mas axe) q
  | Need.both _ h t => if cap axe = 2 then axeInNeedL (mas axe) h else axeInNeedL (mas axe) t
  | Need.none => some false
  | Need.this _ => some false
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

end Comp
end SkaModel
end Formalization
