import proofs.Model.Ska.SofModel
import proofs.Model.Ska.CompTop

/-! # `+sound-far`, `+need-ord-edit` and the test `sof` of a direct call

`runModel` takes `+sound` (its parameter `snd`) and the test `sof` of a direct call (the field `sof` of `CallEnv`) as
parameters.  Here are the models that the compile of one function gives it: `+sound-far` of
`desk/lib/nock-compilation.hoon` with `+need-ord-edit`, `+sound` (`+sound-far` at depth 3), and the
test `sof` (4106 to 4112) on `+need-soft` and `+hinted`, which are modelled in `SofModel.lean` and
`CompModel.lean`.

Crash sites: `+need-ord-edit`: the `+cap` of the axis 0; `+sound-far`: `(~(got by cod) b.u.info.nom)`.
Both are `none` in `needOrdEdit` and `soundFar`.  BUT the two parameters of `runModel` are total (`Bool`): `sndOf` and
`sofTestS` (`proofs/Sound/Compile/FinEnvDef.lean`) read a crash of `+sound-far`, of `+need-soft` (a `%void` sock) and of `+hinted` (`got:by`) as `|`.
So these crash sites of `+run` are NOT `none` in the composition: whoever proves that the compile returns excludes
them apart (`soundFar`, `needSoft`, `hinted` return `some`). -/

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler

/-- `&(x y)`: `y` only when `x` is yes. -/
def andO (x y : Option Bool) : Option Bool := x.bind fun b => if b then y else some false

/-! ## `+need-ord-edit` -/

/-- **`+need-ord-edit`**: the need of what is put at `axe` and the need of
the noun it is put into; `none` is `(cap 0)`. -/
def needOrdEdit (axe : Nat) (ned : NeedOrd) : Option (NeedOrd × NeedOrd) :=
  if axe = 1 then some (ned, NeedOrd.none) else
  match ned with
  | NeedOrd.none => some (NeedOrd.none, NeedOrd.none)
  | NeedOrd.this => some (NeedOrd.none, NeedOrd.none)
  | NeedOrd.lax _ _ => some (NeedOrd.none, NeedOrd.none)
  | NeedOrd.pair h t =>
    if _h : axe < 2 then Option.none else
    if cap axe = 2 then (needOrdEdit (mas axe) h).map fun r => (r.1, consOrd r.2 t)
    else (needOrdEdit (mas axe) t).map fun r => (r.1, consOrd h r.2)
  | NeedOrd.both h t =>
    if _h : axe < 2 then Option.none else
    if cap axe = 2 then (needOrdEdit (mas axe) h).map fun r => (r.1, consOrd r.2 t)
    else (needOrdEdit (mas axe) t).map fun r => (r.1, consOrd h r.2)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-! ## `+sound-far` -/

/-- **One depth of `+sound-far`**: `rec` is `+sound-far` at `dep - 1`. -/
def sfAt (cod : Bell → Option Nomm) (dep : Nat) (rec : Nomm → NeedOrd → Option Bool) :
    Nomm → NeedOrd → Option Bool
  | _, NeedOrd.none => some true
  | _, NeedOrd.this => some true
  | _, NeedOrd.lax _ _ => some true
  | Nomm.cons p q, ned =>
      andO (sfAt cod dep rec p (ordHalves ned).1) (sfAt cod dep rec q (ordHalves ned).2)
  | Nomm.n0 a, _ => some (decide (0 = a))
  | Nomm.n6 _ q r, ned => andO (sfAt cod dep rec q ned) (sfAt cod dep rec r ned)
  | Nomm.n7 _ q, ned => sfAt cod dep rec q ned
  | Nomm.n11s _ q _, ned => sfAt cod dep rec q ned
  | Nomm.n11d _ _ q _, ned => sfAt cod dep rec q ned
  | Nomm.mean _ _ q _ _, ned => sfAt cod dep rec q ned
  | Nomm.n2 _ _ Option.none, _ => some false
  | Nomm.n2 _ _ (some (b, _)), ned => if dep = 0 then some false else (cod b).bind fun m => rec m ned
  | Nomm.n10 a v q, ned =>
      (needOrdEdit a ned).bind fun e => andO (sfAt cod dep rec v e.1) (sfAt cod dep rec q e.2)
  | _, _ => some false

/-- **`+sound-far`** at depth `dep`. -/
def soundFar (cod : Bell → Option Nomm) : Nat → Nomm → NeedOrd → Option Bool
  | 0 => sfAt cod 0 (fun _ _ => Option.none)
  | d + 1 => sfAt cod (d + 1) (soundFar cod d)

/-- **`+sound`** on a code table: `+sound-far` at depth 3.  A crash reads as `|`. -/
def sndOf (cod : Bell → Option Nomm) (n : Nomm) (d : NeedOrd) : Bool := (soundFar cod 3 n d).getD false

end Comp
end SkaModel
end Formalization
