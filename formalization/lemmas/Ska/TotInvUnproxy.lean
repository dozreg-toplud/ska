import lemmas.Ska.RawInvBase
import lemmas.Ska.CompStraightMap

/-!
# The renaming of `+to-straight` through `unproxy` on the defined registers (track O41)

`+to-straight` (`Comp.toStraightF cond blocks ned o`) reads every register `r` of the kept blocks
as `unproxy cond r` when there are proxies (`+rer`), then numbers it.  `unproxy` is not injective
(a proxy reads as its definition), so `DefUniq` of the straight from `DefUniq` of `blocks` needs the
renaming injective on the registers `blocks` defines.  It is the identity there when no defined
register is a key of `cond` (`+proxy` makes a key fresh, and a proxy is only read):

* **`KeyDefFree cond bl`**: no register with a definition in `bl` (a parameter or an op) is a key
  of `cond`.  It gives `KeyFree` (parameters only; `keyFree_of_keyDefFree`, `TotInvFinish.lean`).
* **`unproxy_defd`**: `unproxy cond y = y` for every `y` defined in `bl`.
* **`UnproxyInj cond bl`** (the renaming fact): `unproxy cond` is injective on the registers defined
  in `bl`; **`unproxyInj_of`** gives it from `KeyDefFree`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp

variable {Map : Type → Type} [HoonMap Map]

/-- **The proxy fact on the definitions**: no register with a definition in `bl` (a parameter or an
op) is a key of `cond`. -/
def KeyDefFree (cond : Map (Nat × List Nat)) (bl : Map Blob) : Prop :=
  ∀ y, Defd bl y → HoonMap.get cond y = Option.none

/-- **`unproxy` keeps every defined register** under the proxy fact on the definitions. -/
theorem unproxy_defd {cond : Map (Nat × List Nat)} {bl : Map Blob} (h : KeyDefFree cond bl) {y : Nat}
    (hy : Defd bl y) : unproxy cond y = y := by
  simp only [unproxy, h y hy]

/-- **The renaming fact of `+to-straight`**: `unproxy cond` is injective on the registers defined in
`bl`. -/
def UnproxyInj (cond : Map (Nat × List Nat)) (bl : Map Blob) : Prop :=
  ∀ y y', Defd bl y → Defd bl y' → unproxy cond y = unproxy cond y' → y = y'

/-- **The renaming fact from the proxy fact on the definitions.** -/
theorem unproxyInj_of {cond : Map (Nat × List Nat)} {bl : Map Blob} (h : KeyDefFree cond bl) :
    UnproxyInj cond bl := fun y y' hy hy' e => by
  rw [unproxy_defd h hy, unproxy_defd h hy'] at e; exact e

/-- A parameter is a definition. -/
theorem defd_of_par {bl : Map Blob} {o : Nat} {b : Blob} (hb : HoonMap.get bl o = some b) {r : Nat}
    (hr : r ∈ b.par) : Defd bl r :=
  ⟨(o, Option.none), b, hb, hr⟩

/-- The proxy fact on the definitions gives it on the parameters (the form of `KeyFree`). -/
theorem keyDefFree_par {cond : Map (Nat × List Nat)} {bl : Map Blob} (h : KeyDefFree cond bl) :
    ∀ k b, HoonMap.get bl k = some b → ∀ r ∈ b.par, HoonMap.get cond r = Option.none :=
  fun _ _ hb _ hr => h _ (defd_of_par hb hr)

#check @KeyDefFree
#check @unproxy_defd
#check @UnproxyInj
#check @unproxyInj_of
#check @defd_of_par
#check @keyDefFree_par
#print axioms unproxyInj_of

end Raw
end SkaModel
end Formalization
