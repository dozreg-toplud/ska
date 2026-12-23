import lemmas.Total.FastPoke

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+ska-cole-restore`: the arm that the model of the `%fast` poke writes out (track L2M)

```hoon
++  ska-cole-restore
  |=  [lon=long-ska hot=(set ring)]
  ^-  long-ska
  =.  cole.jets.lon  [~ ~]
  =.  pend.jets.lon  ~
  (ska-cole-update lon ~(key by code.lon) hot)
```

The model `Total.fastPokeN` (`lemmas/Total/FastPoke.lean`) has the arm's line inside its `reset` branch:
`coleUpdate` over all bells of the code table, from the empty map, with no ring hot.  `coleRestore` is that line as
a function of its own, with `hot` a parameter as in the Hoon, and `fastPokeN_reset` is the equation to the caller's
text.  The model is not changed.

WHAT THE FUNCTION IS NOT: the arm returns the whole `long-ska`, with `cole.jets = [call back]` and `pend.jets = ~`.
The model's state has only `call` (no `back.cole`, no `pend.jets`), so `coleRestore` is the map `call.cole.jets` of
the product and nothing else.  A link of the arm to it is a statement about that part of the product (a relation),
not an equation of the product with an encoder.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **`+ska-cole-restore`** (Hoon line 1395), the map `call.cole.jets` of its product: `+ska-cole-update` over all
bells of the code table, from the empty map. -/
def coleRestore (core arms : Noun) (hot : Noun → Nat → Bool) (code : M Bell (VarEntry M)) : Option (M Bell Noun) :=
  coleUpdate core arms hot (allSeeks code) Treap.empty

/-- The `reset` branch of the `%fast` poke calls `+ska-cole-restore`, with no ring hot. -/
theorem fastPokeN_reset (st : CSt M TM (JX M Regs) H (CRX M)) (p : Noun) :
    fastPokeN st true p =
      (fastRoll p ⟨A 0, A 0, A 0, A 0, A 0⟩).bind fun reg =>
        (coleRestore reg.core reg.arms (fun _ _ => false) st.long.code).map fun cole =>
          (({ reg := XN.fresh reg, cole := cole, flags := st.jets.flags } : JX M Regs),
            if Treap.tap cole = Treap.tap st.jets.cole then st.cache else dropCache st.cache) := by
  simp [fastPokeN, coleRestore]

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.fastPokeN_reset
