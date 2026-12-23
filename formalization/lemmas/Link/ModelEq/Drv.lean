import lemmas.Fin.FinEnvDef

/-!
# Arms of the door `comp` that the driver's model writes out in a caller (track L2M)

The model of the driver (`lemmas/Fin/FinEnvDef.lean`, `Formalization.SkaModel.RunSpec.Drv`) has no function for two
arms of the door: their text stands inside `Drv.senvOf`, `Drv.sureOf` and `Drv.needOf`.  A link of an arm needs a
function that is the arm.  Here is one for each, with the equation to the caller's text.  The model is not changed.

```hoon
++  callee-sure
  |=  b-callee=bell
  ^-  need-ordered
  (~(gut by sure.cache.gen) b-callee [%none ~])
::
++  callee-compiled
  |=  b-callee=bell
  ^-  [need-ordered _gen]
  ?^  s=(~(get by nary.cache.gen) b-callee)  [need.u.s gen]
  =^  new-scc=(set bell)  sccs.cache.gen
    (scc-of b-callee calls.long-ska sccs.cache.gen)
  =^  m=(map bell straight)  cache.gen
    (compile-scc-in new-scc long-ska jets-hot cache.gen)
  [need:(~(got by m) b-callee) gen]
```

* `calleeSure` is the whole arm (it reads `sure.cache.gen`, a `Drv.Cache` here, and returns no `gen`).
* `calleeCompiled` is the arm ON A HIT only: `none` is a MISS, where the Hoon compiles the callee's SCC and returns a
  grown `gen` (the model takes the SCCs in a list, callees first: (ORDER) in the header of `FinEnvDef.lean`).  `none`
  is not a crash here, so a link of this arm is stated under `calleeCompiled c b = some nd`: the product is
  `[nd gen]` with `gen` as it was.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp SkaModel.RunSpec

/-- **`+callee-sure`** (Hoon line 4569). -/
def calleeSure (c : Drv.Cache) (b : Bell) : NeedOrd := (Drv.get c.sure b).getD NeedOrd.none

/-- **`+callee-compiled`** (Hoon line 4589) on a hit of `nary.cache.gen`; `none` is a miss. -/
def calleeCompiled (c : Drv.Cache) (b : Bell) : Option NeedOrd := (Drv.get c.nary b).map (·.need)

/-- `sure` of the environment of `+run-shape` is `+callee-sure`. -/
theorem senvOf_sure (T : Drv.Tab) (scc : List Bell) (ml top : Drv.Tbl NeedOrd) (c : Drv.Cache) :
    (Drv.senvOf T scc ml top c).sure = calleeSure c := rfl

/-- `b-sur` of `+run` (Hoon line 4016): `[%none ~]` at a hot jet, else `+callee-sure`. -/
theorem sureOf_eq (T : Drv.Tab) (c : Drv.Cache) (b : Bell) :
    Drv.sureOf T c b = if (T.hot b).isSome then NeedOrd.none else calleeSure c b := rfl

/-- `+callee-need` (Hoon line 4574, `Drv.needOf`): its last line is `+callee-compiled`. -/
theorem needOf_eq (T : Drv.Tab) (scc : List Bell) (ml top : Drv.Tbl NeedOrd) (c : Drv.Cache) (b : Bell) :
    Drv.needOf T scc ml top c b =
      match T.hot b with
      | some nd => some nd
      | Option.none =>
        if b ∈ scc then some ((Drv.get ml b).getD ((Drv.get top b).getD NeedOrd.none))
        else calleeCompiled c b := rfl

/-- The hit, as a hypothesis of a link reads it. -/
theorem calleeCompiled_some (c : Drv.Cache) (b : Bell) (nd : NeedOrd) :
    calleeCompiled c b = some nd ↔ ∃ s, Drv.get c.nary b = some s ∧ s.need = nd := by
  simp [calleeCompiled]

end Link
end Formalization

#print axioms Formalization.Link.needOf_eq
#print axioms Formalization.Link.calleeCompiled_some
