import proofs.Link.Compile.RetsSccX
import proofs.Link.Compile.InlinedX
import proofs.Link.Compile.SccContext

/-!
# `+rets-scc` at the core of the driver's arms

`retsSccN_nock` (`RetsSccX.lean`) takes the link of `+inlined` as a hypothesis (`hinl`).  At the core that holds both
arms (`compileSccContext`) and at the `long-ska` of the state it is `inlinedX_link` (`InlinedX.lean`): the two tables
(`Forms`, `Inlined`) name the same formula, and the core fits what each of them knows of it, both by the kernel.
What is left is a statement about the pill with one hypothesis, that `kids` is the set of the callees.
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler SkaModel.Ana

/-- The formula of `+inlined` in the tables `Forms` and `Inlined`. -/
theorem retsInl_formula : Gen.Forms.formula24 = Gen.Inlined.formula7 := by kernel_rfl

/-- The core of the driver's arms fits what the bell of `+rets-scc` knows of the context of its gate. -/
theorem retsScc_fits : fits Gen.Forms.store Gen.Forms.rets_scc_context compileSccContext := by
  unfold compileSccContext; prove_fits

/-- The same for `+inlined`. -/
theorem retsInl_fits : fits Gen.Inlined.store Gen.Inlined.inlined_context compileSccContext := by
  unfold compileSccContext; prove_fits

/-- **`+rets-scc` at the core of the driver's arms**, on `[scc [code jets calls held] ~ cache]` of the state: where
the model `retsSccN` over `inlinedX` returns a cache, the Nock of the gate returns its noun (`n` bounds the depth of
`+inlined`, `m` that of `+rets-scc`). -/
theorem retsSccN_drv (lib : Lib) (L : Bake.LongB FinMap) (j : Total.JX FinMap Total.Regs) (pend heldN : Noun)
    (kids : Nomm → Nomm → FinMap Bell Unit)
    (hkids : ∀ (n nm : Nomm) (k : Bell), Ana.Treap.has (kids n nm) k =
      (Ana.Treap.has (nommCalleesS n) k || Ana.Treap.has (nommCalleesS nm) k))
    (n m : Nat) (scc : FinMap Bell Unit) (c r : CacheX)
    (h : retsSccN (inlinedX L n) (Bake.realOf L.code) kids (inlHotF j.cole) m scc c = some r)
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Gen.Forms.formula22 (C (C (FinMap.setNoun scc) (C (C (Frame.codeNoun L.code)
        (C (Frame.jetsNoun j pend) (C (callsNoun L) heldN))) (C (A 0) (Frame.cacheNoun c)))) compileSccContext))
      Gen.Forms.formula22 = some (Tone.zero (Frame.cacheNoun r)) := by
  have hc : slot? 126 (Frame.jetsNoun j pend) = some (FinMap.toNoun Ring.toNoun j.cole) := by
    simp only [Frame.jetsNoun, slotLit]
  refine Gen.Forms.retsSccN_nock lib retsScc_fits (inlinedX L n) L.code kids j.cole compileSccContext_layer1 compileSccContext_layer2 hc
    (FinMap.toNoun_empty _).symm rfl hkids ?_ m scc c r h gul tr
  intro b c1 r1 hr gul tr
  rw [retsInl_formula]
  exact Gen.Inlined.inlinedX_link lib retsInl_fits L j.cole compileSccContext_layer1 compileSccContext_layer2 hc n b c1 r1 hr gul tr

end Link
end Formalization
