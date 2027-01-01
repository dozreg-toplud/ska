import proofs.generated.Link.Inlined.SecondFact
import proofs.Link.SccOf.Enc

/-!
# `+inlined` on the model `inlinedX`

The gate `s6/inlined/$` of the pill on the model `inlinedX L n` of `proofs/Link/Compile/InlinedDefs.lean` (the nomm WITH
the cache), at the sample `[bell [code jets calls held] ~ cache]`.  It is the generated gate of the table `Inlined` (stated on
one body `inlinedStep` with the recursion `rec` a premise) closed over the depth by `inlinedN_link`: no premise about
the recursion is left, and there is no hypothesis on the cache.  The ties: `codeN` is `Frame.codeNoun L.code`;
`held` is any noun, `jets-hot` is `~`; `hcall`: `call.cole` of the sample's `jets` is the noun of a map (the gate `hot`, Hoon 3641, runs
`get:by` on it; at `Frame.jetsNoun` it holds by computation, the `example` below); `hctx`, `hl1`, `hl2`: the context
of the gate (at `compileSccContext` by the kernel).
-/

set_option autoImplicit false

namespace Formalization
namespace Link
namespace Gen.Inlined

open Nock SkaModel SkaModel.Comp Compiler SkaModel.Ana

/-- **T1**: `+inlined` on the model `inlinedX L n`, at the sample `[bell [code jets calls held] ~ cache]`. -/
theorem inlinedX_link (lib : Lib) {ctx : Noun} (hctx : fits store inlined_context ctx) {jetsN heldN : Noun} (L : Bake.LongB FinMap)
    (callm : FinMap Bell Ring)
    (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2)
    (hcall : slot? 126 jetsN = some (FinMap.toNoun Ring.toNoun callm)) (n : Nat) (b : Bell) (c : CacheX) :
    ∀ r, inlinedX L n b c = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C formula7 (C (C b.toNoun (C (C (Frame.codeNoun L.code) (C jetsN (C (Link.callsNoun L) heldN)))
        (C (A 0) (Frame.cacheNoun c)))) ctx)) formula7 = some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))) := by
  intro r h
  have hjh : (A 0 : Noun) = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd) :=
    (FinMap.toNoun_empty _).symm
  exact inlinedN_link
    (N := fun b c r => ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C formula7 (C (C b.toNoun (C (C (Frame.codeNoun L.code) (C jetsN (C (Link.callsNoun L) heldN)))
        (C (A 0) (Frame.cacheNoun c)))) ctx)) formula7 = some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (fun rec hrec b c r he => «s6/inlined».link lib hctx L callm rec b c hl1 hl2 hcall hjh hrec r he) n b c r h

/-- The tie of `jets` holds at the noun of the bridge by `rfl`. -/
example (j : SkaModel.Total.JX FinMap SkaModel.Total.Regs) (pend : Noun) :
    slot? 126 (Frame.jetsNoun j pend) = some (FinMap.toNoun Ring.toNoun j.cole) := by
  simp only [SkaModel.Frame.jetsNoun, slotLit]

end Gen.Inlined
end Link
end Formalization
