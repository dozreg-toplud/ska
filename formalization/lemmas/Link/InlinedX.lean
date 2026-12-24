import lemmas.Link.Gen.K16i.L2
import lemmas.Link.Sco.Enc

/-!
# `+inlined` on the model `inlinedX` (track PS, run three, 2026-12-24)

Track DRV's callee text T1 (`S/drv/r5/CALLEE-TEXTS.md`): the gate `s6/inlined/$` of the pill on the model
`inlinedX L n` of `lemmas/Link/Drv/InlinedN.lean` (the nomm WITH the cache), at the sample `[bell [code jets calls]
~ cache]`.  It is the generated gate of the table `K16i` (stated on one body `inlinedStep` with the recursion `rec`
a premise) closed over the depth by DRV's `inlinedN_link`: no premise about the recursion is left, and there is no
hypothesis on the cache.  The ties: `codeN` is `Frame.codeNoun fl L.code`; `jets-hot` is `~`; `hcall`: `call.cole` of
the sample's `jets` is the noun of a map (the gate `hot`, Hoon 3334, runs `get:by` on it; at `Frame.jetsNoun` it
holds by computation, the `example` below); `hctx`, `hl1`, `hl2`: the context of the gate (at DRV's `drvK` by the
kernel).
-/

set_option autoImplicit false

namespace Formalization
namespace Link
namespace Gen.K16i

open Nock SkaModel SkaModel.Comp Compiler SkaModel.Ana

/-- **T1**: `+inlined` on the model `inlinedX L n`, at the sample `[bell [code jets calls] ~ cache]`. -/
theorem inlinedX_l2 (lib : Lib) {ctx : Noun} (hctx : den st inlined_ctxK ctx) {jetsN : Noun} (L : Bake.LongB FinMap)
    (fl : FinMap Bell (Bool × Bool)) (callm : FinMap Bell Noun)
    (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2)
    (hcall : slot? 126 jetsN = some (FinMap.toNoun (fun x => x) callm)) (n : Nat) (b : Bell) (c : CacheX) :
    ∀ r, inlinedX L n b c = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fol7 (C (C b.toNoun (C (C (Frame.codeNoun fl L.code) (C jetsN (Link.callsNoun L)))
        (C (A 0) (Frame.cacheNoun c)))) ctx)) fol7 = some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))) := by
  intro r h
  have hjh : (A 0 : Noun) = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd) :=
    (FinMap.toNoun_empty _).symm
  exact inlinedN_link
    (N := fun b c r => ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C fol7 (C (C b.toNoun (C (C (Frame.codeNoun fl L.code) (C jetsN (Link.callsNoun L)))
        (C (A 0) (Frame.cacheNoun c)))) ctx)) fol7 = some (Tone.zero (C (Nomm.toNoun r.1) (Frame.cacheNoun r.2))))
    (fun rec hrec b c r he => «s6/inlined».l2 lib hctx L fl callm rec b c hl1 hl2 hcall hjh hrec r he) n b c r h

/-- The tie of `jets` holds at the noun of the bridge by `rfl`. -/
example (j : SkaModel.Total.JX FinMap SkaModel.Total.Regs) (pend : Noun) :
    slot? 126 (Frame.jetsNoun j pend) = some (FinMap.toNoun (fun x => x) j.cole) := by
  simp only [SkaModel.Frame.jetsNoun, slotLit]

end Gen.K16i
end Link
end Formalization

#print axioms Formalization.Link.Gen.K16i.inlinedX_l2
