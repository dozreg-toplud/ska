import proofs.generated.Link.Forms.SecondFact.s6_rets_scc

/-!
# `+rets-scc` on the model `retsSccN`

The gate `s6/rets-scc/$` of the pill on the model `retsSccN` of `proofs/Link/Compile/RetsSccN.lean`, at the sample
`[scc [code jets calls held] jets-hot cache]`.  It is the generated gate of the table `Forms` (stated on one body,
`retsSccStep`, with the recursion a premise) closed over the depth by `retsSccN_link`: no premise about the recursion
is left.  What stays: the context of the gate (`hctx`, `hl1`, `hl2`), the ties of the sample (`hcall`: `call.cole`
of `jets` is the noun of a map; `jets-hot` is `~`; `hcode`), the set of callees (`hkids`), and the link of
`+inlined` at the same `long-ska` (`hinl`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link
namespace Gen.Forms

open Nock SkaModel SkaModel.Comp Compiler SkaModel.Ana

/-- **`+rets-scc`** at most `n` deep through the SCCs of the callees: the Nock returns the cache of the model. -/
theorem retsSccN_nock (lib : Lib) {ctx : Noun} (hctx : fits store rets_scc_context ctx)
    {codeN jetsN callsN heldN jhN : Noun} (inl : Bell → CacheX → Option (Nomm × CacheX))
    (code : FinMap Bell (Bake.VarEntry FinMap)) (kids : Nomm → Nomm → FinMap Bell Unit) (callm : FinMap Bell Ring)
    (hl1 : slot? 131071 ctx = some Pill.layer1) (hl2 : slot? 65535 ctx = some Pill.layer2)
    (hcall : slot? 126 jetsN = some (FinMap.toNoun Ring.toNoun callm))
    (hjh : jhN = FinMap.toNoun NeedOrd.toNoun (Ana.Treap.empty : FinMap Noun NeedOrd))
    (hcode : codeN = SkaModel.Frame.codeNoun code)
    (hkids : ∀ (n nm : Nomm) (k : Bell), Ana.Treap.has (kids n nm) k =
      (Ana.Treap.has (nommCalleesS n) k || Ana.Treap.has (nommCalleesS nm) k))
    (hinl : ∀ (b : Bell) (c1 : CacheX) (r1 : Nomm × CacheX), inl b c1 = some r1 → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C formula27 (C (C b.toNoun (C (C codeN (C jetsN (C callsN heldN)))
        (C jhN (SkaModel.Frame.cacheNoun c1)))) ctx)) formula27
          = some (Tone.zero (C r1.1.toNoun (SkaModel.Frame.cacheNoun r1.2))))
    (n : Nat) (scc : FinMap Bell Unit) (c : CacheX) :
    ∀ r, retsSccN inl (Bake.realOf code) kids (inlHotF callm) n scc c = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C formula22 (C (C (FinMap.setNoun scc) (C (C codeN (C jetsN (C callsN heldN)))
        (C jhN (SkaModel.Frame.cacheNoun c)))) ctx)) formula22 = some (Tone.zero (SkaModel.Frame.cacheNoun r)) :=
  retsSccN_link
    (N := fun s c r => ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C formula22 (C (C (FinMap.setNoun s) (C (C codeN (C jetsN (C callsN heldN)))
        (C jhN (SkaModel.Frame.cacheNoun c)))) ctx)) formula22 = some (Tone.zero (SkaModel.Frame.cacheNoun r)))
    (fun rec hrec s c r he => «s6/rets-scc».link lib hctx inl code kids callm rec s c hl1 hl2 hcall hjh hcode hkids
      hrec hinl r he) n scc c

end Gen.Forms
end Link
end Formalization
