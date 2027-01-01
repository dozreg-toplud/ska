import proofs.Link.Compile.CompileUnary
import proofs.Link.Compile.NaryInst

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+compiled-mono` (level 5)

```hoon
++  compiled-mono
  |=  [b=bell scc=(set bell)]
  ^-  [straight _cache.state]
  ?^  s=(~(get by mono.cache.state) b)  [u.s cache.state]
  =^  [=straight n-ary=(map bell straight)]  cache.state
    %-  compile-unary
    [b scc [code jets calls]:long-ska.state jets-hot.state cache.state]
  ::
  [straight cache.state(mono (~(put by mono.cache.state) b straight))]
```

The script's theorem `«s3/compiled-mono».link` (table `CompileScc`) takes the link of `+compile-unary` as a hypothesis
under the miss, on the table's formula of the row `s6/compile-unary/$`.  **`compiledMono_arm`**: with
`compileUnary_pill` (the gate is `road-pure` of its trap), the hypothesis left is the run of the TRAP of
`+compile-unary` (battery `cuTrapBat`, on `[cuTrapBat args core]`, with no scry gate): where it returns
`[[s n-ary] cT]`, the Nock of `+compiled-mono` returns `compiledMonoM c cT s b` = on a hit of `mono.cache.state`
the stored straight and the cache as it was, on a miss `s` and `cT` with `s` put at `b` in `mono`.  What the trap
computes (`+compile-scc-in`, `+run`, `+kerf`, `+to-straight`) is not linked here.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.CompileScc

/-- **The Nock of `+compiled-mono`**, at the pill's core `compileSccContext` of the driver's arms: under the run of the trap
of `+compile-unary` at a miss (`htrap`). -/
theorem compiledMono_arm (lib : Lib) {b3 outer lsF codeN jetsN callsN heldN jhN nmN : Noun} (c cT : CacheX)
    (s : Straight TM) (sc : FinMap Bell Unit) (b : Bell)
    (hctx : fits store compiled_mono_context (C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)))
    (hl2 : slot? 262143 outer = some layer2) (hout : slot? 7 outer = some compileSccContext)
    (hcode : slot? 14 lsF = some codeN) (hjets : slot? 2 lsF = some jetsN) (hcalls : slot? 30 lsF = some callsN) (hheld : slot? 126 lsF = some heldN)
    (htrap : Treap.get c.mono b = none →
      minkR lib (A 0) [] (C cuTrapBat
        (C (C b.toNoun (C (FinMap.setNoun sc) (C (C codeN (C jetsN (C callsN heldN))) (C jhN (Frame.cacheNoun c)))))
          (C (cuFolOf cuTrapBat)
            (C (C b.toNoun (C (FinMap.setNoun sc) (C (C codeN (C jetsN (C callsN heldN))) (C jhN (Frame.cacheNoun c)))))
              compileSccContext)))) cuTrapBat =
        some (Tone.zero (C (C (Straight.toNoun s) nmN) (Frame.cacheNoun cT)))) :
    ∀ r, compiledMonoM c cT s b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C (store.env «s3/compiled-mono/$».row.f) (C (C b.toNoun (FinMap.setNoun sc))
        (C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)))) (store.env «s3/compiled-mono/$».row.f) =
        some (Tone.zero (C (Straight.toNoun r.1) (Frame.cacheNoun r.2))) := by
  rw [compiled_mono_formula]
  exact folBridge (by kernel_rfl)
    («s3/compiled-mono».link lib hctx c cT s nmN sc b3 outer lsF codeN jetsN callsN heldN jhN compileSccContext b rfl hl2 hout hcode
      hjets hcalls hheld)
    (fun hg gul tr => compileUnary_pill lib (htrap hg) gul tr)

end Formalization.Link
