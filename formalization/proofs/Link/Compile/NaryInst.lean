import proofs.Link.Compile.CompileScc

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `+compiled-nary` (level 5)

```hoon
++  compiled-nary
  |=  [b=bell scc=(set bell)]
  ^-  [straight _cache.state]
  ?^  s=(~(get by nary.cache.state) b)  [u.s cache.state]
  =^  m=(map bell straight)  cache.state
    %-  compile-scc
    [scc [code jets calls]:long-ska.state jets-hot.state cache.state]
  ::
  [(~(got by m) b) cache.state]
```

The script's theorem `«s3/compiled-nary».link` (table `CompileScc`) takes the link of `+compile-scc` as a hypothesis under
the miss, stated on the table's formula of the row `s6/compile-scc/$`.  Here:

* `compiledNary_drv`: the same with the hypothesis on `cscFol` (`CompileScc.lean`; the two formulas are one noun,
  a kernel fact passed through `folBridge`, so no position of the table is written here), and the formula of the
  gate named by the table's store;
* **`compiledNary_arm`**: with `compileScc_pill`, the Nock of `+compiled-nary` returns what the poke's model
  returns (`compiledNary` of `proofs/Sound/Analysis/PokeModel.lean`, written out at the arm `sccArmX`): on a hit of
  `nary.cache.state` the stored straight and the cache as it was, on a miss the straight of `b` in the map of
  `sccArmX` and its cache.  On the Nock's side `BodyLink` at `Q := StepQ` is left, asked under the miss only.

The context is the core of the state written out, `[battery [%0 long-ska jets-hot cache] outer]` (the miss branch
edits `cache.state` in it), with the core of the driver's arms `compileSccContext` at 7 of `outer`.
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

/-- A link stated on a formula `G` serves a hypothesis stated on an equal formula `F`. -/
theorem folBridge {lib : Lib} {F G X Z : Noun} {p P : Prop} (e : F = G)
    (key : (p → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C F X) F = some (Tone.zero Z)) → P)
    (h : p → ∀ (gul : Noun) (tr : Trace), minkR lib gul tr (C G X) G = some (Tone.zero Z)) : P := by
  subst e
  exact key h

/-- **`+compiled-nary` at table `CompileScc`**, the link of `+compile-scc` under the miss stated on `cscFol`. -/
theorem compiledNary_drv (lib : Lib) {b3 outer lsF codeN jetsN callsN heldN jhN outC : Noun} (c cT : CacheX)
    (m : FinMap Bell (Straight TM)) (sc : FinMap Bell Unit) (b : Bell)
    (hctx : fits store compiled_nary_context (C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)))
    (hl2 : slot? 262143 outer = some layer2) (hout : slot? 7 outer = some outC)
    (hcode : slot? 14 lsF = some codeN) (hjets : slot? 2 lsF = some jetsN) (hcalls : slot? 30 lsF = some callsN) (hheld : slot? 126 lsF = some heldN)
    (hcs : Treap.get c.nary b = none → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C cscFol (C (C (FinMap.setNoun sc) (C (C codeN (C jetsN (C callsN heldN)))
        (C jhN (Frame.cacheNoun c)))) outC)) cscFol =
        some (Tone.zero (C (FinMap.toNoun Straight.toNoun m) (Frame.cacheNoun cT)))) :
    ∀ r, compiledNaryM c cT m b = some r → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C (store.env «s3/compiled-nary/$».row.f) (C (C b.toNoun (FinMap.setNoun sc))
        (C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)))) (store.env «s3/compiled-nary/$».row.f) =
        some (Tone.zero (C (Straight.toNoun r.1) (Frame.cacheNoun r.2))) := by
  rw [compiled_nary_formula]
  exact folBridge (by kernel_rfl)
    («s3/compiled-nary».link lib hctx c cT m sc b3 outer lsF codeN jetsN callsN heldN jhN outC b rfl hl2 hout hcode hjets
      hcalls hheld) hcs

/-- **The Nock of `+compiled-nary` returns what the poke's model returns**: on a hit of `nary.cache.state` the
stored straight, on a miss the straight of `b` in the map of the model's arm `sccArmX`, with its cache.  Left on
the Nock's side: `BodyLink` at `Q := StepQ`, under the miss; left of the contexts: the `fits` fact of `+compiled-nary`'s own context (`hctx`).
`func` is the head of the set's members and `hkey` the root's entry of `sccs.cache` (as in `closingX_arm`). -/
theorem compiledNary_arm {R H : Type} {lib : Lib} {L : LongB FinMap} {j : JX FinMap R} {c : CacheX}
    {scc : FinMap Bell Unit} {func b : Bell} {fC : UnaFuel FinMap R} {h : H} (hI : InvB lib L)
    (hcov : CallsCover L.code) (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hgd : RetsGoodX L j c.rest.rets) (hw : WholeX L.code c.nary) (hd : SureDom (cacheOf c))
    (hh : (tapKeys scc).head? = some func)
    (hkey : Treap.get c.sccs func = some scc)
    {b3 outer lsF codeN jetsN callsN heldN jhN : Noun}
    (hctx : fits store compiled_nary_context (C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)))
    (hl2 : slot? 262143 outer = some layer2) (hout : slot? 7 outer = some compileSccContext)
    (hcode : slot? 14 lsF = some codeN) (hjets : slot? 2 lsF = some jetsN) (hcalls : slot? 30 lsF = some callsN) (hheld : slot? 126 lsF = some heldN)
    (HBody : Treap.get c.nary b = none →
      ∀ U, DemInPlanCtx (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (rkOf L.code)
        (cacheX sccFuelX L j scc c) U func → CacheLe [] (cacheX sccFuelX L j scc c) U →
      BodyLink (coX (kcX L j scc c)) (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (cacheX sccFuelX L j scc c) U
        func (InlJ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc) (kcX L j scc c))
        (NSccX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (store.env «s6/compile-scc-in/$».row.f) (C codeN (C jetsN (C callsN heldN))) jhN
          compileSccContext (kcX L j scc c))
        (NLeafX (StepQ (tabX sccFuelX L j c.sccs scc c.rest.inl) (ordX sccFuelX L j c.sccs scc)
          ((Treap.tap L.code).length + 1)) lib (store.env «s6/comp/$/callee-compiled/$».row.f)
          (fits store callee_compiled_context) callsN compileSccContext (C codeN (C jetsN (C callsN heldN))) jhN (kcX L j scc c))) :
    ∀ r, (match Treap.get c.nary b with
        | some s => some (s, c)
        | none => (sccArmX sccFuelX fC scc L j h c).bind fun u => (Treap.get u.1 b).map fun s => (s, u.2)) =
        some r →
      ∀ (gul : Noun) (tr : Trace),
        minkR lib gul tr (C (store.env «s3/compiled-nary/$».row.f) (C (C b.toNoun (FinMap.setNoun scc))
          (C b3 (C (C (A 0) (C lsF (C jhN (Frame.cacheNoun c)))) outer)))) (store.env «s3/compiled-nary/$».row.f) =
          some (Tone.zero (C (Straight.toNoun r.1) (Frame.cacheNoun r.2))) := by
  intro r he
  cases hg : Treap.get c.nary b with
  | some s =>
    simp only [hg] at he
    refine compiledNary_drv lib c c (Treap.empty : FinMap Bell (Straight TM)) scc b hctx hl2 hout hcode hjets
      hcalls hheld (fun h0 => ?_) r ?_
    · rw [hg] at h0
      cases h0
    · simp only [compiledNaryM, hg]
      exact he
  | none =>
    simp only [hg] at he
    obtain ⟨u, hu, he'⟩ := Option.bind_eq_some_iff.mp he
    refine compiledNary_drv lib c u.2 u.1 scc b hctx hl2 hout hcode hjets hcalls hheld
      (fun _ => compileScc_pill hI hcov hin hS hscc hinl hgd hw hd hh hu hkey (HBody hg)) r ?_
    simp only [compiledNaryM, hg]
    exact he'

end Formalization.Link
