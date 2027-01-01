import proofs.Link.Compile.LeafDoor
import proofs.Link.Mono.RunGate
import proofs.Total.BridgeBySubject

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The leaf of the walk by subject: `+callee-need` at the door of the trap of `+compile-unary`

The walk by subject asks the need of a callee through `+callee-need` (Hoon 4676).  A member of the class of
`func` is read from `map-local`; another bell goes to `+callee-compiled` (4677), which reads `nary.cache` or
enters `+compile-scc-in` at the class of the callee (4683).  No class is open while the walk runs.

* **`PWd`**: what holds of the cache that the driver's model reads, all along the walk: it is below the plan's cache
  `U`, every class is wholly in or wholly out, the straights of the start cache are kept, and a sure need sits only at
  a bell with a straight.  These are the four facts that `demL_in_planU` (`proofs/Total/BridgeBySubject.lean`) carries along a
  chain of compiles on demand at no open class.  It gives `PB` at every bell (`PWd.pb`).
* **`PU`**: the same of a cache of the Nock's side, with `sccs.cache` fixed and the step relation `StepQ` from
  the cache `cE` at the entry of the walk (`mono.cache` kept, `inl.cache` entered at the bells that got a
  straight).
* **`pwd_ask`**: one compile on demand at an ask keeps `PWd` and is one step of the chain `RDem` at no open
  class.
* **`leafU`**: the leaf `hcn` that the text `RunGateMonoText` (`RunGate.lean`) takes, at a direct callee `k` of the code nomm,
  from the closing induction at every ask (`hclose`), the two links of `+callee-compiled` (`HLeafHit`, `HLeafMiss`)
  and a driving cache `V` below `U`.  The members of the class of `func` have their straights from the entry of the
  walk on (`hmemE`), so a callee with no straight is no member, and is a bell of `asksU`.  It is the row of
  `+callee-need` of table `CalleeNeed` (`«s6/comp/$/callee-need».link`) at the door, as `hLeaf_drv`
  (`proofs/Link/Compile/LeafDoor.lean`) is for a class.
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

/-- **What holds of the cache along the walk by subject.** -/
structure PWd (S : Bell → List Bell × List Bell) (c0 U : Drv.Cache) (e : Drv.Cache) : Prop where
  le : CacheLe [] e U
  whole : WholeS S e
  keys : ∀ a, (Drv.get c0.nary a).isSome = true → (Drv.get e.nary a).isSome = true
  dom : SureDom e

/-- `PWd` gives `PB` at every bell. -/
theorem PWd.pb {T : Drv.Tab} {S : Bell → List Bell × List Bell} {c0 U e : Drv.Cache} (h : PWd S c0 U e)
    (x : Bell) : PB T S c0 U x e :=
  ⟨h.le, h.whole, h.keys, fun a ha => Or.inl (h.dom a ha)⟩

/-- `PWd` reads the cache by its entries. -/
theorem PWd.reads {S : Bell → List Bell × List Bell} {c0 U e e' : Drv.Cache} (h : PWd S c0 U e)
    (hr : Reads e' e) : PWd S c0 U e' where
  le := h.le.reads (fun b => (hr.1 b).1) (fun b => (hr.1 b).2) (fun _ => rfl) (fun _ => rfl) hr.2 rfl
  whole := fun k x hx hs a ha => by
    rw [(hr.1 a).1]
    exact h.whole k x hx (by rw [← (hr.1 x).1]; exact hs) a ha
  keys := fun a ha => by rw [(hr.1 a).1]; exact h.keys a ha
  dom := fun a ha => by
    rw [(hr.1 a).1]
    exact h.dom a (by rw [← (hr.1 a).2]; exact ha)

/-- **One compile on demand at an ask of the walk**: from a cache with `PWd` and no straight of `k`, where the
plan's cache covers what `k` reaches, a derivation `Dem` of the class of `k` whose end reads as `e'` is one step
of the chain at no open class, and `e'` has `PWd`. -/
theorem pwd_ask {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {c0 U : Drv.Cache}
    (hS : ClsS S) (hr : AskRank T S rk) (hI : PlanInv T S c0 U) {e D e' : Drv.Cache} {k : Bell}
    (hP : PWd S c0 U e) (hk : Drv.get e.nary k = Option.none)
    (hcov : ∀ x, AskReach T S k x → ∀ a ∈ (S x).1, (Drv.get U.nary a).isSome = true)
    (hD : Dem T S e (S k) D) (hRd : Reads e' D) :
    RDem T S [] e [k] e' ∧ PWd S c0 U e' := by
  have hL : DemL T S [] e [k] e' :=
    DemL.cons hk (fun h => nomatch h) ⟨fun _ => rfl, fun _ _ => rfl, rfl⟩ hD
      ⟨fun a => (hRd.1 a).1, fun a _ => (hRd.1 a).2, hRd.2⟩ (fun _ h => nomatch h) DemL.nil
  obtain ⟨h1, h2, h3, h4, -, -, -⟩ := demL_in_planU hS hr hI [k] hL
    (fun k' hk' => by
      cases hk' with
      | head => exact hcov
      | tail _ h => cases h) hP.le hP.whole hP.keys hP.dom
  refine ⟨⟨hL, h4, fun k' hk' => ?_⟩, ⟨h1, h2, fun a ha => ?_, h3⟩⟩
  · cases hk' with
    | head => exact hk
    | tail _ h => cases h
  · obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hP.keys a ha)
    rw [h4.1 a s hs]
    rfl

/-- **What holds of a cache of the Nock's side along the walk by subject**, from the cache `cE` at its entry. -/
def PU (T : Drv.Tab) (S : Bell → List Bell × List Bell) (n : Nat) (sccs0 : KC)
    (c0 U : Drv.Cache) (cE c : CacheX) : Prop :=
  c.sccs = sccs0.sccs ∧ PWd S c0 U (coR sccs0.rets c) ∧ StepQ T S n cE c ∧
    ∀ a, Treap.get cE.nary a ≠ none → Treap.get c.nary a ≠ none

/-- The straights of the Nock's cache only grow along a step below `CacheLe`. -/
theorem nary_grows {Rt : RTbl} {c c' : CacheX} (h : CacheLe [] (coR Rt c) (coR Rt c')) :
    ∀ a, Treap.get c.nary a ≠ none → Treap.get c'.nary a ≠ none := fun a ha => by
  cases hg : Treap.get c.nary a with
  | none => exact absurd hg ha
  | some s =>
    have h3 := h.1 a s (by
      show Drv.get (Treap.tap c.nary) a = some s
      rw [get_tap (M := FinMap)]; exact hg)
    have h4 : Drv.get (Treap.tap c'.nary) a = some s := h3
    rw [get_tap (M := FinMap)] at h4
    rw [h4]
    exact fun h => nomatch h

/-- **The leaf of the walk by subject at the door of the trap of `+compile-unary`** (the hypothesis `hcn` of
`RunGateMonoText`), at the predicate `PU`. -/
theorem leafU {lib : Lib} {T : Drv.Tab} {S : Bell → List Bell × List Bell} {rk : Bell → Nat} {n : Nat}
    {sccs0 : KC} {c0 U : Drv.Cache} {func : Bell} {sc : FinMap Bell Unit}
    {j : JX FinMap Total.Regs} {pend codeN callsN fin : Noun}
    (hhot : ∀ a, T.hot a = Option.none) (hS1 : (S func).1 = tapKeys sc)
    (hS : ClsS S) (hr : AskRank T S rk) (hI : PlanInv T S c0 U)
    (hcov : ∀ k ∈ asksU T S func, ∀ x, AskReach T S k x → ∀ a ∈ (S x).1, (Drv.get U.nary a).isSome = true)
    (hclose : ∀ k, k ∈ asksU T S func → ∀ c : KX sccs0, InlJ T S sccs0 c → PWd S c0 U (coX sccs0 c) →
      ∃ c', NSccX (StepQ T S n) lib fin (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) compileSccContext sccs0 c k c' ∧
        ∃ D, Dem T S (coX sccs0 c) (S k) D ∧ Reads (coX sccs0 c') D)
    (HLeafHit : ∀ (c : KX sccs0) k s, Drv.get (coX sccs0 c).nary k = some s →
      NLeafX (StepQ T S n) lib (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f)
        (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) callsN compileSccContext (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held))))
        (A 0) sccs0 c k s.need c)
    (HLeafMiss : ∀ k (c c' : KX sccs0) s, Drv.get (coX sccs0 c).nary k = Option.none →
      NSccX (StepQ T S n) lib fin (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) compileSccContext sccs0 c k c' →
      Drv.get (coX sccs0 c').nary k = some s →
      NLeafX (StepQ T S n) lib (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f)
        (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) callsN compileSccContext (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held))))
        (A 0) sccs0 c k s.need c')
    {V : Drv.Cache} (hVU : CacheLe [] V U) {nm : Nomm} (hnm : T.code func = some nm)
    {cE : CacheX} (hJE : InlTab T cE.rest.inl) (hGE : RGood T S (rtab cE.rest.rets)) (hmemE : ∀ a ∈ (S func).1, Treap.get cE.nary a ≠ none)
    {ml : Drv.Tbl NeedOrd} {mN : FinMap Bell (Straight TM)}
    (hml : ∀ a ∈ (S func).1, (Treap.get mN a).map (·.need) = Drv.get ml a) (bN : Noun)
    (k : Bell) (g1 : GenSf TM) (cc : CacheX) (nd : NeedOrd) (hk : k ∈ infoB nm) (hdrop : g1.g.drop = false)
    (hPc : PU T S n sccs0 c0 U cE cc) (hnd : (Drv.envOf T (S func).1 ml [] V).need k = some nd) :
    ArmGrow (RU sccs0.rets T S func) (PU T S n sccs0 c0 U cE) (coR sccs0.rets) (BU sccs0.rets)
      (readM fun e => (Drv.envOf T (S func).1 ml [] e).need k) g1 cc (nd, g1)
      (fun c' => ∀ (gul : Noun) (tr : Trace),
        minkR rpLib gul tr (C Gen.CalleeNeed.formula1 (C k.toNoun
          (memDoorK (genSfNoun g1 (Frame.cacheNoun cc) (C (A 0) (A 0))) (FinMap.setNoun sc)
            (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) bN))) Gen.CalleeNeed.formula1 =
          some (Tone.zero (C nd.toNoun (genSfNoun g1 (Frame.cacheNoun c') (C (A 0) (A 0)))))) := by
  obtain ⟨g, soft, sofp⟩ := g1
  -- the model's read is the row's
  have hscc : ∀ a, Treap.has sc a = true ↔ a ∈ (S func).1 := fun a => by
    rw [hS1, mem_tapKeys, ← Treap.has_iff]
  have htopG : ∀ a ∈ (S func).1, Treap.get (Treap.empty : FinMap Bell NeedOrd) a = Drv.get [] a := fun a _ =>
    Treap.get_empty a
  have hfun : ∀ e : Drv.Cache, (Drv.envOf T (S func).1 ml [] e).need k =
      calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN e) k := fun e =>
    envOf_need_G hhot hscc hml htopG e k
  -- the row's leaf: `+callee-compiled` at the door
  have hcc : ∀ (c1 : CacheX) (nd' : NeedOrd), PU T S n sccs0 c0 U cE c1 → needN V k = some nd' →
      ArmGrow (RU sccs0.rets T S func) (PU T S n sccs0 c0 U cE) (coR sccs0.rets) (BU sccs0.rets)
        (readM fun e => needN e k) g c1 (nd', g)
        (fun c'' => ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula0 (C k.toNoun (C memBat (C (genNoun g (C (Frame.cacheNoun c1)
            (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) (A 0))))))
            (memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
              bN))))) Gen.CalleeNeed.formula0 =
            some (Tone.zero (C nd'.toNoun (genNoun g (C (Frame.cacheNoun c'')
              (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) (A 0))))))))) := by
    intro c1 nd' hP1 hn1
    obtain ⟨h1, hW1, hQ1, hm1⟩ := hP1
    obtain ⟨sV, hsV, hndV⟩ := Option.map_eq_some_iff.mp hn1
    have hUk : Drv.get U.nary k = some sV := hVU.1 k sV hsV
    have hnock : ∀ (c2 : KX sccs0) (s : Straight TM),
        NLeafX (StepQ T S n) lib (Gen.CompileScc.store.env Gen.CompileScc.«s6/comp/$/callee-compiled/$».row.f)
          (fits Gen.CompileScc.store Gen.CompileScc.callee_compiled_context) callsN compileSccContext (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held))))
          (A 0) sccs0 ⟨c1, h1⟩ k s.need c2 → ∀ (gul : Noun) (tr : Trace),
          minkR rpLib gul tr (C Gen.CalleeNeed.formula0 (C k.toNoun (C memBat (C (genNoun g (C (Frame.cacheNoun c1)
            (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) (A 0))))))
            (memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN)
              bN))))) Gen.CalleeNeed.formula0 =
            some (Tone.zero (C s.need.toNoun (genNoun g (C (Frame.cacheNoun c2.1)
              (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) (A 0)))))))) := by
      intro c2 s hNL gul tr
      have hN := hNL.2 memBat (memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0)
        (mapN mN) bN) (C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) (A 0)))) g
        (ccd_fits g _ _ _ _ _ _ hdrop) hdrop (pay_layer2 _ _ _ _ _) (memPay_s214 _ _ _ _ _ _ _ _) (memPay_ctx _ _ _ _ _)
        (memPay_s26 _ _ _ _ _) (memPay_s54 _ _ _ _ _) (A 0) []
      rw [cndFol0_eq] at hN
      exact minkR_of_nock rpLib gul tr (nock_of_minkR hN)
    cases hg : Drv.get (coR sccs0.rets c1).nary k with
    | some s =>
      have hs_eq : s = sV := by
        have := hW1.le.1 k s hg
        rw [hUk] at this
        exact (Option.some.inj this).symm
      subst hs_eq
      refine ⟨c1, [], (growLaws_U sccs0.rets T S func).nil c1, ⟨h1, hW1, hQ1, hm1⟩, ⟨?_, fun e2 h2 =>
        absurd h2 ((growLaws_U sccs0.rets T S func).none c1 e2)⟩, ?_⟩
      · show (needN (coR sccs0.rets c1) k).map (fun v => (v, g)) = some (nd', g)
        unfold needN
        rw [hg]
        exact congrArg (fun v => some (v, g)) hndV
      · exact hndV ▸ hnock ⟨c1, h1⟩ s (HLeafHit ⟨c1, h1⟩ k s hg)
    | none =>
      -- the members have their straights all along the walk, so `k` is no member: it is an ask of the walk
      have hkn : k ∉ (S func).1 := fun hin => by
        have h4 : Drv.get (Treap.tap c1.nary) k = Option.none := hg
        rw [get_tap (M := FinMap)] at h4
        exact hm1 k (hmemE k hin) h4
      have hkA : k ∈ asksU T S func := mem_asksU hnm hk (hhot k) hkn
      obtain ⟨c2, hN, D, hD, hRd⟩ := hclose k hkA ⟨c1, h1⟩ ⟨hQ1.inlTab hJE, hQ1.2.1.good hGE⟩ hW1
      obtain ⟨hR2, hW2⟩ := pwd_ask (e' := coR sccs0.rets c2.1) hS hr hI hW1 hg (hcov k hkA) hD hRd
      obtain ⟨-, -, hin⟩ := dem_keep hS.partS hD k rfl hW1.whole
      obtain ⟨s, hs0⟩ := Option.isSome_iff_exists.mp (hin k (hS.self k))
      have hc2 : Drv.get (coR sccs0.rets c2.1).nary k = some s := ((hRd.1 k).1).trans hs0
      have hs_eq : s = sV := by
        have := hW2.le.1 k s hc2
        rw [hUk] at this
        exact (Option.some.inj this).symm
      subst hs_eq
      have hq : StepQ T S n c1 c2.1 := by
        obtain ⟨-, -, -, -, -, hq, -⟩ := hN
        exact hq
      have hm2 := nary_grows hR2.2.1
      refine ⟨c2.1, [k], ⟨hR2, fun k' hk' => ?_⟩,
        ⟨c2.2, hW2, hQ1.trans hq hm1 hm2, fun a ha => hm2 a (hm1 a ha)⟩, ⟨?_, fun e2 h2 => ?_⟩, ?_⟩
      · cases hk' with
        | head => exact hkA
        | tail _ h => cases h
      · show (needN (coR sccs0.rets c2.1) k).map (fun v => (v, g)) = some (nd', g)
        unfold needN
        rw [hc2]
        exact congrArg (fun v => some (v, g)) hndV
      · show (needN e2 k).map (fun v => (v, g)) = Option.none
        rw [bGen_one h2]
        rfl
      · exact hndV ▸ hnock c2 s (HLeafMiss k ⟨c1, h1⟩ c2 s hg hN hc2)
  -- the row
  obtain ⟨c', asks, hR, hP, hG, hN⟩ := Gen.CalleeNeed.«s6/comp/$/callee-need».link rpLib (bat := memBat)
    (pay := memPay (FinMap.setNoun sc) (C codeN (C (Frame.jetsNoun j pend) (C callsN (FinMap.toNoun Frame.heldNoun j.held)))) (A 0) (mapN mN) bN)
    (fr' := C (HoonMap.toNoun softCallNoun soft) (C (HoonMap.toNoun softPartNoun sofp) (C (A 0) (A 0)))) g cc
    (cnd_fits g _ _ _ _ _ _ hdrop) j.cole sc mN (Treap.empty : FinMap Bell NeedOrd) k hdrop (pay_layer2 _ _ _ _ _)
    (memPay_s6846 _ _ _ _ _ _ j pend) (memPay_s54 _ _ _ _ _) (memPay_s12 _ _ _ _ _) (memPay_s110 _ _ _ _ _)
    (by rw [State.toNoun_empty]; exact memPay_s222 _ _ _ _ _ _)
    (RU sccs0.rets T S func) (PU T S n sccs0 c0 U cE) (coR sccs0.rets) (BU sccs0.rets)
    (growLaws_U sccs0.rets T S func) needN V hcc hPc nd (by rw [← hfun]; exact hnd)
  refine ⟨c', asks, hR, hP, ⟨?_, fun e2 he2 => ?_⟩, hN⟩
  · have h1 := hG.1
    show ((Drv.envOf T (S func).1 ml [] (coR sccs0.rets c')).need k).map
      (fun v => (v, (⟨g, soft, sofp⟩ : GenSf TM))) = some (nd, ⟨g, soft, sofp⟩)
    rw [hfun]
    have h2 : (calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN (coR sccs0.rets c')) k).map
        (fun v => (v, g)) = some (nd, g) := h1
    cases hq : calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN (coR sccs0.rets c')) k with
    | none => rw [hq] at h2; cases h2
    | some v =>
      rw [hq] at h2
      cases h2
      rfl
  · have h1 := hG.2 e2 he2
    show ((Drv.envOf T (S func).1 ml [] e2).need k).map
      (fun v => (v, (⟨g, soft, sofp⟩ : GenSf TM))) = Option.none
    rw [hfun]
    have h2 : (calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN e2) k).map
        (fun v => (v, g)) = Option.none := h1
    cases hq : calleeNeedG sc mN (Treap.empty : FinMap Bell NeedOrd) (needN e2) k with
    | none => rfl
    | some v => rw [hq] at h2; cases h2

end Formalization.Link
