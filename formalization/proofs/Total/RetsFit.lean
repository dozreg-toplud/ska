import proofs.Total.RetsBound
import proofs.Total.RetsPokeB
import proofs.Sound.Backward.BwdGhostL
import proofs.Sound.Run.RetsEmitAny

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cached code returns in the shape that the table of shapes gives its bell

`shapeSt st` is the table of shapes that code is compiled against at the state `st`
(`proofs/Total/RetsShapeSt.lean`): it has every entry of `rets.cache` (`retsSt_le_shapeSt`) and it only grows
over a `%dire` and a `%full` poke (`shapeSt_poke`).

* `FitAt sh r s`: the straight `s` is well formed as to products in parts (`RetsWf`) at the shape `r` and at
  EVERY table of shapes that has the entries of `sh`.  The quantifier is the point: where `sh` has no entry
  for a bell, the two tables that give it one noun and a pair both count, so the code compares no shape of that
  bell (`fitAt_jmp`: the callee of a tail call has an entry, and it is the shape of the function).
* `NaryFit sh b s`: `sh` has an entry `r` for the bell and `FitAt sh r s`.
* `CacheFit sh c`: every straight of `mono.cache` has `FitAt sh` at one noun, every straight of `nary.cache`
  at its bell has `NaryFit sh`.

**`pokeFit`**, `fastFit`: the three pokes keep `CacheFit (shapeSt st) st.cache`.  A compile reads the table
`retsX` of the driver, whose entries are entries of the table of the state behind the poke
(`drvRetsLe_shapeSt`), and the straight is well formed at every table with those entries
(`RW.memberDone_retsP`, `RW.unary_retsP`); the driver carries this to the caches by the family of
`proofs/Total/RetsBound.lean` (`MemR`).  An old entry of the caches keeps the clause because the table grows.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

variable {gul : Nock.Noun}

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.PokeM Formalization.SkaModel.PokeF
open Formalization.SkaModel.TotOpt Formalization.SkaModel.Ana Formalization.SkaModel.Bake
open Formalization.Tarjan Formalization.Hoon
open Formalization.SkaModel.QRet (StX)

variable {M : Type → Type → Type} [Treap M] {H : Type}

/-- **The straight returns in the shape `r`, at every table of shapes with the entries of `sh`.** -/
def FitAt (sh : RetsOf) (r : Rets) (s : Straight TM) : Prop :=
  ∀ R : Shapes, (∀ a v, sh a = some v → R a = v) → RetsWf R r s.blocks

theorem FitAt.mono {sh sh' : RetsOf} (h : RetsOf.le sh sh') {r : Rets} {s : Straight TM} (hf : FitAt sh r s) :
    FitAt sh' r s := fun R hR => hf R (fun a v ha => hR a v (h a v ha))

/-- **The straight of the bell `b` returns in the shape that `sh` has for `b`.** -/
def NaryFit (sh : RetsOf) (b : Bell) (s : Straight TM) : Prop := ∃ r, sh b = some r ∧ FitAt sh r s

theorem NaryFit.mono {sh sh' : RetsOf} (h : RetsOf.le sh sh') {b : Bell} {s : Straight TM} (hf : NaryFit sh b s) :
    NaryFit sh' b s :=
  let ⟨r, hr, hfr⟩ := hf
  ⟨r, h b r hr, hfr.mono h⟩

/-- **Every straight of the two caches returns in its shape.** -/
def CacheFit (sh : RetsOf) (c : PokeM.Cache M TM (CRX M)) : Prop :=
  (∀ b s, Treap.get c.mono b = some s → FitAt sh Rets.one s) ∧ ∀ b s, Treap.get c.nary b = some s → NaryFit sh b s

theorem CacheFit.mono {sh sh' : RetsOf} (h : RetsOf.le sh sh') {c : PokeM.Cache M TM (CRX M)}
    (hc : CacheFit sh c) : CacheFit sh' c :=
  ⟨fun b s hb => (hc.1 b s hb).mono h, fun b s hb => (hc.2 b s hb).mono h⟩

/-- **The callee of a tail call has an entry, and it is the shape of the function.** -/
theorem fitAt_jmp {sh : RetsOf} {r : Rets} {s : Straight TM} (hf : FitAt sh r s) {o : Nat} {b : Blob}
    (hb : HoonMap.get s.blocks o = some b) {a : Bell}
    (hfin : (∃ v, b.fin = Termin.jmp a v) ∨ ∃ v n, b.fin = Termin.jmf a v n) : sh a = some r := by
  have key : ∀ R : Shapes, (∀ a v, sh a = some v → R a = v) → R a = r := by
    intro R hR
    have h := (hf R hR o b hb).2
    rcases hfin with ⟨v, e⟩ | ⟨v, n, e⟩
    · unfold RetsFit at h
      rw [e] at h
      simpa [retsFin] using h
    · unfold RetsFit at h
      rw [e] at h
      simpa [retsFin] using h
  cases hs : sh a with
  | some v =>
    have h1 := key (fun x => (sh x).getD Rets.one) (fun x v hx => by show (sh x).getD Rets.one = v; rw [hx]; rfl)
    have h2 : (sh a).getD Rets.one = r := h1
    rw [hs] at h2
    exact congrArg some h2
  | none =>
    have h1 := key (fun x => (sh x).getD Rets.one) (fun x v hx => by show (sh x).getD Rets.one = v; rw [hx]; rfl)
    have h2 := key (fun x => (sh x).getD (Rets.pair Rets.one Rets.one))
      (fun x v hx => by show (sh x).getD (Rets.pair Rets.one Rets.one) = v; rw [hx]; rfl)
    have h1' : (sh a).getD Rets.one = r := h1
    have h2' : (sh a).getD (Rets.pair Rets.one Rets.one) = r := h2
    rw [hs] at h1' h2'
    have : Rets.one = Rets.pair Rets.one Rets.one := h1'.trans h2'.symm
    cases this

/-- What the terminators of a straight with `FitAt` are. -/
theorem fitAt_fin {sh : RetsOf} {r : Rets} {s : Straight TM} (hf : FitAt sh r s) {o : Nat} {b : Blob}
    (hb : HoonMap.get s.blocks o = some b) :
    (∀ v n, b.fin = Termin.dox v n → n = r) ∧ (∀ x, b.fin = Termin.don x → r = Rets.one) ∧
      (∀ a x, b.fin = Termin.jsp a x → r = Rets.one) ∧ (∀ a x n, b.fin = Termin.jsf a x n → r = Rets.one) := by
  have h := (hf (fun x => (sh x).getD Rets.one)
    (fun x v hx => by show (sh x).getD Rets.one = v; rw [hx]; rfl) o b hb).2
  unfold RetsFit at h
  refine ⟨fun v n e => ?_, fun x e => ?_, fun a x e => ?_, fun a x n e => ?_⟩
  · rw [e] at h
    have h' : (n == r && v.length == n.size) = true := by simpa [retsFin] using h
    simp only [Bool.and_eq_true, beq_iff_eq] at h'
    exact h'.1
  · rw [e] at h
    have h' : (r == Rets.one) = true := by simpa [retsFin] using h
    exact beq_iff_eq.mp h'
  · rw [e] at h
    have h' : (r == Rets.one) = true := by simpa [retsFin] using h
    exact beq_iff_eq.mp h'
  · rw [e] at h
    have h' : (r == Rets.one) = true := by simpa [retsFin] using h
    exact beq_iff_eq.mp h'

/-! ## One compile -/

/-- **A compile by arguments at a table whose entries are entries of `sh` gives `NaryFit sh`.** -/
theorem memR_fit {T : Drv.Tab} {rt : Drv.Tbl Rets} {sh : RetsOf}
    (hle : ∀ a v, Drv.get rt a = some v → sh a = some v) : MemR T rt (fun b s => NaryFit sh b s) := by
  intro hel fre env b nm keep was prev top out he hm hnm ho
  refine ⟨env.mine, hle b _ hm, fun R hR => ?_⟩
  exact RW.memberDone_retsP (P := ⟨R, env.mine⟩)
    (fun a r ha => hR a r (hle a r (by rw [← he]; exact ha))) rfl ho

/-- **At such a table the code by subject has `FitAt sh` at one noun.** -/
theorem unaryR_fit {rt : Drv.Tbl Rets} {sh : RetsOf} (hle : ∀ a v, Drv.get rt a = some v → sh a = some v)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {s : Straight TM} (he : env.rets = Drv.get rt)
    (hs : unaryDone env snd nm = some s) : FitAt sh Rets.one s := fun R hR =>
  RW.unary_retsP (P := ⟨R, Rets.one⟩) (fun a r ha => hR a r (hle a r (by rw [← he]; exact ha))) rfl hs

/-! ## The arms, the compile step, the pokes -/

/-- **`+compile-unary` of the instance.** -/
theorem unaryArmX_fit {sh : RetsOf} {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {func : Bell} (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hinl : InlInv L j c.rest.inl) (hle : DrvRetsLe L j (Treap.tap c.rest.rets) sh)
    (hq : ∀ k s, Treap.get c.nary k = some s → NaryFit sh k s) {h : H}
    {u : (Straight TM × M Bell (Straight TM)) × PokeM.Cache M TM (CRX M)}
    (hu : unaryArmX sccFuelX (unaFuelX sccFuelX) func scc L j h c = some u) :
    FitAt sh Rets.one u.1.1 ∧ (∀ k s, Treap.get u.2.nary k = some s → NaryFit sh k s) ∧ u.2.mono = c.mono := by
  obtain ⟨rt, w, rs, hrt, hw, -, rfl⟩ := unaryArmX_some.mp hu
  unfold unaryRunX at hw
  have hT := sccX_sccT sccFuelX_ok hS hin hscc
  have hb : ∀ a v, Drv.get rt a = some v → sh a = some v := by
    unfold retsX at hrt
    rw [tabX_eq hinl hT] at hrt
    exact hle c.sccs scc rt hT hrt
  obtain ⟨a, b⟩ := demandRun_rq (Q := fun k s => NaryFit sh k s) (Q' := FitAt sh Rets.one) (memR_fit hb)
    (fun env nm s he _ hs => unaryR_fit hb he hs) (cacheX_rets hrt) (naryQ_tap hq) hw
  exact ⟨a, writeBack_q hq b, rfl⟩

/-- **`+compile-scc` of the instance.** -/
theorem sccArmX_fit {sh : RetsOf} {L : LongB M} {j : JX M Regs} {c : PokeM.Cache M TM (CRX M)} {scc : M Bell Unit}
    {b : Bell} (hin : CallsIn L.code) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code b x ∧ CReach L.code x b)
    (hinl : InlInv L j c.rest.inl) (hle : DrvRetsLe L j (Treap.tap c.rest.rets) sh)
    (hq : ∀ k s, Treap.get c.nary k = some s → NaryFit sh k s) {h : H}
    {u : M Bell (Straight TM) × PokeM.Cache M TM (CRX M)}
    (hu : sccArmX sccFuelX (sccCFuelX sccFuelX) scc L j h c = some u) :
    (∀ k s, Treap.get u.2.nary k = some s → NaryFit sh k s) ∧ u.2.mono = c.mono := by
  cases htk : (tapKeys scc).head? with
  | none =>
    unfold sccArmX at hu
    simp only [htk, Option.some.injEq] at hu
    subst hu
    exact ⟨hq, rfl⟩
  | some func =>
    obtain ⟨rt, w, rs, hrt, hw, -, rfl⟩ := (sccArmX_some htk).mp hu
    unfold sccRunX at hw
    have hT := sccX_sccT sccFuelX_ok hS hin hscc
    have hb : ∀ a v, Drv.get rt a = some v → sh a = some v := by
      unfold retsX at hrt
      rw [tabX_eq hinl hT] at hrt
      exact hle c.sccs scc rt hT hrt
    have b := demandScc_rq (Q := fun k s => NaryFit sh k s) (memR_fit hb) (cacheX_rets hrt) (naryQ_tap hq) hw
    exact ⟨writeBack_q hq b, rfl⟩

/-- The compile step of a poke writes the cache only. -/
theorem compileStepF_frame {A : Arms M TM (JX M Regs) H (CRX M)} {opt : Straight TM → Option (Straight TM)}
    {st : CSt M TM (JX M Regs) H (CRX M)} {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M Regs) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : p.2.long = st.long ∧ p.2.jets = st.jets := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  exact ⟨rfl, rfl⟩

/-- **The compile step of a poke keeps `CacheFit sh`**, at a table `sh` that has the entries of the table of
shapes of the driver. -/
theorem stepFit {A : Arms M TM (JX M Regs) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {sh : RetsOf}
    {st : CSt M TM (JX M Regs) H (CRX M)} (hI : InvXN (M := M) (H := H) lib st) (hC : CacheFit sh st.cache)
    (hle : DrvRetsLe st.long st.jets (Treap.tap st.cache.rest.rets) sh)
    {b : Bell} {m : Bool} {p : Straight TM × CSt M TM (JX M Regs) H (CRX M)}
    (h : compileStepF A opt st b m = some p) : CacheFit sh p.2.cache := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  show CacheFit sh p0.2
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv.inv
  have hscc : ∀ x, Treap.has q.1 x = true ↔ CReach st.long.code b x ∧ CReach st.long.code x b := by
    cases hg : Treap.get st.cache.sccs b with
    | some s0 =>
      have e : q = (s0, st.cache.sccs) := by
        unfold sccArmF at hq'
        simp only [hg, Option.some.injEq] at hq'
        exact hq'.symm
      subst e
      exact hJ.sccs.cls b s0 hg
    | none => exact (sccArmF_miss hJ.sccs.closed hJ.callsIn hg hq').1
  have hT0 : SccT st.long.code (sccX sccFuelX st.long st.cache.sccs q.1) :=
    sccX_sccT sccFuelX_ok hJ.sccs hJ.callsIn hscc
  have hinl1 : InlInv st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)).rest.inl :=
    hJ.inl
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact hC
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hbc := (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨h1, h2, h3⟩ :=
        unaryArmX_fit (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.callsIn
          hS' hcls hJ.inl hle hC.2 hu
      refine ⟨fun k s hk => ?_, h2⟩
      have hk' : Treap.get (Treap.put u.2.mono b u.1.1) k = some s := hk
      rw [Treap.get_put] at hk'
      split at hk'
      · cases hk'
        exact h1
      · rw [h3] at hk'
        exact hC.1 k s hk'
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact hC
    · rename_i hmiss
      obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, hs0, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨k1, k2⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      have hbc : ∃ e, Treap.get st.long.code b = some e := by
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
      obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
      obtain ⟨h2, h3⟩ :=
        sccArmX_fit (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.callsIn
          hS' hcls hJ.inl hle hC.2 hu
      refine ⟨fun k s hk => ?_, h2⟩
      have hk' : Treap.get u.2.mono k = some s := hk
      rw [h3] at hk'
      exact hC.1 k s hk'

/-- **A `%dire` and a `%full` poke keep `CacheFit` at the table of shapes of the state.** -/
theorem pokeFit (A0 : Arms M TM (JX M Regs) H (CRX M)) {env : Env Regs} {fold frozen : Bool}
    (hsoft : SoftRetX M Regs libT sccFuelX) (hW : WalkPre) (hWN : WalkPreN) (hF : FinishOpt)
    {st st' : StX M H} {o : Ovum} {p : Prod TM} (hI : QRet.InvM (gul := gul) libT st)
    (ho : (∃ b m, o = Ovum.dire b m) ∨ ∃ s f, o = Ovum.full s f)
    (hp : pokeSF (armsI A0 env fold frozen) (optArm passesH) st o = some (p, st'))
    (hC : CacheFit (shapeSt st) st.cache) : CacheFit (shapeSt st') st'.cache := by
  obtain ⟨h, h', hold⟩ := poke_invX A0 hsoft hW hWN hF hI ho hp
  have hC' : CacheFit (shapeSt st') st.cache := hC.mono (shapeSt_grow h h' hold)
  have hle : DrvRetsLe st'.long st'.jets (Treap.tap st.cache.rest.rets) (shapeSt st') := drvRetsLe_shapeSt h h' hold
  have hA := stepArms_I A0 env fold frozen
  rcases ho with ⟨b, m, rfl⟩ | ⟨s, f, rfl⟩
  · simp only [pokeSF] at hp
    obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
    cases hp2
    have e := compileStepF_frame hp1
    have hle' : DrvRetsLe st.long st.jets (Treap.tap st.cache.rest.rets) (shapeSt p1.2) := by
      rw [← e.1, ← e.2]
      exact hle
    exact stepFit hA _ hI.n hC' hle' hp1
  · simp only [pokeSF] at hp
    obtain ⟨r, hk, hp⟩ := Option.bind_eq_some_iff.mp hp
    split at hp
    · cases hp
      exact hC'
    · obtain ⟨p1, hp1, hp2⟩ := Option.map_eq_some_iff.mp hp
      cases hp2
      have hI1 : InvXN libT ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H) :=
        ⟨scanKeepsD _ hI.n.inv hk, hI.n.nary⟩
      have e := compileStepF_frame hp1
      have hle' : DrvRetsLe ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H).long
          ({ st with long := r.2.1, jets := r.2.2.1 } : StX M H).jets (Treap.tap st.cache.rest.rets)
          (shapeSt p1.2) := by
        rw [← e.1, ← e.2]
        exact hle
      exact stepFit hA _ hI1 hC' hle' hp1

/-- **A `%fast` poke keeps `CacheFit` at the table of shapes of the state**: the caches are emptied, or the
cache and the table are kept. -/
theorem fastFit (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool)
    (opt : Straight TM → Option (Straight TM)) {st st' : StX M H} {reset : Bool} {p : Noun} {out : Prod TM}
    (hp : pokeSF (armsI A0 env fold frozen) opt st (Ovum.fast reset p) = some (out, st'))
    (hC : CacheFit (shapeSt st) st.cache) : CacheFit (shapeSt st') st'.cache := by
  rcases QRet.fast_needOf_tab A0 env fold frozen opt QRet.shapeSt_reg hp with hc | ⟨hc, -, -, ht⟩
  · rw [hc]
    exact ⟨fun b s hb => by simp [dropCache, Treap.get_empty] at hb,
      fun b s hb => by simp [dropCache, Treap.get_empty] at hb⟩
  · rw [hc, ht]
    exact hC

end Formalization.SkaModel.Total
