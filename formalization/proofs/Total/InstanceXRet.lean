import proofs.Total.InlCache
import proofs.Total.CacheKeep
import proofs.Total.RetsInst
import proofs.Sound.Analysis.RegsKeep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `FullAnswers` of the instance with nothing chosen but fuel, and its invariant

`armsX` (`InstanceX.lean`) at its fuels: `anaFuel`, `bakeFuel` (the scan), `sccFuelX` (`+scc-of`), `unaFuelX` (the
sweeps of the driver: a fuel past which the result does not move, chosen classically) is `armsXC`.

* `inlinedM_mono`, **`withInl_const`**: the model of `+inlined` at the depth "number of bells of the code table" (what
  `tabX` computes) is the one at the rank `rkOf` (what the proofs of the inner statements use);
* **`unaryRunX_stable`**: on a state of the scan the driver returns, past a bound its result does not depend on
  the fuel, and the `nary` it leaves has strictly normal needs; (T-FLAG) is `flagX_some` (the flags are in the entries),
  (T-RANK), (S-CLASS), (T-SCC-CODE) are `sccX_is` (`SccOfSpec.lean`);
* `skaPokeB_memo`: the scan keeps "a memo with no callees" (`memoNoCallees_skaPoke`);
* **`InvX`**, the invariant: `ScanInv` (`InvB`, a memo with no callees), (CALLS-COVER),
  (CALLS-IN), `SccsOK` of `sccs.cache`, `NaryOK` of `nary.cache`, `InlInv` of
  `inl.cache` (a cached entry is what `+inlined` computes now), `CodeTidy` (the bells have tidy socks), `CacheOK`
  of the cache, (RETS-GOOD) of `rets.cache` (`RetsGoodX`, `RetsInst.lean`).  `invX_empty`: it holds of the empty
  state;
* **`fullAnswersX`**: `FullAnswers (pokeS (armsXC ..)) (InvX lib)`;

Premises: `env.he = heSock` and `FastOK env` (on `Env`), `RegsOK X` (on the readers of the registrations:
the templates of `core` are nouns of tidy socks; `+cole-match` crashes where `+huge:so` does), and (SOFT-RET) on the tables of the instance (`SoftRetX`, proved by `softRetX_of`, `SoftRetFold.lean`).
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-! ## The driver on a state of the scan -/

/-- **(SOFT-RET) on the tables of the instance** (proved by `softRetX_of`, `SoftRetFold.lean`): the return of
`+soft-done` at every
`%done` compile of a member, for the SCC of every bell with code, on a state where the invariants hold. -/
def SoftRetX (M : Type → Type → Type) [Treap M] (R : Type) (lib : Lib) (fS : SccFuel M) : Prop :=
  ∀ (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit), InvB lib L →
    CallsCover L.code → CallsIn L.code → SccsOK L.code sccs →
    ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b)

/-- **The driver on the whole plan returns, and past a bound its results do not depend on the fuel**; the `nary`
it leaves has strictly normal needs. -/
theorem unaryRunP_parts {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0)
    (hRA : Drv.RetsCoverAll (tabX fS L j sccs scc inl) c0) :
    ∃ fuel r u, NaryOK u.2.1.nary ∧ ∀ k,
      Drv.compileAll (tabX fS L j sccs scc inl) (fuel + k)
          (planU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) (Treap.tap L.code).length func) c0 [] = some r ∧
        Drv.compileUnary (tabX fS L j sccs scc inl) (fuel + k) (tapKeys scc) (ordX fS L j sccs scc func).2 func
          r.1 r.2 = some u := by
  rw [tabX_eq hinl (sccX_sccT hfS hS hin hscc)] at hRA ⊢
  have hs : SccIs L.code (sccX fS L sccs scc) := sccX_is hfS hS hin hscc
  have e : tabX0 fS L j sccs scc =
      withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX fS L sccs scc)) (rkOf L.code) :=
    withInl_const hI hcov hs _ _ (Nat.le_refl _)
  rw [e] at hRA
  have hflag : ∀ b m, realOf L.code b = some m → ∃ pu, flagX L b = some pu := fun b m hb => flagX_some hb
  have hsoft' : ∀ b, (∃ m, realOf L.code b = some m) →
      SoftRet (withInl (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no)))
        (sccOrd (scanTab L (flagX L) (fun b => Treap.get j.cole b) (fun b => Treap.gut j.held b (Cape.no, Cape.no))) (sccX fS L sccs scc)) (rkOf L.code))
        (sccX fS L sccs scc b) := by
    intro b hb
    have h := hsoft b hb
    rw [e] at h
    exact h
  obtain ⟨fuel, r, u, hn, hr⟩ := compileUnaryScan_stable hI hcov (fl := flagX L)
    (cole := fun b => Treap.get j.cole b) (scc := sccX fS L sccs scc) (rk := rkOf L.code) hflag
    (askRank_scan hI hcov hs _ _) (sccIs_cls hs) (sccIs_code hs) hsoft' hfunc (rkOf_le L.code func) c0 [] hc hco
    hRA
  have hfm : func ∈ tapKeys scc :=
    (mem_tapKeys scc func).mpr ((has_iff scc func).mp ((hscc func).mpr ⟨CReach.refl _, CReach.refl _⟩))
  have ef : tapKeys scc = sccX fS L sccs scc func := by simp [sccX, hfm]
  refine ⟨fuel, r, u, hn, fun k => ?_⟩
  have e1 := (hr k).1
  have e2 := (hr k).2
  unfold ordX tab0X
  rw [e, ef]
  exact ⟨e1, e2⟩

/-- **The driver returns, and past a bound its result does not depend on the fuel**; the `nary` it leaves has
strictly normal needs.  The run is `demandRun` (`Demand.lean`): of the plan it keeps the SCCs that were asked. -/
theorem unaryRunX_stable {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {sccs : M Bell (M Bell Unit)} {scc : M Bell Unit} {func : Bell} {nm : Nomm}
    (hfunc : realOf L.code func = some nm) (hS : SccsOK L.code sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j sccs scc) (sccX fS L sccs scc b))
    {inl : M Bell Nomm} (hinl : InlInv L j inl) (c0 : Drv.Cache) (hc : NaryOK c0.nary) (hco : Drv.CacheOK c0)
    (hRA : Drv.RetsCoverAll (tabX fS L j sccs scc inl) c0) :
    ∃ fuel u, NaryOK u.2.1.nary ∧ ∀ k, unaryRunX fS L j sccs scc inl func c0 (fuel + k) = some u := by
  obtain ⟨N0, r, u, hn, hr⟩ := unaryRunP_parts hfS hI hcov hin hfunc hS hscc hsoft hinl c0 hc hco hRA
  obtain ⟨N, keep, hd⟩ := demandRun_stable
    (cands := asksU (tabX fS L j sccs scc inl) (ordX fS L j sccs scc) func ++
      asksOf (tabX fS L j sccs scc inl) (ordX fS L j sccs scc func)) hr
  exact ⟨N, _, naryOK_prune keep hn, hd⟩

/-- The fuel `n` of the sweeps is enough: the driver returns at `n`, and more fuel changes nothing. -/
def UnaryFuelX (fS : SccFuel M) (L : LongB M) (j : JX M R) (sccs : M Bell (M Bell Unit)) (scc : M Bell Unit)
    (inl : M Bell Nomm) (func : Bell) (c0 : Drv.Cache) (n : Nat) : Prop :=
  (unaryRunX fS L j sccs scc inl func c0 n).isSome = true ∧
    ∀ k, unaryRunX fS L j sccs scc inl func c0 (n + k) = unaryRunX fS L j sccs scc inl func c0 n

/-- **The fuel of the sweeps of the driver**: one that is enough (`UnaryFuelX`), when there is one. -/
noncomputable def unaFuelX (fS : SccFuel M) : UnaFuel M R := fun func scc L j c =>
  fuelOf (UnaryFuelX fS L j c.sccs scc c.rest.inl func (cacheX fS L j scc c))

/-- **`+compile-unary` of the instance returns** on a state of the scan, at the fuel `unaFuelX`; the `nary.cache`
it leaves has strictly normal needs, the `inl.cache` it leaves satisfies `InlInv`, the `rets.cache` it leaves has
(RETS-GOOD); it does not write `sccs.cache` nor `mono.cache`.  The table of shapes `retsX` returns
(`retsX_isSome`) and covers every bell with code (`retsCoverAll_cacheX`, from (RETS-GOOD) of `rets.cache`); the
table written back returns (`retsBack_isSome`: a bell the driver compiled has code). -/
theorem unaryArmX_spec {lib : Lib} {fS : SccFuel M} (hfS : SccFuelOK fS) {L : LongB M} {j : JX M R}
    (hI : InvB lib L) (hcov : CallsCover L.code) (hin : CallsIn L.code)
    {scc : M Bell Unit} {func : Bell} {nm : Nomm} (hfunc : realOf L.code func = some nm)
    (c : PokeM.Cache M TM (CRX M)) (hS : SccsOK L.code c.sccs)
    (hscc : ∀ x, Treap.has scc x = true ↔ CReach L.code func x ∧ CReach L.code x func)
    (hsoft : ∀ b, (∃ m, realOf L.code b = some m) → SoftRet (tabX0 fS L j c.sccs scc) (sccX fS L c.sccs scc b))
    (hinl : InlInv L j c.rest.inl) (hc : NaryOK (Treap.tap c.nary))
    (hco : Drv.CacheOK (cacheOf c)) (hg : RetsGoodX L j c.rest.rets) (h : H) :
    ∃ u, unaryArmX fS (unaFuelX fS) func scc L j h c = some u ∧ NaryOK (Treap.tap u.2.nary) ∧
      InlInv L j u.2.rest.inl ∧ u.2.sccs = c.sccs ∧ u.2.mono = c.mono ∧ RetsGoodX L j u.2.rest.rets := by
  obtain ⟨rt, hrt⟩ := Option.isSome_iff_exists.mp (retsX_isSome hfS hI hcov hin hS hscc hinl c.rest.rets)
  have hRA := retsCoverAll_cacheX hfS hI hcov hin hS hscc hinl hg hrt
  obtain ⟨fuel, u, hn, hrun⟩ := unaryRunX_stable hfS hI hcov hin hfunc hS hscc hsoft hinl
    (cacheX fS L j scc c) hc (cacheX_cok hco) hRA
  have hP : ∃ n, UnaryFuelX fS L j c.sccs scc c.rest.inl func (cacheX fS L j scc c) n :=
    ⟨fuel + 0, by rw [hrun 0]; rfl, fun k => by rw [Nat.add_assoc, hrun, hrun]⟩
  have hsp := fuelOf_spec hP
  have hu : unaryRunX fS L j c.sccs scc c.rest.inl func (cacheX fS L j scc c) (unaFuelX fS func scc L j c) =
      some u := by
    unfold unaFuelX
    rw [← hsp.2 fuel, Nat.add_comm]
    exact hrun _
  have hT := sccX_sccT hfS hS hin hscc
  have hkeys : KeysIn (tabX fS L j c.sccs scc c.rest.inl) (Treap.tap c.nary) u.2.1.nary := by
    have h1 := hu
    unfold unaryRunX at h1
    exact (demandRun_keys h1).1
  have hnew := newBells_code hinl hT hkeys
  obtain ⟨rs, hrs⟩ := Option.isSome_iff_exists.mp (retsBack_isSome hfS hI hcov hin hS hscc hinl hnew c.rest.rets)
  obtain ⟨hg', -, -⟩ := retsBack_good hfS hI hcov hin hS hscc hinl hg hnew hrs
  exact ⟨_, unaryArmX_some.mpr ⟨rt, u, rs, hrt, hu, hrs, rfl⟩, naryOK_write hc hn,
    inlInv_write hinl hT _ _ _, rfl, rfl, hg'⟩

/-! ## The instance at its fuels, the invariant, `FullAnswers` -/

/-- **The instance at its fuels**: `armsX` with `anaFuel`, `bakeFuel`, `sccFuelX`, `unaFuelX`. -/
noncomputable abbrev armsXC (A0 : Arms M TM (JX M R) H (CRX M)) (env : Env R)
    (jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool) (X : RegsX R) :
    Arms M TM (JX M R) H (CRX M) :=
  armsX A0 env jet fold frozen (anaFuel env (regX X)) bakeFuel X sccFuelX (unaFuelX sccFuelX)

/-- **The invariant of the instance**, clause by clause; every clause holds of the empty state (`invX_empty`) and
is kept by a `%full` poke (`fullKeepsW`, `StartWhole.lean`, for the invariant `InvXW`, which contains this one). -/
structure InvX (lib : Lib) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  scan : ScanInv lib st
  cover : CallsCover st.long.code
  callsIn : CallsIn st.long.code
  sccs : SccsOK st.long.code st.cache.sccs
  nary : NaryOK (Treap.tap st.cache.nary)
  inl : InlInv st.long st.jets st.cache.rest.inl
  tidy : CodeTidy st.long.code
  /-- `CacheOK` of the cache the driver is run on: every need of `nary.cache` and every entry of `sure.cache` holds no
  `%lax`, every bell of `nary.cache` has a sock.  The two static premises of the walk are supplied from it
  (`done_stat`, `DrvFinal.lean`); kept by `unaryArmX_cok`, `sccArmX_cok`. -/
  cok : Drv.CacheOK (cacheOf st.cache)
  /-- (RETS-GOOD) of `rets.cache` (`RetsGoodX`, `RetsInst.lean`): a key has code, its SCC is in the table wholly,
  its callees are keys, its entry is what the loop of `+rets-scc` gives on the table itself.  The table of shapes
  the driver compiles with (`retsX`) covers every bell with code from it. -/
  rets : RetsGoodX st.long st.jets st.cache.rest.rets

/-- **`InvX` holds of the empty state**. -/
theorem invX_empty (lib : Lib) {reg : R} (hot : H) :
    InvX lib (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty, Treap.empty⟩⟩⟩ :
        CSt M TM (JX M R) H (CRX M)) where
  scan := ⟨InvB.init lib, memoNoCallees_empty⟩
  cover := callsCover_empty
  callsIn := callsIn_empty
  sccs := sccsOK_empty _
  nary := fun k s hk => by
    have h1 := (Treap.mem_tap _ k s).mp (tbl_get_mem _ k s hk)
    simp [Treap.get_empty] at h1
  inl := inlInv_empty _ _
  tidy := codeTidy_empty
  cok := cacheOK_emptyX
  rets := retsGoodX_nil _ _ (fun b => Treap.get_empty b)

/-- **Every `%full` poke returns** on the instance with nothing chosen but fuel, from every state where `InvX`
holds. -/
theorem fullAnswersX (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    (hhe : env.he = Compiler.heSock) (hfast : FastOK env) (hX : RegsOK X)
    (hsoft : SoftRetX M R lib sccFuelX) :
    FullAnswers (pokeS (armsXC A0 env jet fold frozen X)) (InvX (M := M) (H := H) lib) := by
  intro st s f1 f2 hI
  obtain ⟨r, hk⟩ := scanArmX_ret jet fold frozen X hhe hfast hX hI.scan.invB hI.scan.memo hI.cover
    hI.tidy s (C f1 f2) st.hot ⟨f1, f2, rfl⟩
  obtain ⟨hB, hcov, hin, ⟨nb, hnb⟩, hold, -, -⟩ :=
    scanArmX_keeps hI.scan.invB hI.cover hI.callsIn hk
  have hS := sccsOK_scan hI.sccs hold
  have hinl : InlInv r.2.1 r.2.2.1 st.cache.rest.inl :=
    inlInv_scan hI.scan.invB hI.callsIn hB hcov hold hI.inl
  have hrg : RetsGoodX r.2.1 r.2.2.1 st.cache.rest.rets :=
    retsGoodX_scan hI.scan.invB hI.cover hI.callsIn hB hcov hold (sccRead_sccT sccFuelX_ok hI.sccs hI.callsIn)
      hI.rets
  have hk' : (armsXC A0 env jet fold frozen X).skaPoke s (C f1 f2) st.long st.jets st.hot = some r := hk
  simp only [pokeS, hk', Option.bind_some]
  split
  · exact ⟨_, rfl⟩
  · obtain ⟨q, hq⟩ := sccFuelX_ok r.1 r.2.1 st.cache.sccs
    have hbc : ∃ e, Treap.get r.2.1.code r.1 = some e := by
      obtain ⟨e, he, -⟩ := Option.map_eq_some_iff.mp hnb
      exact ⟨e, he⟩
    obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hS hin hbc hq
    obtain ⟨p, hp⟩ := compileStep_mono_some (armsXC A0 env jet fold frozen X)
      ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) r.1 q hq (fun _ => by
        obtain ⟨u, hu, -⟩ := unaryArmX_spec sccFuelX_ok hB hcov hin hnb
          ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) hS' hcls
          (fun b hb => hsoft _ _ _ _ hB hcov hin hS' b hb) hinl hI.nary hI.cok hrg st.hot
        exact ⟨u, hu⟩)
    exact ⟨_, by rw [hp]; rfl⟩

end Formalization.SkaModel.Total
