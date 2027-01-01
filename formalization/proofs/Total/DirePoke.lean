import proofs.Total.SccArm
import proofs.Total.FastPoke
import proofs.Total.InterpKeeps
import proofs.Total.KerfProof

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The interpreter's steps keep the invariant; `halts` over the full model-level reach

`Reach` of `core/Statement.lean` has four constructors: `id`, `poke` (`%full`, `%fast`), `top` (`+eval-top`) and `run`
(`+eval-top` then `+eval-mook`).  The interpreter changes the compiler's core only by the pokes it issues: `[%full s
f]` in `+eval-top` and `[%dire b mono]` at every call of compiled code
(and in `+eval-rend` for a `%meaf` frame).  Here:

* **`armsI`**: `armsN` with the arm `+compile-scc` of the instance (`sccArmX`, `SccArm.lean`); every arm that
  `%full`, `%fast` and `%dire` call is now a definition (of `A0` only `%jets` and the total `optimize` are left,
  and no poke of `pokeSF` on these three ova reads them);
* **`InvXD`**: `InvXO`, and a key of `nary.cache` and of `mono.cache` has code.  WHY: a `%dire` poke names its
  bell, and `+eval-mook` on a hand-made tone names any bell (`ReachI.mook` takes every tone).  At a bell with no
  code `+scc-of` would write a key of `sccs.cache` with no code (clause K4 of `SccsOK`), if the poke went on; with
  the two clauses a hit of a cache gives the bell code, and a miss makes the compile crash (`+compile-unary` reads
  the code of the bell, Hoon 4087; `+inlined` in `member`, Hoon 4158);
* **`stepKeepsD`**: `+scc-of`, then `+compiled-mono` or `+compiled-nary`, then `+optimize`, at ANY bell and either
  mode, keeps `InvXD` when it returns;
* **`fastKeepsD`**: the `%fast` poke keeps `InvXD` when it returns;

Premises: `env.he = heSock`, `env.registerFast = Regs.registerFast`, (SOFT-RET) on the tables of the instance
(`SoftRetX`), and for `fullAnswersI` `WalkPre`
(`PreOpt.lean`: what the walk of `+compile-unary` hands to `+kerf`) in the place of (OPT-INV) (`OptInvX`), which is
the theorem `optInvX_of_walkPre` (`KerfProof.lean`) under it; the layers below the instance still read `OptInvX`.  A
`%dire` poke need not return for these theorems; that it does (at a bell with code) is the contract's need, and for
the mode by arguments it asks (OPT-INV) of the n-ary straights too. -/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon

variable {M : Type → Type → Type} [Treap M] {H R : Type}

/-- **The three arms of the compile step are those of the instance**: `+scc-of`, `+compile-unary`,
`+compile-scc`. -/
structure StepArms (A : Arms M TM (JX M R) H (CRX M)) : Prop where
  sccOf : A.sccOf = fun b L sccs => sccArmF (sccFuelX b L sccs) b L sccs
  unary : A.compileUnary = unaryArmX sccFuelX (unaFuelX sccFuelX)
  scc : A.compileScc = sccArmX sccFuelX (sccCFuelX sccFuelX)

/-- **The invariant with the keys of the two caches of straights**: `InvXO`, and a bell with a straight in
`nary.cache` or in `mono.cache` has code. -/
structure InvXD (lib : Lib) (st : CSt M TM (JX M R) H (CRX M)) : Prop where
  inv : InvXO lib st
  naryK : ∀ b s, Treap.get st.cache.nary b = some s → ∃ e, Treap.get st.long.code b = some e
  monoK : ∀ b s, Treap.get st.cache.mono b = some s → ∃ e, Treap.get st.long.code b = some e

/-- **`InvXD` holds of the empty state**. -/
theorem invXD_empty (lib : Lib) {reg : R} (hot : H) :
    InvXD lib (⟨⟨Treap.empty, Treap.empty, Treap.empty⟩, ⟨reg, Treap.empty, Treap.empty⟩, hot,
      ⟨Treap.empty, Treap.empty, Treap.empty, ⟨Treap.empty, Treap.empty, Treap.empty⟩⟩⟩ :
        CSt M TM (JX M R) H (CRX M)) where
  inv := invXO_empty lib hot
  naryK := fun b s h => by simp [Treap.get_empty] at h
  monoK := fun b s h => by simp [Treap.get_empty] at h

/-! ## The scan keeps the invariant -/

/-- **The scan of a `%full` poke keeps `InvXD`**: the code table keeps its entries, the caches are not written. -/
theorem scanKeepsD (A0 : Arms M TM (JX M R) H (CRX M)) {lib : Lib} {env : Env R}
    {jet : H → JX M R → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool} {X : RegsX R}
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st) {s f : Noun}
    {r : Bell × LongB M × JX M R × Noun}
    (hk : (armsXC A0 env jet fold frozen X).skaPoke s f st.long st.jets st.hot = some r) :
    InvXD lib ({ st with long := r.2.1, jets := r.2.2.1 } : CSt M TM (JX M R) H (CRX M)) := by
  have hk' : scanArmX env jet fold frozen (anaFuel env (regX X)) bakeFuel X s f st.long st.jets st.hot
      = some r := hk
  have hJ := hI.inv.inv
  obtain ⟨hB, hcov, hin, -, hold, hTk, hsk⟩ :=
    scanArmX_keeps hJ.scan.invB hJ.cover hJ.callsIn hk'
  have hT := hTk hJ.tidy
  have hS := sccsOK_scan hJ.sccs hold
  have hinl : InlInv r.2.1 r.2.2.1 st.cache.rest.inl :=
    inlInv_scan hJ.scan.invB hJ.callsIn hB hcov hold hJ.inl
  obtain ⟨L', reg', hsk, hw, hreg⟩ := hsk
  have hM := skaPokeB_memo hJ.scan.memo hsk
  replace hM : MemoNoCallees r.2.1.memo := hw.1 ▸ hM
  have hrg : RetsGoodX r.2.1 r.2.2.1 st.cache.rest.rets :=
    retsGoodX_scan hJ.scan.invB hJ.cover hJ.callsIn hB hcov hold (sccRead_sccT sccFuelX_ok hJ.sccs hJ.callsIn)
      hJ.rets
  exact ⟨⟨⟨⟨hB, hM⟩, hcov, hin, hS, hJ.nary, hinl, hT, hJ.cok, hrg⟩, hI.inv.mono⟩,
    fun b s hb => (hI.naryK b s hb).elim fun e he => ⟨e, hold b e he⟩,
    fun b s hb => (hI.monoK b s hb).elim fun e he => ⟨e, hold b e he⟩⟩

/-! ## The compile step keeps the invariant -/

/-- **The compile step of a poke keeps `InvXD` when it returns**: `+scc-of`, then `+compiled-mono` or
`+compiled-nary`, then `+optimize`, at any bell, by subject or by arguments.  (A step at a bell with no code does
not return: a hit of a cache is excluded by `naryK`, `monoK`, and the compile reads the code of the bell.) -/
theorem stepKeepsD {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (hsoft : SoftRetX M R lib sccFuelX) (ho : OptInvX M R lib) (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    InvXD lib p.2 := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hB := hJ.scan.invB
  -- the set that `+scc-of` hands back is the class of the bell, code or no code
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
  -- the bell has code: by the key clauses at a hit, by the compile at a miss
  have hbc : ∃ e, Treap.get st.long.code b = some e := by
    cases m with
    | true =>
      simp only [ite_true] at hp0
      unfold compiledMono at hp0
      split at hp0
      · rename_i s0 hs0
        exact hI.monoK b s0 hs0
      · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hp0
        rw [hA.unary] at hu
        exact (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hp0
      unfold compiledNary at hp0
      split at hp0
      · rename_i s0 hs0
        exact hI.naryK b s0 hs0
      · rename_i hmiss
        obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
        obtain ⟨s0, hs0, -⟩ := Option.map_eq_some_iff.mp hp0
        rw [hA.scc] at hu
        obtain ⟨k1, k2⟩ :=
          sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
  obtain ⟨e0, he0⟩ := hbc
  have hnb : realOf st.long.code b = some e0.nomm := by
    unfold realOf
    rw [he0]
    rfl
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact ⟨⟨⟨⟨hB, hJ.scan.memo⟩, hJ.cover, hJ.callsIn, hS', hJ.nary, hJ.inl, hJ.tidy, hJ.cok, hJ.rets⟩,
        hI.inv.mono⟩, hI.naryK, hI.monoK⟩
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      have hu0 := hu
      obtain ⟨rt, w, rs, -, hw, -, e⟩ := unaryArmX_some.mp hu
      have hok : OptOK w.1 :=
        ho st.long st.jets ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) q.1 b e0.nomm hB hJ.cover
          hJ.callsIn hnb hS' hcls hJ.inl hJ.nary hJ.cok hJ.rets w hw
      obtain ⟨u', hu', hn, hil, hs, hm, hrg⟩ := unaryArmX_spec sccFuelX_ok hB hJ.cover hJ.callsIn hnb
        ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) hS' hcls
        (fun b hb => hsoft _ _ _ _ hB hJ.cover hJ.callsIn hS' b hb) hJ.inl hJ.nary hJ.cok hJ.rets st.hot
      have e2 := Option.some.inj (hu'.symm.trans hu0)
      subst e2
      obtain ⟨-, hkeys⟩ :=
        unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu0
      refine ⟨⟨⟨⟨hB, hJ.scan.memo⟩, hJ.cover, hJ.callsIn, ?_, hn, hil, hJ.tidy,
        unaryArmX_cok (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.cok hu0, hrg⟩, ?_⟩,
        ?_, ?_⟩
      · show SccsOK st.long.code u'.2.sccs
        rw [hs]
        exact hS'
      · intro b' s0 hb'
        have hb2 : Treap.get (Treap.put u'.2.mono b u'.1.1) b' = some s0 := hb'
        rw [Treap.get_put, hm] at hb2
        split at hb2
        · cases hb2
          rw [e]
          exact hok
        · exact hI.inv.mono b' s0 hb2
      · exact fun k s0 hk => (hkeys k s0 hk).elim (fun ⟨s1, h1⟩ => hI.naryK k s1 h1) id
      · intro b' s0 hb'
        have hb2 : Treap.get (Treap.put u'.2.mono b u'.1.1) b' = some s0 := hb'
        rw [Treap.get_put, hm] at hb2
        split at hb2
        · rename_i eb
          rw [eb]
          exact ⟨e0, he0⟩
        · exact hI.monoK b' s0 hb2
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact ⟨⟨⟨⟨hB, hJ.scan.memo⟩, hJ.cover, hJ.callsIn, hS', hJ.nary, hJ.inl, hJ.tidy, hJ.cok, hJ.rets⟩,
        hI.inv.mono⟩, hI.naryK, hI.monoK⟩
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, -, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      obtain ⟨u', hu', hn, hil, hs, hm, -, hrg⟩ := sccArmX_spec sccFuelX_ok hB hJ.cover hJ.callsIn hnb
        ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M)) hS' hcls
        (fun b hb => hsoft _ _ _ _ hB hJ.cover hJ.callsIn hS' b hb) hJ.inl hJ.nary hJ.cok hJ.rets st.hot
      have e2 := Option.some.inj (hu'.symm.trans hu)
      subst e2
      obtain ⟨hkeys, -⟩ :=
        sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
      refine ⟨⟨⟨⟨hB, hJ.scan.memo⟩, hJ.cover, hJ.callsIn, ?_, hn, hil, hJ.tidy,
        sccArmX_cok (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hJ.cok hu, hrg⟩, ?_⟩,
        ?_, ?_⟩
      · show SccsOK st.long.code u'.2.sccs
        rw [hs]
        exact hS'
      · intro b' s1 hb'
        have hb2 : Treap.get u'.2.mono b' = some s1 := hb'
        rw [hm] at hb2
        exact hI.inv.mono b' s1 hb2
      · exact fun k s1 hk => (hkeys k s1 hk).elim (fun ⟨s2, h2⟩ => hI.naryK k s2 h2) id
      · intro b' s1 hb'
        have hb2 : Treap.get u'.2.mono b' = some s1 := hb'
        rw [hm] at hb2
        exact hI.monoK b' s1 hb2

/-- **What the compile step of a poke does to `rets.cache`**: nothing (a hit of `mono.cache` or of `nary.cache`, an
SCC with no member), or the write-back of `+rets-scc` at the SCCs of the bells compiled (`retsBack`), on the
table read off the state behind `+scc-of`.  The keep lemma of "every entry of `rets.cache` is true"
(`Sound/Compile/FinCoreInv.lean`) reads this. -/
theorem stepRets {A : Arms M TM (JX M R) H (CRX M)} (hA : StepArms A) {lib : Lib}
    (opt : Straight TM → Option (Straight TM))
    {st : CSt M TM (JX M R) H (CRX M)} (hI : InvXD (M := M) (H := H) lib st) {b : Bell} {m : Bool}
    {p : Straight TM × CSt M TM (JX M R) H (CRX M)} (h : compileStepF A opt st b m = some p) :
    p.2.cache.rest.rets = st.cache.rest.rets ∨
      ∃ (q : M Bell Unit × M Bell (M Bell Unit)) (new : List Bell) (rs : RTbl),
        SccT st.long.code (sccX sccFuelX st.long q.2 q.1) ∧
        retsBack sccFuelX st.long st.jets q.2 q.1 st.cache.rest.inl new st.cache.rest.rets = some rs ∧
        p.2.cache.rest.rets = writeBack rs st.cache.rest.rets := by
  unfold compileStepF at h
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p0, hp0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rw [hA.sccOf] at hq
  have hq' : sccArmF (sccFuelX b st.long st.cache.sccs) b st.long st.cache.sccs = some q := hq
  have hJ := hI.inv.inv
  have hB := hJ.scan.invB
  -- the set that `+scc-of` hands back is the class of the bell, code or no code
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
  -- the bell has code: by the key clauses at a hit, by the compile at a miss
  have hbc : ∃ e, Treap.get st.long.code b = some e := by
    cases m with
    | true =>
      simp only [ite_true] at hp0
      unfold compiledMono at hp0
      split at hp0
      · rename_i s0 hs0
        exact hI.monoK b s0 hs0
      · obtain ⟨u, hu, -⟩ := Option.map_eq_some_iff.mp hp0
        rw [hA.unary] at hu
        exact (unaryArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu).1
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hp0
      unfold compiledNary at hp0
      split at hp0
      · rename_i s0 hs0
        exact hI.naryK b s0 hs0
      · rename_i hmiss
        obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
        obtain ⟨s0, hs0, -⟩ := Option.map_eq_some_iff.mp hp0
        rw [hA.scc] at hu
        obtain ⟨k1, k2⟩ :=
          sccArmX_keys (c := ({ st.cache with sccs := q.2 } : PokeM.Cache M TM (CRX M))) hinl1 hT0 hu
        rcases k1 b s0 (k2 b s0 hs0) with ⟨s1, hs1⟩ | hc
        · cases hs1.symm.trans hmiss
        · exact hc
  obtain ⟨hS', hcls, -, -⟩ := sccArmF_keeps hJ.sccs hJ.callsIn hbc hq'
  have hT : SccT st.long.code (sccX sccFuelX st.long q.2 q.1) := sccX_sccT sccFuelX_ok hS' hJ.callsIn hcls
  cases m with
  | true =>
    simp only [ite_true] at hp0
    unfold compiledMono at hp0
    split at hp0
    · cases hp0
      exact Or.inl rfl
    · obtain ⟨u, hu, hp0⟩ := Option.map_eq_some_iff.mp hp0
      cases hp0
      rw [hA.unary] at hu
      obtain ⟨rt, w, rs, -, -, hrs, rfl⟩ := unaryArmX_some.mp hu
      exact Or.inr ⟨q, _, rs, hT, hrs, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hp0
    unfold compiledNary at hp0
    split at hp0
    · cases hp0
      exact Or.inl rfl
    · obtain ⟨u, hu, hp0⟩ := Option.bind_eq_some_iff.mp hp0
      obtain ⟨s0, -, e⟩ := Option.map_eq_some_iff.mp hp0
      cases e
      rw [hA.scc] at hu
      cases hh : (tapKeys q.1).head? with
      | none =>
        unfold sccArmX at hu
        simp only [hh, Option.some.injEq] at hu
        subst hu
        exact Or.inl rfl
      | some func =>
        obtain ⟨rt, w, rs, -, -, hrs, rfl⟩ := (sccArmX_some hh).mp hu
        exact Or.inr ⟨q, _, rs, hT, hrs, rfl⟩

/-! ## The three pokes keep the invariant -/

/-- The cache that a `%fast` poke leaves is the cache, or the cache dropped. -/
theorem fastPokeN_cache {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    {q : JX M Regs × PokeM.Cache M TM (CRX M)} (h : fastPokeN st reset p = some q) :
    q.2 = st.cache ∨ q.2 = dropCache st.cache := by
  unfold fastPokeN at h
  obtain ⟨reg, -, h⟩ := Option.bind_eq_some_iff.mp h
  cases reset with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    exact Or.inl rfl
  | true =>
    simp only [ite_true] at h
    obtain ⟨cole, -, rfl⟩ := Option.map_eq_some_iff.mp h
    by_cases he : Treap.tap cole = Treap.tap st.jets.cole
    · left
      simp only [he, ite_true]
    · right
      simp only [he, ite_false]

/-- **A `%fast` poke keeps `InvXD lib` when it returns.** -/
theorem fastKeepsD (Ar : Arms M TM (JX M Regs) H (CRX M)) (hA : Ar.fastPoke = fastPokeN) {lib : Lib}
    (opt : Straight TM → Option (Straight TM)) {st : CSt M TM (JX M Regs) H (CRX M)} {reset : Bool} {p : Noun}
    (hI : InvXD (M := M) (H := H) lib st) {out : Prod TM} {st' : CSt M TM (JX M Regs) H (CRX M)}
    (hp : pokeSF Ar opt st (Ovum.fast reset p) = some (out, st')) : InvXD lib st' := by
  have h0 := fastKeepsXON Ar hA opt hI.inv hp
  simp only [pokeSF, hA] at hp
  obtain ⟨q, hq, hp'⟩ := Option.map_eq_some_iff.mp hp
  cases hp'
  have hc := fastPokeN_cache hq
  refine ⟨h0, fun b s hb => ?_, fun b s hb => ?_⟩
  · have hb' : Treap.get q.2.nary b = some s := hb
    rcases hc with e | e
    · rw [e] at hb'
      exact hI.naryK b s hb'
    · rw [e] at hb'
      simp [dropCache, Treap.get_empty] at hb'
  · have hb' : Treap.get q.2.mono b = some s := hb
    rcases hc with e | e
    · rw [e] at hb'
      exact hI.monoK b s hb'
    · rw [e] at hb'
      simp [dropCache, Treap.get_empty] at hb'

/-! ## The instance, and the full model-level reach -/

/-- **The instance with every arm that the pokes `%full`, `%fast` and `%dire` call**: `armsN`
(`FastPoke.lean`) with `+compile-scc` of the instance.  `A0` gives `%jets` and the total `optimize`, which
`pokeSF` on these ova does not read. -/
noncomputable def armsI (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    Arms M TM (JX M Regs) H (CRX M) :=
  armsN { A0 with compileScc := sccArmX sccFuelX (sccCFuelX sccFuelX) } env fold frozen

theorem stepArms_I (A0 : Arms M TM (JX M Regs) H (CRX M)) (env : Env Regs) (fold frozen : Bool) :
    StepArms (armsI A0 env fold frozen) := ⟨rfl, rfl, rfl⟩

/-- **Every `%full` poke of the instance returns** from every state with `InvXD lib`. -/
theorem fullAnswersI (A0 : Arms M TM (JX M Regs) H (CRX M)) {lib : Lib} {env : Env Regs} {fold frozen : Bool}
    (hhe : env.he = Compiler.heSock) (hrf : env.registerFast = Regs.registerFast)
    (hsoft : SoftRetX M Regs lib sccFuelX) (hW : WalkPre) :
    FullAnswers (pokeSF (armsI A0 env fold frozen) (optArm passesH)) (InvXD (M := M) (H := H) lib) :=
  fun st s f₁ f₂ hI => fullAnswersN _ hhe hrf hsoft (optInvX_of_walkPre hW hsoft) st s f₁ f₂ hI.inv

end Formalization.SkaModel.Total
