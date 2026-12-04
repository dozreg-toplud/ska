import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompSccOfMissSem
import lemmas.Compiler.PokeLinkRestNew
import lemmas.Glue.Wire17

/-! # `InlGateSt` at a reached state (track N2, 2026-12-04)

`InlGateSt` (`CompSccOfSoftOneRun.lean`, K17) is what the gate `+inlined` asks of the state in
`oneRunS_of_run` (LEDGER 10 row 7).  Its two invariant fields are theorems at every `PGood5`
state, so at every reached state (`PGood9`, `Glue.I17`):

* `closed` (`SccsClosed calls SC0`): the field `PGood5.sccsClosed` (N2) read on the nouns,
  `sccsClosed_of_M`;
* `info`: `PGood4.info` (`InfoCalls`), `info_of_infoCalls`.

The other fields that read the state alone are proved here too, at the table's own `calls`
(`callsOf`), the singleton test of the table's SCCs (`singleOf`) and the nouns of the state:
`codeN` (`codeN_nmOf`), `callsN` (`callsN_of`), `cole` and `coleMap` (`PGood.jets`), `hotMap`,
`sing` (`sccsSingle_of_is`, from `SccsIs`).

* **`inlGateSt_good`**: `InlGateSt` at a `PGood5` state, at any `jets-hot` noun that is a map.
* **`inlGateSt_reached`**: `InlGateSt` at a `PGood9` state, where `jets-hot = ~` and the gate
  `hot` is constantly false (`hotOf_nil`).  The ONE hypothesis left is `inlM`: the chain's `inl`
  (the `inl` K's records quantify) answers only with the model `inlinedM`.
* `inlGateSt_i17`: the same at `Glue.I17`.
* `inlCoh_of_entries`, **`hcoh_of_entries`** (aim 3, a reduction): `hcoh` of `oneRunS_of_run`
  from the one clause the SCC chain must thread, "every entry of `inl.cache` is the chain's `inl`
  of its key". -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM SkaModel.Comp SkaModel.Glue

/-- The table's `calls` as a test: `d` is in the `calls` of the key `c` (false off the keys). -/
noncomputable def callsOf (T : FinMap Bell (VarEntry FinMap)) (c d : Bell) : Bool :=
  match FinMap.get T c with
  | some e => (FinMap.get e.calls d).isSome
  | none => false

/-- The singleton test `?=([* ~ ~] s)` of the SCC of `c` in the table. -/
noncomputable def singleOf (T : FinMap Bell (VarEntry FinMap)) (c : Bell) : Bool :=
  sing (FinMap.setNoun (sccSet T c))

theorem callsOf_of (T : FinMap Bell (VarEntry FinMap)) : CallsOf T (callsOf T) := by
  intro c e he d
  cases h : FinMap.get e.calls d <;> simp [callsOf, he, h]

/-- **`CodeN`**: the noun of `code.long-ska` holds the nomms of the table. -/
theorem codeN_nmOf (fl : Flags) (T : FinMap Bell (VarEntry FinMap)) : CodeN (codeNoun fl T) (nmOf T) := by
  intro b nb hb
  simp only [nmOf, Option.map_eq_some_iff] at hb
  obtain ⟨e, he, rfl⟩ := hb
  refine ⟨C e.nomm.toNoun (fl T b), ?_, by simp [nock_exec]⟩
  have h := codeNoun_getF fl T b
  rw [show T.get b = some e from he] at h
  exact h

/-- **`CallsN`**: the noun of `calls.long-ska` answers `calls c c` as the table does. -/
theorem callsN_of (L : LongB FinMap) : CallsN (callsNoun L) (callsOf L.code) := by
  intro c
  have hg : getF mugF c.toNoun (callsNoun L) = some (unitNoun (fun e => FinMap.setNoun e.calls) (L.code.get c)) :=
    FinMap.getF_toNoun _ L.code c
  cases he : FinMap.get L.code c with
  | none =>
    refine ⟨A 0, A 0, ?_, Or.inl ⟨rfl, rfl⟩, ?_⟩
    · rw [hg, show L.code.get c = none from he]; rfl
    · simp [callsOf, he, hasInF, getF]
  | some e =>
    refine ⟨_, FinMap.setNoun e.calls, ?_, Or.inr rfl, ?_⟩
    · rw [hg, show L.code.get c = some e from he]; rfl
    · obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (FinMap.setNoun e.calls) c.toNoun (FinMap.isSet_setNoun _)
      rw [ht, Option.some.injEq, Bool.eq_iff_iff, hiff, has_setNoun_enc]
      cases h : FinMap.get e.calls c <;> simp [callsOf, he, h]

/-- **`SccsSingle` from `SccsIs`**: an entry of `sccs.cache` is its bell's SCC. -/
theorem sccsSingle_of_is {T : FinMap Bell (VarEntry FinMap)} {sc : FinMap Bell (FinMap Bell Unit)}
    (hs : SccsIs T sc) : SccsSingle (singleOf T) (sccsNoun sc) := by
  intro c S hS
  obtain ⟨b, x, hb, hk, rfl⟩ := getF_toNoun_some FinMap.setNoun sc _ S hS
  obtain rfl : c = b := TKey.enc_inj _ _ hk
  rw [hs c x hb]
  rfl

/-- With `jets-hot = ~` no bell is hot. -/
theorem hotOf_nil (CALL : Noun) : hotOf CALL (A 0) = fun _ => false := by
  funext c
  unfold hotOf
  split
  · simp [getF]
  · rfl

/-- **`InlGateSt` at a `PGood5` state**: `closed` is the invariant's `sccsClosed`, `info` its
`InfoCalls`; `inlM` is asked of the chain's `inl`. -/
theorem inlGateSt_good {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood5 Cls st) (fl : Flags)
    {CALL JH : Noun} (hcole : slot? 126 st.jets = some CALL) (hJH : IsMap mugF JH) {inl : Noun → Option Nomm}
    (hinl : ∀ k nm, inl k = some nm → ∃ (b : Bell) (f : Nat), k = b.toNoun ∧
      inlinedM (nmOf st.long.code) (callsOf st.long.code) (hotOf CALL JH) (singleOf st.long.code) f b = some nm) :
    InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun fl st.long.code) st.jets
      (callsNoun st.long) CALL JH (sccsNoun st.cache.sccs) inl where
  codeN := codeN_nmOf fl _
  callsN := callsN_of _
  cole := hcole
  coleMap := by
    obtain ⟨cm, hcm, hm, -⟩ := hg.good4.good3.good2.good.jets.1
    rw [hcole] at hcm
    cases hcm
    exact hm
  hotMap := hJH
  sing := sccsSingle_of_is hg.sccsIs
  closed := sccsClosed_of_M hg.sccsClosed hg.sccsIs hg.good4.good3.good2.cache.sccs (callsOf_of _)
  info := info_of_infoCalls hg.good4.info (callsOf_of _)
  inlM := hinl

/-- **`InlGateSt` at a `PGood9` state** (every reached state, `PokeLeaves17.good9`): `jets-hot`
is `~`, so the gate `hot` is constantly false. -/
theorem inlGateSt_reached {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood9 Cls st) (fl : Flags)
    {inl : Noun → Option Nomm}
    (hinl : ∀ k nm, inl k = some nm → ∃ (b : Bell) (f : Nat), k = b.toNoun ∧
      inlinedM (nmOf st.long.code) (callsOf st.long.code) (fun _ => false) (singleOf st.long.code) f b = some nm) :
    ∃ CALL, InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun fl st.long.code)
      st.jets (callsNoun st.long) CALL st.hot (sccsNoun st.cache.sccs) inl := by
  obtain ⟨cm, hcm, -, -⟩ := hg.good8.good7.good6.good5.good4.good3.good2.good.jets.1
  refine ⟨cm, inlGateSt_good hg.good8.good7.good6.good5 fl hcm (by rw [hg.hot]; exact IsMap.nil) ?_⟩
  rw [hg.hot, hotOf_nil]
  exact hinl

/-- **`InlGateSt` at the invariant of the reached states** (`Glue.I17`). -/
theorem inlGateSt_i17 {st : PSt} (hi : I17 st) (fl : Flags) {inl : Noun → Option Nomm}
    (hinl : ∀ k nm, inl k = some nm → ∃ (b : Bell) (f : Nat), k = b.toNoun ∧
      inlinedM (nmOf st.long.code) (callsOf st.long.code) (fun _ => false) (singleOf st.long.code) f b = some nm) :
    ∃ CALL, InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun fl st.long.code)
      st.jets (callsNoun st.long) CALL st.hot (sccsNoun st.cache.sccs) inl :=
  inlGateSt_reached hi.2 fl hinl

/-! ## `hcoh`: what the SCC chain must thread (aim 3, a reduction)

`oneRunS_of_run` asks `InlCoh` at every miss rest with `RKD` (`hcoh`).  `RInl` (inside `RKD`) says
that the keys of the chain's `inl` hold nothing or `inl`'s nomm; it does not say that EVERY entry of
`inl.cache` is at a key of `inl`.  That one clause (`hE` below, no new parameter) is what the chain
must carry: with `InlGateSt.inlM` it is `InlCoh`. -/

/-- **`InlCoh` from "every entry of `inl.cache` is the chain's `inl` of its key"** and
`InlGateSt.inlM`. -/
theorem inlCoh_of_entries {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 : Noun} {inl : Noun → Option Nomm}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl) {NR MO INL SU : Noun} (hmap : IsMap mugF INL)
    (hall : ∀ k v, getF mugF k INL = some (C (A 0) v) → ∃ nm, inl k = some nm ∧ v = nm.toNoun) :
    InlCoh code calls (hotOf CALL JH) single (· = SC0) (cacheN NR MO SC0 INL SU) := by
  refine ⟨NR, MO, SC0, INL, SU, rfl, trivial, rfl, hmap, fun b v hv => ?_⟩
  obtain ⟨nm, hnm, rfl⟩ := hall _ v hv
  obtain ⟨b', f, hk, hm⟩ := G.inlM _ _ hnm
  obtain rfl := inl_bell_inj hk
  exact ⟨f, nm, hm, rfl⟩

/-- **`hcoh` of `oneRunS_of_run` from the entries clause at the rests with `RKD`.** -/
theorem hcoh_of_entries {code : Bell → Option Nomm} {calls : Bell → Bell → Bool} {single : Bell → Bool}
    {CODE JETS CALLS CALL JH SC0 MO0 : Noun} {inl : Noun → Option Nomm} {Pf : Noun → Prop}
    (G : InlGateSt code calls single CODE JETS CALLS CALL JH SC0 inl)
    (hE : ∀ x, RKD SC0 MO0 inl Pf x → ∀ NR MO INL SU, x.cache = cacheN NR MO SC0 INL SU →
      ∀ k v, getF mugF k INL = some (C (A 0) v) → ∃ nm, inl k = some nm ∧ v = nm.toNoun) :
    ∀ x, RKD SC0 MO0 inl Pf x → InlCoh code calls (hotOf CALL JH) single (· = SC0) x.cache := by
  intro x hR
  have hR' := hR
  obtain ⟨⟨⟨⟨NR, MO, INL, SU, hc, hil, -⟩, -⟩, -⟩, -⟩ := hR'
  rw [hc]
  exact inlCoh_of_entries G hil (hE x hR NR MO INL SU hc)

end Compiler
end Formalization
