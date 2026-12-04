import lemmas.Compiler.CompSccOfSoftOneRun
import lemmas.Compiler.CompSccOfMissSem
import lemmas.Compiler.PokeLinkRestNew
import lemmas.Glue.Wire17
import lemmas.Compiler.CompInlinedL6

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

* `inlOf code calls hot single` (N3; with `callsOf`, `singleOf` in `CompInlinedL6.lean`
  since N4, below the gate records): the model `inlinedM` as a function of the noun of the bell,
  the `inl` a chain should fix.  `inlOf_M`, `inlOf_C`: it has `InlGateSt.inlM` and its converse
  `inlC`, and any `inl` with both is this one.
* **`inlGateSt_good`**: `InlGateSt` at a `PGood5` state, at any `jets-hot` noun that is a map, at
  `inl := inlOf ..` of the state: NO hypothesis is left (N3; N2 asked `inlM` of the chain's `inl`).
* **`inlGateSt_reached`**: `InlGateSt` at a `PGood9` state, where `jets-hot = ~` and the gate
  `hot` is constantly false (`hotOf_nil`).
* `inlGateSt_i17`: the same at `Glue.I17`.
`InlCoh` at the rests of the chain (N2's `hcoh_of_entries`) is now a theorem from `RInl`, beside
`InlGateSt` in `CompSccOfSoftOneRun.lean`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM SkaModel.Comp SkaModel.Glue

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

/-- **`InlGateSt` at a `PGood5` state**, at `inl := inlOf ..` of the state: `closed` is the
invariant's `sccsClosed`, `info` its `InfoCalls`; `inlM` and `inlC` are `inlOf_M`, `inlOf_C`. -/
theorem inlGateSt_good {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood5 Cls st) (fl : Flags)
    {CALL JH : Noun} (hcole : slot? 126 st.jets = some CALL) (hJH : IsMap mugF JH) :
    InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun fl st.long.code) st.jets
      (callsNoun st.long) CALL JH (sccsNoun st.cache.sccs)
      (inlOf (nmOf st.long.code) (callsOf st.long.code) (hotOf CALL JH) (singleOf st.long.code)) where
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
  inlM := fun _ _ h => inlOf_M h
  inlC := fun _ _ _ h => inlOf_C h

/-- **`InlGateSt` at a `PGood9` state** (every reached state, `PokeLeaves17.good9`): `jets-hot`
is `~`, so the gate `hot` is constantly false. -/
theorem inlGateSt_reached {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood9 Cls st) (fl : Flags) :
    ∃ CALL, InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun fl st.long.code)
      st.jets (callsNoun st.long) CALL st.hot (sccsNoun st.cache.sccs)
      (inlSt st.long.code) := by
  obtain ⟨cm, hcm, -, -⟩ := hg.good8.good7.good6.good5.good4.good3.good2.good.jets.1
  have h := inlGateSt_good hg.good8.good7.good6.good5 fl hcm (JH := st.hot) (by rw [hg.hot]; exact IsMap.nil)
  rw [show hotOf cm st.hot = fun _ => false by rw [hg.hot, hotOf_nil]] at h
  exact ⟨cm, h⟩

/-- **`InlGateSt` at the invariant of the reached states** (`Glue.I17`). -/
theorem inlGateSt_i17 {st : PSt} (hi : I17 st) (fl : Flags) :
    ∃ CALL, InlGateSt (nmOf st.long.code) (callsOf st.long.code) (singleOf st.long.code) (codeNoun fl st.long.code)
      st.jets (callsNoun st.long) CALL st.hot (sccsNoun st.cache.sccs)
      (inlSt st.long.code) :=
  inlGateSt_reached hi.2 fl

end Compiler
end Formalization
