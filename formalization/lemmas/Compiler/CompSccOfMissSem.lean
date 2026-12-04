import lemmas.Compiler.CompSccOfMissImg
import lemmas.Compiler.CompSccOfMissIs
import lemmas.Compiler.CompInlinedL5

/-!
# `+scc-of` writes whole SCCs: track P's `SccOfIs`, restated truthfully (track Q)

Track P's `SccOfIs` (`PokeLinkGood5.lean`) is FALSE as stated: it needs two
more hypotheses (`CompSccOfMissIs.lean`, `sccOfIs_needs_key`,
`sccOfIs_needs_good`):

* `b` a key of `L.code`: on a non-key `b` the miss stores `b ↦ {b}`, while
  `sccSet L.code b` is empty;
* `SccsGoodM sc`: with `sc = {m ↦ {b, m}}` on a two-cycle `b ↔ m` (`SccsIs`
  holds), the walk of the miss stops at `m` and stores `b ↦ {b}`.

`SccOfIsK` is `SccOfIs` with both; **`sccOfIsK_of`**: it holds for every `Ar`
with `Ar.sccOf = sccOfP`.  At `good5_mid`'s call `SccsGoodM` is
`hg.good4.good3.good2.cache.sccs`; that the root bell is a key of the new
code is track P's.

* `sccOfP_is`: the answer of `+scc-of` on a key is its SCC, and every entry
  of the new `sccs` is its bell's SCC (hit: `sccOfP_hit`; miss:
  `sccOfP_miss`, old entries by `SccsIs`, new ones by `scoScc_set`);
* `singleScc_of_sccOf`: track Q's `SingleScc` (`CompInlinedL5.lean`) for a
  `single` that answers `true` only where `+scc-of`'s set is a singleton.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM Tarjan

/-- **`SccOfIs` with the two hypotheses it needs**: `SccsGoodM sc` and `b` a
key of the table. -/
def SccOfIsK (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)) : Prop :=
  ∀ b L sc q, CodeClosed L.code → SccsIs L.code sc → SccsGoodM sc → (∃ e, FinMap.get L.code b = some e) →
    Ar.sccOf b L sc = some q → SccsIs L.code q.2

/-- **The answer of `+scc-of` on a key is its SCC**, and every entry of the
new `sccs` is its bell's SCC. -/
theorem sccOfP_is {b : Bell} {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hC : CodeClosed L.code) (hs : SccsIs L.code sc)
    (hg : SccsGoodM sc) (hb0 : ∃ e, FinMap.get L.code b = some e) (h : sccOfP b L sc = some q) :
    SccsIs L.code q.2 ∧ q.1 = sccSet L.code b := by
  cases e : sc.get b with
  | some v =>
    rw [sccOfP_hit e] at h
    cases h
    exact ⟨hs, hs b v e⟩
  | none =>
    obtain ⟨h1, h2⟩ := sccOfP_miss e h
    have key : SccsIs L.code q.2 := by
      intro k S hk
      rcases (h2 k S).1 hk with ⟨ho, -⟩ | ⟨hr, hS⟩
      · exact hs k S ho
      · exact scoScc_set hC hs hg hb0 e hr S hS
    exact ⟨key, key b q.1 h1⟩

/-- **`SccOfIsK` holds** for the pill's `+scc-of` read back. -/
theorem sccOfIsK_of {Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)} (hA : Ar.sccOf = sccOfP) :
    SccOfIsK Ar := by
  intro b L sc q hC hs hg hb0 h
  rw [hA] at h
  exact (sccOfP_is hC hs hg hb0 h).1

/-- **`SingleScc` from `+scc-of`**: a `single` that answers `true` on a key
only where `+scc-of`'s set is a singleton. -/
theorem singleScc_of_sccOf {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)} {single : Bell → Bool}
    (hC : CodeClosed L.code) (hs : SccsIs L.code sc) (hg : SccsGoodM sc)
    (hsg : ∀ c, single c = true → (∃ e, FinMap.get L.code c = some e) →
      ∃ q, sccOfP c L sc = some q ∧ ∀ d, FinMap.get q.1 d = some () → d = c) :
    SingleScc L.code single := by
  intro c hc hk d hd
  obtain ⟨q, hq, h1⟩ := hsg c hc hk
  apply h1 d
  rw [(sccOfP_is hC hs hg hk hq).2]
  exact sccSet_get.2 hd

/-! ## `sccs.cache` closed under `calls` (N1, N2)

`SccsClosedM` (`PokeLinkGood2.lean`) is a field of `PGood5` (N2).  Its keepers: `sccOfP_closed`
(`CompSccOfMissImg.lean`, the third conjunct of `SccOfKeeps`) at the writes of `sccs.cache`, which
`+scc-of` alone makes, and `sccsClosedM_code` (`PokeLinkGood5.lean`) at the write of `code` (with
`calls`), which only grows, in `%full`.  Here: the noun form K17's gate asks. -/

/-- **K17's `SccsClosed` on the nouns of a state** (`InlGateSt.closed`), from the model's clause:
`sccs.cache` is `sccsNoun sc`, the keys of `sc` are keys of the table, `calls` is the table's. -/
theorem sccsClosed_of_M {T : FinMap Bell (VarEntry FinMap)} {sc : FinMap Bell (FinMap Bell Unit)}
    {calls : Bell → Bell → Bool} (hc : SccsClosedM T sc) (hs : SccsIs T sc) (hg : SccsGoodM sc)
    (hco : CallsOf T calls) : SccsClosed calls (sccsNoun sc) := by
  rintro b c ⟨S, hS⟩ hcall
  have hgb := FinMap.getF_toNoun FinMap.setNoun sc b
  cases eb : sc.get b with
  | none =>
    rw [eb] at hgb
    have := hS.symm.trans hgb
    simp [unitNoun] at this
  | some S' =>
    cases e0 : FinMap.get T b with
    | none => exact absurd e0 (sccsIs_key hs hg eb)
    | some e =>
      obtain ⟨S'', hS''⟩ := hc b S' e c eb e0 ((hco b e e0 c).1 hcall)
      have hgc := FinMap.getF_toNoun FinMap.setNoun sc c
      rw [show sc.get c = some S'' from hS''] at hgc
      exact ⟨_, hgc⟩

/-- **`callBells` and `nommInfos` hold the same bells** (N1, aim 2: the list of `Ska/CallBells.lean`
and the one of `PokeLinkGood2.lean` differ in order only). -/
theorem mem_callBells_iff (nm : Nomm) (c : Bell) : c ∈ SkaModel.Comp.callBells nm ↔ c ∈ nommInfos nm := by
  induction nm with
  | n2 p q info ihp ihq =>
    cases info with
    | none => simp [SkaModel.Comp.callBells, nommInfos, ihp, ihq]
    | some i =>
      obtain ⟨b, k⟩ := i
      simp [SkaModel.Comp.callBells, nommInfos, ihp, ihq, or_comm, or_left_comm, or_assoc]
  | _ => simp_all [SkaModel.Comp.callBells, nommInfos]

/-- **`InlGateSt.info` from `InfoCalls`** (aim 2): the bells of the direct calls of a code entry are
among its `calls`, on the table's code `nmOf T` and a `calls` that is the table's. -/
theorem info_of_infoCalls {T : FinMap Bell (VarEntry FinMap)} {calls : Bell → Bell → Bool} (hI : InfoCalls T)
    (hco : CallsOf T calls) :
    ∀ b nb, nmOf T b = some nb → ∀ c ∈ SkaModel.Comp.callBells nb, calls b c = true := by
  intro b nb hb c hc
  simp only [nmOf, Option.map_eq_some_iff] at hb
  obtain ⟨e, he, rfl⟩ := hb
  exact (hco b e he c).2 (hI b e he c ((mem_callBells_iff _ _).1 hc))

end Compiler
end Formalization
