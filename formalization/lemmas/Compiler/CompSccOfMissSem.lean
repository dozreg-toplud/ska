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

/-! ## `sccs.cache` closed under `calls` (N1)

`SccsClosedM` (`PokeLinkGood2.lean`) at the writes of `sccs.cache` and of `code`.  `sccs.cache` is
written by `+scc-of` only; `code` (with `calls`) only grows, in `%full`. -/

/-- **`+scc-of` keeps `sccs.cache` closed under `calls`**, at EVERY bell (key or not): the hit
returns the map; on the miss an old key keeps its entry, and a callee of a new key that has no old
entry is a `ScoKids` step further, so it is reached and gets an entry (`sccOfP_reached`).  This is
the pill's gate read back (`sccOfP`), so it serves its four call sites. -/
theorem sccOfP_closed {b : Bell} {L : LongB FinMap} {sc : FinMap Bell (FinMap Bell Unit)}
    {q : FinMap Bell Unit × FinMap Bell (FinMap Bell Unit)} (hc : SccsClosedM L.code sc)
    (h : sccOfP b L sc = some q) : SccsClosedM L.code q.2 := by
  cases hb : sc.get b with
  | some v =>
    rw [sccOfP_hit hb, Option.some.injEq] at h
    subst h
    exact hc
  | none =>
    obtain ⟨-, hq⟩ := sccOfP_miss hb h
    have hkeep : ∀ k S, FinMap.get sc k = some S → FinMap.get q.2 k = some S := fun k S hk =>
      (hq k S).2 (Or.inl ⟨hk, fun hr => scoReach_fresh (scoOK_enc L sc) (getF_miss hb) hr _ ((sccs_get_iff sc k S).1 hk)⟩)
    intro k S e c hk he hcc
    cases hcs : FinMap.get sc c with
    | some S' => exact ⟨S', hkeep c S' hcs⟩
    | none =>
      rcases (hq k S).1 hk with ⟨hold, -⟩ | ⟨hr, -⟩
      · obtain ⟨S', hS'⟩ := hc k S e c hold he hcc
        rw [hcs] at hS'; cases hS'
      · exact sccOfP_reached hb h
          (hr.trans (ScoReach.step ((scoKids_enc k.toNoun c.toNoun).2 ⟨k, c, e, rfl, rfl, he, hcc, hcs⟩) (ScoReach.refl _)))

/-- **A table that grows keeps `sccs.cache` closed**, where every entry is its bell's SCC
(`SccsIs`, `SccsGoodM`: the keys of `sccs` are then keys of the OLD table, `sccsIs_key`, whose
entries, `calls` included, are kept: `SkaCodeKeeps`, `AddsTo.old`).  Without the keys clause this
is FALSE (an entry at a bell that is no key, then the bell added with a callee). -/
theorem sccsClosedM_code {code code' : FinMap Bell (VarEntry FinMap)} {sc : FinMap Bell (FinMap Bell Unit)}
    (hc : SccsClosedM code sc) (hs : SccsIs code sc) (hg : SccsGoodM sc)
    (hk : ∀ b e, FinMap.get code b = some e → FinMap.get code' b = some e) : SccsClosedM code' sc := by
  intro b S e' c hb he' hcc
  cases e0 : FinMap.get code b with
  | none => exact absurd e0 (sccsIs_key hs hg hb)
  | some e =>
    have h := hk b e e0
    rw [he'] at h
    cases h
    exact hc b S e' c hb e0 hcc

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
