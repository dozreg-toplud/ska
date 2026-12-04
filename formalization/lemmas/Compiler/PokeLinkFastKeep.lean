import lemmas.Compiler.PokeLinkDifJu

/-!
# The `%fast` case of `OtherKeeps9` (track P, README Gaps 23)

The pill's `%fast` with a flag on a `PGood7` state with `jets-hot = ~` is the model's
`fastPokeP` (`pokeN_fast_good`), and the model keeps `PGood7`:

* `fastJetsP_cases`: the jets it answers, by the flag: with `reset`, `pend` is `~` and `cole`
  is the fold of `+ska-cole-update`'s gate over `~(key by code)` from `[~ ~]`; without, `pend`
  is `+uni-ju` of the old `pend` and `+dif-ju` of the rolled `core` and the old one, and `cole`
  is kept;
* `cacheGood_fast`: `fastCacheP` (the cache kept, or `nary mono inl sure` emptied) keeps the
  cache clauses;
* **`good7_fast`**: `fastPokeP` keeps `PGood7` (the regs `RegsOK` by `fastRegO_regsOK`; the
  reset `cole` by `coleInv_fold` at `emptySt.long`, whose code has no key, so every key of
  `code` is new, `keySet_nodes`; `pend` by `uniJuO_sets` and `difJuP_sets`);
* **`fastStep9`**: `FastStep9`, the `%fast` case of `OtherKeeps9` (`otherKeeps9_of`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM FinMap

/-- **The jets `fastJetsP` answers, by the flag.** -/
theorem fastJetsP_cases {st : PSt} {rs : Bool} {p j r1 r2 r3 r4 pd ca bk : Noun}
    (hj : st.jets = C r1 (C r2 (C r3 (C r4 (C pd (C ca bk)))))) (h : fastJetsP st rs p = some j) :
    FastListN p ∧ ∃ ro co ba ar nw, fastRegO st.jets rs p = some (C ro (C co (C ba (C ar nw)))) ∧
      ((∃ cole', repO (coleStepO (seekNoun st.long) co ar (A 0)) (FinMap.setNoun (keySet st.long.code))
          (C (A 0) (A 0)) = some cole' ∧ j = C ro (C co (C ba (C ar (C (A 0) cole'))))) ∨
        (∃ d pd', difJuP co r2 = some d ∧ uniJuO pd d = some pd' ∧
          j = C ro (C co (C ba (C ar (C pd' (C ca bk))))))) := by
  unfold fastJetsP at h
  split at h
  · rename_i hf
    refine ⟨hf, ?_⟩
    have hr0 : fastRegO st.jets rs p = fastRegO st.jets rs p := rfl
    revert h
    generalize fastRegO st.jets rs p = R at hr0
    rw [hj]
    intro h0
    obtain ⟨reg, hreg, h⟩ := Option.bind_eq_some_iff.1 h0
    clear h0
    subst hreg
    rcases reg with _ | ⟨ro, _ | ⟨co, _ | ⟨ba, _ | ⟨ar, nw⟩⟩⟩⟩ <;> try cases h
    refine ⟨ro, co, ba, ar, nw, hr0, ?_⟩
    dsimp only at h
    cases rs with
    | true =>
      rw [if_pos rfl] at h
      split at h
      · obtain ⟨cole', hc, rfl⟩ := Option.map_eq_some_iff.1 h
        exact Or.inl ⟨cole', hc, rfl⟩
      · cases h
    | false =>
      rw [if_neg Bool.false_ne_true] at h
      obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨pd', hu, rfl⟩ := Option.map_eq_some_iff.1 h
      exact Or.inr ⟨d, pd', hd, hu, rfl⟩
  · cases h

/-- **`fastCacheP` keeps the cache clauses**: the cache is kept, or `nary`, `mono`, `inl` and
`sure` are emptied and `sccs` kept. -/
theorem cacheGood_fast {code : FinMap Bell (VarEntry FinMap)} {c : Cache FinMap (TreapMap mugF) (Noun × Noun)}
    (h : CacheGood code c) (ca ca' : Noun) : CacheGood code (fastCacheP ca ca' c) := by
  have e : ∀ b, FinMap.get (Treap.empty : FinMap Bell (Straight (TreapMap mugF))) b = none := fun _ => rfl
  unfold fastCacheP
  split
  · exact h
  · exact
      { sureMap := IsMap.nil
        sureKeys := fun kn => ⟨fun ⟨_, hv⟩ => absurd hv Get_atom, fun ⟨b, s, _, hb⟩ => by simp [e] at hb⟩
        inlMap := IsMap.nil
        inlKeys := fun _ _ hv => absurd hv Get_atom
        sccs := h.sccs
        nary := fun k s hk => by simp [e] at hk
        monoKeys := fun k s hk => by simp [e] at hk
        naryKeys := fun k s hk => by simp [e] at hk }

/-- **The model's `%fast` keeps `PGood7`.** -/
theorem good7_fast {Cls : Straight (TreapMap mugF) → Prop} {st : PSt} (hg : PGood7 Cls st) {rs : Bool} {p : Noun}
    {q : Noun × Cache FinMap (TreapMap mugF) (Noun × Noun)} (h : fastPokeP st rs p = some q) :
    PGood7 Cls { st with jets := q.1, cache := q.2 } := by
  have hsub := fastPokeP_sub st rs p q h
  have g := hg.good6.good5.good4.good3.good2
  obtain ⟨j, hJ, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨r1, r2, r3, r4, pd, ca, bk, hj, -, -, -, -, hpm, hca, hbk⟩ := g.good.maps
  obtain ⟨hf, ro, co, ba, ar, nw, hr, hc⟩ := fastJetsP_cases hj hJ
  obtain ⟨ro', co', ba', ar', nw', e, hro, hco, hba, har, hR⟩ := fastRegO_regsOK hf (fun _ => hg.regsOK) hr
  simp only [Noun.cell.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := e
  -- the new `pend` and `cole`, in both cases
  obtain ⟨pd', ca', bk', rfl, hpd', hca', hbk', hrg, hcoh, hdom⟩ : ∃ pd' ca' bk',
      j = C ro (C co (C ba (C ar (C pd' (C ca' bk'))))) ∧ JugSets pd' ∧ IsMap mugF ca' ∧ JugSets bk' ∧
      (∀ k v, Get ca' k v → ∃ n : Ring, v = n.toNoun) ∧
      ColeCoh (C ro (C co (C ba (C ar (C pd' (C ca' bk')))))) ∧
      ColeDom (C ro (C co (C ba (C ar (C pd' (C ca' bk')))))) st.long.code := by
    rcases hc with ⟨cole', hrep, rfl⟩ | ⟨d, pd', hd, hu, rfl⟩
    · have h0 : ColeInv emptySt.long st.long (ringOfO (seekNoun st.long) co ar (A 0)) (C (A 0) (A 0)) :=
        ⟨A 0, A 0, rfl, IsMap.nil, IsMap.nil, fun _ _ h => absurd h Get_atom,
          fun _ _ => ⟨fun h => absurd h Get_atom, fun ⟨_, h, _⟩ => absurd h Get_atom⟩,
          fun _ _ h => absurd h Get_atom⟩
      obtain ⟨ca', bk', rfl, hca', hbk', hbs', hcoh', hdom'⟩ :=
        coleInv_fold _ _ _ (keySet_nodes st.long) h0 hrep
      obtain ⟨_, _, e, -, -, hv⟩ := repO_keeps _ ColePairGood
        (fun _ _ _ h e => coleStepO_good _ _ _ _ _ _ _ h e) _ _ _
        ⟨A 0, A 0, rfl, IsMap.nil, IsMap.nil, fun _ _ h => absurd h Get_atom⟩ hrep
      simp only [Noun.cell.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      refine ⟨A 0, _, _, rfl, jugSets_nil, hca', ⟨hbk', hbs'⟩, hv, coleCoh_of hca' hbk' hcoh', ?_⟩
      intro a1 a2 a3 a4 apd aca abk he c r hc
      simp only [Noun.cell.injEq] at he
      obtain ⟨-, -, -, -, -, rfl, rfl⟩ := he
      rcases hdom' c r ((getF_iff_get hca').1 hc) with ⟨b, -, hold⟩ | ⟨-, b, hb, -, hnew⟩
      · exact absurd rfl hold
      · exact ⟨b, hb, hnew⟩
    · have hR0 := hg.regsOK.regCore
      rw [hj] at hR0
      have hr2 : JugSets r2 := (regCore_regOfP hR0).1
      refine ⟨pd', ca, bk, rfl, uniJuO_sets ⟨hpm, hg.pendSets r1 r2 r3 r4 pd ca bk hj⟩ (difJuP_sets hco hr2 hd) hu,
        hca, ⟨hbk, hg.backSets r1 r2 r3 r4 pd ca bk hj⟩, ?_, ?_, ?_⟩
      · obtain ⟨cm, hcm, -, hv⟩ := g.good.jets.1
        rw [hj, show slot? 126 (C r1 (C r2 (C r3 (C r4 (C pd (C ca bk)))))) = some ca by simp [nock_exec]] at hcm
        cases hcm
        exact hv
      · intro a1 a2 a3 a4 apd aca abk he
        simp only [Noun.cell.injEq] at he
        obtain ⟨-, -, -, -, -, rfl, rfl⟩ := he
        exact hg.good6.good5.cole r1 r2 r3 r4 pd ca bk hj
      · intro a1 a2 a3 a4 apd aca abk he
        simp only [Noun.cell.injEq] at he
        obtain ⟨-, -, -, -, -, rfl, rfl⟩ := he
        exact hg.good6.coleDom r1 r2 r3 r4 pd ca bk hj
  have h3 : PGood3 Cls
      { st with
        jets := C ro (C co (C ba (C ar (C pd' (C ca' bk')))))
        cache := fastCacheP (callOf st.jets) (callOf (C ro (C co (C ba (C ar (C pd' (C ca' bk'))))))) st.cache } :=
    ⟨⟨⟨⟨ro, co, ba, ar, pd', ca', bk', rfl, hro.1, hco.1, hba.1, har.1, hpd'.1, hca', hbk'.1⟩,
        ⟨⟨ca', show slot? 126 (C ro (C co (C ba (C ar (C pd' (C ca' bk')))))) = some ca' by simp [nock_exec],
          hca', hrg⟩, g.good.jets.2⟩, ⟨fun b s hb => g.good.inCls.1 b s (hsub.1 b s hb), fun b s hb => g.good.inCls.2 b s (hsub.2 b s hb)⟩⟩,
      g.closed, cacheGood_fast g.cache _ _⟩, hg.good6.good5.good4.good3.vars⟩
  -- `%fast` writes neither `long` (so `code` and `calls` stay) nor `sccs.cache`
  have hs : (fastCacheP (callOf st.jets) (callOf (C ro (C co (C ba (C ar (C pd' (C ca' bk'))))))) st.cache).sccs =
      st.cache.sccs := by
    unfold fastCacheP; split <;> rfl
  refine ⟨⟨⟨good4_long hg.good6.good5.good4 h3 rfl, hg.good6.good5.invB, ?_, ?_, hcoh⟩, hdom⟩, ?_, ?_, ?_⟩
  · exact hs ▸ hg.good6.good5.sccsIs
  · exact hs ▸ hg.good6.good5.sccsClosed
  · intro _ _ _ _ _ _ _ he k v hk
    simp only [Noun.cell.injEq] at he
    obtain ⟨-, -, -, -, -, -, rfl⟩ := he
    exact hbk'.2 k v hk
  · intro _ _ _ _ _ _ _ he k v hk
    simp only [Noun.cell.injEq] at he
    obtain ⟨-, -, -, -, rfl, -, -⟩ := he
    exact hpd'.2 k v hk
  · exact ⟨ro, co, ba, ar, A 0, rfl, hro, hco, hba, har, hR⟩

/-- **`FastStep9`: the `%fast` case of `OtherKeeps9`**: the pill's `%fast` with a flag keeps
`PGood7`, `long` and `jets-hot = ~` (`pokeN_fast_good`, `good7_fast`). -/
theorem fastStep9 (fl : Flags) (Cls : Straight (TreapMap mugF) → Prop) : FastStep9 fl Cls := by
  intro st rs q p c' hg hh hp
  rw [pokeN_fast_good fl hg hh] at hp
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 hp
  simp only [Noun.cell.injEq] at e
  refine ⟨_, good7_fast hg hr, rfl, hh, e.2, fun inl hI => ?_⟩
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 hr
  show InlEnt inl (fastCacheP (callOf st.jets) (callOf j) st.cache).rest.1
  unfold fastCacheP
  split
  · exact hI
  · intro k v hv
    simp [getF] at hv

end Compiler
end Formalization
