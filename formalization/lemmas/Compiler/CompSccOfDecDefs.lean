import lemmas.Compiler.CompSccOfAnyK

/-!
# The cache decoded through the gate: definitions (README Gaps 19 (g), decoding (b))

The cache `+compile-unary` returns is the noun of a model cache when its `mono` is the `mono` it
started with and its `nary` is the noun of a map of straights (its `sccs` is fixed by `RK`, and
its `inl` and `sure` are any nouns).  Here:

* `FinMap.uniBy` (the model's `+uni:by`: the entries of `b`, and those of `a` at the keys
  outside `b`) and **`FinMap.uniBy_toNoun`**: a map whose pairs are the `UniSpec` of two
  `FinMap.toNoun`s is the `FinMap.toNoun` of their `uniBy` (`isMap_ext`);
* `CacheDec MO0 CA`: `mono` (slot `6`) is `MO0` and `nary` (slot `2`) decodes;
  `cacheDec_cacheN` (blind to `sccs`, `inl`, `sure`), `cacheDec_put` (the `+put:by` of one
  straight), **`cacheDec_uni`** (the `+uni:by` of the loop's map);
* `NestKind` (track K29): the kinds of cache predicate the tower is stated at (`Noun`: `CacheDec`;
  `NestPairs`: `mono` fixed and every pair of `nary` admitted, the loop's `Glue.RNest`);
* `RKD SC0 MO0 inl Pf`: `RKP SC0 inl Pf` with `NestKind.dec MO0` (`CacheDec MO0` at `MO0 : Noun`);
  `rKD_sure`, `rKD_mono`, `rKD_inl`, the instance `restOK_rKD`; `KindLeafAt`: the leaf of a kind;
* `CsiDec`: decoding (a) at a loop (track I): the map `+compile-scc-in` returns is the noun of a
  map of straights.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Comp SkaModel.SccLoop

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace FinMap

variable {κ ν : Type} [DecidableEq κ] [TKey κ]

/-- **The union of `+uni:by`**: the entries of `b`, and those of `a` at the keys outside `b`. -/
def uniBy (a b : FinMap κ ν) : FinMap κ ν :=
  ⟨fun k => (b.1 k).or (a.1 k), a.supp ++ b.supp, fun k h => by
    cases e : b.1 k with
    | some v => exact List.mem_append_right _ (mem_supp b (by rw [e]; simp))
    | none =>
      have h' : (b.1 k).or (a.1 k) ≠ none := h
      rw [e] at h'
      exact List.mem_append_left _ (mem_supp a (by simpa using h'))⟩

theorem uniBy_get (a b : FinMap κ ν) (k : κ) : (uniBy a b).1 k = (b.1 k).or (a.1 k) := rfl

/-- **The `+uni:by` of two maps of the model is the noun of `uniBy`** (`isMap_ext`). -/
theorem uniBy_toNoun (f : ν → Noun) (a b : FinMap κ ν) {N : Noun} (hN : IsMap mugF N)
    (hu : UniSpec (a.toNoun f) (b.toNoun f) N) : N = (uniBy a b).toNoun f := by
  refine isMap_ext hN (isMap_toNoun f _) fun kn vn => ?_
  rw [hu, get_toNoun, get_toNoun, get_toNoun]
  constructor
  · rintro (⟨k, v, h1, rfl, rfl⟩ | ⟨⟨k, v, h1, rfl, rfl⟩, hn⟩)
    · exact ⟨k, v, by rw [uniBy_get, h1]; rfl, rfl, rfl⟩
    · refine ⟨k, v, ?_, rfl, rfl⟩
      cases e : b.1 k with
      | some w => exact absurd ⟨f w, (get_toNoun f b _ _).2 ⟨k, w, e, rfl, rfl⟩⟩ hn
      | none => rw [uniBy_get, e, h1]; rfl
  · rintro ⟨k, v, h1, rfl, rfl⟩
    rw [uniBy_get] at h1
    cases e : b.1 k with
    | some w =>
      rw [e] at h1
      exact Or.inl ⟨k, v, by rw [e]; exact h1, rfl, rfl⟩
    | none =>
      rw [e] at h1
      refine Or.inr ⟨⟨k, v, h1, rfl, rfl⟩, ?_⟩
      rintro ⟨w, hw⟩
      obtain ⟨k', w', h1', hk, -⟩ := (get_toNoun f b _ _).1 hw
      rw [← TKey.enc_inj _ _ hk, e] at h1'
      cases h1'

end FinMap

/-! ## The cache decoded -/

/-- **The cache decodes**: `mono` (slot `6`) is `MO0` and `nary` (slot `2`) is the noun of a map
of straights. -/
def CacheDec (MO0 CA : Noun) : Prop :=
  slot? 6 CA = some MO0 ∧ ∃ m : FinMap Bell (Straight (TreapMap mugF)), slot? 2 CA = some (m.toNoun Straight.toNoun)

/-- `CacheDec` does not read `sccs`, `inl`, `sure`. -/
theorem cacheDec_cacheN {MO0 NR MO SC INL SU SC' INL' SU' : Noun} (h : CacheDec MO0 (cacheN NR MO SC INL SU)) :
    CacheDec MO0 (cacheN NR MO SC' INL' SU') := by
  obtain ⟨h6, m, h2⟩ := h
  exact ⟨by simpa [cacheN, nock_exec] using h6, m, by simpa [cacheN, nock_exec] using h2⟩

/-- **The `+put:by` of one straight keeps `CacheDec`** (`FinMap.putF_toNoun`). -/
theorem cacheDec_put {MO0 NR MO SC INL SU NRU SC' INL' SU' : Noun} {b : Bell} {s : Straight (TreapMap mugF)}
    (hD : CacheDec MO0 (cacheN NR MO SC INL SU)) (hp : putF mugF b.toNoun s.toNoun NR = some NRU) :
    CacheDec MO0 (cacheN NRU MO SC' INL' SU') := by
  obtain ⟨h6, m, h2⟩ := hD
  have e : NR = m.toNoun Straight.toNoun := by simpa [cacheN, nock_exec] using h2
  subst e
  have hp' : putF mugF b.toNoun s.toNoun (m.toNoun Straight.toNoun) = some ((m.put b s).toNoun Straight.toNoun) :=
    FinMap.putF_toNoun Straight.toNoun m b s
  rw [hp'] at hp
  obtain rfl := Option.some.inj hp
  exact ⟨by simpa [cacheN, nock_exec] using h6, m.put b s, by simp [cacheN, nock_exec]⟩

/-- **The `+uni:by` of the loop's map keeps `CacheDec`** (`FinMap.uniBy_toNoun`): the loop's
final cache `[NR REST]` decodes, its map `M` decodes (decoding (a)), and `NARYU` is their union. -/
theorem cacheDec_uni {MO0 NR REST M NARYU : Noun} (hD : CacheDec MO0 (C NR REST))
    (hM : ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun)
    (hNU : IsMap mugF NARYU) (hus : UniSpec NR M NARYU) : CacheDec MO0 (C NARYU REST) := by
  obtain ⟨h6, m, h2⟩ := hD
  obtain ⟨m', rfl⟩ := hM
  have e : NR = m.toNoun Straight.toNoun := by simpa [nock_exec] using h2
  subst e
  refine ⟨by simpa [nock_exec] using h6, FinMap.uniBy m m', ?_⟩
  rw [← FinMap.uniBy_toNoun Straight.toNoun m m' hNU hus]
  simp [nock_exec]

/-! ## The kinds of a decoded cache (track K29) -/

/-- **A kind of cache predicate that the nested compiles keep** (track K29).  The tower from
`calleeCompiled_sccD` to the induction on heights was stated at `CacheDec MO0` (`mono` is `MO0`,
`nary` a map of straights).  It is now stated at `NestKind.dec m` for an index `m : μ` of any kind:
a predicate on the cache noun that does not read `sccs`, `inl`, `sure` (`blind`), is kept by the
`+put:by` into `nary` of a pair the kind admits (`put`, `wOk`: the one entry of a one-bell compile)
and by the `+uni:by` of `nary` with a map the kind admits (`uni`, `uOk`: the map of a loop).  The
old tower is the instance at `μ := Noun` (`CacheDec`, every pair of a bell and a straight, every
map of straights); `NestPairs` is the kind of the loop's `Glue.RNest`. -/
class NestKind (μ : Type) where
  dec : μ → Noun → Prop
  wOk : μ → Noun → Noun → Prop
  uOk : μ → Noun → Prop
  blind : ∀ {m : μ} {NR MO SC INL SU SC' INL' SU' : Noun}, dec m (cacheN NR MO SC INL SU) →
    dec m (cacheN NR MO SC' INL' SU')
  put : ∀ {m : μ} {NR MO SC INL SU NRU SC' INL' SU' k v : Noun}, dec m (cacheN NR MO SC INL SU) → IsMap mugF NR →
    putF mugF k v NR = some NRU → wOk m k v → dec m (cacheN NRU MO SC' INL' SU')
  uni : ∀ {m : μ} {NR REST M NARYU : Noun}, dec m (C NR REST) → uOk m M → IsMap mugF NARYU → UniSpec NR M NARYU →
    dec m (C NARYU REST)

/-- **The kind of the old tower**: `CacheDec MO0`. -/
instance nestKind_noun : NestKind Noun where
  dec := CacheDec
  wOk := fun _ k v => ∃ (b : Bell) (s : Straight (TreapMap mugF)), k = b.toNoun ∧ v = s.toNoun
  uOk := fun _ M => ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun
  blind := cacheDec_cacheN
  put := fun hD _ hp hw => by
    obtain ⟨b, s, rfl, rfl⟩ := hw
    exact cacheDec_put hD hp
  uni := cacheDec_uni

/-- **The kind of a cache whose `mono` is fixed and whose `nary` holds only admitted pairs** (what
`Glue.RNest` says beyond `RK`: `mono` is `mono`, every pair of `nary.cache` satisfies `W`). -/
structure NestPairs where
  mono : Noun
  W : Noun → Noun → Prop

instance nestKind_pairs : NestKind NestPairs where
  dec := fun m CA => ∃ NR REST, CA = C NR (C m.mono REST) ∧ ∀ k v, Get NR k v → m.W k v
  wOk := fun m k v => m.W k v
  uOk := fun m M => ∀ k v, Get M k v → m.W k v
  blind := by
    rintro m NR MO SC INL SU SC' INL' SU' ⟨NR1, REST, hc, hw⟩
    simp only [cacheN, Noun.cell.injEq] at hc
    obtain ⟨rfl, rfl, -⟩ := hc
    exact ⟨NR, _, rfl, hw⟩
  put := by
    rintro m NR MO SC INL SU NRU SC' INL' SU' k v ⟨NR1, REST, hc, hw⟩ hnr hp hW
    simp only [cacheN, Noun.cell.injEq] at hc
    obtain ⟨rfl, rfl, -⟩ := hc
    refine ⟨NRU, _, rfl, fun k' v' hg => ?_⟩
    rcases getF_put_cases hnr hp (getF_some (getF_put_self hnr hp).1 hg) with ⟨e, rfl⟩ | ⟨-, hu⟩
    · rw [e]; exact hW
    · exact hw _ _ (getF_get_map hnr hu)
  uni := by
    rintro m NR REST M NARYU ⟨NR1, REST1, hc, hw⟩ hM hNU hus
    simp only [Noun.cell.injEq] at hc
    obtain ⟨rfl, rfl⟩ := hc
    refine ⟨NARYU, _, rfl, fun k v hg => ?_⟩
    rcases (hus k v).1 hg with h | h
    · exact hM k v h
    · exact hw k v h.1

/-! ## The rest predicate with the cache decoded -/

/-- **`RKP` with the cache decoded** at a kind (`NestKind`; at `MO0 : Noun`: `mono` is `MO0`, `nary`
a map of straights, `CacheDec MO0`). -/
def RKD {μ : Type} [NestKind μ] (SC0 : Noun) (MO0 : μ) (inl : Noun → Option Nomm) (Pf : Noun → Prop) (x : GenRest) : Prop :=
  RKP SC0 inl Pf x ∧ NestKind.dec MO0 x.cache

/-- `RKD` does not read `sure.cache`. -/
theorem rKD_sure {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm} {Pf : Noun → Prop} :
    ∀ NR MO SC INL SU SU' s f : Noun, RKD SC0 MO0 inl Pf ⟨cacheN NR MO SC INL SU, s, f⟩ →
      RKD SC0 MO0 inl Pf ⟨cacheN NR MO SC INL SU', s, f⟩ :=
  fun NR MO SC INL SU SU' s f h => ⟨rKP_sure _ _ _ _ _ _ _ _ h.1, NestKind.blind h.2⟩

theorem rKD_mono {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm} {Pf Pf' : Noun → Prop} {x y : GenRest}
    (hP : ∀ k, Pf k → Pf' k) (hc : y.cache = x.cache) (h : RKD SC0 MO0 inl Pf' x) : RKD SC0 MO0 inl Pf y :=
  ⟨rKP_mono hP hc h.1, by rw [hc]; exact h.2⟩

/-- `RKD` is kept when `inl.cache` is replaced by a map with `InlEnt`. -/
theorem rKD_inl {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm} {Pf : Noun → Prop} :
    ∀ NR MO SC INL INL' SU s f : Noun, RKD SC0 MO0 inl Pf ⟨cacheN NR MO SC INL SU, s, f⟩ → IsMap mugF INL' →
      InlEnt inl INL' → RKD SC0 MO0 inl Pf ⟨cacheN NR MO SC INL' SU, s, f⟩ := by
  intro NR MO SC INL INL' SU s f h hm hin
  refine ⟨⟨rK_inl _ _ _ _ _ _ _ _ h.1.1 hm hin, fun N hN k hk => h.1.2 N ?_ k hk⟩, NestKind.blind h.2⟩
  have e : slot? 2 (cacheN NR MO SC INL' SU) = some N := hN
  rw [cacheN_slot2] at e
  rw [← e]; exact cacheN_slot2 _ _ _ _ _

/-- **`RKD` at any kind and any bells in progress is a rest predicate of the loop gate** (track
K29; `RestOK` of `CompSccLoopMemStep.lean`): the generic `memSweepCall_of_KR`, `memGate_may_K`,
`memGate_must_K`, `memGate_done_K*` apply at it. -/
instance restOK_rKD {μ : Type} [NestKind μ] {SC0 : Noun} {MO0 : μ} {inl : Noun → Option Nomm} {Pf : Noun → Prop} :
    RestOK SC0 inl (RKD SC0 MO0 inl Pf) where
  rk := fun _ h => h.1.1
  sure := rKD_sure
  inl := rKD_inl

/-- **What a kind asks of the nested compiles of one callee `b`** (a leaf of the tower at a kind
other than `Noun`; at `Noun` it is `kindLeafAt_noun`): at every rest where `+compile-scc-in` runs
on the SCC `S` of `b` (`LoopRest`), the map it returns, when it is the one pair of a bell and a
straight, is a pair the kind admits, and when it is a map of straights, is a map the kind admits.
Track K35: asked at the bells in progress `(P, Pf)` of a class `Ab` only (the tower asks it at
`Ab := Above ht (ht b)`, the bells in progress above the callee, and nowhere else; it was asked
at EVERY `(P, Pf)`, where the loop's leaves, which need `Above` for the sweeps' callees, do not
give it). -/
def KindLeafAt {μ : Type} [NestKind μ] (MO0 : μ) (env : CallEnv) (SC0 CODE JETS CALLS JH : Noun)
    (inl : Noun → Option Nomm) (Ab : (Noun → Prop) → (Noun → Prop) → Prop) (b : Bell) : Prop :=
  ∀ (S : Noun) (P Pf : Noun → Prop), Ab P Pf → ∀ (x : GenRest) (NR CR : Noun), getF mugF b.toNoun SC0 = some (C (A 0) S) →
    LoopRest env (RKD SC0 MO0 inl Pf) P S x NR CR → ∀ M T,
    nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
    (∀ (c : Bell) (s : Straight (TreapMap mugF)), M = C (C c.toNoun s.toNoun) (C (A 0) (A 0)) →
      NestKind.wOk MO0 c.toNoun s.toNoun) ∧
    ((∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun) → NestKind.uOk MO0 M)

/-- At the kind `Noun` (`CacheDec`) the leaf is no hypothesis. -/
theorem kindLeafAt_noun {MO0 : Noun} {env : CallEnv} {SC0 CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {Ab : (Noun → Prop) → (Noun → Prop) → Prop} {b : Bell} : KindLeafAt MO0 env SC0 CODE JETS CALLS JH inl Ab b :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ => ⟨fun c s _ => ⟨c, s, rfl, rfl⟩, fun h => h⟩

/-- At the kind `NestPairs` the leaf is: every pair of the map a nested compile returns is admitted. -/
theorem kindLeafAt_pairs {m : NestPairs} {env : CallEnv} {SC0 CODE JETS CALLS JH : Noun} {inl : Noun → Option Nomm}
    {Ab : (Noun → Prop) → (Noun → Prop) → Prop} {b : Bell}
    (H : ∀ (S : Noun) (P Pf : Noun → Prop), Ab P Pf → ∀ (x : GenRest) (NR CR : Noun),
      getF mugF b.toNoun SC0 = some (C (A 0) S) →
      LoopRest env (RKD SC0 m inl Pf) P S x NR CR → ∀ M T,
      nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
      ∀ k v, Get M k v → m.W k v) : KindLeafAt m env SC0 CODE JETS CALLS JH inl Ab b :=
  fun S P Pf hab x NR CR hsc hLR M T hn =>
    ⟨fun c s e => H S P Pf hab x NR CR hsc hLR M T hn _ _ (e ▸ Get.here), fun _ => H S P Pf hab x NR CR hsc hLR M T hn⟩

/-- **Decoding (a) at a loop** (track I): the map `+compile-scc-in` returns on the SCC `S` at the
cache `[NR CR]` is the noun of a map of straights. -/
def CsiDec (S CODE JETS CALLS JH NR CR : Noun) : Prop :=
  ∀ M T, nock (C csiBody (C (csiSam S (C CODE (C JETS CALLS)) JH (C NR CR)) compK)) csiBody = some (C M T) →
    ∃ m : FinMap Bell (Straight (TreapMap mugF)), M = m.toNoun Straight.toNoun

end Compiler
end Formalization
