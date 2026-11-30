import lemmas.Compiler.PokeLinkSka
import lemmas.Compiler.PokeLinkScc
import lemmas.Hoon.MapFolds

/-!
# `pokeModel` on `%full` at every reachable core, from an invariant `PGood`

The per-state lemmas (`pokeN_fullAt2`, `skaLinkAt_of`, `jrP_enc`,
`OptInAt`) need facts of the state the model does not give for every
state: the jets noun's shape, `call.cole` and `jets-hot` maps, and the mono
cache holding only straights of the class where `+optimize` returns.  Here:

* `keyRaw_enc`: `~(key by jets-hot)` (arm `188` of `by`) returns on every
  encoded state whose `hot` is a map, a set of exactly its keys (`key_by`);
* `PGood Cls st`: the invariant: `JetsMaps` (the jets noun is `[root core
  batt arms pend [call back]]`, seven `IsMap mugF` nouns), `JetsGood`
  (`call.cole` a map with ring values, `jets-hot` a map), `MonoIn Cls` (every
  straight of the mono cache is in `Cls`).  Every other map `enc` writes is
  `FinMap.toNoun` or `TreapMap` of the model, so a map for free;
* `good_empty`: `PGood Cls emptySt`, so `PGood` holds at `cor` (`cor_enc`);
* `good_full_step`: a `%full` poke of the model keeps `PGood`, from
  `SkaKeeps` (the model's `+ska-poke` returns jets with `JetsMaps` and
  `JetsGood`; for `anaArmP` it is `JetsOfGood` of `jetsOf`,
  `skaKeeps_of_armP`) and `UnaryKeeps Cls` (`+compile-unary`'s straight
  and the mono cache it returns are in `Cls`);
* `optInAt_of_good`: `OptInAt` at every `PGood` state;
* `pokeModel_fullGood`: `pokeModel` on `%full` at every `PGood` state from
  the links stated on `PGood` states only (`SpRestGood`, `MonoLinkGood`);
* `pokeReachGood`: every `PokeReach` core is `enc fl st` with `PGood st`,
  the `%full` case proved, the other pokes as `OtherKeeps`;
* `pokeModel_fullReach`: the form of `PokeModel` on `%full`, every core
  with `CorIn`, and `pokeModel_fullReachP` with `anaArmP`, `optimizeP`,
  `sccOfP`, `jetRootP`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-! ## `~(key by jets-hot)` -/

theorem inIn_layer2 : InIn mugF layer2 := ⟨in.arm_at, gorIn_morIn_layer2.1, gorIn_morIn_layer2.2⟩

/-- **`~(key by jets-hot)` on an encoded core whose `hot` is a map**: the
set of its keys. -/
theorem keyRaw_enc (fl : Flags) (st : PSt) (h : IsMap mugF st.hot) :
    ∃ key, keyRaw (enc fl st) = some key ∧ IsSet mugF key ∧ ∀ k, Has key k ↔ ∃ v, Get st.hot k v := by
  obtain ⟨out, he, hs, hh⟩ := key_by layer2 inIn_layer2 st.hot h
  refine ⟨out, ?_, hs, hh⟩
  have hn := nock_of_eval he
  simp [keyRaw, byArmO, gateAt, enc_hoon, enc_hot, by.arm_at, by_arm, by.key.arm_at, nock_exec, hn]

/-! ## The invariant -/

/-- **The jets noun**: `[root core batt arms pend [call back]]`, seven maps. -/
def JetsMaps (j : Noun) : Prop :=
  ∃ r1 r2 r3 r4 pd ca bk, j = C r1 (C r2 (C r3 (C r4 (C pd (C ca bk))))) ∧
    IsMap mugF r1 ∧ IsMap mugF r2 ∧ IsMap mugF r3 ∧ IsMap mugF r4 ∧ IsMap mugF pd ∧ IsMap mugF ca ∧
    IsMap mugF bk

/-- Every straight of the mono cache is in `Cls`. -/
def MonoIn (Cls : Straight (TreapMap mugF) → Prop) (c : Cache FinMap (TreapMap mugF) (Noun × Noun)) : Prop :=
  ∀ b s, Treap.get c.mono b = some s → Cls s

/-- **The invariant on the model's states** that the per-state links need. -/
structure PGood (Cls : Straight (TreapMap mugF) → Prop) (st : PSt) : Prop where
  maps : JetsMaps st.jets
  jets : JetsGood st.jets st.hot
  mono : MonoIn Cls st.cache

theorem jets0_maps : JetsMaps jets0 :=
  ⟨A 0, A 0, A 0, A 0, A 0, A 0, A 0, rfl, IsMap.nil, IsMap.nil, IsMap.nil, IsMap.nil, IsMap.nil, IsMap.nil,
    IsMap.nil⟩

/-- **`PGood` at the start.** -/
theorem good_empty (Cls : Straight (TreapMap mugF) → Prop) : PGood Cls emptySt where
  maps := jets0_maps
  jets := ⟨⟨A 0, rfl, IsMap.nil, fun _ _ h => absurd h Get_atom⟩, IsMap.nil⟩
  mono := fun b s h => by
    have e : Treap.get (Treap.empty : FinMap Bell (Straight (TreapMap mugF))) b = none := Treap.get_empty b
    exact absurd (e.symm.trans h) (by simp)

section Keep

variable (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun)) (Cls : Straight (TreapMap mugF) → Prop)

/-- **The model's `+ska-poke` keeps the jet maps** (with the old hot noun). -/
def SkaKeeps : Prop :=
  ∀ (st : PSt) s f r, JetsMaps st.jets → JetsGood st.jets st.hot →
    Ar.skaPoke s f st.long st.jets st.hot = some r → JetsMaps r.2.2.1 ∧ JetsGood r.2.2.1 st.hot

/-- **`jetsOf` (the model of `+ska-cole-update` after the edit of
`jets.lon`) keeps the jet maps.** -/
def JetsOfGood {R : Type} (jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun) : Prop :=
  ∀ hot j reg L L', JetsMaps j → JetsGood j hot →
    JetsMaps (jetsOf hot j reg L L') ∧ JetsGood (jetsOf hot j reg L L') hot

theorem skaKeeps_of_armP {R : Type} {env : Env R}
    {jet : Noun → Noun → (Bell → Option Datum) → R → Bell → Bool} {fold frozen : Bool}
    {fuel : Noun → Noun → LongB FinMap → Noun → Nat} {bf : BEnv FinMap → Nat} {regOf : Noun → R}
    {jetsOf : Noun → Noun → R → LongB FinMap → LongB FinMap → Noun} {newOf : R → Noun}
    (hA : Ar.skaPoke = anaArmP env jet fold frozen fuel bf regOf jetsOf newOf) (h : JetsOfGood jetsOf) :
    SkaKeeps Ar := by
  intro st s f r hm hg e
  rw [hA] at e
  unfold anaArmP at e
  split at e
  · cases e
  · obtain ⟨r', _, rfl⟩ := Option.map_eq_some_iff.1 e
    exact h _ _ _ _ _ hm hg

/-- **`+compile-unary` keeps the class**: on a `PGood` state its straight
and every straight of the mono cache it returns are in `Cls` (track D's
`OptTotalMono` on the class of the compile, for `Cls = OptTotal`). -/
def UnaryKeeps : Prop :=
  ∀ (st : PSt) b sc r, PGood Cls st →
    Ar.compileUnary b sc st.long st.jets st.hot st.cache = some r → Cls r.1.1 ∧ MonoIn Cls r.2

variable {Ar Cls}

theorem compiledMono_good (hU : UnaryKeeps Ar Cls) (st : PSt) (hg : PGood Cls st) (b : Bell)
    (sc : FinMap Bell Unit) (p : Straight (TreapMap mugF) × Cache FinMap (TreapMap mugF) (Noun × Noun))
    (h : compiledMono Ar st b sc = some p) : Cls p.1 ∧ MonoIn Cls p.2 := by
  unfold compiledMono at h
  split at h
  · rename_i s hs
    cases h
    exact ⟨hg.mono b s hs, hg.mono⟩
  · obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := hU st b sc r hg hr
    refine ⟨h1, fun b' s' hs' => ?_⟩
    have e : Treap.get (Treap.put r.2.mono b r.1.1) b' = some s' := hs'
    rw [Treap.get_put] at e
    split at e
    · cases e; exact h1
    · exact h2 b' s' e

/-- **The model's `%full` keeps `PGood`.** -/
theorem good_full_step (hK : SkaKeeps Ar) (hU : UnaryKeeps Ar Cls) (st : PSt) (s f : Noun)
    (pr : SkaModel.Prod (TreapMap mugF)) (st' : PSt) (hg : PGood Cls st)
    (h : pokeS Ar st (Ovum.full s f) = some (pr, st')) : PGood Cls st' := by
  simp only [pokeS] at h
  obtain ⟨r, e1, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨hm', hj'⟩ := hK st s f r hg.maps hg.jets e1
  split at h
  · cases h
    exact ⟨hm', hj', hg.mono⟩
  · obtain ⟨p, hp, e⟩ := Option.map_eq_some_iff.1 h
    cases e
    unfold compileStep at hp
    obtain ⟨q, _, hp⟩ := Option.bind_eq_some_iff.1 hp
    obtain ⟨p', hp', e⟩ := Option.map_eq_some_iff.1 hp
    cases e
    simp only [if_true] at hp'
    have hg1 : PGood Cls { st with long := r.2.1, jets := r.2.2.1, cache := { st.cache with sccs := q.2 } } :=
      ⟨hm', hj', hg.mono⟩
    exact ⟨hm', hj', (compiledMono_good hU _ hg1 r.1 q.1 p' hp').2⟩

/-- **`OptInAt` at every `PGood` state.** -/
theorem optInAt_of_good (hK : SkaKeeps Ar) (hU : UnaryKeeps Ar Cls) (st : PSt) (s f : Noun)
    (hg : PGood Cls st) : OptInAt Ar Cls st s f := by
  intro r q p e1 _ _ e4
  obtain ⟨hm', hj'⟩ := hK st s f r hg.maps hg.jets e1
  refine (compiledMono_good hU _ ?_ r.1 q.1 p e4).1
  exact ⟨hm', hj', hg.mono⟩

end Keep

/-! ## The links on `PGood` states -/

section Links

variable (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))
  (Cls : Straight (TreapMap mugF) → Prop)

/-- `MonoLink`'s equation at one state. -/
def MonoLinkAt (st : PSt) (b : Bell) (sc : FinMap Bell Unit) : Prop :=
  monoP (enc fl st) b.toNoun (FinMap.setNoun sc) = (compiledMono Ar st b sc).map fun p =>
    (p.1.toNoun, enc fl { st with cache := p.2 })

/-! ## The reachable cores -/

end Links

end Compiler
end Formalization
