import lemmas.Link.Lib.MapOps
import lemmas.Hoon.RunByP

/-!
# Library links: `+run:by` (track LIB, run two)

`+run:by` takes a gate, so the link has the shape of `runIn_l2`: the gate `[bp bs bc]` is linked AT THE VALUES
of the map only (`hf`), and the result is the map with the values mapped.

* `runBy_n2`: at the noun (a map of the pill, a gate that returns `G v` on each value `v`).
* `runBy_l2`, `runByT_l2`: the map of the compiler model, a map of the driver; for ANY model map `u` with
  `get u k = (get m k).map F` (the class `Treap` has no such operation).
* `runByV_l2`: the compiler model's own operation `mapVals F m` (`lemmas/Run/Model/Ska/CompUnproxyTop.lean`).
  Its lookup law `mapVals_get` is proved here again: its two other proofs (`get_mapVals` of
  `lemmas/Ska/CompUnproxyTop.lean` and of `lemmas/RunS/RunBase.lean`) are in files outside this directory's
  imports.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- `+run:by` at the noun: a gate linked at the values of the map. -/
theorem runBy_n2 (lib : Lib) {a bp bc : Noun} (bs : Noun) (G : Noun → Noun) (h : IsMap mugF a)
    (hf : ∀ k v, Get a k v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C v bc)) bp = some (Tone.zero (G v))) :
    ∃ out, nock (C by.run.battery (C (C bp (C bs bc)) (C by.battery (C a layer2)))) by.run.battery = some out ∧
      IsMap mugF out ∧ ∀ k w, Get out k w ↔ ∃ v, Get a k v ∧ w = G v :=
  run_by_P layer2 bp bs bc (fun x => ∃ k, Get a k x) G
    (fun x hx => nock_of_minkR (hf hx.choose x hx.choose_spec (A 0) [])) h (fun k _ hk => ⟨k, hk⟩)

/-- **`+run:by`** on the map of the compiler model: any map with the values mapped. -/
theorem runBy_l2 (lib : Lib) {ν μ : Type} (f : ν → Noun) (g : μ → Noun) (F : ν → μ)
    {m : TreapMap mugF ν} {u : TreapMap mugF μ} {mn bp bs bc : Noun} (hm : mn = HoonMap.toNoun f m)
    (hu : ∀ k, HoonMap.get u k = (HoonMap.get m k).map F)
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.run.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.run.battery
      = some (Tone.zero (HoonMap.toNoun g u)) := by
  subst hm
  have gm := Tr.Get_toNoun_iff f m.1 (m.2 f)
  have gu := Tr.Get_toNoun_iff g u.1 (u.2 g)
  have hu' : ∀ k, u.1.get mugF k = (m.1.get mugF k).map F := hu
  have hf' : ∀ k v, m.1.get mugF k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))) := hf
  have hG : ∀ k v, m.1.get mugF k = some v → (nock (C bp (C (f v) bc)) bp).getD (A 0) = g (F v) := by
    intro k v hk
    rw [nock_of_minkR (hf' k v hk (A 0) [])]
    rfl
  obtain ⟨out, he, ho, hs⟩ := runBy_n2 lib bs (fun x => (nock (C bp (C x bc)) bp).getD (A 0))
    (isMap_hoonMap f m) (fun kn vn hk gul tr => by
      obtain ⟨k, v, rfl, hk', rfl⟩ := (gm _ _).1 hk
      show _ = some (Tone.zero ((nock (C bp (C (f v) bc)) bp).getD (A 0)))
      rw [hG k v hk']
      exact hf' k v hk' gul tr)
  have e : out = HoonMap.toNoun g u := by
    apply isMap_ext ho (isMap_hoonMap g u)
    intro kn wn
    show Get out kn wn ↔ Get (u.1.toNoun g) kn wn
    rw [hs kn wn, gu]
    constructor
    · rintro ⟨vn, hv, rfl⟩
      obtain ⟨k, v, rfl, hk, rfl⟩ := (gm _ _).1 hv
      exact ⟨k, F v, rfl, by rw [hu', hk]; rfl, hG k v hk⟩
    · rintro ⟨k, w, rfl, hk, rfl⟩
      rw [hu'] at hk
      cases em : m.1.get mugF k with
      | none => rw [em] at hk; cases hk
      | some v =>
        rw [em] at hk
        cases hk
        exact ⟨f v, (gm _ _).2 ⟨k, v, rfl, em, rfl⟩, (hG k v em).symm⟩
  subst e
  exact minkR_of_nock lib gul tr he

/-! ## The compiler model's `mapVals` -/

section maps

variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] {ν μ : Type}

omit [HoonMapKeys Map] in
theorem mapStep_get (u : ν → μ) (m : Map ν) (k : Nat) :
    ∀ (L : List Nat) (acc : Map μ), HoonMap.get (L.foldl (mapStep u m) acc) k =
      if k ∈ L then (match HoonMap.get m k with | some b => some (u b) | none => HoonMap.get acc k)
      else HoonMap.get acc k
  | [], acc => by simp
  | a :: L, acc => by
    rw [List.foldl_cons, mapStep_get u m k L]
    by_cases hka : k = a
    · subst hka
      cases hm : HoonMap.get m k with
      | none => simp [mapStep, hm]
      | some b => simp [mapStep, hm, HoonMap.get_put]
    · cases hm : HoonMap.get m a with
      | none => simp [mapStep, hm, hka]
      | some b => simp [mapStep, hm, hka, HoonMap.get_put]

/-- `mapVals` maps the value at every key. -/
theorem mapVals_get (u : ν → μ) (m : Map ν) (k : Nat) :
    HoonMap.get (mapVals u m) k = (HoonMap.get m k).map u := by
  unfold mapVals
  rw [mapStep_get]
  cases hm : HoonMap.get m k with
  | none =>
    have hk : k ∉ HoonMapKeys.keys m := by rw [HoonMapKeys.mem_keys, hm]; simp
    simp [hk, HoonMap.get_empty]
  | some b =>
    have hk : k ∈ HoonMapKeys.keys m := by rw [HoonMapKeys.mem_keys, hm]; rfl
    simp [hk]

end maps

/-- **`+run:by`** on the map of the compiler model: the model's `mapVals`. -/
theorem runByV_l2 (lib : Lib) {ν μ : Type} (f : ν → Noun) (g : μ → Noun) (F : ν → μ)
    {m : TreapMap mugF ν} {mn bp bs bc : Noun} (hm : mn = HoonMap.toNoun f m)
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.run.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.run.battery
      = some (Tone.zero (HoonMap.toNoun g (mapVals F m))) :=
  runBy_l2 lib f g F hm (mapVals_get F m) hf gul tr

/-! ## A map of the driver -/

section driver

variable {κ ν μ : Type} [DecidableEq κ] [TKey κ]

/-- **`+run:by`** on a map of the driver: any map with the values mapped. -/
theorem runByT_l2 (lib : Lib) (f : ν → Noun) (g : μ → Noun) (F : ν → μ)
    {m : FinMap κ ν} {u : FinMap κ μ} {mn bp bs bc : Noun} (hm : mn = Treap.toNoun f m)
    (hu : ∀ k, Treap.get u k = (Treap.get m k).map F)
    (hf : ∀ k v, Treap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.run.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.run.battery
      = some (Tone.zero (Treap.toNoun g u)) := by
  subst hm
  have hu' : ∀ k, u.1 k = (m.1 k).map F := hu
  have hf' : ∀ k v, m.1 k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (g (F v))) := hf
  have hG : ∀ k v, m.1 k = some v → (nock (C bp (C (f v) bc)) bp).getD (A 0) = g (F v) := by
    intro k v hk
    rw [nock_of_minkR (hf' k v hk (A 0) [])]
    rfl
  obtain ⟨out, he, ho, hs⟩ := runBy_n2 lib bs (fun x => (nock (C bp (C x bc)) bp).getD (A 0))
    (FinMap.isMap_toNoun f m) (fun kn vn hk gul tr => by
      obtain ⟨k, v, hk', rfl, rfl⟩ := (FinMap.get_toNoun f m _ _).1 hk
      show _ = some (Tone.zero ((nock (C bp (C (f v) bc)) bp).getD (A 0)))
      rw [hG k v hk']
      exact hf' k v hk' gul tr)
  have e : out = FinMap.toNoun g u := by
    apply isMap_ext ho (FinMap.isMap_toNoun g u)
    intro kn wn
    rw [hs kn wn, FinMap.get_toNoun g u]
    constructor
    · rintro ⟨vn, hv, rfl⟩
      obtain ⟨k, v, hk, rfl, rfl⟩ := (FinMap.get_toNoun f m _ _).1 hv
      exact ⟨k, F v, by rw [hu', hk]; rfl, rfl, hG k v hk⟩
    · rintro ⟨k, w, hk, rfl, rfl⟩
      rw [hu'] at hk
      cases em : m.1 k with
      | none => rw [em] at hk; cases hk
      | some v =>
        rw [em] at hk
        cases hk
        exact ⟨f v, (FinMap.get_toNoun f m _ _).2 ⟨k, v, em, rfl, rfl⟩, (hG k v em).symm⟩
  subst e
  exact minkR_of_nock lib gul tr he

end driver

#print axioms runBy_l2
#print axioms runByV_l2
#print axioms runByT_l2

end Link
end Formalization
