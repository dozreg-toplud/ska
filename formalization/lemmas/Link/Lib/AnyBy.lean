import lemmas.Link.Lib.MapOps
import lemmas.Hoon.MapFolds

/-!
# Library links: `+any:by` (track L2M, run two, in track LIB's form)

```hoon
++  any                                               ::  logical OR
  ~/  %any
  |*  b=$-(* ?)
  |-  ^-  ?
  ?~  a
    |
  ?|((b q.n.a) $(a l.a) $(a r.a))
```

`+any:by` takes a gate, so the link has the shape of `runBy_l2` (`lemmas/Link/Lib/RunBy.lean`): the gate `[bp bs
bc]` is linked AT THE VALUES of the map only (`hf`: on the value `v` it returns the flag of the model's test `T
v`), and the result is the flag of the test over the map.  Not registered (a gate-taking arm, as `runBy_l2` and
the `rep` links).

* `any_by_loop_P`: the loop of `lemmas/Hoon/MapFolds.lean` (`any_by_loop`) with the gate's equation asked only
  at the values of the map (the standing lemma asks it at every noun).
* `anyBy_n2`: at the noun: a map of the pill, a gate that returns `loob (g v)` on each value `v`.
* **`anyBy_l2`**: the map of the compiler model, the test over the pairs of `TreapMap.rap`.
* **`anyByK_l2`**: the same over the keys (`HoonMapKeys.keys`; at this instance `Opt.MapKeys.keys` is the same
  list), in the form a model writes it: `(keys m).any fun k => match get m k with | some v => T v | none =>
  false` (`lemmas/Link/ModelEq/MiddleJug.lean`, `readersT`).
* `anyByT_l2`: a map of the driver, `FinMap κ ν`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- The loop of `+any:by`, the gate's equation asked at the values of the map only. -/
theorem any_by_loop_P (B ctx fp fs fc : Noun) (g : Noun → Bool) :
    ∀ (a : Noun) (t : Bool), anyByF g a = some t →
      (∀ k v, Get a k v → nock (C fp (C v fc)) fp = some (loob (g v))) →
      nock (C by.any.loop (C by.any.battery (C (C fp (C fs fc)) (C B (C a ctx))))) by.any.loop
        = some (loob t) := by
  intro a
  fun_induction anyByF g a
  all_goals intro t h hG
  all_goals first
    | (simp at h; done)
    | skip
  all_goals first
    | (cases h
       nock_open by.any.loop
       simp [nock_exec, *]
       done)
    | (have hq := hG _ _ Get.here
       nock_open by.any.loop
       cases t <;> simp_all [nock_exec]
       done)
    | (have hq := hG _ _ Get.here
       rename_i ih1
       have i1 := ih1 _ (by assumption) (fun k v hk => hG k v (Get.left hk))
       nock_open by.any.loop
       cases t <;> simp_all [nock_exec]
       done)
    | (have hq := hG _ _ Get.here
       rename_i ih1 ih2
       have i1 := ih1 _ (by assumption) (fun k v hk => hG k v (Get.left hk))
       have i2 := ih2 _ h (fun k v hk => hG k v (Get.right hk))
       nock_open by.any.loop
       cases t <;> simp_all [nock_exec])

/-- `+any:by` at the noun: a gate linked at the values of the map. -/
theorem anyBy_n2 (lib : Lib) {a bp bc : Noun} (bs : Noun) (g : Noun → Bool) (h : IsMap mugF a)
    (hf : ∀ k v, Get a k v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C v bc)) bp = some (Tone.zero (loob (g v)))) (gul : Noun) (tr : Trace) :
    ∃ t, minkR lib gul tr (C by.any.battery (C (C bp (C bs bc)) (C by.battery (C a layer2)))) by.any.battery
        = some (Tone.zero (loob t)) ∧ (t = true ↔ ∃ k v, Get a k v ∧ g v = true) := by
  obtain ⟨t, ht, hiff⟩ := anyByF_spec g h
  refine ⟨t, minkR_of_nock lib gul tr ?_, hiff⟩
  have hl := any_by_loop_P by.battery layer2 bp bs bc g a t ht
    (fun k v hk => nock_of_minkR (hf k v hk (A 0) []))
  nock_open by.any.battery
  simp only [nock_exec, hl]

theorem loob_eq_flag (b : Bool) : loob b = flag b := by cases b <;> rfl

/-- The test of the gate on a noun: does it return `&`. -/
def gateYes (bp bc : Noun) (x : Noun) : Bool := decide (nock (C bp (C x bc)) bp = some (A 0))

theorem gateYes_of {bp bc x : Noun} {b : Bool} (h : nock (C bp (C x bc)) bp = some (flag b)) :
    gateYes bp bc x = b := by
  unfold gateYes
  rw [h]
  cases b <;> simp [flag]

/-- **`+any:by`** on the map of the compiler model: the test over the pairs of the map. -/
theorem anyBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (T : ν → Bool) {m : TreapMap mugF ν}
    {mn bp bs bc : Noun} (hm : mn = HoonMap.toNoun f m)
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (flag (T v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.any.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.any.battery
      = some (Tone.zero (flag ((TreapMap.rap m).any fun p => T p.2))) := by
  subst hm
  have gm := Tr.Get_toNoun_iff f m.1 (m.2 f)
  have hf' : ∀ k v, m.1.get mugF k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (flag (T v))) := hf
  have hY : ∀ k v, m.1.get mugF k = some v → gateYes bp bc (f v) = T v := fun k v hk =>
    gateYes_of (nock_of_minkR (hf' k v hk (A 0) []))
  obtain ⟨t, he, hiff⟩ := anyBy_n2 lib bs (gateYes bp bc) (isMap_hoonMap f m) (fun kn vn hk gul tr => by
    obtain ⟨k, v, rfl, hk', rfl⟩ := (gm _ _).1 hk
    rw [hY k v hk', loob_eq_flag]
    exact hf' k v hk' gul tr) gul tr
  have e : t = (TreapMap.rap m).any fun p => T p.2 := by
    rw [Bool.eq_iff_iff, hiff, List.any_eq_true]
    constructor
    · rintro ⟨kn, vn, hk, hv⟩
      obtain ⟨k, v, rfl, hk', rfl⟩ := (gm _ _).1 hk
      exact ⟨(k, v), (TreapMap.mem_rap m k v).2 hk', by rw [← hY k v hk']; exact hv⟩
    · rintro ⟨⟨k, v⟩, hp, hv⟩
      have hk' := (TreapMap.mem_rap m k v).1 hp
      exact ⟨A k, f v, (gm _ _).2 ⟨k, v, rfl, hk', rfl⟩, by rw [hY k v hk']; exact hv⟩
  rw [he, e, loob_eq_flag]

/-- The test over the pairs is the test over the keys, each read back. -/
theorem any_rap_keys {ν : Type} (T : ν → Bool) (m : TreapMap mugF ν) :
    ((TreapMap.rap m).any fun p => T p.2)
      = ((TreapMap.rap m).map Prod.fst).any fun k =>
          match HoonMap.get m k with
          | some v => T v
          | none => false := by
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  constructor
  · rintro ⟨⟨k, v⟩, hp, hv⟩
    have hg : HoonMap.get m k = some v := (TreapMap.mem_rap m k v).1 hp
    refine ⟨k, List.mem_map.2 ⟨(k, v), hp, rfl⟩, ?_⟩
    rw [hg]
    exact hv
  · rintro ⟨k, hk, hv⟩
    obtain ⟨⟨k', v⟩, hp, rfl⟩ := List.mem_map.1 hk
    have hg : HoonMap.get m k' = some v := (TreapMap.mem_rap m k' v).1 hp
    rw [hg] at hv
    exact ⟨(k', v), hp, hv⟩

/-- **`+any:by`** on the map of the compiler model: the test over the keys. -/
theorem anyByK_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (T : ν → Bool) {m : TreapMap mugF ν}
    {mn bp bs bc : Noun} (hm : mn = HoonMap.toNoun f m)
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (flag (T v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.any.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.any.battery
      = some (Tone.zero (flag ((HoonMapKeys.keys m).any fun k =>
          match HoonMap.get m k with
          | some v => T v
          | none => false))) := by
  rw [anyBy_l2 lib f T hm hf gul tr, any_rap_keys, treapMap_keys]

/-! ## A map of the driver -/

section driver

variable {κ ν : Type} [DecidableEq κ] [TKey κ]

/-- **`+any:by`** on a map of the driver: the test over the pairs of `Treap.rap`. -/
theorem anyByT_l2 (lib : Lib) (f : ν → Noun) (T : ν → Bool) {m : FinMap κ ν} {mn bp bs bc : Noun}
    (hm : mn = Treap.toNoun f m)
    (hf : ∀ k v, Treap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (flag (T v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.any.battery (C (C bp (C bs bc)) (C by.battery (C mn layer2)))) by.any.battery
      = some (Tone.zero (flag ((Treap.rap m).any fun p => T p.2))) := by
  subst hm
  have hf' : ∀ k v, m.1 k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (f v) bc)) bp = some (Tone.zero (flag (T v))) := hf
  have hY : ∀ k v, m.1 k = some v → gateYes bp bc (f v) = T v := fun k v hk =>
    gateYes_of (nock_of_minkR (hf' k v hk (A 0) []))
  obtain ⟨t, he, hiff⟩ := anyBy_n2 lib bs (gateYes bp bc) (FinMap.isMap_toNoun f m) (fun kn vn hk gul tr => by
    obtain ⟨k, v, hk', rfl, rfl⟩ := (FinMap.get_toNoun f m _ _).1 hk
    rw [hY k v hk', loob_eq_flag]
    exact hf' k v hk' gul tr) gul tr
  have e : t = (Treap.rap m).any fun p => T p.2 := by
    rw [Bool.eq_iff_iff, hiff, List.any_eq_true]
    constructor
    · rintro ⟨kn, vn, hk, hv⟩
      obtain ⟨k, v, hk', rfl, rfl⟩ := (FinMap.get_toNoun f m _ _).1 hk
      exact ⟨(k, v), (Treap.mem_rap m k v).2 hk', by rw [← hY k v hk']; exact hv⟩
    · rintro ⟨⟨k, v⟩, hp, hv⟩
      have hk' := (Treap.mem_rap m k v).1 hp
      exact ⟨TKey.enc k, f v, (FinMap.get_toNoun f m _ _).2 ⟨k, v, hk', rfl, rfl⟩, by rw [hY k v hk']; exact hv⟩
  rw [e, loob_eq_flag] at he
  exact he

end driver

#print axioms anyBy_l2
#print axioms anyByK_l2
#print axioms anyByT_l2

end Link
end Formalization
