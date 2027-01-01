import proofs.Link.Library.MapOps
import proofs.Link.Hoon.UrnByP

/-!
# Library links: `+urn:by`

`+urn:by` takes a gate of the key and the value, so the link has the shape of `runBy_link`
(`proofs/Link/Library/RunBy.lean`): the gate `[bp bs bc]` is linked AT THE ENTRIES of the map only (`hf`), and the
result is any model map `u` with `get u k = (get m k).map (F k)`.  The Nock of the arm is `Hoon.urnBattery`
(`proofs/Link/Hoon/UrnByP.lean`: the pill names no arm `urn`); the door under it is any noun.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- `+urn:by` at the noun: a gate linked at the entries of the map. -/
theorem urnBy_n2 (lib : Lib) {a bp bc : Noun} (bs B ctx : Noun) (G : Noun → Noun → Noun) (h : IsMap mugF a)
    (hf : ∀ k v, Get a k v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C k v) bc)) bp = some (Tone.zero (G k v))) :
    ∃ out, nock (C urnBattery (C (C bp (C bs bc)) (C B (C a ctx)))) urnBattery = some out ∧
      IsMap mugF out ∧ ∀ k w, Get out k w ↔ ∃ v, Get a k v ∧ w = G k v :=
  urn_by_P B ctx bp bs bc (fun k x => Get a k x) G
    (fun k x hx => nock_of_minkR (hf k x hx (A 0) [])) h (fun k _ hk => hk)

/-- **`+urn:by`** on the map of the compiler model: any map with each value mapped at its key. -/
theorem urnBy_link (lib : Lib) {ν μ : Type} (f : ν → Noun) (g : μ → Noun) (F : Nat → ν → μ)
    {m : TreapMap mugF ν} {u : TreapMap mugF μ} {mn bp bs bc B ctx : Noun} (hm : mn = HoonMap.toNoun f m)
    (hu : ∀ k, HoonMap.get u k = (HoonMap.get m k).map (F k))
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A k) (f v)) bc)) bp = some (Tone.zero (g (F k v))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C urnBattery (C (C bp (C bs bc)) (C B (C mn ctx)))) urnBattery
      = some (Tone.zero (HoonMap.toNoun g u)) := by
  subst hm
  have gm := Tr.Get_toNoun_iff f m.1 (m.2 f)
  have gu := Tr.Get_toNoun_iff g u.1 (u.2 g)
  have hu' : ∀ k, u.1.get mugF k = (m.1.get mugF k).map (F k) := hu
  have hf' : ∀ k v, m.1.get mugF k = some v → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A k) (f v)) bc)) bp = some (Tone.zero (g (F k v))) := hf
  have hG : ∀ k v, m.1.get mugF k = some v →
      (nock (C bp (C (C (A k) (f v)) bc)) bp).getD (A 0) = g (F k v) := by
    intro k v hk
    rw [nock_of_minkR (hf' k v hk (A 0) [])]
    rfl
  obtain ⟨out, he, ho, hs⟩ := urnBy_n2 lib bs B ctx (fun kn x => (nock (C bp (C (C kn x) bc)) bp).getD (A 0))
    (isMap_hoonMap f m) (fun kn vn hk gul tr => by
      obtain ⟨k, v, rfl, hk', rfl⟩ := (gm _ _).1 hk
      show _ = some (Tone.zero ((nock (C bp (C (C (A k) (f v)) bc)) bp).getD (A 0)))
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
      exact ⟨k, F k v, rfl, by rw [hu', hk]; rfl, hG k v hk⟩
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

end Link
end Formalization
