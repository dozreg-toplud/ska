import lemmas.Hoon.UnoBy
import lemmas.Hoon.MapFolds
import lemmas.Link.Lib.TSet
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.By
import lemmas.Link.ModelEq.TrimT

/-!
# Library links for `+trim-trace-hints` (track TRM, run one)

Two arms of `by` at maps of the driver (`FinMap κ ν` under `Treap.toNoun`, the keys encoded by `TKey.enc`) that
had no link:

* `unoByT_l2`: **`+uno:by`**, the call `((~(uno by a) b) meg)` as the Nock of the pill makes it (the wet gate
  `unoMegGate` on the gate `[MB MS MC]`), from the link of the gate `meg` (`hf`, at ANY noun as the key: the
  gates in use do not read it) to a function `F` on the values; the result is ANY map `u` of the model with the
  merged lookups (`mergeOpt F`, e.g. `unoT F a b`).  From the November lemma `uno_by`
  (`lemmas/Hoon/UnoBy.lean`).
* `keysByT_l2`: **`+key:by`** at keys of any `TKey`: ANY set `u` of the model whose members are the keys of the
  map (e.g. `keysT m`).  From the November lemma `key_by`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

section driver

variable {κ : Type} [DecidableEq κ] [TKey κ] {ν : Type}

/-- The value at an encoded key of the noun of a map of the driver. -/
theorem look_fm (f : ν → Noun) (m : FinMap κ ν) (k : κ) :
    look (Treap.toNoun f m) (TKey.enc k) = (Treap.get m k).map f := by
  show look (m.toNoun f) (TKey.enc k) = (m.1 k).map f
  have hm := FinMap.isMap_toNoun f m
  cases e : look (m.toNoun f) (TKey.enc k) with
  | some vn =>
    obtain ⟨k', v, h1, h2, rfl⟩ := (FinMap.get_toNoun f m _ _).1 ((look_get hm _ _).1 e)
    cases TKey.enc_inj _ _ h2
    rw [h1]; rfl
  | none =>
    cases e1 : m.1 k with
    | none => rfl
    | some v =>
      have h := (look_get hm _ _).2 ((FinMap.get_toNoun f m _ _).2 ⟨k, v, e1, rfl, rfl⟩)
      rw [e] at h; cases h

/-- No value at a noun that encodes no key. -/
theorem look_fm_none (f : ν → Noun) (m : FinMap κ ν) (kn : Noun) (h : ∀ k : κ, kn ≠ TKey.enc k) :
    look (Treap.toNoun f m) kn = none := by
  show look (m.toNoun f) kn = none
  cases e : look (m.toNoun f) kn with
  | none => rfl
  | some vn =>
    obtain ⟨k', v, -, h2, -⟩ := (FinMap.get_toNoun f m _ _).1 ((look_get (FinMap.isMap_toNoun f m) _ _).1 e)
    exact absurd h2 (h k')

/-- **`+uno:by`** on two maps of the driver, with a gate whose link is `F` on the values. -/
theorem unoByT_l2 (lib : Lib) (f : ν → Noun) (F : ν → ν → ν) (a b u : FinMap κ ν) {MB MS MC : Noun}
    (hu : ∀ k, Treap.get u k = mergeOpt F (Treap.get a k) (Treap.get b k))
    (hf : ∀ (kn : Noun) (va vb : ν) (gul : Noun) (tr : Trace),
      minkR lib gul tr (C MB (C (C kn (C (f va) (f vb))) MC)) MB = some (Tone.zero (f (F va vb))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C unoMegGate (C (C MB (C MS MC))
        (C unoOuter (C (Treap.toNoun f b) (C by.battery (C (Treap.toNoun f a) layer2)))))) unoMegGate
      = some (Tone.zero (Treap.toNoun f u)) := by
  have hn : ∀ kn va vb, nock (C MB (C (C kn (C (f va) (f vb))) MC)) MB = some (f (F va vb)) :=
    fun kn va vb => nock_of_minkR (hf kn va vb (A 0) [])
  have hg : ∀ kn va vb, (nock (C MB (C (C kn (C (f va) (f vb))) MC)) MB).getD (A 0) = f (F va vb) := by
    intro kn va vb
    rw [hn]; rfl
  obtain ⟨out, he, hm, -, hs⟩ := uno_by (mug := mugF) layer2 gorIn_morIn_layer2 (fun vn => ∃ v, vn = f v)
    (fun k va vb => (nock (C MB (C (C k (C va vb)) MC)) MB).getD (A 0)) MB MS MC
    (by
      rintro k _ _ ⟨va, rfl⟩ ⟨vb, rfl⟩
      show _ = some ((nock _ MB).getD (A 0))
      rw [hn]; rfl)
    (by
      rintro k _ _ ⟨va, rfl⟩ ⟨vb, rfl⟩
      exact ⟨F va vb, hg k va vb⟩)
    (Treap.toNoun f a) (Treap.toNoun f b) (FinMap.isMap_toNoun f a) (FinMap.isMap_toNoun f b)
    (by
      intro k v h
      obtain ⟨_, w, -, -, rfl⟩ := (FinMap.get_toNoun f a _ _).1 h
      exact ⟨w, rfl⟩)
    (by
      intro k v h
      obtain ⟨_, w, -, -, rfl⟩ := (FinMap.get_toNoun f b _ _).1 h
      exact ⟨w, rfl⟩)
  have e : out = Treap.toNoun f u := by
    have hmu : IsMap mugF (Treap.toNoun f u) := FinMap.isMap_toNoun f u
    apply isMap_ext hm hmu
    intro kn vn
    rw [← look_get hm, ← look_get hmu, hs]
    by_cases hk : ∃ k : κ, kn = TKey.enc k
    · obtain ⟨k, rfl⟩ := hk
      rw [look_fm, look_fm, look_fm, hu]
      cases Treap.get a k <;> cases Treap.get b k <;> simp [mergeO, mergeOpt, hg]
    · have hno : ∀ k : κ, kn ≠ TKey.enc k := fun k e => hk ⟨k, e⟩
      rw [look_fm_none f a kn hno, look_fm_none f b kn hno, look_fm_none f u kn hno]
      rfl
  subst e
  exact minkR_of_nock lib gul tr he

/-- **`+key:by`** on a map of the driver: any set of the model with the keys of the map. -/
theorem keysByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (u : FinMap κ Unit)
    (hu : ∀ k, Treap.has u k = (Treap.get m k).isSome) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.battery (C (Treap.toNoun f m) layer2)) by.key.arm
      = some (Tone.zero (Treap.setNoun u)) := by
  obtain ⟨out, he, hs, hh⟩ := key_by (mug := mugF) layer2 ⟨in.arm_at, gorIn_morIn_layer2⟩
    (Treap.toNoun f m) (FinMap.isMap_toNoun f m)
  have e : out = Treap.setNoun u := fs_eq u hs (fun kn => by
    rw [hh]
    constructor
    · rintro ⟨v, hg⟩
      obtain ⟨k, w, h1, rfl, -⟩ := (FinMap.get_toNoun f m _ _).1 hg
      refine ⟨k, ?_, rfl⟩
      rw [hu]
      show (m.1 k).isSome = true
      rw [h1]; rfl
    · rintro ⟨k, h, rfl⟩
      rw [hu] at h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
      exact ⟨f v, (FinMap.get_toNoun f m _ _).2 ⟨k, v, hv, rfl, rfl⟩⟩)
  subst e
  exact minkR_of_nock lib gul tr (nock_of_eval he)

end driver

#print axioms unoByT_l2
#print axioms keysByT_l2

end Link
end Formalization
