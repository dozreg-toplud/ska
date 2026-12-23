import lemmas.Link.Lib.Sets
import lemmas.Hoon.DelBy
import lemmas.Hoon.UniBy
import lemmas.Hoon.GasBy

/-!
# Library links: the plain arms of `by` (track LIB, run two)

`+get`, `+has`, `+gut`, `+del`, `+gas`, `+uni` of the door `by` (and `+put`, `+got` for the maps of the driver;
those of the compiler model are `putBy_l2`, `gotBy_l2` of `lemmas/Link/StdLib.lean`).  The run meets the gate on
the door: `C by.X.battery (C SAMPLE (C by.battery (C MAP layer2)))`.

Each arm is linked ONCE AT THE NOUN (`*_n2`: the Nock is the noun model of `lemmas/Hoon`, `getF`, `delF`, ..) and
then stated at the two map types of the proof, each a corollary by the bridge of that type:

* the map of the compiler model, `TreapMap mugF ν` under `HoonMap.toNoun f`, keys atoms, the model's operations
  those of the class `HoonMap` (`getBy_l2`, `hasBy_l2`, `gutBy_l2`, `delBy_l2`, `gasBy_l2`, `uniBy_l2`);
* a map of the driver, `FinMap κ ν` under `Treap.toNoun f`, any key type with `TKey`, the model's operations those
  of the class `Treap` (`getByT_l2`, `hasByT_l2`, `gutByT_l2`, `delByT_l2`, `putByT_l2`, `gotByT_l2`, `gasByT_l2`,
  `uniByT_l2`).

`+gut`: the default is ANY noun `d`, the result `((get m k).map f).getD d`; where the default is an encoding,
`gut_enc` turns it into `f ((get m k).getD d)`.

`+uni:by`: no model function is named at its callers yet, so the link is for ANY map `u` of the model with the
lookups of the union (`b` wins where both have the key): a side condition, kind `rw`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-! ## At the noun -/

theorem get_n2 (lib : Lib) {kn a out : Noun} (h : getF mugF kn a = some out) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C kn (C by.battery (C a layer2)))) by.get.battery
      = some (Tone.zero out) :=
  minkR_of_nock lib gul tr (get_gate layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ h)

theorem has_n2 (lib : Lib) {kn a out : Noun} (h : getF mugF kn a = some out) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.has.battery (C kn (C by.battery (C a layer2)))) by.has.battery
      = some (Tone.zero (loob (decide (out ≠ A 0)))) :=
  minkR_of_nock lib gul tr (has_gate layer2 ⟨someIn_layer2, gorIn_morIn_layer2.1⟩ _ _ _ h)

theorem gut_n2 (lib : Lib) {ν : Type} (f : ν → Noun) {kn a : Noun} {o : Option ν} (d : Noun)
    (h : getF mugF kn a = some (unitNoun f o)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gut.battery (C (C kn d) (C by.battery (C a layer2)))) by.gut.battery
      = some (Tone.zero ((o.map f).getD d)) := by
  cases o with
  | none =>
    have hg := gut_gate layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ kn d a (A 0) h (Or.inl rfl)
    rw [if_pos rfl] at hg
    exact minkR_of_nock lib gul tr hg
  | some v =>
    have hg := gut_gate layer2 ⟨fall.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ kn d a (C (A 0) (f v)) h
      (Or.inr ⟨_, rfl⟩)
    rw [if_neg (by simp)] at hg
    exact minkR_of_nock lib gul tr hg

theorem del_n2 (lib : Lib) {kn a out : Noun} (h : delF mugF kn a = some out) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.del.battery (C kn (C by.battery (C a layer2)))) by.del.battery
      = some (Tone.zero out) :=
  minkR_of_nock lib gul tr (del_gate layer2 gorIn_morIn_layer2 _ _ _ h)

theorem loob_unit {ν : Type} (f : ν → Noun) (o : Option ν) :
    loob (decide (unitNoun f o ≠ A 0)) = flag o.isSome := by
  cases o <;> simp [unitNoun, loob, flag]

/-- `+gut` with a default that is an encoding. -/
theorem gut_enc {ν : Type} (f : ν → Noun) (o : Option ν) (d : ν) : (o.map f).getD (f d) = f (o.getD d) := by
  cases o <;> rfl

/-! ## The map of the compiler model -/

/-- **`+get:by`** on the map of the compiler model: the unit of `HoonMap.get`. -/
theorem getBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C (A k) (C by.battery (C (HoonMap.toNoun f m) layer2)))) by.get.battery
      = some (Tone.zero (unitNoun f (HoonMap.get m k))) :=
  get_n2 lib (getF_hoonMap f m k) gul tr

/-- **`+has:by`** on the map of the compiler model. -/
theorem hasBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.has.battery (C (A k) (C by.battery (C (HoonMap.toNoun f m) layer2)))) by.has.battery
      = some (Tone.zero (flag (HoonMap.get m k).isSome)) := by
  rw [← loob_unit f]
  exact has_n2 lib (getF_hoonMap f m k) gul tr

/-- **`+gut:by`** on the map of the compiler model, with any noun as the default. -/
theorem gutBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (d gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.gut.battery (C (C (A k) d) (C by.battery (C (HoonMap.toNoun f m) layer2))))
      by.gut.battery = some (Tone.zero (((HoonMap.get m k).map f).getD d)) :=
  gut_n2 lib f d (getF_hoonMap f m k) gul tr

/-- **`+del:by`** on the map of the compiler model. -/
theorem delBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (k : Nat) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.del.battery (C (A k) (C by.battery (C (HoonMap.toNoun f m) layer2)))) by.del.battery
      = some (Tone.zero (HoonMap.toNoun f (HoonMap.del m k))) :=
  del_n2 lib (delF_hoonMap f m k) gul tr

/-- **`+gas:by`** on the map of the compiler model: the pairs put in order. -/
theorem gasBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : TreapMap mugF ν) (L : List (Nat × ν))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gas.battery (C (listNoun (Tr.pairNoun f) L) (C by.battery
      (C (HoonMap.toNoun f m) layer2)))) by.gas.battery
      = some (Tone.zero (HoonMap.toNoun f (L.foldl (fun m p => HoonMap.put m p.1 p.2) m))) := by
  have hg := gas_gate layer2 gorIn_morIn_layer2 _ _ _ (gasF_pairs f L m)
  have e : listNoun (Tr.pairNoun f) L = listN ((L.map fun p => (A p.1, f p.2)).map pairNoun) := by
    rw [listNoun_listN, List.map_map]
    rfl
  rw [e]
  exact minkR_of_nock lib gul tr hg

/-- **`+uni:by`** on two maps of the compiler model: any map with the lookups of the union. -/
theorem uniBy_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (a b u : TreapMap mugF ν) (gul : Noun) (tr : Trace)
    (hu : ∀ k, HoonMap.get u k = (HoonMap.get b k).orElse fun _ => HoonMap.get a k) :
    minkR lib gul tr (C by.uni.battery (C (HoonMap.toNoun f b) (C by.battery (C (HoonMap.toNoun f a) layer2))))
      by.uni.battery = some (Tone.zero (HoonMap.toNoun f u)) := by
  obtain ⟨out, he, hm, hs⟩ := uni_by (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (isMap_hoonMap f a)
    (isMap_hoonMap f b)
  have e : out = HoonMap.toNoun f u := by
    apply isMap_ext hm (isMap_hoonMap f u)
    intro kn vn
    have ga := Tr.Get_toNoun_iff f a.1 (a.2 f)
    have gb := Tr.Get_toNoun_iff f b.1 (b.2 f)
    have gu := Tr.Get_toNoun_iff f u.1 (u.2 f)
    have hu' : ∀ k, u.1.get mugF k = (b.1.get mugF k).orElse fun _ => a.1.get mugF k := hu
    show Get out kn vn ↔ Get (u.1.toNoun f) kn vn
    rw [hs kn vn, gu]
    constructor
    · rintro (h | ⟨h, hn⟩)
      · obtain ⟨k, v, rfl, hk, rfl⟩ := (gb _ _).1 h
        exact ⟨k, v, rfl, by rw [hu', hk]; rfl, rfl⟩
      · obtain ⟨k, v, rfl, hk, rfl⟩ := (ga _ _).1 h
        refine ⟨k, v, rfl, ?_, rfl⟩
        rw [hu']
        cases eb : b.1.get mugF k with
        | none => exact hk
        | some w => exact absurd ⟨f w, (gb _ _).2 ⟨k, w, rfl, eb, rfl⟩⟩ hn
    · rintro ⟨k, v, rfl, hk, rfl⟩
      rw [hu'] at hk
      cases eb : b.1.get mugF k with
      | none =>
        rw [eb] at hk
        refine Or.inr ⟨(ga _ _).2 ⟨k, v, rfl, hk, rfl⟩, ?_⟩
        rintro ⟨w, hw⟩
        obtain ⟨k', v', e1, hk', -⟩ := (gb _ _).1 hw
        cases e1
        rw [eb] at hk'
        cases hk'
      | some w =>
        rw [eb] at hk
        cases hk
        exact Or.inl ((gb _ _).2 ⟨k, v, rfl, eb, rfl⟩)
  subst e
  exact minkR_of_nock lib gul tr he

/-! ## A map of the driver -/

section driver

variable {κ ν : Type} [DecidableEq κ] [TKey κ]

/-- **`+get:by`** on a map of the driver: the unit of `Treap.get`. -/
theorem getByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.get.battery (C (TKey.enc k) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.get.battery = some (Tone.zero (unitNoun f (Treap.get m k))) :=
  get_n2 lib (FinMap.getF_toNoun f m k) gul tr

/-- **`+has:by`** on a map of the driver: `Treap.has`. -/
theorem hasByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.has.battery (C (TKey.enc k) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.has.battery = some (Tone.zero (flag (Treap.has m k))) := by
  show _ = some (Tone.zero (flag (Treap.get m k).isSome))
  rw [← loob_unit f]
  exact has_n2 lib (FinMap.getF_toNoun f m k) gul tr

/-- **`+gut:by`** on a map of the driver, with any noun as the default. -/
theorem gutByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (d gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gut.battery (C (C (TKey.enc k) d) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.gut.battery = some (Tone.zero (((Treap.get m k).map f).getD d)) :=
  gut_n2 lib f d (FinMap.getF_toNoun f m k) gul tr

/-- `+gut` at an encoded default is the model's `Treap.gut`. -/
theorem gutT_enc (f : ν → Noun) (m : FinMap κ ν) (k : κ) (d : ν) :
    ((Treap.get m k).map f).getD (f d) = f (Treap.gut m k d) :=
  gut_enc f _ d

/-- **`+del:by`** on a map of the driver. -/
theorem delByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.del.battery (C (TKey.enc k) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.del.battery = some (Tone.zero (Treap.toNoun f (Treap.del m k))) :=
  del_n2 lib (FinMap.delF_toNoun f m k) gul tr

/-- **`+put:by`** on a map of the driver. -/
theorem putByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (v : ν) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C (TKey.enc k) (f v)) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.put.battery = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) :=
  minkR_of_nock lib gul tr
    (put_gate layer2 gorIn_morIn_layer2 (TKey.enc k) (f v) _ _ (FinMap.putF_toNoun f m k v))

/-- **`+got:by`** on a map of the driver, at a key that is there. -/
theorem gotByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (k : κ) (v : ν) (gul : Noun) (tr : Trace)
    (h : Treap.get m k = some v) :
    minkR lib gul tr (C by.got.battery (C (TKey.enc k) (C by.battery (C (Treap.toNoun f m) layer2))))
      by.got.battery = some (Tone.zero (f v)) := by
  have hg := FinMap.getF_toNoun f m k
  have h' : FinMap.get m k = some v := h
  rw [h'] at hg
  exact minkR_of_nock lib gul tr
    (got_gate layer2 ⟨need.arm_at, someIn_layer2, gorIn_morIn_layer2.1⟩ (TKey.enc k) _ _ hg)

/-- `+gas:by` of encoded pairs onto the noun of a map of the driver. -/
theorem gasF_pairsT (f : ν → Noun) : ∀ (L : List (κ × ν)) (m : FinMap κ ν),
    gasF mugF (FinMap.toNoun f m) (L.map fun p => (TKey.enc p.1, f p.2))
      = some (FinMap.toNoun f (L.foldl (fun m p => FinMap.put m p.1 p.2) m))
  | [], m => rfl
  | p :: rest, m => by
    simp only [List.map_cons, gasF, FinMap.putF_toNoun, List.foldl_cons]
    exact gasF_pairsT f rest _

/-- **`+gas:by`** on a map of the driver: the pairs put in order. -/
theorem gasByT_l2 (lib : Lib) (f : ν → Noun) (m : FinMap κ ν) (L : List (κ × ν)) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.gas.battery (C (listNoun (fun p : κ × ν => C (TKey.enc p.1) (f p.2)) L)
      (C by.battery (C (Treap.toNoun f m) layer2)))) by.gas.battery
      = some (Tone.zero (Treap.toNoun f (L.foldl (fun m p => Treap.put m p.1 p.2) m))) := by
  have hg := gas_gate layer2 gorIn_morIn_layer2 _ _ _ (gasF_pairsT f L m)
  have e : listNoun (fun p : κ × ν => C (TKey.enc p.1) (f p.2)) L
      = listN ((L.map fun p => (TKey.enc p.1, f p.2)).map pairNoun) := by
    rw [listNoun_listN, List.map_map]
    rfl
  rw [e]
  exact minkR_of_nock lib gul tr hg

/-- **`+uni:by`** on two maps of the driver: any map with the lookups of the union. -/
theorem uniByT_l2 (lib : Lib) (f : ν → Noun) (a b u : FinMap κ ν) (gul : Noun) (tr : Trace)
    (hu : ∀ k, Treap.get u k = (Treap.get b k).orElse fun _ => Treap.get a k) :
    minkR lib gul tr (C by.uni.battery (C (Treap.toNoun f b) (C by.battery (C (Treap.toNoun f a) layer2))))
      by.uni.battery = some (Tone.zero (Treap.toNoun f u)) := by
  obtain ⟨out, he, hm, hs⟩ := uni_by (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (FinMap.isMap_toNoun f a)
    (FinMap.isMap_toNoun f b)
  have e : out = FinMap.toNoun f u := by
    apply isMap_ext hm (FinMap.isMap_toNoun f u)
    intro kn vn
    have hu' : ∀ k, u.1 k = (b.1 k).orElse fun _ => a.1 k := hu
    rw [hs kn vn, FinMap.get_toNoun f u]
    constructor
    · rintro (h | ⟨h, hn⟩)
      · obtain ⟨k, v, hk, rfl, rfl⟩ := (FinMap.get_toNoun f b _ _).1 h
        exact ⟨k, v, by rw [hu', hk]; rfl, rfl, rfl⟩
      · obtain ⟨k, v, hk, rfl, rfl⟩ := (FinMap.get_toNoun f a _ _).1 h
        refine ⟨k, v, ?_, rfl, rfl⟩
        rw [hu']
        cases eb : b.1 k with
        | none => exact hk
        | some w => exact absurd ⟨f w, (FinMap.get_toNoun f b _ _).2 ⟨k, w, eb, rfl, rfl⟩⟩ hn
    · rintro ⟨k, v, hk, rfl, rfl⟩
      rw [hu'] at hk
      cases eb : b.1 k with
      | none =>
        rw [eb] at hk
        refine Or.inr ⟨(FinMap.get_toNoun f a _ _).2 ⟨k, v, hk, rfl, rfl⟩, ?_⟩
        rintro ⟨w, hw⟩
        obtain ⟨k', v', hk', e1, -⟩ := (FinMap.get_toNoun f b _ _).1 hw
        rw [TKey.enc_inj _ _ e1, hk'] at eb
        cases eb
      | some w =>
        rw [eb] at hk
        cases hk
        exact Or.inl ((FinMap.get_toNoun f b _ _).2 ⟨k, v, eb, rfl, rfl⟩)
  subst e
  exact minkR_of_nock lib gul tr he

end driver

#print axioms getBy_l2
#print axioms hasBy_l2
#print axioms gutBy_l2
#print axioms delBy_l2
#print axioms gasBy_l2
#print axioms uniBy_l2
#print axioms getByT_l2
#print axioms hasByT_l2
#print axioms gutByT_l2
#print axioms delByT_l2
#print axioms putByT_l2
#print axioms gotByT_l2
#print axioms gasByT_l2
#print axioms uniByT_l2

end Link
end Formalization
