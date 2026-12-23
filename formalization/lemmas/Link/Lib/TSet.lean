import lemmas.Link.Lib.Sets
import lemmas.Link.Lib.Rep
import lemmas.Hoon.DifIn
import lemmas.Hoon.IntIn
import lemmas.Hoon.UniIn
import lemmas.Ska.AnaInv

/-!
# Library links: the arms of `in` on a set of the driver (track LIB, run two)

A set of the driver and of the analysis (`(set bell)`, `(set identity)`, `(set ring)`) is a `FinMap κ Unit`
under `Treap.setNoun`, the keys encoded by `TKey.enc`; the model's operations are those of the class `Treap`
(`lemmas/Ska/Analysis.lean`: `Treap.has`, `Treap.ins`, `Treap.del`, `Treap.dif`, `Treap.silt`, `Treap.wyt`,
`Treap.tap`).  The noun of such a set is a set of the pill (`fs_isSet`) with the encoded members (`fs_has`), and
a set noun of the pill is fixed by its members, so (`fs_eq`) each arm needs only the November lemma (the Hoon's
result is a set with these members) and the membership law of the model's operation.

* `hasInT_l2`, `putInT_l2`, `delInT_l2`, `difInT_l2`, `gasInT_l2`, `siltT_l2`, `tapInT_l2`, `wytInT_l2`: the
  model's own operation.
* `uniInT_l2`, `intInT_l2`: the class `Treap` has no union and no intersection (the union has two definitions
  in the proof: `uniIn` of `lemmas/Ska/BakeGraph.lean` and of `lemmas/Link/State/Jug.lean`), so the link is for
  ANY set `u` of the model with the members of the union, resp. of the intersection: a side condition.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

section driver

variable {κ : Type} [DecidableEq κ] [TKey κ]

omit [DecidableEq κ] in
theorem fs_isSet (s : FinMap κ Unit) : IsSet mugF (Treap.setNoun s) := FinMap.isSet_setNoun s

/-- The members of the noun of a set of the driver. -/
theorem fs_has (s : FinMap κ Unit) (kn : Noun) :
    Has (Treap.setNoun s) kn ↔ ∃ k, Treap.has s k = true ∧ kn = TKey.enc k := by
  show Has (FinMap.setNoun s) kn ↔ _
  rw [FinMap.has_setNoun]
  constructor
  · rintro ⟨k, h, rfl⟩
    refine ⟨k, ?_, rfl⟩
    show (s.1 k).isSome = true
    rw [h]
    rfl
  · rintro ⟨k, h, rfl⟩
    refine ⟨k, ?_, rfl⟩
    have h' : (s.1 k).isSome = true := h
    cases e : s.1 k with
    | none => rw [e] at h'; cases h'
    | some u => rfl

/-- **The canonical form**: a set of the pill with the members of `s` IS the noun of `s`. -/
theorem fs_eq {out : Noun} (s : FinMap κ Unit) (hs : IsSet mugF out)
    (hh : ∀ kn, Has out kn ↔ ∃ k, Treap.has s k = true ∧ kn = TKey.enc k) : out = Treap.setNoun s :=
  isSet_ext hs (fs_isSet s) (fun kn => by rw [hh, fs_has])

omit [DecidableEq κ] in
theorem fs_empty : Treap.setNoun (Treap.empty : FinMap κ Unit) = A 0 := by
  show (FinMap.empty : FinMap κ Unit).setNoun = A 0
  unfold FinMap.setNoun FinMap.toNoun
  generalize (FinMap.empty : FinMap κ Unit).supp = l
  induction l with
  | nil => rfl
  | cons k l ih => simpa [List.foldl, FinMap.step, FinMap.empty] using ih

/-- **`+has:in`** on a set of the driver: `Treap.has`. -/
theorem hasInT_l2 (lib : Lib) (s : FinMap κ Unit) (k : κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.has.battery (C (TKey.enc k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.has.battery = some (Tone.zero (flag (Treap.has s k))) := by
  obtain ⟨t, ht, hiff⟩ := hasInF_spec mugF (Treap.setNoun s) (TKey.enc k) (fs_isSet s)
  have e : t = Treap.has s k := by
    rw [Bool.eq_iff_iff, hiff, fs_has]
    constructor
    · rintro ⟨k', h, e⟩
      rw [TKey.enc_inj _ _ e]
      exact h
    · intro h
      exact ⟨k, h, rfl⟩
  subst e
  have h := has_in_gate layer2 gorIn_morIn_layer2.1 _ _ _ ht
  have e : ∀ b : Bool, loob b = flag b := by intro b; cases b <;> rfl
  rw [e] at h
  exact minkR_of_nock lib gul tr h

/-- **`+put:in`** on a set of the driver: `Treap.ins`. -/
theorem putInT_l2 (lib : Lib) (s : FinMap κ Unit) (k : κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.put.battery (C (TKey.enc k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.put.battery = some (Tone.zero (Treap.setNoun (Treap.ins s k))) :=
  minkR_of_nock lib gul tr (put_in_gate layer2 gorIn_morIn_layer2 _ _ _ (FinMap.putInF_setNoun s k))

/-- `delInF` on the noun of a set of the driver. -/
theorem delInF_fs (s : FinMap κ Unit) (k : κ) :
    delInF mugF (TKey.enc k) (Treap.setNoun s) = some (Treap.setNoun (Treap.del s k)) := by
  obtain ⟨out', hd, hm, hg⟩ := delF_spec (TKey.enc k) (fs_isSet s)
  rw [delF_toMap (TKey.enc k) _ (fs_isSet s)] at hd
  cases hx : delInF mugF (TKey.enc k) (Treap.setNoun s) with
  | none => rw [hx] at hd; cases hd
  | some out =>
    rw [hx] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    subst hd
    have hs : IsSet mugF out := hm
    have hh : ∀ k', Has out k' ↔ k' ≠ TKey.enc k ∧ Has (Treap.setNoun s) k' := fun k' => hg k' (A 0)
    rw [fs_eq (Treap.del s k) hs (fun kn => by
      rw [hh, fs_has]
      constructor
      · rintro ⟨hne, k', h, rfl⟩
        refine ⟨k', ?_, rfl⟩
        have hk : k' ≠ k := fun e => hne (by rw [e])
        simp only [Treap.has, Treap.get_del, if_neg hk]
        exact h
      · rintro ⟨k', h, rfl⟩
        simp only [Treap.has, Treap.get_del] at h
        by_cases e : k' = k
        · rw [if_pos e] at h
          cases h
        · rw [if_neg e] at h
          exact ⟨fun e' => e (TKey.enc_inj _ _ e'), k', h, rfl⟩)]

/-- **`+del:in`** on a set of the driver: `Treap.del`. -/
theorem delInT_l2 (lib : Lib) (s : FinMap κ Unit) (k : κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.del.battery (C (TKey.enc k) (C in.battery (C (Treap.setNoun s) layer2))))
      in.del.battery = some (Tone.zero (Treap.setNoun (Treap.del s k))) :=
  minkR_of_nock lib gul tr (del_in_gate layer2 gorIn_morIn_layer2 _ _ _ (delInF_fs s k))

/-- **`+dif:in`** on two sets of the driver: `Treap.dif`. -/
theorem difInT_l2 (lib : Lib) (a b : FinMap κ Unit) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.dif.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.dif.battery = some (Tone.zero (Treap.setNoun (Treap.dif a b))) := by
  obtain ⟨out, he, hs, hh⟩ := dif_in (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (fs_isSet a) (fs_isSet b)
  have e : out = Treap.setNoun (Treap.dif a b) := fs_eq _ hs (fun kn => by
    rw [hh, fs_has a, fs_has b]
    constructor
    · rintro ⟨⟨k, h, rfl⟩, hn⟩
      refine ⟨k, ?_, rfl⟩
      have hb : ¬ Treap.has b k = true := fun hb => hn ⟨k, hb, rfl⟩
      show (Treap.get (Treap.dif a b) k).isSome = true
      rw [Treap.get_dif, if_neg hb]
      exact h
    · rintro ⟨k, h0, rfl⟩
      have h : (Treap.get (Treap.dif a b) k).isSome = true := h0
      rw [Treap.get_dif] at h
      by_cases hb : Treap.has b k = true
      · rw [if_pos hb] at h
        cases h
      · rw [if_neg hb] at h
        refine ⟨⟨k, h, rfl⟩, ?_⟩
        rintro ⟨k', h', e⟩
        apply hb
        rw [TKey.enc_inj _ _ e]
        exact h')
  subst e
  exact minkR_of_nock lib gul tr he

/-- **`+int:in`** on two sets of the driver: any set with the members of the intersection. -/
theorem intInT_l2 (lib : Lib) (a b u : FinMap κ Unit) (gul : Noun) (tr : Trace)
    (hu : ∀ k, Treap.has u k = (Treap.has a k && Treap.has b k)) :
    minkR lib gul tr (C in.int.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.int.battery = some (Tone.zero (Treap.setNoun u)) := by
  obtain ⟨out, he, hs, hh⟩ := int_in (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (fs_isSet a) (fs_isSet b)
  have e : out = Treap.setNoun u := fs_eq _ hs (fun kn => by
    rw [hh, fs_has a, fs_has b]
    constructor
    · rintro ⟨⟨k, ha, rfl⟩, k', hb, e⟩
      refine ⟨k, ?_, rfl⟩
      rw [hu, Bool.and_eq_true]
      refine ⟨ha, ?_⟩
      rw [TKey.enc_inj _ _ e]
      exact hb
    · rintro ⟨k, h, rfl⟩
      rw [hu, Bool.and_eq_true] at h
      exact ⟨⟨k, h.1, rfl⟩, k, h.2, rfl⟩)
  subst e
  exact minkR_of_nock lib gul tr he

/-- **`+uni:in`** on two sets of the driver: any set with the members of the union. -/
theorem uniInT_l2 (lib : Lib) (a b u : FinMap κ Unit) (gul : Noun) (tr : Trace)
    (hu : ∀ k, Treap.has u k = (Treap.has a k || Treap.has b k)) :
    minkR lib gul tr (C in.uni.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.uni.battery = some (Tone.zero (Treap.setNoun u)) := by
  obtain ⟨out, he, hs, hh⟩ := uni_in (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (fs_isSet a) (fs_isSet b)
  have e : out = Treap.setNoun u := fs_eq _ hs (fun kn => by
    rw [hh, fs_has a, fs_has b]
    constructor
    · rintro (⟨k, h, rfl⟩ | ⟨k, h, rfl⟩)
      · exact ⟨k, by rw [hu, Bool.or_eq_true]; exact Or.inl h, rfl⟩
      · exact ⟨k, by rw [hu, Bool.or_eq_true]; exact Or.inr h, rfl⟩
    · rintro ⟨k, h, rfl⟩
      rw [hu, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr ⟨k, h, rfl⟩)
  subst e
  exact minkR_of_nock lib gul tr he

/-- `+gas:in` of encoded keys onto the noun of a set of the driver. -/
theorem gasInF_fs : ∀ (l : List κ) (s : FinMap κ Unit),
    gasInF mugF (Treap.setNoun s) (l.map TKey.enc) = some (Treap.setNoun (l.foldl Treap.ins s))
  | [], s => rfl
  | x :: rest, s => by
    have hp : putInF mugF (TKey.enc x) (Treap.setNoun s) = some (Treap.setNoun (Treap.ins s x)) :=
      FinMap.putInF_setNoun s x
    simp only [List.map_cons, gasInF, hp, List.foldl_cons]
    exact gasInF_fs rest _

/-- **`+gas:in`** on a set of the driver: the keys put in order. -/
theorem gasInT_l2 (lib : Lib) (s : FinMap κ Unit) (l : List κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.gas.battery (C (listNoun TKey.enc l) (C in.battery (C (Treap.setNoun s) layer2))))
      in.gas.battery = some (Tone.zero (Treap.setNoun (l.foldl Treap.ins s))) := by
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (gas_in_gate _ _ _ (gasInF_fs l s))

/-- **`+silt`** on a list of keys of the driver: `Treap.silt`. -/
theorem siltT_l2 (lib : Lib) (l : List κ) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C silt.battery (C (listNoun TKey.enc l) layer2)) silt.battery
      = some (Tone.zero (Treap.setNoun (Treap.silt l : FinMap κ Unit))) := by
  have h := gasInF_fs l (Treap.empty : FinMap κ Unit)
  rw [fs_empty] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (silt_gate _ _ h)

/-- The noun list of `~(tap in s)` on the noun of a set of the driver. -/
theorem fs_tapList (s : FinMap κ Unit) :
    tapList (Treap.setNoun s) = ((Treap.tap s).map Prod.fst).map TKey.enc := by
  apply map_cell_inj (A 0)
  show (tapList (FinMap.setNoun s)).map _ = _
  rw [← tapList_toMap, FinMap.toMap_setNoun, FinMap.tapList_toNoun]
  simp only [List.map_map]
  rfl

/-- The noun of a set of the driver is `~` exactly when the set has no member. -/
theorem fs_nil_iff (s : FinMap κ Unit) : Treap.setNoun s = A 0 ↔ (Treap.tap s).isEmpty = true := by
  constructor
  · intro h
    have ht := fs_tapList s
    rw [h] at ht
    have e0 : tapList (A 0) = [] := by first | rfl | simp [tapList]
    rw [e0] at ht
    cases hs : Treap.tap s with
    | nil => rfl
    | cons p l => rw [hs] at ht; cases ht
  · intro h
    have ht : Treap.tap s = [] := List.isEmpty_iff.1 h
    rw [← fs_empty (κ := κ)]
    refine (fs_eq (Treap.empty : FinMap κ Unit) (fs_isSet s) (fun kn => ?_))
    rw [fs_has]
    constructor
    · rintro ⟨k, hk, -⟩
      have hg : Treap.get s k = some () := by
        have hk' : (Treap.get s k).isSome = true := hk
        cases e : Treap.get s k with
        | none => rw [e] at hk'; cases hk'
        | some u => rfl
      have hm := (Treap.mem_tap s k ()).2 hg
      rw [ht] at hm
      cases hm
    · rintro ⟨k, hk, -⟩
      have hk' : (Treap.get (Treap.empty : FinMap κ Unit) k).isSome = true := hk
      rw [Treap.get_empty] at hk'
      cases hk'

/-- **`+tap:in`** on a set of the driver: the keys of `Treap.tap`. -/
theorem tapInT_l2 (lib : Lib) (s : FinMap κ Unit) (ctx gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.battery (C (Treap.setNoun s) ctx)) by.tap.arm
      = some (Tone.zero (listNoun TKey.enc ((Treap.tap s).map Prod.fst))) := by
  have h := (tap_in (mug := mugF) ctx _ (fs_isSet s)).1
  rw [fs_tapList] at h
  rw [listNoun_listN]
  exact minkR_of_nock lib gul tr (nock_of_eval h)

/-- The pre-order and the tap of a noun have one length. -/
theorem length_preorder_tapList : ∀ a : Noun, (Hoon.preorder a).length = (tapList a).length
  | Noun.atom _ => rfl
  | Noun.cell _ (Noun.atom _) => rfl
  | Noun.cell n (Noun.cell l r) => by
    simp only [Hoon.preorder, tapList, List.length_cons, List.length_append,
      length_preorder_tapList l, length_preorder_tapList r]
    omega

/-- **`+wyt:in`** on a set of the driver: `Treap.wyt`. -/
theorem wytInT_l2 (lib : Lib) (s : FinMap κ Unit) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.battery (C (Treap.setNoun s) layer2)) by.wyt.arm
      = some (Tone.zero (A (Treap.wyt s))) := by
  have h := wyt_in layer2 (arith_layer1.1 : Below AddIn layer2) (Treap.setNoun s) (Tree.of_isSet (fs_isSet s))
  rw [length_preorder_tapList, fs_tapList, List.length_map, List.length_map] at h
  exact minkR_of_nock lib gul tr (nock_of_eval h)

end driver

#print axioms fs_eq
#print axioms hasInT_l2
#print axioms putInT_l2
#print axioms delInT_l2
#print axioms difInT_l2
#print axioms intInT_l2
#print axioms uniInT_l2
#print axioms gasInT_l2
#print axioms siltT_l2
#print axioms tapInT_l2
#print axioms wytInT_l2

end Link
end Formalization
