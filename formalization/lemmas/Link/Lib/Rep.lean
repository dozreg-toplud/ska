import lemmas.Link.Lib.LSet
import lemmas.Link.Lib.By
import lemmas.Hoon.LibRep

/-!
# Library links: `+rep:by` and `+rep:in`, the folds of a gate over a treap (track LIB, run two)

`+rep:in` and `+rep:by` are ONE formula of the pill (`in.battery` holds `by.rep.arm`).  The run meets the gate of
`+rep` on the door: `C by.rep.battery (C GATE (C DOOR.battery (C CONTAINER ctx)))`, with `GATE = [bp [e x] bc]`
the caller's gate as a value.  The shape is that of `roll_l2` (`lemmas/Link/StdLib.lean`): the gate's own link is
the hypothesis `hf`, over `minkR` with the trace and the scry gate quantified, asked only at the members of the
container, at states that satisfy the invariant `I`, and only where the gate's model `gf` returns; where the
fold of the model returns (`hr`), `+rep` returns its encoding.

THE ORDER is the pre-order of the treap (the node, the left subtree, the right subtree): `preorder` of the
noun.  That is the order of every listing the models fold over: `TreapMap.rap`, `HoonMapKeys.keys` /
`Opt.MapKeys.keys` (its first components), `Treap.rap` at `FinMap`, `HoonSet.toList`.

THE START of the fold is the noun at `+<+` of the gate value (`x`), whatever it is: the loop of `+rep` reads its
accumulator there (`rep_loop_M`); the head `e` of the gate's sample is never read.

* `rep_l2`: GENERIC, any door battery `B` and any tree noun `a` whose pre-order is the encoding of a list.  The
  class `Treap M` has no law tying `toNoun` to `rap`, so the generic statement is at the noun, and each container
  type is a corollary by its own `preorder` lemma:
* `repBy_l2` (the pairs of `TreapMap.rap`), `repByK_l2` (the keys of `HoonMapKeys.keys`, the gate's link asked at
  a key with its value): the map of the compiler model, `TreapMap mugF ν` under `HoonMap.toNoun f`;
* `repByT_l2`: a map of the driver, `FinMap κ ν` under `Treap.toNoun f`, any key type with `TKey`;
* `repIn_l2`: a set of the driver, `FinMap κ Unit` under `Treap.setNoun`;
* `repInLS_l2`, `repInCS_l2`: a set of atoms of the class `HoonSet` (`LS`, `CSet`), the fold over `HoonSet.toList`.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- The fold of a noun step over the encodings, where the model's fold returns and the step is the encoding
of the model's step along the run. -/
theorem foldlM_enc {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ) (I : σ → Prop)
    (G : Noun → Noun → Option Noun) {r : σ} (hI : ∀ p s s', I s → gf p s = some s' → I s') :
    ∀ (L : List α) (s : σ), I s →
      (∀ p ∈ L, ∀ s s', I s → gf p s = some s' → G (pn p) (toN s) = some (toN s')) →
      L.foldlM (fun s p => gf p s) s = some r →
      (L.map pn).foldlM (fun acc y => G y acc) (toN s) = some (toN r) := by
  intro L
  induction L with
  | nil =>
    intro s _ _ h
    simp only [List.foldlM_nil, pure, Option.some.injEq] at h
    simp [h]
  | cons p L ih =>
    intro s hs hf h
    simp only [List.foldlM_cons, bind, Option.bind_eq_some_iff] at h
    obtain ⟨s', h1, h2⟩ := h
    simp only [List.map_cons, List.foldlM_cons, hf p (by simp) s s' hs h1, bind, Option.bind_some]
    exact ih s' (hI p s s' hs h1) (fun q hq => hf q (by simp [hq])) h2

/-- **`+rep` of any door over a tree noun, with a gate that has a state, where the fold returns.** -/
theorem rep_l2 (lib : Lib) {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (gf : α → σ → Option σ)
    (I : σ → Prop) {L : List α} {s r : σ} {a x bp e bc B ctx : Noun}
    (hr : L.foldlM (fun s p => gf p s) s = some r) (ht : Tree a) (hl : preorder a = L.map pn)
    (hx : x = toN s) (h0 : I s) (hI : ∀ p s s', I s → gf p s = some s' → I s')
    (hf : ∀ p ∈ L, ∀ s s', I s → gf p s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (pn p) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C B (C a ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  subst hx
  have h := rep_gate_M B ctx bp e (toN s) bc a
  rw [repM_tree _ ht, hl] at h
  have key := foldlM_enc pn toN gf I (fun y acc => nock (C bp (C (C y acc) bc)) bp) hI L s h0
    (fun p hp s s' hs h' => nock_of_minkR (hf p hp s s' hs h' (A 0) [])) hr
  exact minkR_of_nock lib gul tr (h.trans key)

/-- **`+rep:by`** on the map of the compiler model: the fold over the pairs of `TreapMap.rap`. -/
theorem repBy_l2 (lib : Lib) {ν σ : Type} (f : ν → Noun) (toN : σ → Noun) (gf : Nat × ν → σ → Option σ)
    (I : σ → Prop) {m : TreapMap mugF ν} {s r : σ} {mn x bp e bc ctx : Noun}
    (hr : (TreapMap.rap m).foldlM (fun s p => gf p s) s = some r) (hm : mn = HoonMap.toNoun f m)
    (hx : x = toN s) (h0 : I s) (hI : ∀ p s s', I s → gf p s = some s' → I s')
    (hf : ∀ p ∈ TreapMap.rap m, ∀ s s', I s → gf p s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (Tr.pairNoun f p) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C by.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  subst hm
  exact rep_l2 lib (Tr.pairNoun f) toN gf I hr (Tree.of_isMap (isMap_hoonMap f m))
    (TreapMap.preorder_toNoun f m) hx h0 hI hf gul tr

/-- **`+rep:by`** on the map of the compiler model, the fold over its keys (`HoonMapKeys.keys`, at this
instance `Opt.MapKeys.keys` too): the gate's link is asked at a key with its value. -/
theorem repByK_l2 (lib : Lib) {ν σ : Type} (f : ν → Noun) (toN : σ → Noun) (gf : Nat → σ → Option σ)
    (I : σ → Prop) {m : TreapMap mugF ν} {s r : σ} {mn x bp e bc ctx : Noun}
    (hr : (HoonMapKeys.keys m).foldlM (fun s k => gf k s) s = some r) (hm : mn = HoonMap.toNoun f m)
    (hx : x = toN s) (h0 : I s) (hI : ∀ k s s', I s → gf k s = some s' → I s')
    (hf : ∀ k v, HoonMap.get m k = some v → ∀ s s', I s → gf k s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (C (A k) (f v)) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C by.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  rw [treapMap_keys, List.foldlM_map] at hr
  exact repBy_l2 lib f toN (fun p s => gf p.1 s) I hr hm hx h0 (fun p => hI p.1)
    (fun p hp => hf p.1 p.2 ((TreapMap.mem_rap m p.1 p.2).1 hp)) gul tr

/-- **`+rep:by`** on a map of the driver (`FinMap κ ν`): the fold over the pairs of `Treap.rap`. -/
theorem repByT_l2 (lib : Lib) {κ ν σ : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) (toN : σ → Noun)
    (gf : κ × ν → σ → Option σ) (I : σ → Prop) {m : FinMap κ ν} {s r : σ} {mn x bp e bc ctx : Noun}
    (hr : (Treap.rap m).foldlM (fun s p => gf p s) s = some r) (hm : mn = Treap.toNoun f m)
    (hx : x = toN s) (h0 : I s) (hI : ∀ p s s', I s → gf p s = some s' → I s')
    (hf : ∀ p ∈ Treap.rap m, ∀ s s', I s → gf p s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (C (TKey.enc p.1) (f p.2)) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C by.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  subst hm
  exact rep_l2 lib (fun p : κ × ν => C (TKey.enc p.1) (f p.2)) toN gf I hr
    (Tree.of_isMap (FinMap.isMap_toNoun f m)) (FinMap.preorder_toNoun f m) hx h0 hI hf gul tr

/-- The pre-order of the noun of a set of the driver: the keys of `rap`. -/
theorem preorder_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (m : FinMap κ Unit) :
    preorder (FinMap.setNoun m) = (FinMap.rap m).map fun p => TKey.enc p.1 := by
  apply map_cell_inj (A 0)
  rw [← preorder_toMap, FinMap.toMap_setNoun, FinMap.preorder_toNoun, List.map_map]
  rfl

/-- **`+rep:in`** on a set of the driver (`FinMap κ Unit`): the fold over `Treap.rap`. -/
theorem repIn_l2 (lib : Lib) {κ σ : Type} [DecidableEq κ] [TKey κ] (toN : σ → Noun) (gf : κ × Unit → σ → Option σ)
    (I : σ → Prop) {m : FinMap κ Unit} {s r : σ} {mn x bp e bc ctx : Noun}
    (hr : (Treap.rap m).foldlM (fun s p => gf p s) s = some r) (hm : mn = Treap.setNoun m)
    (hx : x = toN s) (h0 : I s) (hI : ∀ p s s', I s → gf p s = some s' → I s')
    (hf : ∀ p ∈ Treap.rap m, ∀ s s', I s → gf p s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (TKey.enc p.1) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C in.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  subst hm
  exact rep_l2 lib (fun p : κ × Unit => TKey.enc p.1) toN gf I hr
    (Tree.of_isSet (FinMap.isSet_setNoun m)) (preorder_setNoun m) hx h0 hI hf gul tr

/-- **`+rep:in`** on a look set: the fold over `HoonSet.toList`. -/
theorem repInLS_l2 (lib : Lib) {σ : Type} (toN : σ → Noun) (gf : Nat → σ → Option σ)
    (I : σ → Prop) {m : LS} {s r : σ} {mn x bp e bc ctx : Noun}
    (hr : (HoonSet.toList m).foldlM (fun s k => gf k s) s = some r) (hm : mn = HoonSet.toNoun m)
    (hx : x = toN s) (h0 : I s) (hI : ∀ k s s', I s → gf k s = some s' → I s')
    (hf : ∀ k ∈ HoonSet.toList m, ∀ s s', I s → gf k s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A k) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C in.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  subst hm
  exact rep_l2 lib A toN gf I hr (Tree.of_isSet (ls_isSet m)) (ls_preorder m) hx h0 hI hf gul tr

/-- **`+rep:in`** on the pill's set of atoms `CSet`: the fold over `HoonSet.toList`. -/
theorem repInCS_l2 (lib : Lib) {σ : Type} (toN : σ → Noun) (gf : Nat → σ → Option σ)
    (I : σ → Prop) {m : CSet} {s r : σ} {mn x bp e bc ctx : Noun}
    (hr : (HoonSet.toList m).foldlM (fun s k => gf k s) s = some r) (hm : mn = HoonSet.toNoun m)
    (hx : x = toN s) (h0 : I s) (hI : ∀ k s s', I s → gf k s = some s' → I s')
    (hf : ∀ k ∈ HoonSet.toList m, ∀ s s', I s → gf k s = some s' → ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (A k) (toN s)) bc)) bp = some (Tone.zero (toN s')))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C by.rep.battery (C (C bp (C (C e x) bc)) (C in.battery (C mn ctx)))) by.rep.battery
      = some (Tone.zero (toN r)) := by
  subst hm
  exact rep_l2 lib A toN gf I hr (Tree.of_isSet (cs_isSet m)) (cs_preorder m) hx h0 hI hf gul tr

#print axioms rep_l2
#print axioms repBy_l2
#print axioms repByK_l2
#print axioms repByT_l2
#print axioms repIn_l2
#print axioms repInLS_l2
#print axioms repInCS_l2

end Link
end Formalization
