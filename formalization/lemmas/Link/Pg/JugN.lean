import lemmas.Link.Drv.JugD
import lemmas.Link.State.JugLaws
import lemmas.Link.Lib.MapOps
import lemmas.Link.Lib.TSet
import lemmas.Link.Lib.JugOps

/-!
# The library links at a treap keyed by nouns (track PG, run three)

The links of track LIB at a map of the driver are stated at `TKey.enc k` for a key `k` of any key type
(`getJuT_l2`, `putByT_l2`), and `uniInT_l2` takes the union as any set `u` with the members of the two.  At the key
type `Noun` the noun of a key is the key itself, so in a run the key stands bare and the rewrite does not find
`TKey.enc`.  Here the three links of the gate of `+uni-ju` (Hoon 1077: `(~(put by a) p (~(uni in (~(get ju a) p))
q))`) in the words of the run, with the model's functions (`Jug.getJu`, `Jug.uniIn`) on the right, and the shape of
the noun of a map (`treapNoun_cases`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill SkaModel.Jug

/-- **`+get:ju`** on a jug keyed by nouns: the set under the key, `~` where there is none. -/
theorem getJuPg_l2 (lib : Lib) (m : FinMap Noun (FinMap Noun Unit)) (k B gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.get.battery (C k (C B (C (Treap.toNoun Treap.setNoun m) layer2)))) ju.get.battery
      = some (Tone.zero (Treap.setNoun (getJu m k))) :=
  (getJuT_l2 lib Treap.setNoun m k B gul tr).trans (by rw [getJuT_set m k]; rfl)

/-- **`+uni:in`** on sets of nouns, with the model's `uniIn`. -/
theorem uniInN_l2 (lib : Lib) (a b : FinMap Noun Unit) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.uni.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.uni.battery = some (Tone.zero (Treap.setNoun (uniIn a b))) :=
  uniInT_l2 lib a b (uniIn a b) gul tr (fun k => by
    have h := get_uniIn a b k
    simp only [Treap.has]
    cases ha : Treap.get a k <;> cases hb : Treap.get b k <;> cases hu : Treap.get (uniIn a b) k <;> simp_all)

/-- **`+put:by`** on a map keyed by nouns. -/
theorem putByN_l2 (lib : Lib) {ν : Type} (f : ν → Noun) (m : FinMap Noun ν) (k : Noun) (v : ν) (gul : Noun)
    (tr : Trace) :
    minkR lib gul tr (C by.put.battery (C (C k (f v)) (C by.battery (C (Treap.toNoun f m) layer2)))) by.put.battery
      = some (Tone.zero (Treap.toNoun f (Treap.put m k v))) :=
  putByT_l2 lib f m k v gul tr

/-- **The noun of a map of the driver is `~` or a node `[[p q] l r]`.**  The wet gate of `+uni-ju` builds the bunt
of its sample from `n.b` (`p=_?>(?=(^ b) p.n.b)`), so its Nock reads slots 4 and 5 of the jug's noun. -/
theorem treapNoun_cases {κ ν : Type} [DecidableEq κ] [TKey κ] (f : ν → Noun) (m : FinMap κ ν) :
    Treap.toNoun f m = A 0 ∨ ∃ p q l r, Treap.toNoun f m = C (C p q) (C l r) := by
  have hm : IsMap mugF (Treap.toNoun f m) := FinMap.isMap_toNoun f m
  generalize Treap.toNoun f m = x at hm
  cases hm with
  | nil => exact Or.inl rfl
  | node _ _ _ _ => exact Or.inr ⟨_, _, _, _, rfl⟩

/-- A fact kept out of the reach of `simp [*]` (the run's simp set takes every hypothesis as a rewrite rule: the
equation "this node is the noun of `b`" would turn the node back into the noun), still found by `assumption`. -/
def PgKept (p : Prop) : Prop := p

#print axioms treapNoun_cases
#print axioms getJuPg_l2
#print axioms uniInN_l2
#print axioms putByN_l2

end Link
end Formalization
