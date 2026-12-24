import lemmas.Link.Mold.IntBy
import lemmas.Link.Pg.JugN

/-!
# `+dif-ju` (helper k19)

Hoon 1080: a wet curried gate, as `+uni-ju` (track PG, `lemmas/Link/Pg/JugN.lean`).  `(~(dif by a) b)` is the start,
the fold runs over `i = (~(int by b) a)` (the entries of `a` at the keys of `b`) and writes `(~(dif in q) r)` where it
is not `~`.  The model `Jug.difJu` (track ST) folds over ALL entries of `a` and leaves out those whose key `b` does not
have: `difJu_fold` says that the two folds end in the same jug.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Ana Compiler Hoon Pill SkaModel.Jug

/-- **The gate of `+dif-ju`'s `rep:by`** (Hoon 1088..1092). -/
noncomputable def difJuStepN (p : Noun) (q : FinMap Noun Unit) (acc b : JugN) : JugN :=
  if (Treap.tap (Treap.dif q (getJu b p))).isEmpty = true then acc else Treap.put acc p (Treap.dif q (getJu b p))

theorem difJuStepN_eq {b acc : JugN} {p : Noun × FinMap Noun Unit} (h : (Treap.get b p.1).isSome = true) :
    difJuStepN p.1 p.2 acc b = difStep b acc p := by
  obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h
  simp [difJuStepN, difStep, getJu, hr]

theorem difJuStepN_foldlM (b : JugN) : ∀ (l : List (Noun × FinMap Noun Unit)) (c : JugN),
    (∀ p ∈ l, (Treap.get b p.1).isSome = true) →
    l.foldlM (fun s p => some (difJuStepN p.1 p.2 s b)) c = some (l.foldl (difStep b) c)
  | [], _, _ => rfl
  | p :: l, c, h => by
    rw [List.foldlM_cons, List.foldl_cons, difJuStepN_eq (h p List.mem_cons_self)]
    exact difJuStepN_foldlM b l _ (fun q hq => h q (List.mem_cons_of_mem _ hq))

/-- **`Jug.difJu` is the fold of the gate** over the entries of `(~(int by b) a)`. -/
theorem difJu_fold (a b : JugN) :
    (Treap.rap (intN b a)).foldlM (fun s p => some (difJuStepN p.1 p.2 s b)) (Treap.dif a b) = some (difJu a b) := by
  have hi : ∀ p ∈ Treap.rap (intN b a), (Treap.get b p.1).isSome = true ∧ Treap.get a p.1 = some p.2 := fun p hp => by
    have h := (Treap.mem_rap (intN b a) p.1 p.2).mp hp
    rw [get_intN] at h
    split at h
    · rename_i hb; exact ⟨hb, h⟩
    · cases h
  rw [difJuStepN_foldlM b _ _ (fun p hp => (hi p hp).1), difJu_eq, Option.some.injEq]
  apply Treap.ext
  intro k
  have hall : ∀ p ∈ Treap.rap a, Treap.get a p.1 = some p.2 := fun p hp => (Treap.mem_rap a p.1 p.2).mp hp
  by_cases hact : ∃ p ∈ Treap.rap a, ActAt b k p
  · have hact' : ∃ p ∈ Treap.rap (intN b a), ActAt b k p := by
      obtain ⟨p, hp, hk, r, hr, hE⟩ := hact
      refine ⟨p, (Treap.mem_rap (intN b a) p.1 p.2).mpr ?_, hk, r, hr, hE⟩
      rw [get_intN, hk, hr, ← hk]
      exact hall p hp
    obtain ⟨r, s, h1, h2, -, h3⟩ := get_difFold_act a b k _ (Treap.dif a b) hall hact
    obtain ⟨r', s', h1', h2', -, h3'⟩ := get_difFold_act a b k _ (Treap.dif a b) (fun p hp => (hi p hp).2) hact'
    rw [h1] at h1'; cases h1'
    rw [h2] at h2'; cases h2'
    rw [h3, h3']
  · rw [get_difFold_none b k _ _ (fun p hp h => hact ⟨p, hp, h⟩),
      get_difFold_none b k _ _ (fun p hp h => hact ⟨p, (Treap.mem_rap a p.1 p.2).mpr (hi p hp).2, h⟩)]

/-- Where `(~(int by b) a)` is `~`, `+dif-ju` is `(~(dif by a) b)`. -/
theorem difJu_zero (a b : JugN) (h : Treap.toNoun Treap.setNoun (intN b a) = A 0) : difJu a b = Treap.dif a b := by
  have hf := difJu_fold a b
  rw [jugNoun_zero (intN b a) h] at hf
  exact (Option.some.inj hf).symm

/-- `=(~ s)` on the noun of a set. -/
theorem nil_eq_setNoun {κ : Type} [DecidableEq κ] [TKey κ] (s : FinMap κ Unit) :
    (A 0 = Treap.setNoun s) = ((Treap.tap s).isEmpty = true) :=
  propext (eq_comm.trans (fs_nil_iff s))

/-- **`+dif:in`** on sets of nouns, in the words of the class. -/
theorem difInN_l2 (lib : Lib) (a b : FinMap Noun Unit) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.dif.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.dif.battery = some (Tone.zero (Treap.setNoun (Treap.dif a b))) := difInT_l2 lib a b gul tr

end Link
end Formalization

#print axioms Formalization.Link.difJu_fold
#print axioms Formalization.Link.difJu_zero
