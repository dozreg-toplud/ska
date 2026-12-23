import lemmas.Link.Lib.LSet
import lemmas.Link.Lib.By
import lemmas.Hoon.UniIn
import lemmas.Hoon.SetFolds

/-!
# Library links: the arms of `in` on a set of atoms, GENERIC in the set type (track LIB, run two)

The class `HoonSet` (the sets of atoms of the compiler model) has no law tying `toNoun` to `toList`.  `CanonSet`
is that law as a class of its own, with theorems as instances: the noun of a set is a set of the pill
(`IsSet mugF`), its members are those of `toList`, and its pre-order is `toList`.  Its two instances are the
look sets `LS` (track SET: `ls_isSet`, `ls_has`, `ls_preorder`) and `CSet` (run one).  A set noun of the pill is
fixed by its members (`isSet_ext`, `lemmas/Hoon/Canon.lean`), so a link of an arm of `in` needs only: the
November lemma (the Hoon's result is a set with these members) and the membership law of the model's own
operation (`canon_eq`).  One proof per arm, every instance.

* `uniIn_l2`: `+uni:in`, the model's `HoonSet.uni`.
* `runIn_l2`: `+run:in` with a gate on atoms, the model's `setRun F` (`lemmas/Run/Model/Ska/CompModel.lean`).
  The gate's own link is a hypothesis asked ONLY AT THE MEMBERS (the gate of `+from-sure` is
  `|=(x=@ (peg axe x))`, which crashes at 0).  The loop for such a gate (`run_in_loop_on`, `run_in_gate_on`) is
  a PORT of the dead `lemmas/Compiler/CompSet.lean` (lines 187 to 227, the text unchanged).
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Ana

/-- A set type of the compiler model whose noun is the pill's canonical treap of its members. -/
class CanonSet (S : Type) [HoonSet S] : Prop where
  set (s : S) : IsSet mugF (HoonSet.toNoun s)
  mem (s : S) (kn : Noun) : Has (HoonSet.toNoun s) kn ↔ ∃ k, k ∈ HoonSet.toList s ∧ kn = A k
  pre (s : S) : Hoon.preorder (HoonSet.toNoun s) = (HoonSet.toList s).map A

instance canonLS : CanonSet LS := ⟨ls_isSet, ls_has, ls_preorder⟩
instance canonCS : CanonSet CSet := ⟨cs_isSet, cs_has, cs_preorder⟩

/-- **The canonical form**: a set of the pill with the members of `s` IS the noun of `s`. -/
theorem canon_eq {S : Type} [HoonSet S] [CanonSet S] {out : Noun} (s : S) (hs : IsSet mugF out)
    (hh : ∀ kn, Has out kn ↔ ∃ k, k ∈ HoonSet.toList s ∧ kn = A k) : out = HoonSet.toNoun s :=
  isSet_ext hs (CanonSet.set s) (fun kn => by rw [hh, CanonSet.mem])

/-! ## `+uni:in` -/

/-- **`+uni:in`** on two sets of atoms: the model's union. -/
theorem uniIn_l2 (lib : Lib) {S : Type} [HoonSet S] [CanonSet S] (a b : S) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.uni.battery (C (HoonSet.toNoun b) (C in.battery (C (HoonSet.toNoun a) layer2))))
      in.uni.battery = some (Tone.zero (HoonSet.toNoun (HoonSet.uni a b))) := by
  obtain ⟨out, he, hs, hh⟩ := uni_in (mug := mugF) layer2 gorIn_morIn_layer2 _ _ (CanonSet.set a)
    (CanonSet.set b)
  have e : out = HoonSet.toNoun (HoonSet.uni a b) := canon_eq _ hs (fun kn => by
    rw [hh, CanonSet.mem, CanonSet.mem]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
      · exact ⟨k, (HoonSet.mem_uni a b k).2 (Or.inl hk), rfl⟩
      · exact ⟨k, (HoonSet.mem_uni a b k).2 (Or.inr hk), rfl⟩
    · rintro ⟨k, hk, rfl⟩
      rcases (HoonSet.mem_uni a b k).1 hk with h | h
      · exact Or.inl ⟨k, h, rfl⟩
      · exact Or.inr ⟨k, h, rfl⟩)
  subst e
  exact minkR_of_nock lib gul tr he

/-! ## `+run:in` with a gate known on the members -/

theorem run_in_loop_on {mug : Noun → Nat} (ctx : Noun) (hc : InIn mug ctx) (fp fs fc : Noun)
    (f : Noun → Noun) :
    ∀ (a : Noun), Tree a → (∀ x ∈ Hoon.preorder a, nock (C fp (C x fc)) fp = some (f x)) →
    ∀ (c out : Noun), runInF mug f a c = some out →
      nock (C in.run.loop (C c (C in.run.battery (C (C fp (C fs fc)) (C in.battery (C a ctx))))))
        in.run.loop = some out := by
  obtain ⟨hin, hgo, hmo⟩ := hc
  have hput := put_in_gate (mug := mug) ctx ⟨hgo, hmo⟩
  intro a ha
  induction ha with
  | nil =>
    intro _ c out h
    simp only [runInF, Option.some.injEq] at h
    subst h
    nock_open in.run.loop
    simp [nock_exec]
  | @node n l r _ _ ihl ihr =>
    intro hg c out h
    have hn := hg n (by simp [Hoon.preorder])
    simp only [runInF] at h
    cases e1 : putInF mug (f n) c with
    | none => simp [e1] at h
    | some c1 =>
      cases e2 : runInF mug f l c1 with
      | none => simp [e1, e2] at h
      | some c2 =>
        simp only [e1, e2] at h
        have hl := ihl (fun x hx => hg x (by simp [Hoon.preorder, hx])) c1 c2 e2
        have hr := ihr (fun x hx => hg x (by simp [Hoon.preorder, hx])) c2 out h
        have hp := hput _ _ _ e1
        nock_open in.run.loop
        simp [nock_exec, in_arm, put_in_arm, hin, hp, hn, hl, hr]

theorem run_in_gate_on {mug : Noun → Nat} (ctx : Noun) (hc : InIn mug ctx) (fp fs fc : Noun)
    (f : Noun → Noun) (a : Noun) (ha : Tree a)
    (hf : ∀ x ∈ Hoon.preorder a, nock (C fp (C x fc)) fp = some (f x)) (out : Noun)
    (h : runInF mug f a (A 0) = some out) :
    nock (C in.run.battery (C (C fp (C fs fc)) (C in.battery (C a ctx)))) in.run.battery
      = some out := by
  nock_open in.run.battery
  simp only [nock_exec, run_in_loop_on ctx hc fp fs fc f a ha hf (A 0) out h]

/-- The members of `setRun f s`, in any order of the fold. -/
theorem mem_setRun_l {S : Type} [HoonSet S] (f : Nat → Nat) (s : S) (x : Nat) :
    x ∈ HoonSet.toList (setRun f s) ↔ ∃ y ∈ HoonSet.toList s, x = f y := by
  unfold setRun
  generalize HoonSet.toList s = l
  induction l with
  | nil => simp [HoonSet.mem_empty]
  | cons y l ih =>
    rw [List.foldr_cons, HoonSet.mem_put, ih]
    constructor
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact ⟨y, List.mem_cons_self, rfl⟩
      · exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact Or.inl rfl
      · exact Or.inr ⟨z, hz, rfl⟩

/-- The gate of `+run:in` on nouns, from a function on atoms. -/
def natLift (f : Nat → Nat) : Noun → Noun
  | Noun.atom y => A (f y)
  | _ => A 0

/-- `+run:in`'s model from `~` on the noun of a set is the noun of `setRun`. -/
theorem runInF_canon {S : Type} [HoonSet S] [CanonSet S] (f : Nat → Nat) (s : S) :
    runInF mugF (natLift f) (HoonSet.toNoun s) (A 0) = some (HoonSet.toNoun (setRun f s)) := by
  obtain ⟨out, h, hs, hh⟩ := runInF_spec (mug := mugF) (natLift f) (Tree.of_isSet (CanonSet.set s)) (A 0) (by
    unfold IsSet; exact IsMap.nil)
  rw [h, canon_eq (setRun f s) hs]
  intro k
  rw [hh, CanonSet.pre]
  constructor
  · rintro (hk | ⟨y, hy, rfl⟩)
    · exact absurd hk not_has_atom
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      exact ⟨f z, (mem_setRun_l f s _).2 ⟨z, hz, rfl⟩, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz, rfl⟩ := (mem_setRun_l f s x).1 hx
    exact Or.inr ⟨A z, List.mem_map.2 ⟨z, hz, rfl⟩, rfl⟩

/-- **`+run:in`** on a set of atoms with a gate whose model on atoms is `F`, linked at the members: the
model's `setRun F`. -/
theorem runIn_l2 (lib : Lib) {S : Type} [HoonSet S] [CanonSet S] (F : Nat → Nat) {s : S}
    {mn bp bs bc : Noun} (hm : mn = HoonSet.toNoun s)
    (hf : ∀ x ∈ HoonSet.toList s, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (A x) bc)) bp = some (Tone.zero (A (F x))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.run.battery (C (C bp (C bs bc)) (C in.battery (C mn layer2)))) in.run.battery
      = some (Tone.zero (HoonSet.toNoun (setRun F s))) := by
  subst hm
  apply minkR_of_nock
  refine run_in_gate_on layer2 ⟨in.arm_at, gorIn_morIn_layer2⟩ bp bs bc (natLift F) _
    (Tree.of_isSet (CanonSet.set s)) ?_ _ (runInF_canon F s)
  intro x hx
  rw [CanonSet.pre] at hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  exact nock_of_minkR (hf k hk (A 0) [])

#print axioms canon_eq
#print axioms uniIn_l2
#print axioms runIn_l2

end Link
end Formalization
