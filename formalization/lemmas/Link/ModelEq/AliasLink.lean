import lemmas.Link.ModelEq.AliasJoin
import lemmas.Link.ModelEq.MiddleLink
import lemmas.Link.Lib.All
import lemmas.Link.State.Inj

/-!
# `+alias`: what the entries of its bells name (track L2M, run four)

The twin of `+alias` (`lemmas/Link/ModelEq/AliasT.lean`) is on any treap `M`; the Nock run of its 20 bells is linked
at `Map := TreapMap mugF`, `M := FinMap` with the keys `csTKeyNat` (`enc = A`) and the keys of any noun.  This file
has the encoders of the molds that only `+alias` has (`info-reg`, its maps, the state `gen`) and the library links
in the form the run meets them.

```hoon
+$  info-reg
  $:  is-cell=$~(| ?)
      is-loob=$~(| ?)
      hed-of=(set @uvre)
      tel-of=(set @uvre)
      has-hed=(unit @uvre)
      has-tel=(unit @uvre)
      dec-of=(unit @uvre)
      has-imm=(unit *)
  ==
```
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill SkaModel.Comp SkaModel.Opt SkaModel.Ana SkaModel.Jug

/-! ## The mold `info-reg` -/

/-- The noun of an `info-reg`. -/
noncomputable def InfoRegT.toNoun (x : InfoRegT FinMap) : Noun :=
  C (flag x.isCell) (C (flag x.isLoob) (C (Treap.setNoun x.hedOf) (C (Treap.setNoun x.telOf)
    (C (unitNoun A x.hasHed) (C (unitNoun A x.hasTel) (C (unitNoun A x.decOf) (unitNoun (fun n => n) x.hasImm)))))))

/-- The encoder at the constructor (the only form a script opens). -/
theorem InfoRegT.toNoun_mk (c l : Bool) (h t : FinMap Nat Unit) (hh ht d : Option Nat) (i : Option Noun) :
    InfoRegT.toNoun ⟨c, l, h, t, hh, ht, d, i⟩ =
      C (flag c) (C (flag l) (C (Treap.setNoun h) (C (Treap.setNoun t)
        (C (unitNoun A hh) (C (unitNoun A ht) (C (unitNoun A d) (unitNoun (fun n => n) i))))))) := rfl

/-- The tuple read back as the encoding (the product of `join-reg`, of a lens). -/
theorem infoReg_fold (c l : Bool) (h t : FinMap Nat Unit) (hh ht d : Option Nat) (i : Option Noun) :
    C (flag c) (C (flag l) (C (Treap.setNoun h) (C (Treap.setNoun t)
        (C (unitNoun A hh) (C (unitNoun A ht) (C (unitNoun A d) (unitNoun (fun n => n) i))))))) =
      InfoRegT.toNoun ⟨c, l, h, t, hh, ht, d, i⟩ := rfl

/-- Every `info-reg` is a cell. -/
theorem InfoRegT.toNoun_wut (x : InfoRegT FinMap) : wut x.toNoun = A 0 := rfl

theorem InfoRegT.toNoun_ne_atom (x : InfoRegT FinMap) (a : Nat) : x.toNoun ≠ A a := by
  intro h; cases h

theorem InfoRegT.atom_ne_toNoun (x : InfoRegT FinMap) (a : Nat) : A a ≠ x.toNoun := by
  intro h; cases h

/-- `=(x y)` on two units of registers is the equation of the units. -/
theorem unitNoun_A_eq (o o' : Option Nat) : (unitNoun A o = unitNoun A o') = (o = o') := by
  apply propext
  constructor
  · intro h
    cases o <;> cases o' <;> first | rfl | (cases h; rfl) | cases h
  · intro h; rw [h]

/-- `=(x y)` on two units of nouns (`has-imm`). -/
theorem unitNoun_n_eq (o o' : Option Noun) :
    (unitNoun (fun n => n) o = unitNoun (fun n => n) o') = (o = o') := by
  apply propext
  constructor
  · intro h
    cases o <;> cases o' <;> first | rfl | (cases h; rfl) | cases h
  · intro h; rw [h]

/-- The noun of the empty set of the driver. -/
theorem setNoun_empty_fin : Treap.setNoun (Treap.empty : FinMap Nat Unit) = A 0 := by
  have h := (fs_nil_iff (Treap.empty : FinMap Nat Unit)).2 (by
    cases e : Treap.tap (Treap.empty : FinMap Nat Unit) with
    | nil => rfl
    | cons p l =>
      exfalso
      obtain ⟨k, u⟩ := p
      have hm : (k, u) ∈ Treap.tap (Treap.empty : FinMap Nat Unit) := by rw [e]; exact List.mem_cons_self
      rw [Treap.mem_tap, Treap.get_empty] at hm
      cases hm)
  exact h

/-- The bunt `*info-reg`. -/
theorem InfoRegT.toNoun_bunt :
    (InfoRegT.bunt : InfoRegT FinMap).toNoun = C (A 1) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))) := by
  show C (flag false) (C (flag false) (C (Treap.setNoun (Treap.empty : FinMap Nat Unit))
    (C (Treap.setNoun (Treap.empty : FinMap Nat Unit)) _))) = _
  rw [setNoun_empty_fin]
  rfl

/-- The constant `*info-reg` of the pill is the encoding of the twin's bunt. -/
theorem infoReg_bunt_noun : Pill.nh86c30d8496d7 = (InfoRegT.bunt : InfoRegT FinMap).toNoun := by
  rw [InfoRegT.toNoun_bunt]; rfl

/-- A fold of a total step, as the links of the folds ask for it (`roll_l2`: `foldlM` of the gate's model). -/
theorem foldlM_pureL {α σ : Type} (f : α → σ → σ) : ∀ (L : List α) (s : σ),
    L.foldlM (fun s p => some (f p s)) s = some (L.foldl (fun s p => f p s) s)
  | [], _ => rfl
  | x :: L, s => by
    rw [List.foldlM_cons, List.foldl_cons]
    exact foldlM_pureL f L (f x s)

/-- **`+roll` with a total gate**: the product is the model's `foldl`.  (`roll_l2` asks for `foldlM` of the gate's
model as its first side condition, before the rewrite has fixed the list: with a total gate there is no hypothesis
to give it.) -/
theorem rollT_l2 (lib : Lib) {α σ : Type} (pn : α → Noun) (toN : σ → Noun) (f : α → σ → σ)
    {L : List α} {s : σ} {xl x bp e bc c : Noun}
    (hl : xl = listNoun pn L) (hx : x = toN s)
    (hf : ∀ p ∈ L, ∀ s, ∀ (gul : Noun) (tr : Trace),
      minkR lib gul tr (C bp (C (C (pn p) (toN s)) bc)) bp = some (Tone.zero (toN (f p s))))
    (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C roll.battery (C (C xl (C bp (C (C e x) bc))) c)) roll.battery
      = some (Tone.zero (toN (L.foldl (fun s p => f p s) s))) :=
  roll_l2 lib pn toN (fun p s => some (f p s)) (fun _ => True) (foldlM_pureL f L s) hl hx trivial
    (fun _ _ _ _ _ => trivial)
    (fun p hp s s' _ h gul tr => by
      have e : f p s = s' := Option.some.inj h
      rw [← e]
      exact hf p hp s gul tr) gul tr

/-- **`+lent`** of a list whose first cell the run has opened. -/
theorem lentCons_l2 (lib : Lib) {α : Type} (f : α → Noun) (x : Noun) (t : List α) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C lent.battery (C (C x (listNoun f t)) c)) lent.battery
      = some (Tone.zero (A (t.length + 1))) := by
  have e : ∀ l : List α, listNoun (fun n : Noun => n) (l.map f) = listNoun f l := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, listNoun, ih]
  have h := lent_l2 lib (fun n : Noun => n) (x :: t.map f) c gul tr
  simp only [listNoun, e, List.length_cons, List.length_map] at h
  exact h

/-- `have` of `param-info`: `(murn ins same)`, under a name of its own (an equation `List.filterMap id ins = l` in the
context of a script is rewritten by `simp` into a statement about the members). -/
def haveOf {α : Type} (ins : List (Option α)) : List α := ins.filterMap id

theorem haveOf_eq {α : Type} (ins : List (Option α)) : List.filterMap id ins = haveOf ins := rfl

/-! ## A tuple built field by field

The product of `join-reg` is a tuple of eight fields, each with tests of its own: run as one goal the cases of
the fields multiply (the script timed out).  The run of a `cons` is split into the runs of its two parts. -/

/-- The run of `[p q]` from the runs of `p` and `q`. -/
theorem tbind_pair_of {x y : Option Tone} {a b : Noun} (h1 : x = some (Tone.zero a)) (h2 : y = some (Tone.zero b)) :
    (tbind x fun a => tbind y fun b => some (Tone.zero (C a b))) = some (Tone.zero (C a b)) := by
  subst h1 h2; rfl

/-! ## The library links in the form of the run -/

/-- **`+int:in`** on two sets of registers: the twin's `intIn`. -/
theorem intInA_l2 (lib : Lib) (a b : FinMap Nat Unit) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C in.int.battery (C (Treap.setNoun b) (C in.battery (C (Treap.setNoun a) layer2))))
      in.int.battery = some (Tone.zero (Treap.setNoun (intIn a b))) :=
  intInT_l2 lib a b (intIn a b) gul tr (has_intIn a b)

/-- **`+del:ju`** on a jug of blocks (`rev.gen`), the key and the member written as the run has them. -/
theorem delJuA_l2 (lib : Lib) (a : FinMap Nat (FinMap Nat Unit)) (k v : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C ju.del.battery (C (C (A k) (A v)) (C ju.battery (C (jugN a) layer2)))) ju.del.battery
      = some (Tone.zero (jugN (delJuB a k v))) :=
  delJuT_l2 lib a k v gul tr

end Link
end Formalization

#print axioms Formalization.Link.delJuA_l2
#print axioms Formalization.Link.InfoRegT.toNoun_bunt
#print axioms Formalization.Link.intInA_l2
#print axioms Formalization.Link.tbind_pair_of
#print axioms Formalization.Link.unitNoun_n_eq
#print axioms Formalization.Link.infoReg_bunt_noun
#print axioms Formalization.Link.foldlM_pureL
#print axioms Formalization.Link.rollT_l2
