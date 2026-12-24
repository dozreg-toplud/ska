import lemmas.Link.Mold.EachImm
import lemmas.Link.Mold.Soft
import lemmas.Link.Lib.Higher
import lemmas.Link.MoldsGen
import lemmas.Run.Model.Ska.CollapseSpecSoft

/-!
# `+crash-need` (helper k19): the `+murn` that fills the registers of the need

Hoon 6183: `%+  murn  (flatten-need ned)  |=  x=@uvre  ?:  &(?=(%| -.atom) =(x p.atom))  ~  `[%imm 0 x]`.  The gate is no
bell: its Nock is run where the link is used (`hf`).  The context of the gate (`[sof <gate of +crash-need>]`) is written
out as far as the gate reads it, so that the rewrite fixes the register `p`.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon Pill

theorem fill_filter (p : Nat) : ∀ L : List Nat,
    (L.filter (· != p)).map (fun x => Pole.imm (A 0) x) = L.filterMap (fun x => if x = p then none else some (Pole.imm (A 0) x))
  | [] => rfl
  | x :: L => by
    have ih := fill_filter p L
    by_cases h : x = p <;> simp [h, ← ih]

/-- The fill where the atom is in the register `p`: `p` itself is not filled. -/
theorem fillReg_l2 (lib : Lib) (L : List Nat) (p : Nat) {fp fs sof f o r d : Noun}
    (hf : ∀ (x : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C (A x) (C sof (C f (C (C o (C (C (A 1) (A p)) r)) d))))) fp
      = some (Tone.zero (unitNoun Pole.toNoun (if x = p then none else some (Pole.imm (A 0) x))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun A L) (C fp (C fs (C sof (C f (C (C o (C (C (A 1) (A p)) r)) d)))))) layer2))
      murn.battery = some (Tone.zero (listNoun Pole.toNoun ((L.filter (· != p)).map fun x => Pole.imm (A 0) x))) := by
  rw [fill_filter]
  exact murn_l2 lib A Pole.toNoun _ rfl (fun x _ => hf x) gul tr

/-- The fill where the atom is an immediate: every register of the need. -/
theorem fillImm_l2 (lib : Lib) (L : List Nat) {fp fs sof f o i r d : Noun}
    (hf : ∀ (x : Nat) (gul : Noun) (tr : Trace), minkR lib gul tr (C fp (C (A x) (C sof (C f (C (C o (C (C (A 0) i) r)) d))))) fp
      = some (Tone.zero (unitNoun Pole.toNoun (some (Pole.imm (A 0) x))))) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C murn.battery (C (C (listNoun A L) (C fp (C fs (C sof (C f (C (C o (C (C (A 0) i) r)) d)))))) layer2))
      murn.battery = some (Tone.zero (listNoun Pole.toNoun (L.map fun x => Pole.imm (A 0) x))) := by
  have h : L.map (fun x => Pole.imm (A 0) x) = L.filterMap (fun x => some (Pole.imm (A 0) x)) := by
    rw [List.filterMap_eq_map']
  rw [h]
  exact murn_l2 lib A Pole.toNoun _ rfl (fun x _ => hf x) gul tr

end Link
end Formalization
