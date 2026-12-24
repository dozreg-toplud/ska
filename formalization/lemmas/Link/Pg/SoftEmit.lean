import lemmas.RunS.SoftKeeps
import lemmas.Link.MoldsGen
import lemmas.Link.Lib.All

/-!
# The callees of `+soft-emit`: the Lean side of their entries (track PG, run four)

* The mode of `gen` (`drop`) through the functions of the text of `+soft-emit` (Hoon 5439): the instances `KeepsDrop`
  that the tactic `l2_drops` of the link scripts looks for, from the theorems `KeepsCD` of
  `lemmas/RunS/SoftKeeps.lean` (no hypothesis on the state).  The generated instance (`keeps=True` of an entry,
  `unfold model; keeps_drop`) does not see through `monoTryCall` of `softTry` nor through the loops.
* `snoc_some_l2`: `+snoc` of a `(list (unit @uvre))` and a `[~ r]` written out, as the Nock of `+soft-try` (Hoon 5672,
  `(snoc (turn (flatten-need tem) some) `pre)`) leaves it: the item is the cell `[0 r]`, not the text `unitNoun A
  (some r)` that `snoc_l2` reads.  `listNoun_const_unit`: the list `(turn out |=(* ``zero))` of the same hop.
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Pill

variable {Map : Type → Type} [HoonMap Map]

instance keepsDrop_monoTryCall (ned : Need) (opt sub pes : Nat) :
    KeepsDrop (monoTryCall ned opt sub pes : CM Map Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.monoTryCall ned opt sub pes g r.1 r.2 h).2⟩

instance keepsDrop_softTry (src : Nat) (ned : Need) (pre f nxt : Nat) :
    KeepsDrop (softTry src ned pre f nxt : CM Map Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softTry src ned pre f nxt g r.1 r.2 h).2⟩

instance keepsDrop_reN (n : Nat) : KeepsDrop (reN n : CM Map (List Nat)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.reN n g r.1 r.2 h).2⟩

instance keepsDrop_softFlagLoop (f0 : Nat) (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat) :
    KeepsDrop (softFlagLoop f0 tops fla nxt : CM Map (Nat × Nat)) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softFlagLoop f0 tops fla nxt g r.1 r.2 h).2⟩

instance keepsDrop_softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : KeepsDrop (softFlag s ops tries ht lt fail : CM Map Nat) :=
  ⟨fun g r h => (SkaModel.RunSpec.KeepsCD.softFlag s ops tries ht lt fail g r.1 r.2 h).2⟩

/-- `+snoc` of a list of units and the unit `[~ b]` written as a cell. -/
theorem snoc_some_l2 (lib : Lib) (l : List (Option Nat)) (b : Nat) (gul : Noun) (tr : Trace) :
    minkR lib gul tr (C snoc.battery (C (C (listNoun (unitNoun A) l) (C (A 0) (A b))) layer2)) snoc.battery
      = some (Tone.zero (listNoun (unitNoun A) (l ++ [some b]))) :=
  snoc_l2 lib (unitNoun A) l (some b) gul tr

/-- The list of one `[~ z]` per item is the encoder of `map (fun _ => some z)` (Hoon 5679, `(turn out |=(* ``zero))`). -/
theorem listNoun_const_unit (z : Nat) (l : List Nat) :
    listNoun (fun _ => C (A 0) (A z)) l = listNoun (unitNoun A) (l.map fun _ => some z) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp only [listNoun, List.map_cons, unitNoun, ih]

#print axioms listNoun_const_unit
#print axioms keepsDrop_softTry
#print axioms keepsDrop_softFlag
#print axioms snoc_some_l2

end Link
end Formalization
