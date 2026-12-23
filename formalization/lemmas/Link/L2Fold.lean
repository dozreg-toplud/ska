import lemmas.Link.MoldsGen
import lemmas.Link.StdLib
import lemmas.Run.Model.Ska.CompLazyRun

/-!
# Fold lemmas of layer two: literal nouns of the IR back to the encoders (track PS, 2026-12-23)

The run of an arm of the door builds a pole, a jump or a block out of registers: the noun in the goal is a literal
(`C (C (A 7237475) (C (A h) (C (A t) (A d)))) (A 0)` for `[%con h t d]~`).  A callee of the door takes it as it is
(its `.call` theorem asks `x = blob.toNoun`, closed by `rfl`).  A link stated on an encoder does not: `weld_l2`
wants `listNoun f l`, a `put:by` on the blocks wants `Blob.toNoun b`.  The lemmas below fold the literal, each keyed
on something that only the folded value has:

* a pole or a terminator: on its tag (`pole_con_fold`, `termin_hop_fold`, ..);
* a list: on the encoder of its head (`listNoun_fold1 f`, `listNoun_foldc f`, with `f` GIVEN where they are named:
  `listNoun_fold1 Pole.toNoun`; with `f` open the left side would match any cell);
* a jump: on the encoder of its arguments (`jmp_fold`), or under the tag of its terminator where the arguments are
  none or one register (`hop_fold0`, `hop_fold1`: `C (A 0) (A t)` alone is any pair of atoms);
* a block: on the encoder of its terminator (`blob_fold_nn`, `blob_fold_np`, `blob_fold_pn`; `blob_fold` of
  `MoldsGen.lean` is the case of two lists that are not empty).

The empty list stays `A 0` (no fold can find it); `listNoun_nil` opens the encoder's side.

They are named in an entry's `extra` (the simp set of every step of the loop), not in the scripts' standing set: an
arm whose entry opens the encoders (`Pole.toNoun`, `listNoun` in its `extra`) must not get the folds too.  THE LIST
FOLDS LOOP where a mold of the arm opens `listNoun` (every `(list X)` whose item mold has a simp set does: `(list
soft-walk)` in `+soft-cons`; simp then ends at the recursion depth).  There the list stays open and the link is
taken in the open form: `weld_pole1` (a `+weld` with `[pole]~`), with the pole folded by its tag only.

Also here: the mode of `gen` through `crashM`, `+emir`, `+emit`, `+set-tag`, `+proxy` (`KeepsDrop`), which `l2_drops`
needs at the `gen` that a call of `+emit` returned (the second `+emit` of `+forl`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp

variable {Map : Type → Type} [HoonMap Map]

/-! ## The mode of `gen` -/

instance keepsDrop_crashM {α : Type} : KeepsDrop (crashM : CM Map α) :=
  ⟨fun g r h => by simp [crashM] at h⟩

instance keepsDrop_emir (o : Nat) (b : Blob) : KeepsDrop (emir o b : CM Map Unit) :=
  ⟨fun g r h => by
    simp only [emir, Option.some.injEq] at h
    subst h; dsimp only; split <;> rfl⟩

instance keepsDrop_emit (b : Blob) : KeepsDrop (emit b : CM Map Nat) := by
  unfold emit; keeps_drop

instance keepsDrop_setTag (o : Nat) (region : List Nat) : KeepsDrop (setTag o region : CM Map Unit) :=
  ⟨fun g r h => by
    simp only [setTag, Option.some.injEq] at h
    subst h; dsimp only; split <;> rfl⟩

instance keepsDrop_proxy (r o : Nat) : KeepsDrop (proxy r o : CM Map Nat) :=
  ⟨fun g x h => by
    unfold proxy at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨tag, _, rfl⟩ := h
      rfl⟩

/-! ## Lists -/

theorem listNoun_nil {α : Type} (f : α → Noun) : listNoun f [] = A 0 := rfl

/-- A list of one item (name it with its encoder: `listNoun_fold1 Pole.toNoun`). -/
theorem listNoun_fold1 {α : Type} (f : α → Noun) (x : α) : C (f x) (A 0) = listNoun f [x] := rfl

/-- An item before a folded list (name it with its encoder). -/
theorem listNoun_foldc {α : Type} (f : α → Noun) (x : α) (l : List α) :
    C (f x) (listNoun f l) = listNoun f (x :: l) := rfl

/-! ## Poles, by the tag -/

theorem pole_imm_fold (n : Noun) (d : Nat) : C (A 7171433) (C n (A d)) = (Pole.imm n d).toNoun := rfl
theorem pole_mov_fold (s d : Nat) : C (A 7761773) (C (A s) (A d)) = (Pole.mov s d).toNoun := rfl
theorem pole_inc_fold (s d : Nat) : C (A 6516329) (C (A s) (A d)) = (Pole.inc s d).toNoun := rfl
theorem pole_con_fold (h t d : Nat) : C (A 7237475) (C (A h) (C (A t) (A d))) = (Pole.con h t d).toNoun := rfl
theorem pole_hed_fold (s d : Nat) : C (A 6579560) (C (A s) (A d)) = (Pole.hed s d).toNoun := rfl
theorem pole_tal_fold (s d : Nat) : C (A 7102836) (C (A s) (A d)) = (Pole.tal s d).toNoun := rfl
theorem pole_cel_fold (p : Nat) : C (A 7103843) (A p) = (Pole.cel p).toNoun := rfl
theorem pole_lob_fold (p : Nat) : C (A 6451052) (A p) = (Pole.lob p).toNoun := rfl
theorem pole_equ_fold (l r : Nat) : C (A 7696741) (C (A l) (A r)) = (Pole.equ l r).toNoun := rfl

/-- **`+weld`** of poles with one pole, the second list in the OPEN form (`[pole]~` as the run builds it, the pole
folded by its tag): for an arm whose simp set opens `listNoun`. -/
theorem weld_pole1 (lib : Lib) (l : List Pole) (p : Pole) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (listNoun Pole.toNoun l) (C p.toNoun (A 0))) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ [p]))) :=
  weld_l2 lib Pole.toNoun l [p] c gul tr

/-! ## Jumps and terminators -/

/-- A jump whose arguments are a folded list. -/
theorem jmp_fold (a : List (Option Nat)) (t : Nat) : C (listNoun (unitNoun A) a) (A t) = Jmp.toNoun ⟨a, t⟩ := rfl

theorem termin_hop_fold (j : Jmp) : C (A 7368552) j.toNoun = (Termin.hop j).toNoun := rfl
theorem termin_clq_fold (s : Nat) (z o : Jmp) : C (A 7433315) (C (A s) (C z.toNoun o.toNoun)) = (Termin.clq s z o).toNoun := rfl
theorem termin_eqq_fold (l r : Nat) (z o : Jmp) :
    C (A 7434597) (C (A l) (C (A r) (C z.toNoun o.toNoun))) = (Termin.eqq l r z o).toNoun := rfl
theorem termin_brn_fold (s : Nat) (z o : Jmp) : C (A 7238242) (C (A s) (C z.toNoun o.toNoun)) = (Termin.brn s z o).toNoun := rfl
theorem termin_don_fold (s : Nat) : C (A 7237476) (A s) = (Termin.don s).toNoun := rfl

/-- `[%hop ~ t]`: a jump with no argument, under its tag. -/
theorem hop_fold0 (t : Nat) : C (A 7368552) (C (A 0) (A t)) = (Termin.hop ⟨[], t⟩).toNoun := rfl

/-- `[%hop [[~ r] ~] t]`: a jump with one register, under its tag. -/
theorem hop_fold1 (r t : Nat) : C (A 7368552) (C (C (C (A 0) (A r)) (A 0)) (A t)) = (Termin.hop ⟨[some r], t⟩).toNoun := rfl

/-- `[%clq s [~ z] [~ o]]`: the two jumps with no argument, under the tag. -/
theorem clq_fold0 (s z o : Nat) :
    C (A 7433315) (C (A s) (C (C (A 0) (A z)) (C (A 0) (A o)))) = (Termin.clq s ⟨[], z⟩ ⟨[], o⟩).toNoun := rfl

/-! ## Blocks, by the encoder of the terminator -/

/-- No parameter, no pole. -/
theorem blob_fold_nn (f : Termin) : C (A 0) (C (A 0) f.toNoun) = Blob.toNoun ⟨[], [], f⟩ := rfl

/-- No parameter. -/
theorem blob_fold_np (l : List Pole) (f : Termin) :
    C (A 0) (C (listNoun Pole.toNoun l) f.toNoun) = Blob.toNoun ⟨[], l, f⟩ := rfl

/-- No pole. -/
theorem blob_fold_pn (p : List Nat) (f : Termin) : C (listNoun A p) (C (A 0) f.toNoun) = Blob.toNoun ⟨p, [], f⟩ := rfl

/-- One parameter, no pole (`[[r ~] ~ fin]`: the block that two branches meet in). -/
theorem blob_fold_1n (r : Nat) (f : Termin) : C (C (A r) (A 0)) (C (A 0) f.toNoun) = Blob.toNoun ⟨[r], [], f⟩ := rfl

/-- One parameter. -/
theorem blob_fold_1p (r : Nat) (l : List Pole) (f : Termin) :
    C (C (A r) (A 0)) (C (listNoun Pole.toNoun l) f.toNoun) = Blob.toNoun ⟨[r], l, f⟩ := rfl

/-- The folds at work: the block `[~ [[%imm 0 r] ~] %hop [[~ r] ~] o]` of `+forl`, from its literal. -/
example (r o : Nat) :
    C (A 0) (C (C (C (A 7171433) (C (A 0) (A r))) (A 0)) (C (A 7368552) (C (C (C (A 0) (A r)) (A 0)) (A o))))
      = Blob.toNoun ⟨[], [Pole.imm (A 0) r], Termin.hop ⟨[some r], o⟩⟩ := by
  simp only [pole_imm_fold, hop_fold1, listNoun_fold1 Pole.toNoun, blob_fold_np]

/-- The same for `[%con h t d]~` before `+weld` (`+soft-cons`). -/
example (h t d : Nat) (l : List Pole) :
    C (listNoun Pole.toNoun l) (C (C (A 7237475) (C (A h) (C (A t) (A d)))) (A 0))
      = C (listNoun Pole.toNoun l) (listNoun Pole.toNoun [Pole.con h t d]) := by
  simp only [pole_con_fold, listNoun_fold1 Pole.toNoun]

end Link
end Formalization

#print axioms Formalization.Link.keepsDrop_emit
#print axioms Formalization.Link.keepsDrop_setTag
#print axioms Formalization.Link.keepsDrop_proxy
#print axioms Formalization.Link.blob_fold_np
#print axioms Formalization.Link.weld_pole1
