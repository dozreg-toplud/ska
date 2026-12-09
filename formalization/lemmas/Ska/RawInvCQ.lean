import lemmas.Ska.Trip
import lemmas.Ska.RawInvAT
import lemmas.Ska.CompSimBody
import lemmas.Ska.ArmWalk

/-!
# Steps that make no label: `QM`

README Gaps 14 (b), track D.  `QM m`: every run of `m` is `Quiet` (track C,
`CompDown.lean`: it grows the state and makes no label, so the blocks keep
their parameters and ends and no block is added).  Kept by `pure`, `bind`,
`if`, `re`, `+add-ops`, `+set-tag`, `+copy-tag`, `+proxy`, `get`,
`getCond`, `liftO`.  The arms are instances (`qm_quietSteps`, track M16) of the
walks of `Ska/ArmWalkNeed.lean` and `Ska/ArmWalk.lean`, as are those of
`CompSimBody.lean` (`SimM`): the needs (`+split-sure`, `+sure-require-look`,
`+crash-need`, the loops of `+mede` and `+kern-need`), the walks over lazy
needs (`splitLoop`, `intoLoopL`, `copyLazyL`, `walkLazy`), the gate of
`+collapse-lazy-atom`, `+kern` and `+lazy-shut`.  None of them emits a block: the arms that do (`+split`,
`+copy`, `+kerf`, ...) are in `RawInvCAT.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

omit [HoonMapKeys Map] in
/-- **Every run of `m` makes no label**: a relation instance of `Raw.Trip` at `Quiet` (track M41; a structure
before, so that `intro` does not open it, which `Trip` is), so its combinator laws are `Trip`'s. -/
abbrev QM {α : Type} (m : CM Map α) : Prop :=
  Raw.Trip id (fun _ => True) (fun g g' : Gen Map => Quiet g g') (fun _ => True) m (fun _ _ => True)

omit [HoonMapKeys Map] in
theorem QM.q {α : Type} {m : CM Map α} (h : QM m) : ∀ g x g', m g = some (x, g') → Quiet g g' := Raw.Trip.rel h

/-- A step that changes neither the blocks nor `bo` nor `drop`. -/
theorem quiet_same {g g' : Gen Map} (hb : g'.blocks = g.blocks) (hbo : g'.bo = g.bo) (hd : g'.drop = g.drop) :
    Quiet g g' :=
  ⟨⟨Nat.le_of_eq hbo.symm, hd, fun _ b _ h => ⟨b, by rw [hb]; exact h, rfl, rfl⟩,
    fun _ b h => Or.inl ⟨b, by rw [← hb]; exact h, rfl, rfl⟩⟩, hbo⟩

namespace QM

theorem pure' {α : Type} (a : α) : QM (pure a : CM Map α) := Raw.Trip.pure' Quiet.refl fun _ _ => trivial

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : QM m) (hf : ∀ a, QM (f a)) :
    QM (m >>= f) := Raw.Trip.bind' (fun _ _ _ a b => a.trans b) hm hf

theorem fail {α : Type} : QM (fun _ => Option.none : CM Map α) := Raw.Trip.fail

theorem crash {α : Type} : QM (crashM : CM Map α) := fail

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : QM a) (hb : QM b) :
    QM (if c then a else b) := Raw.Trip.ite' c ha hb

theorem re' : QM (re : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by rw [re_apply] at h; cases h; exact quiet_re g

theorem freshId' : QM (freshId : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; exact quiet_same rfl rfl rfl

theorem idM' : QM (idM : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; exact quiet_same rfl rfl rfl

theorem get' : QM (get : CM Map (Gen Map)) := Raw.Trip.ofSame Quiet.refl fun g x g' h => by rw [get_apply] at h; cases h; rfl

theorem getCond' : QM (getCond : CM Map (Map (Nat × List Nat))) := Raw.Trip.ofSame Quiet.refl fun g x g' h => by cases h; rfl

theorem addOps' (o : Nat) (ops : List Pole) : QM (addOps o ops : CM Map Unit) := Raw.Trip.ofRel fun _ _ _ h => quiet_addOps h

theorem setTag' (o : Nat) (region : List Nat) : QM (setTag o region : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    cases h
    split
    · exact Quiet.refl g
    · exact quiet_same rfl rfl rfl

theorem copyTag' (frm : Nat) (tos : List Nat) : QM (copyTag frm tos : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold copyTag at h
    split at h
    · cases h; exact Quiet.refl g
    · obtain ⟨rg, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact quiet_same rfl rfl rfl

theorem proxy' (r o : Nat) : QM (proxy r o : CM Map Nat) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold proxy at h
    simp only at h
    split at h
    · cases h; exact quiet_same rfl rfl rfl
    · obtain ⟨tag, _, e⟩ := Option.map_eq_some_iff.mp h
      cases e; exact quiet_same rfl rfl rfl

theorem liftO' {α : Type} (x : Option α) : QM (liftO x : CM Map α) :=
  Raw.Trip.ofSame Quiet.refl fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem lift' {α : Type} (x : Option α) : QM ((fun g => x.map fun a => (a, g)) : CM Map α) :=
  Raw.Trip.ofSame Quiet.refl fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem foldl' {α β : Type} (f : CM Map α → β → CM Map α) (hf : ∀ acc b, QM acc → QM (f acc b)) :
    ∀ (l : List β) (acc : CM Map α), QM acc → QM (l.foldl f acc) := Raw.Trip.foldl' f hf

end QM

/-- One step of the tactic `qmb`. -/
macro "qmb_step" : tactic => `(tactic| first
  | exact QM.pure' _ | exact QM.re' | exact QM.freshId' | exact QM.idM' | exact QM.get'
  | exact QM.getCond' | exact QM.addOps' _ _ | exact QM.setTag' _ _
  | exact QM.copyTag' _ _ | exact QM.proxy' _ _
  | exact QM.fail | exact QM.crash | exact QM.liftO' _ | exact QM.lift' _
  | apply QM.bind' | apply QM.ite' | split | intro _)

/-- Prove `QM` of a computation built from the primitives. -/
macro "qmb" : tactic => `(tactic| repeat qmb_step)

/-! ## The arms: instances of the walks of `Ska/ArmWalk.lean` (track M16) -/

/-- **`QM` has the laws of the need loops** (`QuietSteps`): the walks of `Ska/ArmWalkNeed.lean` and
`Ska/ArmWalk.lean` give its arms. -/
theorem qm_quietSteps : QuietSteps (Map := Map) (fun _ _ m => QM m) where
  pure := fun a => QM.pure' a
  bind := fun hm hf => QM.bind' hm hf
  fail := QM.fail
  re := QM.re'
  addOps := fun ops _ => QM.addOps' _ ops

theorem qm_splitSure (sur : Sure S) (o : Nat) : QM (splitSure sur o : CM Map (Sure S × Sure S)) :=
  qs_splitSure (E := fun _ => True) qm_quietSteps sur trivial

theorem qm_sureRequireLook (sur : Sure S) : QM (sureRequireLook sur : CM Map Need) :=
  qs_sureRequireLook (E := fun _ => True) qm_quietSteps sur

theorem qm_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : QM (crashNeed o atom ned : CM Map Unit) :=
  qs_crashNeed (E := fun _ => True) qm_quietSteps atom ned trivial

theorem qm_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need), QM (medeLoop o som ned : CM Map Unit) :=
  qs_medeLoop (E := fun _ => True) qm_quietSteps trivial

theorem qm_kernLoop : ∀ (r : Nat) (ned : Need) (ops : List Pole), QM (kernLoop r ned ops : CM Map (List Pole)) :=
  qs_kernLoop (E := fun _ => True) qm_quietSteps

theorem qm_splitLoop : ∀ (l : Lazy S) (o : Nat), QM (splitLoop l o : CM Map (Lazy S × Lazy S)) :=
  fun l o => aw_splitLoop (E := fun _ => True) qm_quietSteps.toBindSteps (fun s o _ => qm_splitSure s o) l o trivial
    fun _ _ => trivial

theorem qm_intoLoopL (axe : Nat) : ∀ (l : Lazy S) (o : Nat), QM (intoLoopL axe l o : CM Map (Lazy S × Lazy S)) :=
  fun l o => aw_intoLoopL (E := fun _ => True) qm_quietSteps.toBindSteps axe
    (fun s _ _ => qs_intoSure (E := fun _ => True) qm_quietSteps axe s trivial) l o trivial fun _ _ => trivial

theorem qm_copyLazyL (o : Nat) : ∀ (a b : Lazy S), QM (copyLazyL o a b : CM Map (Lazy S)) :=
  fun a b => aw_copyLazyL (E := fun _ => True) qm_quietSteps o a b trivial fun _ _ => trivial

theorem qm_walkLazy {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, QM (f o s)) :
    ∀ (o : Nat) (l : Lazy S), QM (walkLazy f o l : CM Map Unit) :=
  fun o l => aw_walkLazy (E := fun _ => True) qm_quietSteps.toBindSteps o l fun _ _ => hf _ _

theorem qm_collapseGate (r o oLaz : Nat) (sur : Sure S) : QM (collapseGate r o oLaz sur : CM Map Unit) :=
  aw_collapseGate (E := fun _ => True) qm_quietSteps (fun r o => QM.proxy' r o) trivial

theorem qm_kern (o : Nat) (laz : Lazy S) : QM (kern o laz : CM Map Nat) :=
  aw_kern (E := fun _ => True) qm_quietSteps (fun _ hs => QM.bind' QM.get' hs) (fun r o => QM.proxy' r o) trivial
    fun _ _ => trivial

theorem qm_lazyShut (o : Nat) (laz : Lazy S) : QM (lazyShut o laz : CM Map (Lazy S)) :=
  aw_lazyShut (E := fun _ => True) qm_quietSteps (fun _ hs => QM.bind' QM.get' hs) (fun r o => QM.proxy' r o) trivial
    fun _ _ => trivial

end Comp
end SkaModel
end Formalization
