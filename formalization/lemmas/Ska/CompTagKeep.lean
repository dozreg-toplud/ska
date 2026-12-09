import lemmas.Ska.Trip
import lemmas.Ska.CompSixNextCond
import lemmas.Ska.ForkWalk
import lemmas.Ska.ArmWalk

/-!
# The fork-free arms keep `tags`

`KT m`: the computation `m` of `+comp` leaves `tags`, the map of the regions
of the lazy blocks, as it found it.  Only `+set-tag` and `+copy-tag` write
`tags`, and the fork-free model never calls them, so every arm of it is
`KT`: `run` on every nomm and goal (`kt_run`), `+fork-sure` and `+copy`
over full lazy needs (`kt_forkSure`, `kt_copyL`).  Generated from
`CompCond.lean` and `CompSixNextCond.lean` (`KC` with `tags` in place of
`cond`, `+set-tag` left out).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

omit [HoonMapKeys Map] in
/-- `m` keeps `tags`: a relation instance of `Raw.Trip` (track M41; a structure before, so that `intro` does not
open it, which `Trip` is), so its combinator laws are `Trip`'s. -/
abbrev KT {α : Type} (m : CM Map α) : Prop :=
  Raw.Trip id (fun _ => True) (fun g g' : Gen Map => g'.tags = g.tags) (fun _ => True) m (fun _ _ => True)

namespace KT

omit [HoonMapKeys Map] in
theorem keep {α : Type} {m : CM Map α} (h : KT m) : ∀ g x g', m g = some (x, g') → g'.tags = g.tags :=
  Raw.Trip.rel h

theorem pure' {α : Type} (a : α) : KT (pure a : CM Map α) := Raw.Trip.pure' (fun _ => rfl) fun _ _ => trivial

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KT m) (hf : ∀ a, KT (f a)) :
    KT (m >>= f) := Raw.Trip.bind' (fun _ _ _ a b => b.trans a) hm hf

theorem fail {α : Type} : KT (fun _ => Option.none : CM Map α) := Raw.Trip.fail

theorem crash {α : Type} : KT (crashM : CM Map α) := fail

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : KT a) (hb : KT b) :
    KT (if c then a else b) := Raw.Trip.ite' c ha hb

theorem re' : KT (re : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; rfl
theorem oo' : KT (oo : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; rfl
theorem freshId' : KT (freshId : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; rfl
theorem get' : KT (get : CM Map (Gen Map)) := Raw.Trip.ofSame (fun _ => rfl) fun g x g' h => by cases h; rfl

theorem emir' (o : Nat) (b : Blob) : KT (emir o b : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by cases h; split <;> rfl

theorem emit' (b : Blob) : KT (emit b : CM Map Nat) :=
  Raw.Trip.ofRel fun g x g' h => by rw [emit_apply] at h; cases h; rfl

theorem addOps' (o : Nat) (ops : List Pole) : KT (addOps o ops : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold addOps at h
    split at h
    · cases h; rfl
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem liftO' {α : Type} (x : Option α) : KT (liftO x : CM Map α) :=
  Raw.Trip.ofSame (fun _ => rfl) fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem lift' {α : Type} (x : Option α) : KT ((fun g => x.map fun a => (a, g)) : CM Map α) :=
  Raw.Trip.ofSame (fun _ => rfl) fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

/-- A fold of steps that keep `tags`. -/
theorem foldl' {α β : Type} (f : CM Map α → β → CM Map α) (hf : ∀ acc b, KT acc → KT (f acc b)) :
    ∀ (l : List β) (acc : CM Map α), KT acc → KT (l.foldl f acc) := Raw.Trip.foldl' f hf

end KT

/-- One step of the tactic `kt`. -/
macro "kt_step" : tactic => `(tactic| first
  | exact KT.pure' _ | exact KT.re' | exact KT.oo' | exact KT.freshId' | exact KT.get'
  | exact KT.emit' _ | exact KT.addOps' _ _ | exact KT.emir' _ _
  | exact KT.fail | exact KT.crash | exact KT.liftO' _ | exact KT.lift' _
  | apply KT.bind' | apply KT.ite' | split | intro _)

/-- Prove `KT` of a computation built from the primitives. -/
macro "kt" : tactic => `(tactic| repeat kt_step)

/-! ## The arms -/

theorem kt_simpleNext (goal : CGoal S) : KT (simpleNext goal : CM Map (Next S)) := by
  unfold simpleNext; kt

theorem kt_bomb (miss : Option Nat) : KT (bomb miss : CM Map (Next S)) := by unfold bomb; kt

/-- **`KT` has the laws of the need loops** (`QuietSteps`, `Ska/ArmWalkNeed.lean`): the need loops below are
instances of its walks (track M16). -/
theorem kt_quietSteps : QuietSteps (Map := Map) (fun _ _ m => KT m) where
  pure := fun a => KT.pure' a
  bind := fun hm hf => KT.bind' hm hf
  fail := KT.fail
  re := KT.re'
  addOps := fun ops _ => KT.addOps' _ ops

theorem kt_splitSure (sur : Sure S) (o : Nat) : KT (splitSure sur o : CM Map (Sure S × Sure S)) :=
  qs_splitSure (E := fun _ => True) kt_quietSteps sur trivial

theorem kt_intoSure (axe : Nat) (sur : Sure S) (o : Nat) : KT (intoSure axe sur o : CM Map (Sure S × Sure S)) :=
  qs_intoSure (E := fun _ => True) kt_quietSteps axe sur trivial

theorem kt_copyNeed : ∀ (a b : Need) (ops : List Pole), KT (copyNeed a b ops : CM Map (Need × List Pole)) :=
  qs_copyNeed (E := fun _ => True) kt_quietSteps

theorem kt_sureRequireLook (sur : Sure S) : KT (sureRequireLook sur : CM Map Need) :=
  qs_sureRequireLook (E := fun _ => True) kt_quietSteps sur

theorem kt_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : KT (crashNeed o atom ned : CM Map Unit) :=
  qs_crashNeed (E := fun _ => True) kt_quietSteps atom ned trivial

theorem kt_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need), KT (medeLoop o som ned : CM Map Unit) :=
  qs_medeLoop (E := fun _ => True) kt_quietSteps trivial

theorem kt_split (nex : Next S) : KT (split nex : CM Map (Sure S × Sure S × Nat)) := by
  unfold split
  exact KT.bind' (KT.emit' _) fun _ => KT.bind' (kt_splitSure _ _) fun _ => by kt

theorem kt_into (nex : Next S) (axe : Nat) : KT (into nex axe : CM Map (Sure S × Sure S × Nat)) := by
  unfold into
  exact KT.bind' (KT.emit' _) fun _ => KT.bind' (kt_intoSure _ _ _) fun _ => by kt

theorem kt_copy (first : Next S) (second : Sure S) : KT (copy first second : CM Map (Next S)) := by
  unfold copy copyLazy
  exact KT.bind' (KT.emit' _) fun _ =>
    KT.bind' (KT.bind' (kt_copyNeed _ _ _) fun _ => by kt) fun _ => by kt

theorem kt_mede (th : Jmp) (som : Noun) (laz : Sure S) : KT (mede th som laz : CM Map Nat) := by
  unfold mede
  exact KT.bind' (KT.emit' _) fun _ => KT.bind' KT.get' fun _ => KT.ite' _ (KT.pure' _)
    (KT.bind' (kt_sureRequireLook _) fun _ => KT.bind' (kt_medeLoop _ _ _) fun _ => KT.pure' _)

theorem kt_collapseLazyAtom (nex : Next S) : KT (collapseLazyAtom nex : CM Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtom
  refine KT.ite' _ KT.fail (KT.ite' _ (KT.pure' _) (KT.bind' (kt_sureRequireLook _) fun ned => ?_))
  refine KT.bind' (by split <;> kt) fun p => ?_
  refine KT.bind' KT.get' fun _ => KT.ite' _ (KT.pure' _) (KT.bind' (kt_sureRequireLook _) fun ned' => ?_)
  split
  · kt
  · kt
  all_goals exact KT.bind' (kt_crashNeed _ _ _) fun _ => KT.pure' _

theorem kt_forl (r o : Nat) : KT (forl r o : CM Map (Nat × Nat)) := by unfold forl; kt

theorem kt_doneBlocks : KT (doneBlocks : CM Map (Nat × Nat)) := by unfold doneBlocks; kt

theorem kt_past (cod : Bell → Option Bool) (nex : Next S) (nom : Nomm) : KT (past cod nex nom : CM Map (Next S)) := by
  unfold past; kt

/-- **`run` keeps `tags`**, on every nomm and goal. -/
theorem kt_run : ∀ (nm : Nomm) (goal : CGoal S), KT (run nm goal : CM Map (Next S)) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro goal
    unfold run
    refine KT.bind' (by cases goal <;> kt) fun goal => ?_
    cases goal
    · exact KT.bind' (KT.emit' _) fun _ => KT.bind' (ihq _) fun _ => KT.bind' (kt_past _ _ _) fun _ =>
        KT.bind' (ihp _) fun _ => kt_copy _ _
    · exact KT.fail
    · exact KT.bind' (kt_split _) fun _ => KT.bind' (kt_past _ _ _) fun _ => KT.bind' (ihq _) fun _ =>
        KT.bind' (kt_past _ _ _) fun _ => KT.bind' (ihp _) fun _ => kt_copy _ _
  | n0 ax =>
    intro goal
    unfold run
    refine KT.ite' _ (kt_bomb _) (KT.bind' (kt_simpleNext _) fun _ => KT.ite' _ (KT.pure' _) ?_)
    split <;> kt
  | n1 k =>
    intro goal
    unfold run
    cases goal
    · exact KT.ite' _ (KT.pure' _) (KT.ite' _ (KT.pure' _) (kt_bomb _))
    · kt
    · exact KT.bind' (kt_mede _ _ _) fun _ => KT.pure' _
  | n3 p ih =>
    intro goal
    unfold run
    cases goal
    · exact KT.bind' KT.re' fun _ => KT.bind' (KT.emit' _) fun _ => ih _
    · exact KT.bind' kt_doneBlocks fun _ => KT.bind' KT.re' fun _ => KT.bind' (KT.emit' _) fun _ => ih _
    · refine KT.ite' _ (ih _) (KT.bind' (kt_collapseLazyAtom _) fun a => ?_)
      cases a
      · exact KT.fail
      · exact KT.bind' (kt_forl _ _) fun _ => KT.bind' KT.re' fun _ => KT.bind' (KT.emit' _) fun _ => ih _
  | n4 p ih =>
    intro goal
    unfold run
    cases goal
    · exact KT.bind' KT.re' fun _ => KT.bind' KT.re' fun _ => KT.bind' (KT.emit' _) fun _ => ih _
    · exact KT.bind' KT.re' fun _ => KT.bind' KT.re' fun _ => KT.bind' (KT.emit' _) fun _ => ih _
    · refine KT.bind' (kt_collapseLazyAtom _) fun a => KT.bind' (by cases a <;> kt) fun _ => ?_
      exact KT.bind' KT.re' fun _ => KT.bind' (KT.emit' _) fun _ => ih _
  | n5 p q ihp ihq =>
    intro goal
    unfold run
    refine KT.bind' KT.re' fun _ => KT.bind' KT.re' fun _ => KT.bind' ?_ fun _ =>
      KT.bind' (ihq _) fun _ => KT.bind' (kt_past _ _ _) fun _ => KT.bind' (ihp _) fun _ => kt_copy _ _
    cases goal
    · kt
    · exact KT.bind' kt_doneBlocks fun _ => KT.emit' _
    · refine KT.bind' (kt_collapseLazyAtom _) fun a => ?_
      cases a
      · kt
      · exact KT.bind' (kt_forl _ _) fun _ => KT.emit' _
  | n7 p q ihp ihq =>
    intro goal
    unfold run
    exact KT.bind' (ihq _) fun _ => ihp _
  | n10 a v q ihv ihq =>
    intro goal
    unfold run
    exact KT.bind' (kt_simpleNext _) fun _ => KT.bind' (kt_into _ _) fun _ => KT.bind' (kt_past _ _ _) fun _ =>
      KT.bind' (ihv _) fun _ => KT.bind' (kt_past _ _ _) fun _ => KT.bind' (ihq _) fun _ => kt_copy _ _
  | _ =>
    intro goal
    unfold run
    exact KT.fail

/-! ## `+fork-sure` and `+copy` -/

/-- `KT` is closed under the steps of `+fork-need` (`Ska/ForkWalk.lean`). -/
theorem kt_needSteps : NeedSteps (Map := Map) (fun _ _ m => KT m) (fun _ => True) where
  pure := fun a => KT.pure' a
  bind := fun hm hf => KT.bind' hm hf
  re := KT.re'
  join := fun _ _ => KT.emit' _
  kid := fun _ _ _ => KT.emir' _ _

theorem kt_forkSure (sur : Sure S) (o o0 o1 : Nat) : KT (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  fw_forkSure (E := fun _ => True) kt_needSteps sur trivial trivial trivial

/-- **`+copy-lazy` keeps the field** (the walk `aw_copyLazyL`, `Ska/ArmWalk.lean`). -/
theorem kt_copyLazyL (o : Nat) : ∀ (a b : Lazy S), KT (copyLazyL o a b : CM Map (Lazy S)) :=
  fun a b => aw_copyLazyL (E := fun _ => True) kt_quietSteps o a b trivial fun _ _ => trivial

theorem kt_copyL (first : NextL S) (second : Lazy S) : KT (copyL first second : CM Map (NextL S)) :=
  aw_copyL (E := fun _ => True) kt_quietSteps (fun hf => KT.bind' (KT.emit' _) hf) fun _ _ => trivial

end Comp
end SkaModel
end Formalization
