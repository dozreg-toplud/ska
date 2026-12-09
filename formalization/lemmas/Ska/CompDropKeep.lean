import lemmas.Ska.Trip
import lemmas.Ska.GenUp
import lemmas.Ska.CompSixNextCond
import lemmas.Ska.ForkWalk
import lemmas.Ska.ArmWalk

/-!
# The arms keep `drop`

`KD m`: the computation `m` of `+comp` leaves the flag `drop` as it found
it: `run` on every nomm and goal (`kd_run`), `+fork-sure` and `+copy` over
full lazy needs (`kd_forkSure`, `kd_copyL`).  Generated from `CompCond.lean`
and `CompSixNextCond.lean` (`KC` with `drop` in place of `cond`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

omit [HoonMapKeys Map] in
/-- `m` keeps `drop`: a relation instance of `Raw.Trip` (track M41; a structure before, so that `intro` does not
open it, which `Trip` is), so its combinator laws are `Trip`'s. -/
abbrev KD {α : Type} (m : CM Map α) : Prop :=
  Raw.Trip id (fun _ => True) (fun g g' : Gen Map => g'.drop = g.drop) (fun _ => True) m (fun _ _ => True)

namespace KD

omit [HoonMapKeys Map] in
theorem keep {α : Type} {m : CM Map α} (h : KD m) : ∀ g x g', m g = some (x, g') → g'.drop = g.drop :=
  Raw.Trip.rel h

theorem pure' {α : Type} (a : α) : KD (pure a : CM Map α) := Raw.Trip.pure' (fun _ => rfl) fun _ _ => trivial

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KD m) (hf : ∀ a, KD (f a)) :
    KD (m >>= f) := Raw.Trip.bind' (fun _ _ _ a b => b.trans a) hm hf

theorem fail {α : Type} : KD (fun _ => Option.none : CM Map α) := Raw.Trip.fail

theorem crash {α : Type} : KD (crashM : CM Map α) := fail

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : KD a) (hb : KD b) :
    KD (if c then a else b) := Raw.Trip.ite' c ha hb

theorem re' : KD (re : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; rfl
theorem oo' : KD (oo : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; rfl
theorem freshId' : KD (freshId : CM Map Nat) := Raw.Trip.ofRel fun g x g' h => by cases h; rfl
theorem get' : KD (get : CM Map (Gen Map)) := Raw.Trip.ofSame (fun _ => rfl) fun g x g' h => by cases h; rfl

theorem setTag' (o : Nat) (region : List Nat) : KD (setTag o region : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by cases h; split <;> rfl

theorem emir' (o : Nat) (b : Blob) : KD (emir o b : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by cases h; split <;> rfl

theorem emit' (b : Blob) : KD (emit b : CM Map Nat) :=
  Raw.Trip.ofRel fun g x g' h => by rw [emit_apply] at h; cases h; rfl

theorem addOps' (o : Nat) (ops : List Pole) : KD (addOps o ops : CM Map Unit) :=
  Raw.Trip.ofRel fun g x g' h => by
    unfold addOps at h
    split at h
    · cases h; rfl
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem liftO' {α : Type} (x : Option α) : KD (liftO x : CM Map α) :=
  Raw.Trip.ofSame (fun _ => rfl) fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

theorem lift' {α : Type} (x : Option α) : KD ((fun g => x.map fun a => (a, g)) : CM Map α) :=
  Raw.Trip.ofSame (fun _ => rfl) fun g a g' h => by obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; rfl

/-- A fold of steps that keep `drop`. -/
theorem foldl' {α β : Type} (f : CM Map α → β → CM Map α) (hf : ∀ acc b, KD acc → KD (f acc b)) :
    ∀ (l : List β) (acc : CM Map α), KD acc → KD (l.foldl f acc) := Raw.Trip.foldl' f hf

end KD

omit [HoonMapKeys Map] in
/-- **`KD` is the clause `drop` of the order** (`GUp`, `GenUp.lean`, track M41): its per-helper lemmas below are
projections of the helpers' one walk at `UpM`. -/
theorem KD.ofUp {α : Type} {m : CM Map α} (h : UpM m) : KD m := Raw.Trip.monoK h fun _ _ u => u.drop

/-- One step of the tactic `kd`. -/
macro "kd_step" : tactic => `(tactic| first
  | exact KD.pure' _ | exact KD.re' | exact KD.oo' | exact KD.freshId' | exact KD.get'
  | exact KD.emit' _ | exact KD.addOps' _ _ | exact KD.setTag' _ _ | exact KD.emir' _ _
  | exact KD.fail | exact KD.crash | exact KD.liftO' _ | exact KD.lift' _
  | apply KD.bind' | apply KD.ite' | split | intro _)

/-- Prove `KD` of a computation built from the primitives. -/
macro "kd" : tactic => `(tactic| repeat kd_step)

/-! ## The arms -/

theorem kd_simpleNext (goal : CGoal S) : KD (simpleNext goal : CM Map (Next S)) := by
  unfold simpleNext; kd

theorem kd_bomb (miss : Option Nat) : KD (bomb miss : CM Map (Next S)) := by unfold bomb; kd

/-- **`KD` has the laws of the need loops** (`QuietSteps`, `Ska/ArmWalkNeed.lean`): the need loops below are
instances of its walks (track M16). -/
theorem kd_quietSteps : QuietSteps (Map := Map) (fun _ _ m => KD m) where
  pure := fun a => KD.pure' a
  bind := fun hm hf => KD.bind' hm hf
  fail := KD.fail
  re := KD.re'
  addOps := fun ops _ => KD.addOps' _ ops

theorem kd_splitSure (sur : Sure S) (o : Nat) : KD (splitSure sur o : CM Map (Sure S × Sure S)) := KD.ofUp (up_splitSure sur o)

theorem kd_intoSure (axe : Nat) (sur : Sure S) (o : Nat) : KD (intoSure axe sur o : CM Map (Sure S × Sure S)) :=
  KD.ofUp (up_intoSure axe sur o)

theorem kd_copyNeed : ∀ (a b : Need) (ops : List Pole), KD (copyNeed a b ops : CM Map (Need × List Pole)) :=
  fun a b ops => KD.ofUp (up_copyNeed a b ops)

theorem kd_sureRequireLook (sur : Sure S) : KD (sureRequireLook sur : CM Map Need) := KD.ofUp (up_sureRequireLook sur)

theorem kd_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : KD (crashNeed o atom ned : CM Map Unit) :=
  KD.ofUp (up_crashNeed o atom ned)

theorem kd_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need), KD (medeLoop o som ned : CM Map Unit) :=
  fun som ned => KD.ofUp (up_medeLoop o som ned)

theorem kd_split (nex : Next S) : KD (split nex : CM Map (Sure S × Sure S × Nat)) := by
  unfold split
  exact KD.bind' (KD.emit' _) fun _ => KD.bind' (kd_splitSure _ _) fun _ => by kd

theorem kd_into (nex : Next S) (axe : Nat) : KD (into nex axe : CM Map (Sure S × Sure S × Nat)) := by
  unfold into
  exact KD.bind' (KD.emit' _) fun _ => KD.bind' (kd_intoSure _ _ _) fun _ => by kd

theorem kd_copy (first : Next S) (second : Sure S) : KD (copy first second : CM Map (Next S)) := by
  unfold copy copyLazy
  exact KD.bind' (KD.emit' _) fun _ =>
    KD.bind' (KD.bind' (kd_copyNeed _ _ _) fun _ => by kd) fun _ => by kd

theorem kd_mede (th : Jmp) (som : Noun) (laz : Sure S) : KD (mede th som laz : CM Map Nat) := by
  unfold mede
  exact KD.bind' (KD.emit' _) fun _ => KD.bind' KD.get' fun _ => KD.ite' _ (KD.pure' _)
    (KD.bind' (kd_sureRequireLook _) fun _ => KD.bind' (kd_medeLoop _ _ _) fun _ => KD.pure' _)

theorem kd_collapseLazyAtom (nex : Next S) : KD (collapseLazyAtom nex : CM Map (Option (Nat × Nat))) := by
  unfold collapseLazyAtom
  refine KD.ite' _ KD.fail (KD.ite' _ (KD.pure' _) (KD.bind' (kd_sureRequireLook _) fun ned => ?_))
  refine KD.bind' (by split <;> kd) fun p => ?_
  refine KD.bind' KD.get' fun _ => KD.ite' _ (KD.pure' _) (KD.bind' (kd_sureRequireLook _) fun ned' => ?_)
  split
  · kd
  · kd
  all_goals exact KD.bind' (kd_crashNeed _ _ _) fun _ => KD.pure' _

theorem kd_forl (r o : Nat) : KD (forl r o : CM Map (Nat × Nat)) := KD.ofUp (up_forl r o)

theorem kd_doneBlocks : KD (doneBlocks : CM Map (Nat × Nat)) := KD.ofUp up_doneBlocks

theorem kd_past (cod : Bell → Option Bool) (nex : Next S) (nom : Nomm) : KD (past cod nex nom : CM Map (Next S)) := by
  unfold past; kd

/-- **`run` keeps `drop`**, on every nomm and goal. -/
theorem kd_run : ∀ (nm : Nomm) (goal : CGoal S), KD (run nm goal : CM Map (Next S)) := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro goal
    unfold run
    refine KD.bind' (by cases goal <;> kd) fun goal => ?_
    cases goal
    · exact KD.bind' (KD.emit' _) fun _ => KD.bind' (ihq _) fun _ => KD.bind' (kd_past _ _ _) fun _ =>
        KD.bind' (ihp _) fun _ => kd_copy _ _
    · exact KD.fail
    · exact KD.bind' (kd_split _) fun _ => KD.bind' (kd_past _ _ _) fun _ => KD.bind' (ihq _) fun _ =>
        KD.bind' (kd_past _ _ _) fun _ => KD.bind' (ihp _) fun _ => kd_copy _ _
  | n0 ax =>
    intro goal
    unfold run
    refine KD.ite' _ (kd_bomb _) (KD.bind' (kd_simpleNext _) fun _ => KD.ite' _ (KD.pure' _) ?_)
    split <;> kd
  | n1 k =>
    intro goal
    unfold run
    cases goal
    · exact KD.ite' _ (KD.pure' _) (KD.ite' _ (KD.pure' _) (kd_bomb _))
    · kd
    · exact KD.bind' (kd_mede _ _ _) fun _ => KD.pure' _
  | n3 p ih =>
    intro goal
    unfold run
    cases goal
    · exact KD.bind' KD.re' fun _ => KD.bind' (KD.emit' _) fun _ => ih _
    · exact KD.bind' kd_doneBlocks fun _ => KD.bind' KD.re' fun _ => KD.bind' (KD.emit' _) fun _ => ih _
    · refine KD.ite' _ (ih _) (KD.bind' (kd_collapseLazyAtom _) fun a => ?_)
      cases a
      · exact KD.fail
      · exact KD.bind' (kd_forl _ _) fun _ => KD.bind' KD.re' fun _ => KD.bind' (KD.emit' _) fun _ => ih _
  | n4 p ih =>
    intro goal
    unfold run
    cases goal
    · exact KD.bind' KD.re' fun _ => KD.bind' KD.re' fun _ => KD.bind' (KD.emit' _) fun _ => ih _
    · exact KD.bind' KD.re' fun _ => KD.bind' KD.re' fun _ => KD.bind' (KD.emit' _) fun _ => ih _
    · refine KD.bind' (kd_collapseLazyAtom _) fun a => KD.bind' (by cases a <;> kd) fun _ => ?_
      exact KD.bind' KD.re' fun _ => KD.bind' (KD.emit' _) fun _ => ih _
  | n5 p q ihp ihq =>
    intro goal
    unfold run
    refine KD.bind' KD.re' fun _ => KD.bind' KD.re' fun _ => KD.bind' ?_ fun _ =>
      KD.bind' (ihq _) fun _ => KD.bind' (kd_past _ _ _) fun _ => KD.bind' (ihp _) fun _ => kd_copy _ _
    cases goal
    · kd
    · exact KD.bind' kd_doneBlocks fun _ => KD.emit' _
    · refine KD.bind' (kd_collapseLazyAtom _) fun a => ?_
      cases a
      · kd
      · exact KD.bind' (kd_forl _ _) fun _ => KD.emit' _
  | n7 p q ihp ihq =>
    intro goal
    unfold run
    exact KD.bind' (ihq _) fun _ => ihp _
  | n10 a v q ihv ihq =>
    intro goal
    unfold run
    exact KD.bind' (kd_simpleNext _) fun _ => KD.bind' (kd_into _ _) fun _ => KD.bind' (kd_past _ _ _) fun _ =>
      KD.bind' (ihv _) fun _ => KD.bind' (kd_past _ _ _) fun _ => KD.bind' (ihq _) fun _ => kd_copy _ _
  | _ =>
    intro goal
    unfold run
    exact KD.fail

/-! ## `+fork-sure` and `+copy` -/

theorem kd_forkSure (sur : Sure S) (o o0 o1 : Nat) : KD (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) :=
  KD.ofUp (up_forkSure sur o o0 o1)

/-- **`+copy-lazy` keeps the field** (the walk `aw_copyLazyL`, `Ska/ArmWalk.lean`). -/
theorem kd_copyLazyL (o : Nat) : ∀ (a b : Lazy S), KD (copyLazyL o a b : CM Map (Lazy S)) :=
  fun a b => KD.ofUp (up_copyLazyL o a b)

theorem kd_copyL (first : NextL S) (second : Lazy S) : KD (copyL first second : CM Map (NextL S)) :=
  KD.ofUp (up_copyL first second)

end Comp
end SkaModel
end Formalization
