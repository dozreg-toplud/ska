import lemmas.Compiler.CompRunCopyRegs

/-!
# The counters only grow and the mode stays

`KM m`: the computation `m` of `+comp` does not lower the register counter
`re` nor the label counter `bo`, and leaves `drop` as it found it.  The
primitives (`re`, `oo`, `emit`, `addOps`, `setTag`, `+proxy`, ...) meet it,
binds and branches keep it (the tactic `km`, as `kd` of
`Ska/CompDropKeep.lean`), and so do the helpers of `+run` on lazy needs:
`+walk-lazy` (with a gate that meets it), `+kern`, `+kerf`, `+mede`,
`+collapse-lazy-atom`, `+split`, `+into`, `+copy` (instances of the walks of
`Ska/ArmWalk*.lean`), `+past`, `+simple-next`, `+bomb`, `+forl`.  `GRes` asks the counters to grow; this
file gives it for every step between the runs of the parts.  Every block
with a tag keeps it (`TagsUp`): only `+set-tag` writes `tags`, and it puts.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- Every block with a tag in `g` has one in `g'`. -/
def TagsUp (g g' : Gen Map) : Prop := ∀ o, (HoonMap.get g.tags o).isSome = true → (HoonMap.get g'.tags o).isSome = true

theorem TagsUp.refl (g : Gen Map) : TagsUp g g := fun _ h => h

theorem TagsUp.trans {g0 g1 g2 : Gen Map} (a : TagsUp g0 g1) (b : TagsUp g1 g2) : TagsUp g0 g2 :=
  fun o h => b o (a o h)

/-- `m` does not lower the counters, keeps `drop`, and keeps every tag. -/
structure KM {α : Type} (m : CM Map α) : Prop where
  keep : ∀ g x g', m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ g'.drop = g.drop
  tags : ∀ g x g', m g = some (x, g') → TagsUp g g'

namespace KM

theorem pure' {α : Type} (a : α) : KM (pure a : CM Map α) := by
  constructor
  · intro g x g' h; cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  · intro g x g' h; cases h; exact TagsUp.refl _

theorem bind' {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : KM m) (hf : ∀ a, KM (f a)) :
    KM (m >>= f) := by
  constructor
  · intro g x g' h
    rw [bind_apply] at h
    obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, b1, c1⟩ := hm.keep g a g1 h1
    obtain ⟨a2, b2, c2⟩ := (hf a).keep g1 x g' h2
    exact ⟨Nat.le_trans a1 a2, Nat.le_trans b1 b2, c2.trans c1⟩
  · intro g x g' h
    rw [bind_apply] at h
    obtain ⟨⟨a, g1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact (hm.tags g a g1 h1).trans ((hf a).tags g1 x g' h2)

theorem fail {α : Type} : KM (fun _ => Option.none : CM Map α) := by
  constructor <;> (intro g x g' h; cases h)

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : KM a) (hb : KM b) :
    KM (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A step that keeps the tags and the mode and moves the counters up. -/
theorem of_gen {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ g'.drop = g.drop ∧ g'.tags = g.tags) :
    KM m :=
  ⟨fun g x g' e => let k := h g x g' e; ⟨k.1, k.2.1, k.2.2.1⟩,
   fun g x g' e o ho => by rw [(h g x g' e).2.2.2]; exact ho⟩

theorem re' : KM (re : CM Map Nat) := of_gen fun g x g' h => by cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, rfl, rfl⟩
theorem oo' : KM (oo : CM Map Nat) := of_gen fun g x g' h => by cases h; exact ⟨Nat.le_refl _, Nat.le_succ _, rfl, rfl⟩
theorem freshId' : KM (freshId : CM Map Nat) :=
  of_gen fun g x g' h => by cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
theorem idM' : KM (idM : CM Map Nat) := of_gen fun g x g' h => by cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
theorem get' : KM (get : CM Map (Gen Map)) :=
  of_gen fun g x g' h => by cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem setTag' (o : Nat) (region : List Nat) : KM (setTag o region : CM Map Unit) := by
  constructor
  · intro g x g' h; cases h; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
  · intro g x g' h; cases h
    split
    · exact TagsUp.refl _
    · intro o' h'
      simp only [HoonMap.get_put]
      split
      · rfl
      · exact h'

theorem emir' (o : Nat) (b : Blob) : KM (emir o b : CM Map Unit) :=
  of_gen fun g x g' h => by cases h; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem emit' (b : Blob) : KM (emit b : CM Map Nat) :=
  of_gen fun g x g' h => by rw [emit_apply] at h; cases h; exact ⟨Nat.le_refl _, Nat.le_succ _, rfl, rfl⟩

theorem addOps' (o : Nat) (ops : List Pole) : KM (addOps o ops : CM Map Unit) :=
  of_gen fun g x g' h => by
    unfold addOps at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem liftO' {α : Type} (x : Option α) : KM (liftO x : CM Map α) :=
  of_gen fun g a g' h => by
    obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem proxy' (r o : Nat) : KM (proxy r o : CM Map Nat) :=
  of_gen fun g x g' h => by
    unfold proxy at h
    simp only at h
    split at h
    · cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, rfl, rfl⟩
    · obtain ⟨b, _, e⟩ := Option.map_eq_some_iff.mp h; cases e; exact ⟨Nat.le_succ _, Nat.le_refl _, rfl, rfl⟩

theorem foldl' {α β : Type} (f : CM Map α → β → CM Map α) (hf : ∀ acc b, KM acc → KM (f acc b)) :
    ∀ (l : List β) (acc : CM Map α), KM acc → KM (l.foldl f acc)
  | [], _, h => h
  | b :: l, acc, h => foldl' f hf l (f acc b) (hf acc b h)

end KM

/-- One step of the tactic `km`. -/
macro "km_step" : tactic => `(tactic| first
  | exact KM.pure' _ | exact KM.re' | exact KM.oo' | exact KM.freshId' | exact KM.idM' | exact KM.get'
  | exact KM.emit' _ | exact KM.addOps' _ _ | exact KM.setTag' _ _ | exact KM.emir' _ _
  | exact KM.fail | exact KM.liftO' _ | exact KM.proxy' _ _
  | apply KM.bind' | apply KM.ite' | split | intro _)

/-- Prove `KM` of a computation built from the primitives. -/
macro "km" : tactic => `(tactic| repeat km_step)

/-! ## The walks, as instances of `Ska/ArmWalkNeed.lean` and `Ska/ArmWalk.lean`

`KM` read as a step predicate with no label set (`KMP`: it lets a step write anywhere) meets `QuietSteps`,
`GetDropLaw`, `ProxyLaw` and `EmitLaw`, so every walk on sure and lazy needs is the one walk of
`Ska/ArmWalkNeed.lean` / `Ska/ArmWalk.lean` at `E := fun _ => True`.  `+forl`, `+done-blocks`, `+past`,
`+simple-next` and `+bomb` have no walk there: the tactic `km`. -/

/-- `KM` as a step predicate of `Ska/ArmWalk*.lean`. -/
abbrev KMP (_ : Nat → Prop) (α : Type) (m : CM Map α) : Prop := KM m

theorem kmp_quiet : QuietSteps (KMP (Map := Map)) where
  pure a := KM.pure' a
  bind hm hf := KM.bind' hm hf
  fail := KM.fail
  re := KM.re'
  addOps ops _ := KM.addOps' _ ops

theorem kmp_get : GetDropLaw (KMP (Map := Map)) := fun _ hf => KM.bind' KM.get' hf

theorem kmp_proxy : ProxyLaw (KMP (Map := Map)) := fun r o => KM.proxy' r o

theorem kmp_emit : EmitLaw (KMP (Map := Map)) := fun hf => KM.bind' (KM.emit' _) hf

/-! ## The arms on sure needs -/

theorem km_must (ned : Need) : KM (must ned : CM Map (Nat × Need)) := qs_must kmp_quiet (E := fun _ => True) ned

theorem km_splitNeed (ned : Need) (o : Nat) : KM (splitNeed ned o : CM Map (Need × Need)) :=
  qs_splitNeed kmp_quiet (E := fun _ => True) ned trivial

theorem km_splitSure (sur : Sure S) (o : Nat) : KM (splitSure sur o : CM Map (Sure S × Sure S)) :=
  qs_splitSure kmp_quiet (E := fun _ => True) sur trivial

theorem km_intoLoop (o : Nat) : ∀ (axe : Nat) (ned : Need) (tack : List (Bool × Need)) (ops : List Pole),
    KM (intoLoop o axe ned tack ops : CM Map (Need × Need)) := qs_intoLoop kmp_quiet (E := fun _ => True) (o := o) trivial

theorem km_intoNeed (axe : Nat) (ned : Need) (o : Nat) : KM (intoNeed axe ned o : CM Map (Need × Need)) :=
  qs_intoNeed kmp_quiet (E := fun _ => True) axe ned trivial

theorem km_intoSure (axe : Nat) (sur : Sure S) (o : Nat) : KM (intoSure axe sur o : CM Map (Sure S × Sure S)) :=
  qs_intoSure kmp_quiet (E := fun _ => True) axe sur trivial

theorem km_copyNeed : ∀ (a b : Need) (ops : List Pole), KM (copyNeed a b ops : CM Map (Need × List Pole)) :=
  qs_copyNeed kmp_quiet (E := fun _ => True)

theorem km_lookPath : ∀ (axe : Nat) (ned : Need), KM (lookPath ned axe : CM Map Need) := qs_lookPath kmp_quiet (E := fun _ => True)

theorem km_sureRequireLook (sur : Sure S) : KM (sureRequireLook sur : CM Map Need) :=
  qs_sureRequireLook kmp_quiet (E := fun _ => True) sur

theorem km_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : KM (crashNeed o atom ned : CM Map Unit) :=
  qs_crashNeed kmp_quiet (E := fun _ => True) atom ned trivial

theorem km_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need), KM (medeLoop o som ned : CM Map Unit) :=
  qs_medeLoop kmp_quiet (E := fun _ => True) (o := o) trivial

theorem km_forl (r o : Nat) : KM (forl r o : CM Map (Nat × Nat)) := by unfold forl; km

theorem km_doneBlocks : KM (doneBlocks : CM Map (Nat × Nat)) := by unfold doneBlocks; km

theorem km_kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM Map (List Pole)}
    (hh : ∀ x a, KM (kh x a)) (ht : ∀ x a, KM (kt x a)) (ops : List Pole) :
    KM (kernBoth r d kh kt ops : CM Map (List Pole)) := qs_kernBoth kmp_quiet (E := fun _ => True) r d hh ht ops

theorem km_kernLoop : ∀ (r : Nat) (ned : Need) (ops : List Pole), KM (kernLoop r ned ops : CM Map (List Pole)) :=
  qs_kernLoop kmp_quiet (E := fun _ => True)

/-! ## The arms on lazy needs -/

theorem km_walkLazy {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, KM (f o s)) :
    ∀ (o : Nat) (laz : Lazy S), KM (walkLazy f o laz : CM Map Unit) :=
  fun o laz => aw_walkLazy kmp_quiet.toBindSteps (E := fun _ => True) o laz fun _ _ => hf _ _

theorem km_walkForks {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, KM (f o s)) :
    ∀ (fk : List (ForkE S)), KM (walkForks f fk : CM Map Unit) :=
  fun fk => aw_walkForks kmp_quiet.toBindSteps (E := fun _ => True) fk fun _ _ => hf _ _

theorem km_walkBonds {f : Nat → Sure S → CM Map Unit} (hf : ∀ o s, KM (f o s)) :
    ∀ (bd : List (Nat × Lazy S)), KM (walkBonds f bd : CM Map Unit) :=
  fun bd => aw_walkBonds kmp_quiet.toBindSteps (E := fun _ => True) bd fun _ _ => hf _ _

theorem km_kern (o : Nat) (laz : Lazy S) : KM (kern o laz : CM Map Nat) :=
  aw_kern kmp_quiet (E := fun _ => True) kmp_get kmp_proxy trivial fun _ _ => trivial

theorem km_kerf (nex : NextL S) : KM (kerf nex : CM Map (Nat × Nat)) :=
  aw_kerf kmp_quiet (E := fun _ => True) kmp_get kmp_proxy kmp_emit fun _ _ => trivial

theorem km_medeL (th : Jmp) (som : Noun) (laz : Lazy S) : KM (medeL th som laz : CM Map Nat) :=
  aw_medeL kmp_quiet (E := fun _ => True) kmp_get kmp_emit fun _ _ => trivial

theorem km_collapseGate (r o oLaz : Nat) (sur : Sure S) : KM (collapseGate r o oLaz sur : CM Map Unit) :=
  aw_collapseGate kmp_quiet (E := fun _ => True) kmp_proxy trivial

theorem km_collapseLazyAtomL (nex : NextL S) : KM (collapseLazyAtomL nex : CM Map (Option (Nat × Nat))) :=
  aw_collapseLazyAtomL kmp_quiet (E := fun _ => True) kmp_get kmp_proxy kmp_emit fun _ => trivial

theorem km_splitLoop : ∀ (laz : Lazy S) (o : Nat), KM (splitLoop laz o : CM Map (Lazy S × Lazy S)) :=
  fun laz o => aw_splitLoop kmp_quiet.toBindSteps (E := fun _ => True) (fun s o _ => km_splitSure s o) laz o trivial fun _ _ => trivial

theorem km_splitForks : ∀ (f : List (ForkE S)), KM (splitForks f : CM Map (List (ForkE S) × List (ForkE S))) :=
  fun f => aw_splitForks kmp_quiet.toBindSteps (E := fun _ => True) (fun s o _ => km_splitSure s o) f fun _ _ => trivial

theorem km_splitBonds : ∀ (b : List (Nat × Lazy S)), KM (splitBonds b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) :=
  fun b => aw_splitBonds kmp_quiet.toBindSteps (E := fun _ => True) (fun s o _ => km_splitSure s o) b fun _ _ => trivial

theorem km_splitL (nex : NextL S) : KM (splitL nex : CM Map (Lazy S × Lazy S × Nat)) :=
  aw_splitL kmp_quiet (E := fun _ => True) kmp_emit fun _ _ => trivial

theorem km_intoLoopL (axe : Nat) : ∀ (laz : Lazy S) (o : Nat), KM (intoLoopL axe laz o : CM Map (Lazy S × Lazy S)) :=
  fun laz o => aw_intoLoopL kmp_quiet.toBindSteps (E := fun _ => True) axe (fun s o _ => km_intoSure axe s o) laz o trivial
    fun _ _ => trivial

theorem km_intoForks (axe : Nat) : ∀ (f : List (ForkE S)), KM (intoForks axe f : CM Map (List (ForkE S) × List (ForkE S))) :=
  fun f => aw_intoForks kmp_quiet.toBindSteps (E := fun _ => True) axe (fun s o _ => km_intoSure axe s o) f fun _ _ => trivial

theorem km_intoBonds (axe : Nat) : ∀ (b : List (Nat × Lazy S)),
    KM (intoBonds axe b : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) :=
  fun b => aw_intoBonds kmp_quiet.toBindSteps (E := fun _ => True) axe (fun s o _ => km_intoSure axe s o) b fun _ _ => trivial

theorem km_intoL (nex : NextL S) (axe : Nat) : KM (intoL nex axe : CM Map (Lazy S × Lazy S × Nat)) :=
  aw_intoL kmp_quiet (E := fun _ => True) kmp_emit fun _ _ => trivial

theorem km_copyLazyL (o : Nat) : ∀ (a b : Lazy S), KM (copyLazyL (Map := Map) o a b : CM Map (Lazy S)) :=
  fun a b => aw_copyLazyL kmp_quiet (E := fun _ => True) o a b trivial fun _ _ => trivial

theorem km_mergeForks (idx : Map (ForkE S)) : ∀ (l : List (ForkE S)),
    KM (mergeForks idx l : CM Map (List (ForkE S))) :=
  fun l => aw_mergeForks kmp_quiet (E := fun _ => True) idx l fun _ _ => trivial

theorem km_mergeBonds (idx : Map (Nat × Lazy S)) : ∀ (l : List (Nat × Lazy S)),
    KM (mergeBonds idx l : CM Map (List (Nat × Lazy S))) :=
  fun l => aw_mergeBonds kmp_quiet (E := fun _ => True) idx l fun _ _ => trivial

theorem km_copyL (first : NextL S) (second : Lazy S) : KM (copyL first second : CM Map (NextL S)) :=
  aw_copyL kmp_quiet (E := fun _ => True) kmp_emit fun _ _ => trivial

theorem km_pastL (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
    KM (pastL cod nex nom region : CM Map (NextL S)) := by
  unfold pastL; km

theorem km_simpleNextL (goal : CGoalL S) : KM (simpleNextL goal : CM Map (NextL S)) := by
  unfold simpleNextL; km

theorem km_bombL (miss : Option Nat) : KM (bombL miss : CM Map (NextL S)) := by unfold bombL; km

end Compiler
end Formalization
