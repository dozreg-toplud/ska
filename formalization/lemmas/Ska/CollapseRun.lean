import lemmas.Ska.CollapseArms
import lemmas.Ska.CompEnvCongr
import lemmas.Ska.RunShapeSofs
import lemmas.Compiler.CompRunAllNormArms

/-! # `+run` against `+run-shape`: the simulation, and `CollapseAgree` on a fragment (tracks M3 to M6)

**`SimAt nxt R R'`**: wherever the run `R` of `runLCS2` on a goal and the run `R'` of `runShape` on a
related goal both answer, from states that meet `SInv` (a one to one correspondence `ρ` of lazy
blocks and identifiers bounded by `bo-gen` and `id-gen`, `Inv`; a block that `ρ` names is in
`soft.gen` exactly when its identifier is in `sofs`, `SfRel`), the lazy need and the `laze` they
return are related (`LzRel`) through a correspondence that extends `ρ` by blocks of the run only,
the older blocks keeping their soft test (`RUp`, track M6), and `SInv` holds of the new states.
`nxt = false` asks it under `%done` and `%pick` only.

**`sim_run`**: `SimAt nxt (runLCS2 env snd sup n) (runShape (shapeEnvOf x env) sup n)` for every
nomm `n` of the fragment `simFrag nxt`: cons, `%0`, `%1`, `%2` with no known callee, THE DIRECT `%2`
WITH KEY `~`, `%3`, `%4`, `%5`, `%7`, `%10`, `%12`, `%6` under every goal (under `%done` and `%pick`
`six_branch`; under `[%next laz]`, track M8, `six_next`: `sixNextLCS` against `sixShape` by
induction on the fuel, a leap, a kerf, the fork path `six_fork` with `+fork` against `+laze-branch`,
`forkL_rel`, the simple path `six_simple`; the two share the tail `six_tail`), and
(track M6) the hints `+run` drops: a static `%11` whose tag is not `+hint-static` (the body under
the hint's goal on both sides), a dynamic `%11` whose tag is not `+hint-dynamic` (`%fast`: the body
under the hint's goal, then, unless `+safe-nomm` of the clue, `+past` by the clue and the clue under
`[%next none]`, `+copy`: `pair_steps` with its first run under any goal), and (track M7) `%mean`
(`+past-if`, the body, `+lazy-bound` against the identifier of the bond, `lazyBoundS_rel`; the trap
under the need of its arm, behind a soft bond where `+sound` drops it: `+soft-new` at `prol`,
`softBond_up`, its middle hop paired AT ONCE with the identifier `+run-shape` puts in `sofs`), and
(track L7) the hints `+run` keeps: a static `%11` with `+hint-static` (`+past-if`, the body under
`%next`, `+lazy-bound` against the identifier of the bond, as the first half of `%mean`) and a dynamic
`%11` with `+hint-dynamic` (the same, then the clue under one register, `SimAt.this`, and `+copy`),
and the memo-keyed direct call (`memo_call`: never soft, its block `keyBlockS` fresh and not soft,
`keyBlock_up`, the need `memoNeed` on both sides, then `call_tail`); so every nomm is in the fragment
(`simFrag_true`)
(ONE induction on the nomm, every goal and `sup`), under `CallsOK`: at every direct call the NAMED
HYPOTHESIS `SofAgreeAt` (the two soft tests agree; track M6: a soft call is in the fragment, its
middle block paired with the identifier of `+run-shape` after the run of the formula, `RUp`); and
`MeanOK` (track M7: `+sound` and the flag `pure` read alike by the two runs where `+run-shape`
answers; at the table by definition, `meanOK_tab`).  Until track M8 `CallsOK` also asked `CodPure`
(the callee has a code entry); `MeanOK.pure` gives what the direct call read from it.
**`collapseAgree_frag`**: `CollapseAgree x env snd m` under `CallsOK` and `MeanOK` (until track L7
where `m.nm` is in `simFrag false`).

The steps of `+run` that only emit code (`+mede`, `+collapse-lazy-atom`, `+forl`, the blocks of a
`%done`, `+kern`) matter here only in that they do not lower `bo-gen` and keep the keys of
`soft.gen`: `StUp`, `BoUp` / `BoUpS` and the tactic `bo_up`.  Since track S1 both classes also say
that the step does not lower the register counter and keeps `drop` (the field `keep`), which
gives **`medeLS_keep`**: `MedeKeepS k` of the soft class, for every `k`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler Hoon Pill

/-! ## Steps that do not lower `bo-gen` -/

/-- A step of `CM` that does not lower `bo-gen` (`le`), nor the register counter, and leaves
`drop` as it found it (`keep`, track S1). -/
structure BoUp {α : Type} (m : CM (TreapMap mugF) α) : Prop where
  le : ∀ g a g', m g = some (a, g') → g.bo ≤ g'.bo
  keep : ∀ g a g', m g = some (a, g') → g.re ≤ g'.re ∧ g'.drop = g.drop

/-- A step given by all three facts at once. -/
theorem BoUp.of_gen {α : Type} {m : CM (TreapMap mugF) α}
    (h : ∀ g a g', m g = some (a, g') → g.bo ≤ g'.bo ∧ g.re ≤ g'.re ∧ g'.drop = g.drop) : BoUp m :=
  ⟨fun g a g' e => (h g a g' e).1, fun g a g' e => (h g a g' e).2⟩

/-- **`s'` comes after `s`**: `bo-gen` is not lower, and `soft.gen` has the same keys (track M4). -/
structure StUp (s s' : GenSf (TreapMap mugF)) : Prop where
  bo : s.g.bo ≤ s'.g.bo
  sf : s'.isSoft = s.isSoft

theorem StUp.refl (s : GenSf (TreapMap mugF)) : StUp s s := ⟨Nat.le_refl _, rfl⟩

theorem StUp.trans {s s1 s2 : GenSf (TreapMap mugF)} (h1 : StUp s s1) (h2 : StUp s1 s2) : StUp s s2 :=
  ⟨Nat.le_trans h1.bo h2.bo, h2.sf.trans h1.sf⟩

/-- A step on the `Gen` part. -/
theorem StUp.gen {s : GenSf (TreapMap mugF)} {g' : Gen (TreapMap mugF)} (h : s.g.bo ≤ g'.bo) : StUp s ⟨g', s.soft⟩ :=
  ⟨h, rfl⟩

/-- A step of `CMS` that does not lower `bo-gen` and keeps the keys of `soft.gen` (`le`), does
not lower the register counter and leaves `drop` as it found it (`keep`, track S1). -/
structure BoUpS {α : Type} (m : CMS (TreapMap mugF) α) : Prop where
  le : ∀ s a s', m s = some (a, s') → StUp s s'
  keep : ∀ s a s', m s = some (a, s') → s.g.re ≤ s'.g.re ∧ s'.g.drop = s.g.drop

theorem BoUp.pure {α : Type} (a : α) : BoUp (pure a) :=
  BoUp.of_gen fun g a' g' h => by cases st_pure h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩

theorem BoUp.crash {α : Type} : BoUp (fun _ => Option.none : CM (TreapMap mugF) α) := BoUp.of_gen fun g a g' h => by cases h

theorem BoUp.bind {α β : Type} {m : CM (TreapMap mugF) α} {f : α → CM (TreapMap mugF) β} (hm : BoUp m)
    (hf : ∀ a, BoUp (f a)) : BoUp (m >>= f) := BoUp.of_gen fun g b g' h => by
  obtain ⟨a, g1, e1, e2⟩ := st_bind h
  obtain ⟨r1, d1⟩ := hm.keep _ _ _ e1
  obtain ⟨r2, d2⟩ := (hf a).keep _ _ _ e2
  exact ⟨Nat.le_trans (hm.le _ _ _ e1) ((hf a).le _ _ _ e2), Nat.le_trans r1 r2, d2.trans d1⟩

theorem boUp_re : BoUp (re : CM (TreapMap mugF) Nat) :=
  BoUp.of_gen fun g a g' h => by cases h; exact ⟨Nat.le_refl _, Nat.le_succ _, rfl⟩
theorem boUp_oo : BoUp (oo : CM (TreapMap mugF) Nat) :=
  BoUp.of_gen fun g a g' h => by cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, rfl⟩
theorem boUp_emit (b : Blob) : BoUp (emit b : CM (TreapMap mugF) Nat) :=
  BoUp.of_gen fun g a g' h => by rw [emit_apply] at h; cases h; exact ⟨Nat.le_succ _, Nat.le_refl _, rfl⟩
theorem boUp_setTag (o : Nat) (r : List Nat) : BoUp (setTag o r : CM (TreapMap mugF) Unit) :=
  BoUp.of_gen fun g a g' h => by cases h; split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
theorem boUp_addOps (o : Nat) (ops : List Pole) : BoUp (addOps o ops : CM (TreapMap mugF) Unit) :=
  BoUp.of_gen fun g a g' h => by
    unfold addOps at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
    · obtain ⟨b, -, e⟩ := Option.map_eq_some_iff.1 h
      cases e; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
theorem boUp_get : BoUp (get : CM (TreapMap mugF) (Gen (TreapMap mugF))) := BoUp.of_gen fun g a g' h => by
  cases h; exact ⟨Nat.le_refl _, Nat.le_refl _, rfl⟩
theorem boUp_proxy (r o : Nat) : BoUp (proxy r o : CM (TreapMap mugF) Nat) := BoUp.of_gen fun g a g' h => by
  unfold proxy at h
  dsimp only at h
  split at h
  · cases h; exact ⟨Nat.le_refl _, Nat.le_succ _, rfl⟩
  · obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact ⟨Nat.le_refl _, Nat.le_succ _, rfl⟩

theorem BoUpS.pure {α : Type} (a : α) : BoUpS (pure a) :=
  ⟨fun s a' s' h => (by cases st_pure h; exact StUp.refl _), fun s a' s' h => by cases st_pure h; exact ⟨Nat.le_refl _, rfl⟩⟩

theorem BoUpS.crash {α : Type} : BoUpS (fun _ => Option.none : CMS (TreapMap mugF) α) :=
  ⟨fun s a s' h => (by cases h), fun s a s' h => by cases h⟩

theorem BoUpS.bind {α β : Type} {m : CMS (TreapMap mugF) α} {f : α → CMS (TreapMap mugF) β} (hm : BoUpS m)
    (hf : ∀ a, BoUpS (f a)) : BoUpS (m >>= f) := ⟨fun s b s' h => (by
  obtain ⟨a, s1, e1, e2⟩ := st_bind h
  exact (hm.le _ _ _ e1).trans ((hf a).le _ _ _ e2)), fun s b s' h => by
  obtain ⟨a, s1, e1, e2⟩ := st_bind h
  obtain ⟨r1, d1⟩ := hm.keep _ _ _ e1
  obtain ⟨r2, d2⟩ := (hf a).keep _ _ _ e2
  exact ⟨Nat.le_trans r1 r2, d2.trans d1⟩⟩

theorem BoUpS.liftS {α : Type} {m : CM (TreapMap mugF) α} (hm : BoUp m) : BoUpS (liftS m) := ⟨fun s a s' h => (by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  exact StUp.gen (hm.le _ _ _ e)), fun s a s' h => by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  exact hm.keep _ _ _ e⟩

theorem BoUpS.withSoft {α : Type} {k : (Nat → Bool) → CMS (TreapMap mugF) α} (hk : ∀ sf, BoUpS (k sf)) :
    BoUpS (withSoft k) := ⟨fun s a s' h => (hk _).le _ _ _ h, fun s a s' h => (hk _).keep _ _ _ h⟩

theorem boUpS_get : BoUpS (get : CMS (TreapMap mugF) (GenSf (TreapMap mugF))) := ⟨fun s a s' h => (by
  cases h; exact StUp.refl _), fun s a s' h => by cases h; exact ⟨Nat.le_refl _, rfl⟩⟩

/-- `head:(~(got by soft.gen) o)` (track L1) keeps the state. -/
theorem boUpS_softHead (o : Nat) : BoUpS (softHead o : CMS (TreapMap mugF) Nat) :=
  ⟨fun s a s' h => (by
    unfold softHead at h
    obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact StUp.refl _), fun s a s' h => by
    unfold softHead at h
    obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact ⟨Nat.le_refl _, rfl⟩⟩

theorem boUpS_softAsk (o src : Nat) (ned : Need) : BoUpS (softAsk o src ned : CMS (TreapMap mugF) Unit) :=
  ⟨fun s a s' h => (by
    unfold softAsk at h
    split at h
    · cases h; exact StUp.refl _
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      refine ⟨Nat.le_refl _, ?_⟩
      funext o'
      simp only [GenSf.isSoft, HoonMap.get_put]
      split
      · rename_i h1
        subst h1
        rw [hc]
        rfl
      · rfl), fun s a s' h => by
    unfold softAsk at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, rfl⟩
    · obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.1 h
      cases e
      exact ⟨Nat.le_refl _, rfl⟩⟩

/-- Take a goal `BoUp m` / `BoUpS m` apart along the binds, the `if`s and the matches of `m`. -/
macro "bo_up" : tactic => `(tactic| repeat' first
  | exact BoUp.pure _ | exact BoUp.crash | exact boUp_re | exact boUp_oo | exact boUp_emit _
  | exact boUp_setTag _ _ | exact boUp_addOps _ _ | exact boUp_get | exact boUp_proxy _ _
  | exact BoUpS.pure _ | exact BoUpS.crash | exact boUpS_get | exact boUpS_softAsk _ _ _
  | assumption
  | apply BoUpS.liftS | apply BoUpS.withSoft | apply BoUp.bind | apply BoUpS.bind
  | intro _ | split)

theorem boUp_lookPath : ∀ (axe : Nat) (ned : Need), BoUp (lookPath ned axe : CM (TreapMap mugF) Need) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ned
    rw [lookPath.eq_def]
    split
    · bo_up
    · rename_i h1
      have hm := mas_lt axe (by omega)
      split
      · exact BoUp.bind (ih _ hm _) (fun _ => BoUp.pure _)
      · exact BoUp.bind (ih _ hm _) (fun _ => BoUp.pure _)

theorem boUp_sureRequireLook (sur : Sure CSet) : BoUp (sureRequireLook sur : CM (TreapMap mugF) Need) := by
  unfold sureRequireLook
  suffices h : ∀ (l : List Nat) (acc : CM (TreapMap mugF) Need), BoUp acc →
      BoUp (l.foldl (fun acc axe => do
        let ned ← acc
        if axe = 1 then pure ned else
        if axe = 0 then fun _ => Option.none else
        lookPath ned axe) acc) from h _ _ (BoUp.pure _)
  intro l
  induction l with
  | nil => intro acc h; exact h
  | cons a r ih =>
    intro acc h
    rw [List.foldl_cons]
    apply ih
    apply BoUp.bind h
    intro ned
    split
    · exact BoUp.pure _
    · split
      · exact BoUp.crash
      · exact boUp_lookPath _ _

theorem boUp_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) :
    BoUp (crashNeed o atom ned : CM (TreapMap mugF) Unit) := by
  unfold crashNeed
  bo_up

theorem boUpS_crashNeedS (o : Nat) (atom : Sum Nat Nat) (ned : Need) :
    BoUpS (crashNeedS o atom ned : CMS (TreapMap mugF) Unit) := by
  unfold crashNeedS
  have := boUp_crashNeed (o := o) (ned := ned)
  have := boUpS_softHead (o := o)
  bo_up
  all_goals first | exact boUp_crashNeed _ _ _ | skip

theorem boUpS_medeLoopS (o : Nat) : ∀ (som : Noun) (ned : Need), BoUpS (medeLoopS o som ned : CMS (TreapMap mugF) Unit)
  | _, Need.none => by simp only [medeLoopS]; exact BoUpS.pure _
  | som, Need.this r => by simp only [medeLoopS]; exact BoUpS.liftS (boUp_addOps _ _)
  | Noun.atom n, Need.pair p q => by simp only [medeLoopS]; exact boUpS_crashNeedS _ _ _
  | Noun.cell a b, Need.pair p q => by
    simp only [medeLoopS]
    exact BoUpS.bind (boUpS_medeLoopS o a p) (fun _ => boUpS_medeLoopS o b q)
  | Noun.atom n, Need.both r h t => by simp only [medeLoopS]; exact boUpS_crashNeedS _ _ _
  | Noun.cell a b, Need.both r h t => by
    simp only [medeLoopS]
    exact BoUpS.bind (BoUpS.liftS (boUp_addOps _ _))
      (fun _ => BoUpS.bind (boUpS_medeLoopS o a h) (fun _ => boUpS_medeLoopS o b t))

mutual
theorem boUpS_walkLazyS {f : Nat → Sure CSet → CMS (TreapMap mugF) Unit} (hf : ∀ o s, BoUpS (f o s)) :
    ∀ (o : Nat) (l : Lazy CSet), BoUpS (walkLazyS f o l)
  | o, Lazy.mk s fk bd => by
    simp only [walkLazyS]
    apply BoUpS.bind (hf o s)
    intro _
    split
    · exact BoUpS.pure _
    · exact BoUpS.bind (boUpS_walkForksS hf fk) (fun _ => boUpS_walkBondsS hf bd)
theorem boUpS_walkForksS {f : Nat → Sure CSet → CMS (TreapMap mugF) Unit} (hf : ∀ o s, BoUpS (f o s)) :
    ∀ (fk : List ((Nat × Lazy CSet) × (Nat × Lazy CSet))), BoUpS (walkForksS f fk)
  | [] => by simp only [walkForksS]; exact BoUpS.pure _
  | ((oy, y), (on, n)) :: rest => by
    simp only [walkForksS]
    exact BoUpS.bind (boUpS_walkLazyS hf oy y)
      (fun _ => BoUpS.bind (boUpS_walkLazyS hf on n) (fun _ => boUpS_walkForksS hf rest))
theorem boUpS_walkBondsS {f : Nat → Sure CSet → CMS (TreapMap mugF) Unit} (hf : ∀ o s, BoUpS (f o s)) :
    ∀ (bd : List (Nat × Lazy CSet)), BoUpS (walkBondsS f bd)
  | [] => by simp only [walkBondsS]; exact BoUpS.pure _
  | (o, l) :: rest => by
    simp only [walkBondsS]
    exact BoUpS.bind (boUpS_walkLazyS hf o l) (fun _ => boUpS_walkBondsS hf rest)
end

theorem boUpS_medeLS (th : Jmp) (som : Noun) (laz : Lazy CSet) :
    BoUpS (medeLS th som laz : CMS (TreapMap mugF) Nat) := by
  unfold medeLS
  have hw : ∀ o, BoUpS (walkLazyS (Map := TreapMap mugF) (fun o sur => do
      let ned ← liftS (sureRequireLook sur)
      medeLoopS o som ned) o laz) := fun o =>
    boUpS_walkLazyS (fun o s => BoUpS.bind (BoUpS.liftS (boUp_sureRequireLook s)) (fun _ => boUpS_medeLoopS _ _ _)) o laz
  bo_up
  all_goals first | exact hw _ | skip

/-- **What `+mede` keeps at a soft map** (track S1): from a state with `drop` off the counters `re`
and `bo` do not go down and `drop` stays off.  For every `k` this is the statement `MedeKeepS k`
of `Compiler/CompRunSoftChain2.lean`, text for text. -/
theorem medeLS_keep (k : Noun) (th : Jmp) (laz : Lazy CSet) (gs gs' : GenSf (TreapMap mugF)) (o : Nat)
    (hd : gs.g.drop = false) (h : medeLS th k laz gs = some (o, gs')) :
    gs.g.re ≤ gs'.g.re ∧ gs.g.bo ≤ gs'.g.bo ∧ gs'.g.drop = false := by
  obtain ⟨r, d⟩ := (boUpS_medeLS th k laz).keep _ _ _ h
  exact ⟨r, ((boUpS_medeLS th k laz).le _ _ _ h).bo, d.trans hd⟩

theorem boUpS_collapseGateS (r o oLaz : Nat) (sur : Sure CSet) :
    BoUpS (collapseGateS r o oLaz sur : CMS (TreapMap mugF) Unit) := by
  unfold collapseGateS
  have h1 := boUp_sureRequireLook sur
  bo_up
  all_goals first | exact boUpS_crashNeedS _ _ _ | skip

theorem boUp_collapseHead (ned : Need) (there : Nat) : BoUp (collapseHead ned there : CM (TreapMap mugF) (Nat × Nat)) := by
  unfold collapseHead
  bo_up

attribute [local irreducible] walkLazyS in
theorem boUpS_collapseLazyAtomLS (nex : NextL CSet) :
    BoUpS (collapseLazyAtomLS nex : CMS (TreapMap mugF) (Option (Nat × Nat))) := by
  unfold collapseLazyAtomLS
  have h1 := boUp_sureRequireLook nex.laz.sure
  have hw : ∀ r there l, BoUpS (walkLazyS (Map := TreapMap mugF) (collapseGateS r there) there l) := fun r there l =>
    boUpS_walkLazyS (fun o s => boUpS_collapseGateS _ _ _ _) _ _
  bo_up
  all_goals first | exact boUp_collapseHead _ _ | exact hw _ _ _ | skip

theorem boUp_forl (r o : Nat) : BoUp (forl r o : CM (TreapMap mugF) (Nat × Nat)) := by
  unfold forl
  bo_up

theorem boUp_doneBlocks : BoUp (doneBlocks : CM (TreapMap mugF) (Nat × Nat)) := by
  unfold doneBlocks
  bo_up

theorem boUp_kernBoth (r d : Nat) {kh kt : Nat → List Pole → CM (TreapMap mugF) (List Pole)}
    (hh : ∀ x a, BoUp (kh x a)) (ht : ∀ x a, BoUp (kt x a)) (ops : List Pole) : BoUp (kernBoth r d kh kt ops) := by
  unfold kernBoth
  dsimp only
  have hc : BoUp (crashM : CM (TreapMap mugF) (List Pole)) := BoUp.crash
  bo_up
  all_goals first | exact hh _ _ | exact ht _ _ | exact hc | skip

theorem boUp_kernLoop : ∀ (ned : Need) (r : Nat) (ops : List Pole),
    BoUp (kernLoop r ned ops : CM (TreapMap mugF) (List Pole))
  | Need.none, r, ops => by simp only [kernLoop]; exact BoUp.pure _
  | Need.this d, r, ops => by
    simp only [kernLoop]
    split
    · exact BoUp.crash
    · exact BoUp.pure _
  | Need.pair p q, r, ops => by
    simp only [kernLoop]
    exact BoUp.bind boUp_re (fun rn => boUp_kernBoth r rn (fun x a => boUp_kernLoop p x a)
      (fun x a => boUp_kernLoop q x a) ops)
  | Need.both d h t, r, ops => by
    simp only [kernLoop]
    exact boUp_kernBoth r d (fun x a => boUp_kernLoop h x a) (fun x a => boUp_kernLoop t x a) ops

attribute [local irreducible] walkLazyS in
theorem boUpS_kernS (o : Nat) (laz : Lazy CSet) : BoUpS (kernS o laz : CMS (TreapMap mugF) Nat) := by
  unfold kernS
  have hw : ∀ (f : Nat → Sure CSet → CMS (TreapMap mugF) Unit), (∀ o s, BoUpS (f o s)) → BoUpS (walkLazyS f o laz) :=
    fun f hf => boUpS_walkLazyS hf o laz
  bo_up
  all_goals first
    | (apply hw
       intro oLaz sur
       have h1 := boUp_sureRequireLook sur
       bo_up
       all_goals first | exact boUp_kernLoop _ _ _ | skip)
    | skip

theorem boUpS_kerfS (nex : NextL CSet) : BoUpS (kerfS nex : CMS (TreapMap mugF) (Nat × Nat)) := by
  unfold kerfS
  exact BoUpS.bind (BoUpS.liftS (boUp_emit _)) (fun o => BoUpS.bind (boUpS_kernS o _) (fun r => BoUpS.pure _))

/-! ## Goals -/

/-- Two goals correspond. -/
def GoRel (ρ : Nat → Nat → Prop) : CGoalL CSet → GoalS CSet → Prop
  | CGoalL.pick _ _, GoalS.pick => True
  | CGoalL.done, GoalS.done => True
  | CGoalL.next laz _, GoalS.next l => LzRel ρ laz l
  | _, _ => False

theorem lzRel_this {ρ : Nat → Nat → Prop} (r : Nat) : LzRel ρ (Lazy.ofSure (lazyReg (S := CSet) r)) thisL :=
  lzRel_ofSure trivial rfl rfl

theorem lzRel_none {ρ : Nat → Nat → Prop} : LzRel ρ (Lazy.ofSure (Sure.bunt (S := CSet))) noneL :=
  lzRel_ofSure trivial rfl rfl

/-- **`+simple-next` against the goal `simple` of `+run-shape`.** -/
theorem simpleNextL_rel {ρ : Nat → Nat → Prop} {gL : CGoalL CSet} {gS : GoalS CSet} {g g' : Gen (TreapMap mugF)}
    {nex : NextL CSet} (hg : GoRel ρ gL gS) (h : simpleNextL gL g = some (nex, g')) :
    LzRel ρ nex.laz (simpleS gS) ∧ g.bo ≤ g'.bo := by
  rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l <;> try (exact False.elim hg)
  · simp only [simpleNextL] at h
    obtain ⟨r, g1, e1, h⟩ := st_bind h
    obtain ⟨o', g2, e2, h⟩ := st_bind h
    cases st_pure h
    exact ⟨lzRel_this r, by rw [(emit_bo e2).2, re_bo e1]; omega⟩
  · simp only [simpleNextL] at h
    obtain ⟨r, g1, e1, h⟩ := st_bind h
    obtain ⟨o', g2, e2, h⟩ := st_bind h
    cases st_pure h
    exact ⟨lzRel_this r, by rw [(emit_bo e2).2, re_bo e1]; omega⟩
  · simp only [simpleNextL] at h
    cases st_pure h
    exact ⟨hg, Nat.le_refl _⟩

/-! ## The simulation -/

/-- **The invariant of the two states**: `ρ` is one to one and bounded by `bo-gen` and `id-gen`
(`Inv`), and a block that `ρ` names is in `soft.gen` exactly when its identifier is in `sofs`
(`SfRel`, with the bounds that keep a new block and a new identifier soft on neither side). -/
structure SInv (ρ : Nat → Nat → Prop) (s : GenSf (TreapMap mugF)) (st : RSt CSet) : Prop where
  inv : Inv ρ s.g.bo st.idg
  sf : SfRel ρ s.g.bo st.idg s.isSoft (sofsHas st.sofs)

theorem SInv.up {ρ : Nat → Nat → Prop} {s s' : GenSf (TreapMap mugF)} {st : RSt CSet} (h : SInv ρ s st)
    (u : StUp s s') : SInv ρ s' st :=
  ⟨h.inv.mono u.bo (Nat.le_refl _), by rw [u.sf]; exact h.sf.mono u.bo (Nat.le_refl _)⟩

/-- A block emitted after the invariant held is not soft. -/
theorem SInv.fresh {ρ : Nat → Nat → Prop} {s s1 s2 : GenSf (TreapMap mugF)} {st : RSt CSet} (h : SInv ρ s st)
    (u1 : StUp s s1) (u2 : StUp s1 s2) {o : Nat} (ho : o = s1.g.bo) : s2.isSoft o = false := by
  rw [u2.sf, u1.sf]
  cases e : s.isSoft o with
  | false => rfl
  | true =>
    have h1 := h.sf.blk o e
    have h2 := u1.bo
    omega

/-- The block of an `+emit` is `bo-gen`, which goes up by one. -/
theorem emitS_fresh {s s' : GenSf (TreapMap mugF)} {b : Blob} {o : Nat}
    (h : liftS (emit b) s = some (o, s')) : o = s.g.bo ∧ s'.g.bo = s.g.bo + 1 := by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  exact emit_bo e

/-- The goals a simulation is asked at: every goal (`nxt = true`), or `%done` and `%pick` only
(`nxt = false`: the place of a `%6` whose case under `%next` is not proved). -/
def GoOK (nxt : Bool) (gL : CGoalL CSet) : Prop := nxt = false → ∀ laz th, gL ≠ CGoalL.next laz th

theorem goOK_true (gL : CGoalL CSet) : GoOK true gL := fun h => Bool.noConfusion h

theorem goOK_pick (nxt : Bool) (z o : Jmp) : GoOK nxt (CGoalL.pick z o : CGoalL CSet) := fun _ _ _ h => by cases h

theorem goOK_done (nxt : Bool) : GoOK nxt (CGoalL.done : CGoalL CSet) := fun _ _ _ h => by cases h

/-- **How a run moves the correspondence and the state of `+run`** (track M6): `ρ'` extends `ρ`
(`le`) by pairs whose block was made during the run (`new`), `bo-gen` does not go down (`bo`), and
every older block keeps its soft test (`sf`: `+soft-new` and `+soft-bond` write blocks of the run,
`+soft-ask` keeps the keys).  What the soft call needs: its middle block, made before the run of
the formula and named by no identifier yet, is still soft and still unnamed after that run. -/
structure RUp (ρ ρ' : Nat → Nat → Prop) (s s' : GenSf (TreapMap mugF)) : Prop where
  le : ∀ o i, ρ o i → ρ' o i
  new : ∀ o i, ρ' o i → ρ o i ∨ s.g.bo ≤ o
  bo : s.g.bo ≤ s'.g.bo
  sf : ∀ o, o < s.g.bo → s'.isSoft o = s.isSoft o

theorem RUp.of_up {ρ : Nat → Nat → Prop} {s s' : GenSf (TreapMap mugF)} (u : StUp s s') : RUp ρ ρ s s' :=
  ⟨fun _ _ h => h, fun _ _ h => Or.inl h, u.bo, fun _ _ => by rw [u.sf]⟩

theorem RUp.refl {ρ : Nat → Nat → Prop} {s : GenSf (TreapMap mugF)} : RUp ρ ρ s s := RUp.of_up (StUp.refl s)

theorem RUp.trans {ρ ρ1 ρ2 : Nat → Nat → Prop} {s s1 s2 : GenSf (TreapMap mugF)} (h1 : RUp ρ ρ1 s s1)
    (h2 : RUp ρ1 ρ2 s1 s2) : RUp ρ ρ2 s s2 :=
  ⟨fun o i h => h2.le _ _ (h1.le _ _ h),
   fun o i h => (h2.new o i h).elim (h1.new o i) (fun h' => Or.inr (Nat.le_trans h1.bo h')),
   Nat.le_trans h1.bo h2.bo,
   fun o ho => (h2.sf o (Nat.lt_of_lt_of_le ho h1.bo)).trans (h1.sf o ho)⟩

/-- One more pair, whose block is made during the run. -/
theorem RUp.add {ρ ρ1 : Nat → Nat → Prop} {s s1 : GenSf (TreapMap mugF)} (h : RUp ρ ρ1 s s1) {o i : Nat}
    (ho : s.g.bo ≤ o) : RUp ρ (ext1 ρ1 o i) s s1 :=
  ⟨fun o' i' h' => ext1_le _ _ _ _ _ (h.le _ _ h'),
   fun o' i' h' => (ext1_from ρ1 ho o' i' h').elim (h.new o' i') Or.inr, h.bo, h.sf⟩

/-- **The simulation of one run**: related goals, the invariant of the two states; the results are
related through an extension of the correspondence by blocks of the run (`RUp`), and the invariant
holds of the new states.  `nxt = false` asks it under `%done` and `%pick` only. -/
def SimAt (nxt : Bool) (R : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (R' : GoalS CSet → SM CSet (Laze CSet)) : Prop :=
  ∀ (gL : CGoalL CSet) (gS : GoalS CSet) (region : List Nat) (s s' : GenSf (TreapMap mugF)) (st st' : RSt CSet)
    (ρ : Nat → Nat → Prop) (nex : NextL CSet) (l : Laze CSet), GoOK nxt gL → GoRel ρ gL gS → SInv ρ s st →
    R gL region s = some (nex, s') → R' gS st = some (l, st') →
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l

/-- The run of a subformula under one register: the goal `[%next this]` of `+run-shape`. -/
theorem SimAt.this {R : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {R' : GoalS CSet → SM CSet (Laze CSet)} (h : SimAt true R R') {r : Nat} {th : Jmp} {region : List Nat}
    {s0 s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {ρ : Nat → Nat → Prop} {nex : NextL CSet} {l : Laze CSet}
    (hi : SInv ρ s0 st) (hB : StUp s0 s)
    (hr : R (CGoalL.next (Lazy.ofSure (lazyReg r)) th) region s = some (nex, s'))
    (hs : R' (GoalS.next thisL) st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s0 s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  obtain ⟨ρ', u, i, r⟩ := h (CGoalL.next (Lazy.ofSure (lazyReg r)) th) (GoalS.next thisL) _ _ _ _ _ _ _ _
    (goOK_true _) (lzRel_this r) (hi.up hB) hr hs
  exact ⟨ρ', (RUp.of_up hB).trans u, i, r⟩

/-- A run that is skipped (`+safe-fol-fol` of the formula of a call): the goal `[%none ~]` comes
back. -/
theorem simAt_const (th : Jmp) : SimAt true (fun _ _ => pure ⟨Lazy.ofSure (Sure.bunt (S := CSet)), th⟩) (fun _ => pure noneL) := by
  intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
  cases st_pure hr
  cases st_pure hs
  exact ⟨ρ, RUp.refl, hi, lzRel_none⟩

/-- `+simple-next` on the state with `soft.gen`. -/
theorem simpleNextS_rel {ρ : Nat → Nat → Prop} {gL : CGoalL CSet} {gS : GoalS CSet} {s s' : GenSf (TreapMap mugF)}
    {nex : NextL CSet} (hg : GoRel ρ gL gS) (h : liftS (simpleNextL gL) s = some (nex, s')) :
    LzRel ρ nex.laz (simpleS gS) ∧ StUp s s' := by
  obtain ⟨g1, e1, rfl⟩ := liftS_some h
  exact ⟨(simpleNextL_rel hg e1).1, StUp.gen (simpleNextL_rel hg e1).2⟩

/-- `+past` against `+laze-past` on the two states. -/
theorem pastS_rel {ρ : Nat → Nat → Prop} {env : CallEnv} {x : SccLoop.ShapeX} {nex nex' : NextL CSet} {nom : Nomm}
    {region : List Nat} {s s' : GenSf (TreapMap mugF)} {l l' : Laze CSet} {st st' : RSt CSet}
    (hr : LzRel ρ nex.laz l) (hi : SInv ρ s st)
    (hp : liftS (pastL env.cod nex nom region) s = some (nex', s'))
    (hs : lazePast (SccLoop.shapeEnvOf x env) l nom st = some (l', st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex'.laz l' := by
  obtain ⟨g', e, rfl⟩ := liftS_some hp
  obtain ⟨ρ', le, nw, bo, i, sf, r⟩ := pastL_rel (env := SccLoop.shapeEnvOf x env) rfl hr hi.inv hi.sf e hs
  exact ⟨ρ', ⟨le, nw, bo, fun _ _ => rfl⟩, ⟨i, sf⟩, r⟩

/-- **`+past-if` against `+laze-past-if`** on the two states (track M6, for the kept hints and
`%mean`): where the lock is small and the test `+sound` keeps the need, both keep it; otherwise the
need goes behind a new bond, a new block against a new identifier.  `+run` reads `+sound` as `snd`,
`+run-shape` as `soundS`: `hsnd` says they agree on the hinted formula where `soundS` answers
(track M7: `MeanOK.sound`; a crash of `soundS` is a crash of `+laze-past-if`). -/
theorem pastIfS_rel {ρ : Nat → Nat → Prop} {env : ShapeEnv} {snd : Nomm → NeedOrd → Bool} {nex nex' : NextL CSet}
    {nom : Nomm} {region : List Nat} {s s' : GenSf (TreapMap mugF)} {l l' : Laze CSet} {st st' : RSt CSet}
    (hsnd : ∀ ned v, soundS env nom ned = some v → snd nom ned = v) (hr : LzRel ρ nex.laz l) (hi : SInv ρ s st)
    (hp : liftS (pastIfL snd nex nom region) s = some (nex', s'))
    (hs : lazePastIf env l nom st = some (l', st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex'.laz l' := by
  obtain ⟨g', hq, rfl⟩ := liftS_some hp
  obtain ⟨laz, th⟩ := nex
  cases laz with
  | mk sr f bd =>
  cases l with
  | mk sr' f' b' =>
  obtain ⟨hn, e1, e2, rf, rb⟩ := lzRel_mk.1 hr
  unfold pastIfL at hq
  unfold lazePastIf at hs
  obtain ⟨kp, st1, ek, ht⟩ := st_bind hs
  simp only [Laze.sure] at ek
  have hk0 : kp = (HoonSet.small sr.lok && snd nom (needToOrd sr.ned)) ∧ st1 = st := by
    cases hsm : HoonSet.small sr.lok
    · simp only [e2, hsm, Bool.false_eq_true, ↓reduceIte] at ek
      cases st_pure ek
      exact ⟨rfl, rfl⟩
    · simp only [e1, e2, hsm, ↓reduceIte] at ek
      obtain ⟨ek', rfl⟩ := shLift_some ek
      exact ⟨by simp [hsm, hsnd _ _ ek'], rfl⟩
  obtain ⟨rfl, rfl⟩ := hk0
  cases hk : (HoonSet.small sr.lok && snd nom (needToOrd sr.ned))
  · have hc : ¬ (HoonSet.small (Lazy.mk sr f bd).sure.lok = true ∧
        snd nom (needToOrd (Lazy.mk sr f bd).sure.ned) = true) := by
      simp only [Lazy.sure]
      rw [Bool.and_eq_false_iff] at hk
      rintro ⟨h1, h2⟩
      rcases hk with h | h <;> simp_all
    rw [if_neg hc] at hq
    simp only [hk, Bool.false_eq_true, ↓reduceIte] at ht
    obtain ⟨o, g1, eo, hq⟩ := st_bind hq
    obtain ⟨u, g2, et, hq⟩ := st_bind hq
    cases st_pure hq
    obtain ⟨i, st2, ei, ht⟩ := st_bind ht
    cases ei
    cases st_pure ht
    obtain ⟨rfl, bo1⟩ := emit_bo eo
    have bo2 := setTag_bo et
    refine ⟨ext1 ρ s.g.bo st1.idg, ⟨ext1_le ρ _ _, ext1_from ρ (Nat.le_refl _), by simp only; omega,
      fun _ _ => rfl⟩, ⟨?_, ?_⟩, ?_⟩
    · have := hi.inv.ext (hi.inv.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl _)
      show Inv _ g'.bo (st1.idg + 1)
      rw [bo2, bo1]; exact this
    · have := hi.sf.ext (Nat.le_refl _) (Nat.le_refl _)
      show SfRel _ g'.bo (st1.idg + 1) s.isSoft (sofsHas st1.sofs)
      rw [bo2, bo1]; exact this
    · refine lzRel_mk.2 ⟨trivial, rfl, rfl, FkRel.mono (ext1_le ρ _ _) _ _ rf, ?_⟩
      simp only [BdRel]
      exact ⟨_, _, _, rfl, ext1_new ρ _ _, lzRel_mk.2 ⟨hn, e1, e2, fkRel_nil, bdRel_nil⟩,
        BdRel.mono (ext1_le ρ _ _) _ _ rb⟩
  · have hc : HoonSet.small (Lazy.mk sr f bd).sure.lok = true ∧
        snd nom (needToOrd (Lazy.mk sr f bd).sure.ned) = true := by
      simp only [Lazy.sure]
      rw [Bool.and_eq_true] at hk
      exact hk
    rw [if_pos hc] at hq
    simp only [hk, ↓reduceIte] at ht
    cases st_pure hq
    cases st_pure ht
    exact ⟨ρ, RUp.refl, hi, hr⟩

/-- **`+lazy-bound` against the identifier `+run-shape` takes after the body** (track M7, for
`%mean`): a new block against a new identifier, the body's lazy need behind it. -/
theorem lazyBoundS_rel {ρ : Nat → Nat → Prop} {nex nex' : NextL CSet} {region : List Nat}
    {s s' : GenSf (TreapMap mugF)} {l : Laze CSet} {st : RSt CSet}
    (hr : LzRel ρ nex.laz l) (hi : SInv ρ s st) (h : liftS (lazyBound nex region) s = some (nex', s')) :
    RUp ρ (ext1 ρ s.g.bo st.idg) s s' ∧ SInv (ext1 ρ s.g.bo st.idg) s' { st with idg := st.idg + 1 } ∧
      LzRel (ext1 ρ s.g.bo st.idg) nex'.laz (Laze.mk SureO.bunt [] [(st.idg, l)]) ∧ s'.g.bo = s.g.bo + 1 := by
  obtain ⟨g', hq, rfl⟩ := liftS_some h
  unfold lazyBound at hq
  obtain ⟨o, g1, eo, hq⟩ := st_bind hq
  obtain ⟨u, g2, et, hq⟩ := st_bind hq
  split at hq
  · cases st_pure hq
    obtain ⟨rfl, bo1⟩ := emit_bo eo
    have bo2 := setTag_bo et
    refine ⟨⟨ext1_le ρ _ _, ext1_from ρ (Nat.le_refl _), by simp only; omega, fun _ _ => rfl⟩, ⟨?_, ?_⟩, ?_,
      by simp only; omega⟩
    · have := hi.inv.ext (hi.inv.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl _)
      show Inv _ g'.bo (st.idg + 1)
      rw [bo2, bo1]; exact this
    · have := hi.sf.ext (Nat.le_refl _) (Nat.le_refl _)
      show SfRel _ g'.bo (st.idg + 1) s.isSoft (sofsHas st.sofs)
      rw [bo2, bo1]; exact this
    · refine lzRel_mk.2 ⟨trivial, rfl, rfl, fkRel_nil, ?_⟩
      simp only [BdRel]
      exact ⟨_, _, _, rfl, ext1_new ρ _ _, LzRel.mono (ext1_le ρ _ _) _ _ hr, rfl⟩
  · cases hq

/-- `+copy` against `+laze-copy` on the two states. -/
theorem copyS_rel {ρ : Nat → Nat → Prop} {first nex : NextL CSet} {second : Lazy CSet} {a' b' l : Laze CSet}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} (hi : SInv ρ s st) (ha : LzRel ρ first.laz a')
    (hb : LzRel ρ second b') (hc : liftS (copyL first second) s = some (nex, s'))
    (hs : (shLiftS (lazeCopy a' b') : SM CSet (Laze CSet)) st = some (l, st')) :
    StUp s s' ∧ SInv ρ s' st' ∧ LzRel ρ nex.laz l := by
  obtain ⟨g', e, rfl⟩ := liftS_some hc
  obtain ⟨c', ec, rc, bo⟩ := copyL_rel hi.inv ha hb e
  obtain ⟨el, rfl⟩ := shLift_some hs
  rw [ec] at el
  cases el
  exact ⟨StUp.gen bo, hi.up (StUp.gen bo), rc⟩

/-- **The steps of every case with two subformulas**: the first under its goal (any goal the
first run's simulation allows: `%next` in a case of two subformulas, the hint's own goal at a
dropped dynamic hint), `+past` by the second, the second under its goal, `+copy`. -/
theorem pair_steps {env : CallEnv} {x : SccLoop.ShapeX}
    {rA rB : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rA' rB' : GoalS CSet → SM CSet (Laze CSet)} {nA : Bool} (hA : SimAt nA rA rA') (hB : SimAt true rB rB')
    {nomB : Nomm} {region : List Nat} {gA : CGoalL CSet} {gA' : GoalS CSet} {lzB : Lazy CSet} {mB : Laze CSet}
    {ρ : Nat → Nat → Prop}
    {s s1 s2 s3 s' : GenSf (TreapMap mugF)} {st st1 st2 st3 st' : RSt CSet} {nex2 nex2' nex1 nex : NextL CSet}
    {l2 l2' l1 l : Laze CSet}
    (ga : GoOK nA gA) (ra : GoRel ρ gA gA') (rb : LzRel ρ lzB mB) (hi : SInv ρ s st)
    (e1 : rA gA region s = some (nex2, s1))
    (e2 : liftS (pastL env.cod nex2 nomB region) s1 = some (nex2', s2))
    (e3 : rB (CGoalL.next lzB nex2'.th) region s2 = some (nex1, s3))
    (e4 : liftS (copyL nex1 nex2'.laz) s3 = some (nex, s'))
    (f1 : rA' gA' st = some (l2, st1))
    (f2 : lazePast (SccLoop.shapeEnvOf x env) l2 nomB st1 = some (l2', st2))
    (f3 : rB' (GoalS.next mB) st2 = some (l1, st3))
    (f4 : (shLiftS (lazeCopy l1 l2') : SM CSet (Laze CSet)) st3 = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  obtain ⟨ρ1, le1, i1, r1⟩ := hA gA gA' _ _ _ _ _ _ _ _ ga ra hi e1 f1
  obtain ⟨ρ2, le2, i2, r2⟩ := pastS_rel r1 i1 e2 f2
  have rb2 : LzRel ρ2 lzB mB := LzRel.mono (le1.trans le2).le _ _ rb
  obtain ⟨ρ3, le3, i3, r3⟩ := hB (CGoalL.next lzB _) (GoalS.next mB) _ _ _ _ _ _ _ _ (goOK_true _) rb2 i2 e3 f3
  obtain ⟨u4, i4, rc⟩ := copyS_rel i3 r3 (LzRel.mono le3.le _ _ r2) e4 f4
  exact ⟨ρ3, (le1.trans le2).trans (le3.trans (RUp.of_up u4)), i4, rc⟩

/-- **The tail of every case with two subformulas**, as the two runs write it. -/
theorem pair_tail {env : CallEnv} {x : SccLoop.ShapeX}
    {rA rB : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rA' rB' : GoalS CSet → SM CSet (Laze CSet)} (hA : SimAt true rA rA') (hB : SimAt true rB rB') (nomB : Nomm)
    {region : List Nat} {lzA lzB : Lazy CSet} {thA : Jmp} {mA mB : Laze CSet} {ρ : Nat → Nat → Prop}
    {s0 s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {nex : NextL CSet} {l : Laze CSet}
    (ra : LzRel ρ lzA mA) (rb : LzRel ρ lzB mB) (hi : SInv ρ s0 st) (hB' : StUp s0 s)
    (hr : (do
      let nex2 ← rA (CGoalL.next lzA thA) region
      let nex2 ← liftS (pastL env.cod nex2 nomB region)
      let nex1 ← rB (CGoalL.next lzB nex2.th) region
      liftS (copyL nex1 nex2.laz)) s = some (nex, s'))
    (hs : (do
      let l2 ← rA' (GoalS.next mA)
      let l2 ← lazePast (SccLoop.shapeEnvOf x env) l2 nomB
      let l1 ← rB' (GoalS.next mB)
      shLiftS (lazeCopy l1 l2)) st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s0 s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  obtain ⟨nex2, s1, e1, hr1⟩ := st_bind hr
  obtain ⟨nex2', s2, e2, hr2⟩ := st_bind hr1
  obtain ⟨nex1, s3, e3, hr3⟩ := st_bind hr2
  obtain ⟨l2, st1, f1, hs1⟩ := st_bind hs
  obtain ⟨l2', st2, f2, hs2⟩ := st_bind hs1
  obtain ⟨l1, st3, f3, hs3⟩ := st_bind hs2
  obtain ⟨ρ', u, i, r⟩ := pair_steps (gA := CGoalL.next lzA thA) (gA' := GoalS.next mA) hA hB (goOK_true _) ra rb
    (hi.up hB') e1 e2 e3 hr3 f1 f2 f3 hs3
  exact ⟨ρ', (RUp.of_up hB').trans u, i, r⟩

/-! ## `%6` -/

theorem GoRel.mono {ρ ρ' : Nat → Nat → Prop} (hρ : ∀ o i, ρ o i → ρ' o i) {gL : CGoalL CSet} {gS : GoalS CSet}
    (h : GoRel ρ gL gS) : GoRel ρ' gL gS := by
  rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim h)
  · trivial
  · trivial
  · exact LzRel.mono hρ _ _ h

/-- **`+lazy-shut` against the test `+laze-big` of `+run-shape`**, where a block that `ρ` names is
in `soft.gen` exactly when its identifier is soft (`so`): a big need is shut into one register
(`this`), another one is kept. -/
theorem lazyShutS_rel {ρ : Nat → Nat → Prop} {o : Nat} {laz laz' : Lazy CSet} {lz : Laze CSet}
    {s s' : GenSf (TreapMap mugF)} {so : Nat → Bool} (hss : ∀ o i, ρ o i → s.isSoft o = so i)
    (hr : LzRel ρ laz lz) (h : lazyShutS o laz s = some (laz', s')) :
    StUp s s' ∧ LzRel ρ laz' (if lazeBig so lz then thisL else lz) := by
  have hb : Lazy.lazyBig (Lazy.softLess s.isSoft laz) = lazeBig so lz := lazyBig_rel hss hr
  unfold lazyShutS at h
  simp only [withSoft] at h
  rw [← hb]
  cases hbig : Lazy.lazyBig (Lazy.softLess s.isSoft laz)
  · rw [hbig] at h
    simp only [Bool.not_false, ↓reduceIte] at h
    cases st_pure h
    refine ⟨StUp.refl _, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hr
  · rw [hbig] at h
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨r, s1, e1, h⟩ := st_bind h
    cases st_pure h
    refine ⟨(boUpS_kernS _ _).le _ _ _ e1, ?_⟩
    simp only [↓reduceIte]
    exact lzRel_this r

/-- A simulation under every goal is one under `%done` and `%pick`. -/
theorem SimAt.pick {nxt : Bool} {R : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {R' : GoalS CSet → SM CSet (Laze CSet)} (h : SimAt nxt R R') : SimAt false R R' :=
  fun gL gS region s s' st st' ρ nex l hgo => h gL gS region s s' st st' ρ nex l (fun _ => hgo rfl)

/-- **The tail of `%6` where the test runs under `%pick`** (track M8, from `+past-fork` on; the end
of `six_branch` and of the simple path under `%next`): `+past-fork`, the test under `%pick`,
`+lazy-shut` of a big need, `+copy`. -/
theorem six_tail {env : CallEnv} {x : SccLoop.ShapeX}
    {rp : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)} {rp' : GoalS CSet → SM CSet (Laze CSet)}
    (hp : SimAt false rp rp') (hup : ∀ g, SoUp (rp' g)) (p : Nomm) {region : List Nat} {ρ : Nat → Nat → Prop}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {yes nuh : Nat} {lazy0 : Lazy CSet} {lz0 : Laze CSet}
    {nex : NextL CSet} {l : Laze CSet} (hi : SInv ρ s st) (h0 : LzRel ρ lazy0 lz0)
    (hr : (do
      let lazy ← liftS (liftO (Lazy.pastFork env.cod lazy0 p))
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      withSoft fun sf => if !(Lazy.lazyBig (Lazy.softLess sf lazy)) then liftS (copyL nexCond lazy) else do
        let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
        let lazy ← lazyShutS o lazy
        liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)) s = some (nex, s'))
    (hs : (do
      let lazy ← shLiftS (lazePastFork (SccLoop.shapeEnvOf x env) lz0 p)
      let st ← get
      let lazy := if lazeBig (sofsHas st.sofs) lazy then thisL else lazy
      let lc ← rp' GoalS.pick
      shLiftS (lazeCopy lc lazy)) st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  -- `+past-fork`
  obtain ⟨lazy, s7, e7, hr1⟩ := st_bind hr
  clear hr
  obtain ⟨g7, e7', rfl⟩ := liftS_some e7
  clear e7
  obtain ⟨a1, ea1, eg7⟩ : ∃ a1, Lazy.pastFork env.cod lazy0 p = some a1 ∧ (a1, s.g) = (lazy, g7) := by
    unfold liftO at e7'
    obtain ⟨a1, h1, h2⟩ := Option.map_eq_some_iff.1 e7'
    exact ⟨a1, h1, h2⟩
  cases eg7
  obtain ⟨nexCond, s8, e8, hr2⟩ := st_bind hr1
  clear hr1
  obtain ⟨lz2, st4, f4, hs1⟩ := st_bind hs
  clear hs
  obtain ⟨f4', rfl⟩ := shLift_some f4
  clear f4
  obtain ⟨b1, eb1, rpf⟩ := pastFork_rel (env := SccLoop.shapeEnvOf x env) rfl h0 ea1
  rw [eb1] at f4'
  cases f4'
  obtain ⟨stg, st5, f5, hs2⟩ := st_bind hs1
  clear hs1
  cases f5
  obtain ⟨lc, st6, f6, hs3⟩ := st_bind hs2
  clear hs2
  -- the test
  have U7 : StUp s ⟨s.g, s.soft⟩ := StUp.gen (Nat.le_refl _)
  obtain ⟨ρ4, le4, i4, r4⟩ := hp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) GoalS.pick _ _ _ _ _ _ _ _ (goOK_pick _ _ _)
    trivial (hi.up U7) e8 f6
  have rl := LzRel.mono le4.le _ _ rpf
  have R8 : RUp ρ ρ4 s s8 := (RUp.of_up U7).trans le4
  -- the soft identifiers of the need are those of the state BEFORE the test: `+run-shape` tests
  -- `+laze-big` before it runs the test of the `%6`, `+run` tests `+lazy-big` after
  have hup6 := (hup GoalS.pick).le _ _ _ f6
  have hss : ∀ o i, ρ o i → s8.isSoft o = sofsHas st4.sofs i :=
    fun o i h => (i4.sf.eq o i (le4.le o i h)).trans (hup6.2 i (hi.inv.bnd o i h).2)
  have hb : Lazy.lazyBig (Lazy.softLess s8.isSoft lazy) = lazeBig (sofsHas st4.sofs) lz2 := lazyBig_rel hss rpf
  simp only [withSoft] at hr2
  refine ⟨ρ4, ?_⟩
  cases hbig : Lazy.lazyBig (Lazy.softLess s8.isSoft lazy)
  · rw [hbig] at hr2
    simp only [Bool.not_false, ↓reduceIte] at hr2
    have hs7 : (shLiftS (lazeCopy lc lz2) : SM CSet (Laze CSet)) st6 = some (l, st') := by
      have h0 : lazeBig (sofsHas st4.sofs) lz2 = false := by rw [← hb, hbig]
      simpa only [h0, Bool.false_eq_true, ↓reduceIte] using hs3
    obtain ⟨u, i, r⟩ := copyS_rel i4 r4 rl hr2 hs7
    exact ⟨R8.trans (RUp.of_up u), i, r⟩
  · rw [hbig] at hr2
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr2
    obtain ⟨o, s9, e9, hr9⟩ := st_bind hr2
    obtain ⟨lazy', s10, e10, hr10⟩ := st_bind hr9
    have u9 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e9
    obtain ⟨u10, rl'⟩ := lazyShutS_rel (fun o i h => by rw [u9.sf]; exact hss o i h) rpf e10
    obtain ⟨u, i, r⟩ := copyS_rel (first := ⟨nexCond.laz, jmp0 o⟩) ((i4.up u9).up u10) r4 (LzRel.mono le4.le _ _ rl')
      hr10 hs3
    exact ⟨R8.trans (RUp.of_up ((u9.trans u10).trans u)), i, r⟩

/-- **`%6` where the branches run under the goal itself** (`%done`, `%pick`: lines 4153 to 4183
against `sixBranch`): the two branches, two new blocks against the two identifiers of
`+laze-sect`, then the tail (`six_tail`: `+past-fork`, the test under `%pick`, `+lazy-shut` of a big
need, `+copy`). -/
theorem six_branch {env : CallEnv} {x : SccLoop.ShapeX}
    {rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rp' rq' rr' : GoalS CSet → SM CSet (Laze CSet)} (hp : SimAt false rp rp') (hup : ∀ g, SoUp (rp' g)) {nxt : Bool}
    (hq : SimAt nxt rq rq')
    (hrr : SimAt nxt rr rr') (p : Nomm) {gL : CGoalL CSet} {gS : GoalS CSet} {region : List Nat} {ρ : Nat → Nat → Prop}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {nex : NextL CSet} {l : Laze CSet}
    (hgo : GoOK nxt gL) (hg : GoRel ρ gL gS) (hi : SInv ρ s st)
    (hr : (do
      let nex1 ← rr gL region
      let nex0 ← rq gL region
      let yes ← liftS (emit ⟨[], [], Termin.hop nex0.th⟩)
      let nuh ← liftS (emit ⟨[], [], Termin.hop nex1.th⟩)
      liftS (setTag yes region)
      liftS (setTag nuh region)
      if nex0.th.args ≠ [] then fun _ => Option.none else
      if nex1.th.args ≠ [] then fun _ => Option.none else
      let lazy ← liftS (liftO (Lazy.pastFork env.cod (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p))
      let nexCond ← rp (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region
      withSoft fun sf => if !(Lazy.lazyBig (Lazy.softLess sf lazy)) then liftS (copyL nexCond lazy) else do
        let o ← liftS (emit ⟨[], [], Termin.hop nexCond.th⟩)
        let lazy ← lazyShutS o lazy
        liftS (copyL ⟨nexCond.laz, jmp0 o⟩ lazy)) s = some (nex, s'))
    (hs : sixBranch (SccLoop.shapeEnvOf x env) rp' rq' rr' p gS st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  obtain ⟨nex1, s1, e1, hr1⟩ := st_bind hr
  obtain ⟨nex0, s2, e2, hr2⟩ := st_bind hr1
  obtain ⟨yes, s3, e3, hr3⟩ := st_bind hr2
  obtain ⟨nuh, s4, e4, hr4⟩ := st_bind hr3
  obtain ⟨u5, s5, e5, hr5⟩ := st_bind hr4
  obtain ⟨u6, s6, e6, hr6⟩ := st_bind hr5
  clear hr hr1 hr2 hr3 hr4 hr5
  split at hr6
  · cases hr6
  split at hr6
  · cases hr6
  unfold sixBranch at hs
  obtain ⟨l1, st1, f1, hs1⟩ := st_bind hs
  obtain ⟨l0, st2, f2, hs2⟩ := st_bind hs1
  obtain ⟨lz, st3, f3, hs3⟩ := st_bind hs2
  clear hs hs1 hs2
  -- the branches
  obtain ⟨ρ1, le1, i1, r1⟩ := hrr gL gS _ _ _ _ _ _ _ _ hgo hg hi e1 f1
  obtain ⟨ρ2, le2, i2, r2⟩ := hq gL gS _ _ _ _ _ _ _ _ hgo (hg.mono le1.le) i1 e2 f2
  -- the two blocks and the two identifiers
  obtain ⟨g3, e3', rfl⟩ := liftS_some e3
  obtain ⟨g4, e4', rfl⟩ := liftS_some e4
  obtain ⟨g5, e5', rfl⟩ := liftS_some e5
  obtain ⟨g6, e6', rfl⟩ := liftS_some e6
  obtain ⟨rfl, bo3⟩ := emit_bo e3'
  obtain ⟨rfl, bo4⟩ := emit_bo e4'
  have bo5 := setTag_bo e5'
  have bo6 := setTag_bo e6'
  unfold lazeSect at f3
  obtain ⟨o0, sa, ea, f3⟩ := st_bind f3
  obtain ⟨o1, sb, eb, f3⟩ := st_bind f3
  cases ea
  cases eb
  cases st_pure f3
  have i3 : SInv (ext1 (ext1 ρ2 s2.g.bo st2.idg) g3.bo (st2.idg + 1)) ⟨g6, s2.soft⟩
      ⟨st2.idg + 1 + 1, st2.sofs⟩ := by
    have e : g6.bo = g3.bo + 1 := by rw [bo6, bo5, bo4]
    refine ⟨?_, ?_⟩
    · have h1 := i2.inv.ext (i2.inv.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl _)
      have h2 := h1.ext (h1.unnamed (Nat.le_of_eq bo3.symm)) (Nat.lt_succ_self _) (Nat.le_succ_of_le (Nat.le_of_eq bo3.symm))
        (Nat.le_refl _)
      show Inv _ g6.bo (st2.idg + 1 + 1)
      rw [e]
      exact h2
    · have h1 := i2.sf.ext (Nat.le_refl _) (Nat.le_refl _)
      have h2 := h1.ext (Nat.le_of_eq bo3.symm) (Nat.le_refl _)
      show SfRel _ g6.bo (st2.idg + 1 + 1) s2.isSoft (sofsHas st2.sofs)
      rw [e]
      exact h2
  have le3 : ∀ o i, ρ2 o i → ext1 (ext1 ρ2 s2.g.bo st2.idg) g3.bo (st2.idg + 1) o i :=
    fun o i h => ext1_le _ _ _ _ _ (ext1_le _ _ _ _ _ h)
  have rsect : LzRel (ext1 (ext1 ρ2 s2.g.bo st2.idg) g3.bo (st2.idg + 1))
      (Lazy.mk Sure.bunt [((s2.g.bo, nex0.laz), (g3.bo, nex1.laz))] [])
      (Laze.mk SureO.bunt [((st2.idg, l0), (st2.idg + 1, l1))] []) := by
    refine lzRel_mk.2 ⟨trivial, rfl, rfl, ?_, bdRel_nil⟩
    simp only [FkRel]
    exact ⟨_, _, _, _, _, rfl, ext1_le _ _ _ _ _ (ext1_new _ _ _), ext1_new _ _ _, LzRel.mono le3 _ _ r2,
      LzRel.mono (fun o i h => le3 _ _ (le2.le _ _ h)) _ _ r1, rfl⟩
  have R6 : RUp ρ (ext1 (ext1 ρ2 s2.g.bo st2.idg) g3.bo (st2.idg + 1)) s ⟨g6, s2.soft⟩ := by
    have b12 := (le1.trans le2).bo
    refine (((le1.trans le2).trans (RUp.of_up (StUp.gen (g' := g6) ?_))).add ?_).add ?_
    · rw [bo6, bo5, bo4, bo3]; omega
    · exact b12
    · rw [bo3]; omega
  -- the tail, from `+past-fork` on
  obtain ⟨ρ4, le4, i4, r4⟩ := six_tail (env := env) (x := x) hp hup p i3 rsect hr6 hs3
  exact ⟨ρ4, R6.trans le4, i4, r4⟩

/-! ## `%6` under `%next`: the arm pairs (track M7) -/

theorem sectStep_bo {rid : Nat} {yes : Bool} {made : TreapMap mugF (Nat × List Nat)} {acc acc' : SectAcc (TreapMap mugF)}
    {k : Nat} {g g' : Gen (TreapMap mugF)} (h : sectStep rid yes made acc k g = some (acc', g')) : g'.bo = g.bo := by
  unfold sectStep at h
  split at h
  · cases h; rfl
  · split at h
    · cases h; rfl
    · split at h
      · cases h; rfl
      · cases h; rfl

theorem foldlM_sectStep_bo {rid : Nat} {yes : Bool} {made : TreapMap mugF (Nat × List Nat)} :
    ∀ (ks : List Nat) (acc acc' : SectAcc (TreapMap mugF)) (g g' : Gen (TreapMap mugF)),
    (ks.foldlM (sectStep rid yes made) acc : CM (TreapMap mugF) (SectAcc (TreapMap mugF))) g = some (acc', g') →
    g'.bo = g.bo
  | [], acc, acc', g, g', h => by
    simp only [List.foldlM] at h
    cases st_pure h
    rfl
  | k :: ks, acc, acc', g, g', h => by
    simp only [List.foldlM] at h
    obtain ⟨a1, g1, h1, h2⟩ := st_bind h
    rw [foldlM_sectStep_bo ks _ _ _ _ h2, sectStep_bo h1]

theorem jabBlock_bo {o : Nat} {f : Blob → Option Blob} {g g' : Gen (TreapMap mugF)} {u : Unit}
    (h : jabBlock o f g = some (u, g')) : g'.bo = g.bo := by
  unfold jabBlock at h
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b', -, h⟩ := Option.map_eq_some_iff.mp h
  cases h
  rfl

/-- The threading of `+sect` keeps `bo-gen`. -/
theorem sectThread_bo {rid o0end o1end : Nat} {cB cW : TreapMap mugF (Nat × List Nat)} {g g' : Gen (TreapMap mugF)}
    {u : Unit} (e : (sectThread rid o0end o1end cB cW : CM (TreapMap mugF) Unit) g = some (u, g')) : g'.bo = g.bo := by
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  rotate_left
  · cases e
  split at e
  · cases e
  obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨acc1, gf1, hf1, e⟩ := st_bind e
  obtain ⟨acc2, gf2, hf2, e⟩ := st_bind e
  obtain ⟨u4, gh1, hj1, e⟩ := st_bind e
  obtain ⟨u5, gh2, hj2, hj3⟩ := st_bind e
  rw [jabBlock_bo hj3, jabBlock_bo hj2, jabBlock_bo hj1, foldlM_sectStep_bo _ _ _ _ _ hf2,
    foldlM_sectStep_bo _ _ _ _ _ hf1]

/-- **`+sect` against `+laze-sect`** (track M7): the two blocks where the branches begin against the
two identifiers of the fork, new on both sides. -/
theorem sectS_rel {ρ : Nat → Nat → Prop} {nex0 nex1 : NextL CSet} {o0end o1end : Nat} {rb : List Nat}
    {cB cW : TreapMap mugF (Nat × List Nat)} {s s' : GenSf (TreapMap mugF)} {lz : Lazy CSet} {yes nuh : Nat}
    {l0 l1 l : Laze CSet} {st st' : RSt CSet}
    (h0 : LzRel ρ nex0.laz l0) (h1 : LzRel ρ nex1.laz l1) (hi : SInv ρ s st)
    (h : liftS (sect nex0 nex1 o0end o1end rb cB cW) s = some ((lz, yes, nuh), s'))
    (hs : lazeSect l0 l1 st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' lz l := by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  clear h
  cases rb with
  | nil => cases e
  | cons rid rest =>
  unfold sect at e
  have h := e
  clear e
  obtain ⟨o0b, g1, a1, h⟩ := st_bind h
  obtain ⟨o1b, g2, a2, h⟩ := st_bind h
  obtain ⟨u3, g3, a3, h⟩ := st_bind h
  obtain ⟨u4, g4, a4, h⟩ := st_bind h
  obtain ⟨g5, g5', a5, h⟩ := st_bind h
  simp only [get, getThe, MonadStateOf.get, StateT.get, Option.some.injEq, Prod.mk.injEq] at a5
  obtain ⟨rfl, rfl⟩ := a5
  try dsimp only at h
  have hrest : ∃ g6 : Gen (TreapMap mugF), g6.bo = g4.bo ∧
      ((if nex0.th.args ≠ [] then fun _ => Option.none else
        if nex1.th.args ≠ [] then fun _ => Option.none
        else pure (Lazy.mk Sure.bunt [((o0b, nex0.laz), (o1b, nex1.laz))] [], o0b, o1b)) :
          CM (TreapMap mugF) (Lazy CSet × Nat × Nat)) g6 = some ((lz, yes, nuh), g') := by
    split at h
    · exact ⟨g4, rfl, h⟩
    · obtain ⟨u6, g6, a6, h⟩ := st_bind h
      exact ⟨g6, sectThread_bo a6, h⟩
  obtain ⟨g6, b6, h⟩ := hrest
  split at h
  · cases h
  split at h
  · cases h
  cases st_pure h
  obtain ⟨rfl, b1⟩ := emit_bo a1
  obtain ⟨rfl, b2⟩ := emit_bo a2
  have b3 := setTag_bo a3
  have b4 := setTag_bo a4
  unfold lazeSect at hs
  obtain ⟨i0, st1, f1, hs⟩ := st_bind hs
  obtain ⟨i1, st2, f2, hs⟩ := st_bind hs
  simp only [idS, Option.some.injEq, Prod.mk.injEq] at f1 f2
  obtain ⟨rfl, rfl⟩ := f1
  obtain ⟨rfl, rfl⟩ := f2
  cases st_pure hs
  have hB : g'.bo = s.g.bo + 2 := by omega
  have i1 := hi.inv.ext (hi.inv.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl st.idg)
  have i2 := i1.ext (i1.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl (st.idg + 1))
  have f1 := hi.sf.ext (Nat.le_refl _) (Nat.le_refl st.idg)
  have f2 := f1.ext (Nat.le_refl _) (Nat.le_refl (st.idg + 1))
  refine ⟨ext1 (ext1 ρ s.g.bo st.idg) (s.g.bo + 1) (st.idg + 1),
    ⟨fun o i h => ext1_le _ _ _ _ _ (ext1_le _ _ _ _ _ h), fun o i h => ?_, by simp only; omega, fun _ _ => rfl⟩,
    ⟨?_, ?_⟩, ?_⟩
  · rcases h with (h | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Nat.le_refl _)
    · exact Or.inr (Nat.le_succ _)
  · show Inv _ g'.bo (st.idg + 1 + 1)
    rw [hB]; exact i2
  · show SfRel _ g'.bo (st.idg + 1 + 1) s.isSoft (sofsHas st.sofs)
    rw [hB]; exact f2
  · refine lzRel_mk.2 ⟨trivial, rfl, rfl, ?_, bdRel_nil⟩
    simp only [FkRel]
    exact ⟨_, _, _, _, _, rfl, Or.inl (ext1_new _ _ _), by rw [b1]; exact ext1_new _ _ _,
      LzRel.mono (fun o i h => ext1_le _ _ _ _ _ (ext1_le _ _ _ _ _ h)) _ _ h0,
      LzRel.mono (fun o i h => ext1_le _ _ _ _ _ (ext1_le _ _ _ _ _ h)) _ _ h1, rfl⟩

/-- A copy of a need is `none` only where the need is. -/
theorem NCopy.none_of : ∀ {ned n : Need}, NCopy ned n → n = Need.none → ned = Need.none
  | Need.none, Need.none, _, _ => rfl
  | Need.this _, Need.this _, _, e => by cases e
  | Need.pair _ _, Need.pair _ _, _, e => by cases e
  | Need.both _ _ _, Need.both _ _ _, _, e => by cases e

/-- A copy of an `NN` need is `NN` (track M7, for `+fork-sure`). -/
theorem NCopy.nn : ∀ {ned n : Need}, NCopy ned n → NN ned → NN n
  | Need.none, Need.none, _, _ => trivial
  | Need.this _, Need.this _, _, _ => trivial
  | Need.pair _ _, Need.pair _ _, h, hn =>
    ⟨h.1.nn hn.1, h.2.nn hn.2.1, fun e => hn.2.2 ⟨h.1.none_of e.1, h.2.none_of e.2⟩⟩
  | Need.both _ _ _, Need.both _ _ _, h, hn =>
    ⟨h.1.nn hn.1, h.2.nn hn.2.1, fun e => hn.2.2 ⟨h.1.none_of e.1, h.2.none_of e.2⟩⟩

/-- **`+fork-sure`** against the halves of `+run-shape`'s `%6` with no fork (track M7): each half
is the sure need of the goal on fresh registers, related to the goal's `laze` with its forks and
bonds dropped (`[%next [sure ~ ~]]` of `sixBranch`). -/
theorem forkSure_rel {ρ : Nat → Nat → Prop} {sur : Sure CSet} {s' : SureO CSet} {o o0 o1 : Nat}
    {g g' : Gen (TreapMap mugF)} {s0 s1 : Sure CSet} (hn : NN sur.ned) (e1 : s'.ned = needToOrd sur.ned)
    (e2 : s'.lok = sur.lok) (h : forkSure sur o o0 o1 g = some ((s0, s1), g')) :
    LzRel ρ (Lazy.ofSure s0) (Laze.mk s' [] []) ∧ LzRel ρ (Lazy.ofSure s1) (Laze.mk s' [] []) ∧
      g.bo ≤ g'.bo := by
  unfold forkSure at h
  obtain ⟨⟨n0, n1⟩, g1, hf, h⟩ := st_bind h
  cases st_pure h
  unfold forkNeed at hf
  obtain ⟨⟨m0, m1⟩, ga, hga, hf⟩ := st_bind hf
  obtain ⟨barg, gb, hgb, hf⟩ := st_bind hf
  obtain ⟨u1, gc, hgc, hf⟩ := st_bind hf
  obtain ⟨u2, gd, hgd, hf⟩ := st_bind hf
  cases st_pure hf
  obtain ⟨⟨k, rfl⟩, c0, c1, -⟩ := forkNeedGo_spec _ _ _ _ _ hga
  have b1 := (emit_bo hgb).2
  have b2 := emir_bo hgc
  have b3 := emir_bo hgd
  refine ⟨lzRel_ofSure (c0.nn hn) (by rw [e1, c0.ord]) e2, lzRel_ofSure (c1.nn hn) (by rw [e1, c1.ord]) e2, ?_⟩
  simp only at b1
  omega

/-! ## The direct call -/

/-- **`CodPure`** (until track M8 the NAMED HYPOTHESIS 1 of the fragment, a part of `CallsOK`; the
direct call now reads it off `MeanOK.pure`): the flag `pure` of the callee as `+run` reads it (a
loobean, `pure:(~(got by code.long-ska) b)`, line 3951) is the flag `+run-shape` reads (through
`+got:by`: `ShapeEnv.pure = env.cod`, line 4447), that is, the callee has a code entry. -/
def CodPure (env : CallEnv) (b : Bell) : Prop := env.cod b = some (env.pure b)

/-- **NAMED HYPOTHESIS 2 of the fragment, `SofAgreeAt`** (track M6; tracks M4, M5 asked `NoSoftAt`,
both tests false): at a direct call with no memo key the two soft tests agree: `sof` of `+run`
(lines 3967 to 3974, `CallEnv.sof`) and the test of `+run-shape` (lines 4466 to 4472, `softTest`).
They are two functions, equal at the final views (L2, `tabOf_sof`). -/
def SofAgreeAt (x : SccLoop.ShapeX) (env : CallEnv) (sup : Option Nomm) (p q : Nomm) (b : Bell) : Prop :=
  ∀ bNed, env.need b = some bNed →
    softTest (SccLoop.shapeEnvOf x env) p q b Option.none bNed
      (if (SccLoop.shapeEnvOf x env).jet b then NeedOrd.none else (SccLoop.shapeEnvOf x env).sure b) sup =
      some (env.sof (made p sup) p q b bNed)

/-- **A property of every direct call of a nomm** (`sup` as `+run` threads it: the first part of a
`%7` for its second): `P sup p q b` at every `[%2 p q [~ b k]]`. -/
def CallsAll (P : Option Nomm → Nomm → Nomm → Bell → Prop) : Option Nomm → Nomm → Prop
  | sup, Nomm.cons p q => CallsAll P sup p ∧ CallsAll P sup q
  | _, Nomm.n0 _ => True
  | _, Nomm.n1 _ => True
  | sup, Nomm.n2 p q Option.none => CallsAll P sup p ∧ CallsAll P sup q
  | sup, Nomm.n2 p q (some (b, _)) => CallsAll P sup p ∧ CallsAll P sup q ∧ P sup p q b
  | sup, Nomm.n3 p => CallsAll P sup p
  | sup, Nomm.n4 p => CallsAll P sup p
  | sup, Nomm.n5 p q => CallsAll P sup p ∧ CallsAll P sup q
  | sup, Nomm.n6 p q r => CallsAll P sup p ∧ CallsAll P sup q ∧ CallsAll P sup r
  | sup, Nomm.n7 p q => CallsAll P sup p ∧ CallsAll P (some p) q
  | sup, Nomm.n10 _ v q => CallsAll P sup v ∧ CallsAll P sup q
  | sup, Nomm.n11s _ q _ => CallsAll P sup q
  | sup, Nomm.n11d _ h q _ => CallsAll P sup h ∧ CallsAll P sup q
  | sup, Nomm.mean p _ q _ _ => CallsAll P sup p ∧ CallsAll P sup q
  | sup, Nomm.n12 p q => CallsAll P sup p ∧ CallsAll P sup q

/-- `CallsAll`, decided. -/
def callsAllB (P : Option Nomm → Nomm → Nomm → Bell → Bool) : Option Nomm → Nomm → Bool
  | sup, Nomm.cons p q => callsAllB P sup p && callsAllB P sup q
  | _, Nomm.n0 _ => true
  | _, Nomm.n1 _ => true
  | sup, Nomm.n2 p q Option.none => callsAllB P sup p && callsAllB P sup q
  | sup, Nomm.n2 p q (some (b, _)) => callsAllB P sup p && callsAllB P sup q && P sup p q b
  | sup, Nomm.n3 p => callsAllB P sup p
  | sup, Nomm.n4 p => callsAllB P sup p
  | sup, Nomm.n5 p q => callsAllB P sup p && callsAllB P sup q
  | sup, Nomm.n6 p q r => callsAllB P sup p && callsAllB P sup q && callsAllB P sup r
  | sup, Nomm.n7 p q => callsAllB P sup p && callsAllB P (some p) q
  | sup, Nomm.n10 _ v q => callsAllB P sup v && callsAllB P sup q
  | sup, Nomm.n11s _ q _ => callsAllB P sup q
  | sup, Nomm.n11d _ h q _ => callsAllB P sup h && callsAllB P sup q
  | sup, Nomm.mean p _ q _ _ => callsAllB P sup p && callsAllB P sup q
  | sup, Nomm.n12 p q => callsAllB P sup p && callsAllB P sup q

/-- From one property of the direct calls to another, `Q` with a property `R` of the callee among
the direct calls of the nomm (`callInfos`). -/
theorem CallsAll.imp {P Q : Option Nomm → Nomm → Nomm → Bell → Prop} {R : Bell → Prop}
    (h : ∀ sup p q b, R b → P sup p q b → Q sup p q b) : ∀ (n : Nomm) (sup : Option Nomm),
    (∀ i ∈ callInfos n, R i.1) → CallsAll P sup n → CallsAll Q sup n
  | Nomm.cons p q, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.n0 _, _, _, _ => trivial
  | Nomm.n1 _, _, _, _ => trivial
  | Nomm.n2 p q Option.none, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.n2 p q (some (b, k)), sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2.1,
     h sup p q b (hr (b, k) (by simp [callInfos])) hc.2.2⟩
  | Nomm.n3 p, sup, hr, hc => CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc
  | Nomm.n4 p, sup, hr, hc => CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc
  | Nomm.n5 p q, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.n6 p q r, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2.1,
     CallsAll.imp h r sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2.2⟩
  | Nomm.n7 p q, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q (some p) (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.n10 _ v q, sup, hr, hc =>
    ⟨CallsAll.imp h v sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.n11s _ q _, sup, hr, hc => CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc
  | Nomm.n11d _ hh q _, sup, hr, hc =>
    ⟨CallsAll.imp h hh sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.mean p _ q _ _, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩
  | Nomm.n12 p q, sup, hr, hc =>
    ⟨CallsAll.imp h p sup (fun i hi => hr i (by simp [callInfos, hi])) hc.1,
     CallsAll.imp h q sup (fun i hi => hr i (by simp [callInfos, hi])) hc.2⟩

theorem callsAll_of_B {P : Option Nomm → Nomm → Nomm → Bell → Prop} {PB : Option Nomm → Nomm → Nomm → Bell → Bool}
    (h : ∀ sup p q b, PB sup p q b = true → P sup p q b) : ∀ (n : Nomm) (sup : Option Nomm),
    callsAllB PB sup n = true → CallsAll P sup n
  | Nomm.cons p q, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1, callsAll_of_B h q sup hb.2⟩
  | Nomm.n0 _, _, _ => trivial
  | Nomm.n1 _, _, _ => trivial
  | Nomm.n2 p q Option.none, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1, callsAll_of_B h q sup hb.2⟩
  | Nomm.n2 p q (some (b, k)), sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1.1, callsAll_of_B h q sup hb.1.2, h sup p q b hb.2⟩
  | Nomm.n3 p, sup, hb => by
    simp only [callsAllB] at hb
    exact callsAll_of_B h p sup hb
  | Nomm.n4 p, sup, hb => by
    simp only [callsAllB] at hb
    exact callsAll_of_B h p sup hb
  | Nomm.n5 p q, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1, callsAll_of_B h q sup hb.2⟩
  | Nomm.n6 p q r, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1.1, callsAll_of_B h q sup hb.1.2, callsAll_of_B h r sup hb.2⟩
  | Nomm.n7 p q, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1, callsAll_of_B h q (some p) hb.2⟩
  | Nomm.n10 _ v q, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h v sup hb.1, callsAll_of_B h q sup hb.2⟩
  | Nomm.n11s _ q _, sup, hb => by
    simp only [callsAllB] at hb
    exact callsAll_of_B h q sup hb
  | Nomm.n11d _ hh q _, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h hh sup hb.1, callsAll_of_B h q sup hb.2⟩
  | Nomm.mean p _ q _ _, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1, callsAll_of_B h q sup hb.2⟩
  | Nomm.n12 p q, sup, hb => by
    simp only [callsAllB, Bool.and_eq_true] at hb
    exact ⟨callsAll_of_B h p sup hb.1, callsAll_of_B h q sup hb.2⟩

/-- **The hypotheses of the fragment over a nomm**: `SofAgreeAt` at every direct call (until track
M8 `CodPure` too: `MeanOK.pure` makes it redundant). -/
def CallsOK (x : SccLoop.ShapeX) (env : CallEnv) : Option Nomm → Nomm → Prop :=
  CallsAll (SofAgreeAt x env)

/-- `SofAgreeAt`, decided over a computable environment. -/
def sofAgreeB (x : SccLoop.ShapeX) (env : CallEnv) (sup : Option Nomm) (p q : Nomm) (b : Bell) : Bool :=
  match env.need b with
  | Option.none => true
  | some bNed => softTest (SccLoop.shapeEnvOf x env) p q b Option.none bNed
      (if (SccLoop.shapeEnvOf x env).jet b then NeedOrd.none else (SccLoop.shapeEnvOf x env).sure b) sup ==
        some (env.sof (made p sup) p q b bNed)

theorem sofAgreeAt_of_B {x : SccLoop.ShapeX} {env : CallEnv} {sup : Option Nomm} {p q : Nomm} {b : Bell}
    (h : sofAgreeB x env sup p q b = true) : SofAgreeAt x env sup p q b := by
  intro bNed hn
  unfold sofAgreeB at h
  rw [hn] at h
  simpa only [beq_iff_eq] using h

/-- **The hypotheses of the fragment, decided** (`SofAgreeAt` at every direct call, as a Bool over a
computable environment: the corpus count of `Ska/CollapseCheck.lean`). -/
def callsOKB (x : SccLoop.ShapeX) (env : CallEnv) : Option Nomm → Nomm → Bool :=
  callsAllB (sofAgreeB x env)

theorem callsOK_of_B (x : SccLoop.ShapeX) (env : CallEnv) (n : Nomm) (sup : Option Nomm)
    (h : callsOKB x env sup n = true) : CallsOK x env sup n :=
  callsAll_of_B (fun sup p q b hb => sofAgreeAt_of_B hb) n sup h

/-- **`CallsOK` is `SofAgreeAt` at every direct call** (track M8: `CodPure`, which this lemma
discharged at the table until then, is no longer asked). -/
theorem callsOK_of_soft {x : SccLoop.ShapeX} {env : CallEnv} {n : Nomm} {sup : Option Nomm}
    (hs : CallsAll (SofAgreeAt x env) sup n) : CallsOK x env sup n := hs

/-- `+need-ord-alloc-regs` answers with an `NN` need (it crashes with `?<` before it builds a cell
or a `%both` of two `%none`, lines 6788 and 6795) and keeps `bo-gen`. -/
theorem needOrdAllocRegs_nn : ∀ (ord : NeedOrd) (g g' : Gen (TreapMap mugF)) (ned : Need),
    needOrdAllocRegs ord g = some (ned, g') → NN ned ∧ g'.bo = g.bo
  | NeedOrd.none, g, g', ned, h => by
    simp only [needOrdAllocRegs] at h
    cases st_pure h
    exact ⟨trivial, rfl⟩
  | NeedOrd.this, g, g', ned, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨r, g1, e1, h⟩ := st_bind h
    cases st_pure h
    exact ⟨trivial, re_bo e1⟩
  | NeedOrd.pair p q, g, g', ned, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨hn, ga, h1, h⟩ := st_bind h
    obtain ⟨tn, gb, h2, h⟩ := st_bind h
    obtain ⟨n1, b1⟩ := needOrdAllocRegs_nn p _ _ _ h1
    obtain ⟨n2, b2⟩ := needOrdAllocRegs_nn q _ _ _ h2
    split at h
    · cases h
    · rename_i hne
      cases st_pure h
      exact ⟨⟨n1, n2, hne⟩, b2.trans b1⟩
  | NeedOrd.both p q, g, g', ned, h => by
    simp only [needOrdAllocRegs] at h
    obtain ⟨r, g0, h0, h⟩ := st_bind h
    obtain ⟨hn, ga, h1, h⟩ := st_bind h
    obtain ⟨tn, gb, h2, h⟩ := st_bind h
    obtain ⟨n1, b1⟩ := needOrdAllocRegs_nn p _ _ _ h1
    obtain ⟨n2, b2⟩ := needOrdAllocRegs_nn q _ _ _ h2
    split at h
    · cases h
    · rename_i hne
      cases st_pure h
      exact ⟨⟨n1, n2, hne⟩, b2.trans (b1.trans (re_bo h0))⟩

/-- `shLiftS` of a value, then a step. -/
theorem shLift_bind {α β : Type} (a : α) (f : α → SM CSet β) : ((shLiftS (some a) : SM CSet α) >>= f) = f a := rfl

theorem boUp_simpleNextL (gL : CGoalL CSet) : BoUp (simpleNextL gL : CM (TreapMap mugF) (NextL CSet)) := by
  rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> simp only [simpleNextL] <;> bo_up

/-- **The block of a direct call** (lines 3985 to 4006), made after `s` (`ho`, `ho'`), with
`+soft-new` at it where `sof` (track M6): the correspondence is kept, the invariant holds, and the
block is soft exactly when `sof`. -/
theorem callBlock_up {ρ : Nat → Nat → Prop} {s t s2 : GenSf (TreapMap mugF)} {st : RSt CSet} {o : Nat}
    {sof : Bool} {kin : Nat} {b : Bell} {rin : Option Noun} {ned : Need} {sur : NeedOrd} {pro out : Nat}
    {aux : Option (Nat × Noun)} {cb : Nat}
    (hi : SInv ρ s st) (u : StUp s t) (ho : s.g.bo ≤ o) (ho' : o < t.g.bo)
    (h : (if sof = true then (do softNew o kin b rin ned sur pro out aux; pure o) else pure o :
      CMS (TreapMap mugF) Nat) t = some (cb, s2)) :
    cb = o ∧ RUp ρ ρ s s2 ∧ SInv ρ s2 st ∧ s2.isSoft o = sof := by
  have h0 : t.isSoft o = false := by
    rw [u.sf]
    cases e : s.isSoft o with
    | false => rfl
    | true => have := hi.sf.blk o e; omega
  cases sof with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    cases st_pure h
    exact ⟨rfl, RUp.of_up u, hi.up u, h0⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨v, t', h1, h2⟩ := st_bind h
    cases st_pure h2
    simp only [softNew, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨-, rfl⟩ := h1
    have hS : ∀ o', GenSf.isSoft (⟨t.g, HoonMap.put t.soft o ⟨kin, b, rin, ned, sur, o, o, o, pro, out, aux, []⟩⟩ :
        GenSf (TreapMap mugF)) o' = (decide (o' = o) || t.isSoft o') := by
      intro o'
      simp only [GenSf.isSoft, HoonMap.get_put]
      by_cases e : o' = o <;> simp [e]
    refine ⟨rfl, ⟨fun _ _ h => h, fun _ _ h => Or.inl h, u.bo, fun o' ho'' => ?_⟩,
      ⟨hi.inv.mono u.bo (Nat.le_refl _), ⟨fun o' i hr => ?_, fun o' ho'' => ?_, hi.sf.idn⟩⟩, ?_⟩
    · rw [hS, decide_eq_false (by omega), Bool.false_or]
      exact congrFun u.sf o'
    · have := (hi.inv.bnd o' i hr).1
      rw [hS, decide_eq_false (by omega), Bool.false_or, congrFun u.sf o']
      exact hi.sf.eq o' i hr
    · rw [hS] at ho''
      show o' < t.g.bo
      by_cases e : o' = o
      · omega
      · rw [decide_eq_false e, Bool.false_or, congrFun u.sf o'] at ho''
        have := hi.sf.blk o' ho''
        have := u.bo
        omega
    · rw [hS, decide_eq_true rfl]
      rfl

/-- **`+soft-bond`** (line 5212) at a soft block `cb`, made after `s` and named by no identifier
(track M7, extracted from the soft call): three hops at `bo-gen` of `s2` and the two after it, the
entry moved from `cb` to the middle hop, which is soft after it; the correspondence is kept, the
invariant holds.  The soft call pairs the middle hop after the run of its formula, the soft trap
of `%mean` at once. -/
theorem softBond_up {ρ : Nat → Nat → Prop} {s s2 s3 : GenSf (TreapMap mugF)} {st : RSt CSet}
    {lz : Lazy CSet} {cb : Nat} {region : List Nat} {nexArg : NextL CSet}
    (hu : RUp ρ ρ s s2) (hi2 : SInv ρ s2 st) (hun : ∀ j, ¬ ρ cb j) (hcb : s.g.bo ≤ cb)
    (hb : s2.isSoft cb = true) (e3 : softBond ⟨lz, jmp0 cb⟩ region s2 = some (nexArg, s3)) :
    nexArg = ⟨Lazy.mk Sure.bunt [] [(s2.g.bo + 1, Lazy.ofSure lz.sure)], jmp0 (s2.g.bo + 2)⟩ ∧
      s3.g.bo = s2.g.bo + 3 ∧ s3.isSoft (s2.g.bo + 1) = true ∧ RUp ρ ρ s s3 ∧ SInv ρ s3 st := by
  have hcb2 : cb < s2.g.bo := hi2.sf.blk cb hb
  unfold softBond at e3
  obtain ⟨lb, t1, a1, e3⟩ := st_bind e3
  obtain ⟨om, t2, a2, e3⟩ := st_bind e3
  obtain ⟨hh, t3, a3, e3⟩ := st_bind e3
  obtain ⟨u4, t4, a4, e3⟩ := st_bind e3
  obtain ⟨bl1, bo1⟩ := emitS_fresh a1
  obtain ⟨bl2, bo2⟩ := emitS_fresh a2
  obtain ⟨bl3, bo3⟩ := emitS_fresh a3
  obtain ⟨g4, a4', rfl⟩ := liftS_some a4
  have bo4 := setTag_bo a4'
  obtain ⟨g1, -, rfl⟩ := liftS_some a1
  obtain ⟨g2, -, rfl⟩ := liftS_some a2
  obtain ⟨g3, -, rfl⟩ := liftS_some a3
  obtain ⟨c, hc, hce⟩ := Option.map_eq_some_iff.1 e3
  simp only at bl1 bl2 bl3 bo1 bo2 bo3 bo4
  have hS3 : ∀ o', s3.isSoft o' = (decide (o' = om) || (!decide (o' = cb) && s2.isSoft o')) := by
    intro o'
    rw [← (Prod.mk.inj hce).2]
    simp only [GenSf.isSoft, HoonMap.get_put, HoonMap.get_del, jmp0]
    by_cases e1 : o' = om
    · simp [e1]
    · by_cases e2 : o' = cb
      · subst e2
        simp [e1]
      · simp [e1, e2]
  have hg3 : s3.g.bo = s2.g.bo + 3 := by
    rw [← (Prod.mk.inj hce).2]
    show g4.bo = s2.g.bo + 3
    omega
  have hom : om = s2.g.bo + 1 := by omega
  have hhh : hh = s2.g.bo + 2 := by omega
  have hsb := hu.bo
  refine ⟨?_, hg3, ?_, ?_, ?_⟩
  · rw [← hom, ← hhh]
    exact (Prod.mk.inj hce).1.symm
  · rw [hS3, hom]; simp
  · exact ⟨fun _ _ h => h, fun _ _ h => Or.inl h, by omega, fun o' ho' => by
      rw [hS3, decide_eq_false (by omega), decide_eq_false (by omega), Bool.false_or, Bool.not_false,
        Bool.true_and]
      exact hu.sf o' ho'⟩
  · refine ⟨hi2.inv.mono (by omega) (Nat.le_refl _), ⟨fun o' i hr => ?_, fun o' ho' => ?_, hi2.sf.idn⟩⟩
    · have := (hi2.inv.bnd o' i hr).1
      have hne : o' ≠ cb := fun e => hun i (e ▸ hr)
      rw [hS3, decide_eq_false (by omega), decide_eq_false hne, Bool.false_or, Bool.not_false,
        Bool.true_and]
      exact hi2.sf.eq o' i hr
    · rw [hS3] at ho'
      by_cases e : o' = om
      · omega
      · rw [decide_eq_false e, Bool.false_or, Bool.and_eq_true] at ho'
        have := hi2.sf.blk o' ho'.2
        omega

/-- **The tail of a direct call**: the formula (skipped when `+safe-fol-fol`), `+past`, the
subject under the need of the call (`nexArg`, related to `la`), `+copy`. -/
theorem call_tail {env : CallEnv} {x : SccLoop.ShapeX}
    {rp rq : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rp' rq' : GoalS CSet → SM CSet (Laze CSet)} (hp : SimAt true rp rp') (hq : SimAt true rq rq') (p q : Nomm)
    {region : List Nat} {nexArg : NextL CSet} {la : Laze CSet} {ρ : Nat → Nat → Prop}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {nex : NextL CSet} {l : Laze CSet}
    (ra : LzRel ρ nexArg.laz la) (hi : SInv ρ s st)
    (hr : (do
      let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
        else rq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region : CMS (TreapMap mugF) (NextL CSet))
      let nexFol ← liftS (pastL env.cod nexFol p region)
      let nexSub ← rp (CGoalL.next nexArg.laz nexFol.th) region
      liftS (copyL nexSub nexFol.laz)) s = some (nex, s'))
    (hs : (do
      let lf ← (if safeFolFol q then pure noneL else rq' (GoalS.next noneL) : SM CSet (Laze CSet))
      let lf ← lazePast (SccLoop.shapeEnvOf x env) lf p
      let ls ← rp' (GoalS.next la)
      shLiftS (lazeCopy ls lf)) st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  obtain ⟨nex2, s1, e1, hr1⟩ := st_bind hr
  obtain ⟨nex2', s2, e2, hr2⟩ := st_bind hr1
  obtain ⟨nex1, s3, e3, hr3⟩ := st_bind hr2
  obtain ⟨l2, st1, f1, hs1⟩ := st_bind hs
  obtain ⟨l2', st2, f2, hs2⟩ := st_bind hs1
  obtain ⟨l1, st3, f3, hs3⟩ := st_bind hs2
  clear hr hr1 hr2 hs hs1 hs2
  rcases Bool.eq_false_or_eq_true (safeFolFol q) with hq0 | hq0
  · rw [if_pos hq0] at e1 f1
    exact pair_steps (gA := CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) (gA' := GoalS.next noneL) (simAt_const nexArg.th) hp (goOK_true _) lzRel_none ra hi
      e1 e2 e3 hr3 f1 f2 f3 hs3
  · rw [if_neg (by rw [hq0]; exact Bool.false_ne_true)] at e1 f1
    exact pair_steps (gA := CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) (gA' := GoalS.next noneL) hq hp (goOK_true _) lzRel_none ra hi
      e1 e2 e3 hr3 f1 f2 f3 hs3

/-- The registers of `%4` on `%next`: the atom's register and block. -/
theorem boUpS_n4pre (a : Option (Nat × Nat)) (th : Jmp) : BoUpS (match a with
    | some x => pure x
    | Option.none => do
        let r ← liftS re
        if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS (TreapMap mugF) (Nat × Nat)) := by
  bo_up

/-- **NAMED HYPOTHESIS 3 of the fragment, `MeanOK`** (track M7, for `%mean`): the two runs read the
same thing where `+run-shape` answers.  `sound`: `+sound` as `+run` reads it (`snd`) is `+sound` of
`+run-shape` (`soundS`), at the body (`+past-if`) and at the trap.  `pure`: the flag `pure` of a bell
as `+run` reads it (`+mean-konst`) is the flag `+run-shape` reads (`meanKonstS`).  Both are about the
environment, not the nomm; at the table they hold by definition (`snP_soundS`; the flags are
`(cod b).getD |`). -/
structure MeanOK (x : SccLoop.ShapeX) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) : Prop where
  sound : ∀ nom ned v, soundS (SccLoop.shapeEnvOf x env) nom ned = some v → snd nom ned = v
  pure : ∀ b v, env.cod b = some v → env.pure b = v

/-- `!&((sound q ned) (sound r ned))` of `+soft-fork` as the two runs read it (track M7, from
`MeanOK.sound`; `andO` reads `r` only where `q` is sound). -/
theorem unsS_rel {x : SccLoop.ShapeX} {env : CallEnv} {snd : Nomm → NeedOrd → Bool} (hm : MeanOK x env snd)
    (q r : Nomm) : ∀ n v, unsS (SccLoop.shapeEnvOf x env) q r (needToOrd n) = some v → unsoundQR snd q r n = v := by
  intro n v h
  unfold unsS andO at h
  unfold unsoundQR
  cases hq : soundS (SccLoop.shapeEnvOf x env) q (needToOrd n) with
  | none => rw [hq] at h; cases h
  | some a =>
    rw [hq] at h
    rw [hm.sound _ _ _ hq]
    cases a with
    | false =>
      simp only [Option.bind_some, Bool.false_eq_true, if_false, Option.map_some, Option.some.injEq] at h
      subst h
      rfl
    | true =>
      cases hr : soundS (SccLoop.shapeEnvOf x env) r (needToOrd n) with
      | none => rw [hr] at h; simp at h
      | some c =>
        rw [hr] at h
        rw [hm.sound _ _ _ hr]
        simp only [Option.bind_some, if_true, Option.map_some, Option.some.injEq] at h
        subst h
        rfl

/-! ## `%6` under `%next` (track M8) -/

/-! ## `+fork` against `+laze-branch` (track M8) -/

theorem copyTag_bo {frm : Nat} {tos : List Nat} {g g' : Gen (TreapMap mugF)} {u : Unit}
    (h : copyTag frm tos g = some (u, g')) : g'.bo = g.bo := by
  unfold copyTag at h
  split at h
  · cases h; rfl
  · obtain ⟨r, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; rfl

theorem insertHop_bo {a o1 o2 : Nat} {g g' : Gen (TreapMap mugF)} {u : Unit}
    (h : insertHop a o1 o2 g = some (u, g')) : g'.bo = g.bo := by
  unfold insertHop at h
  split at h
  · cases h; rfl
  · obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · split at h
      · cases h
      · cases h; rfl
    · cases h

/-- **A block of `+oo` against an identifier of `+id`**, both new: one more pair. -/
theorem SInv.oo {ρ : Nat → Nat → Prop} {sft : TreapMap mugF SoftCall} {g g' : Gen (TreapMap mugF)}
    {st st' : RSt CSet} {o i : Nat} (h : SInv ρ ⟨g, sft⟩ st) (e : (oo : CM (TreapMap mugF) Nat) g = some (o, g'))
    (f : (idS : SM CSet Nat) st = some (i, st')) :
    RUp ρ (ext1 ρ o i) ⟨g, sft⟩ ⟨g', sft⟩ ∧ SInv (ext1 ρ o i) ⟨g', sft⟩ st' := by
  obtain ⟨rfl, b⟩ := oo_bo e
  simp only [idS, Option.some.injEq, Prod.mk.injEq] at f
  obtain ⟨rfl, rfl⟩ := f
  refine ⟨(RUp.of_up (StUp.gen (s := ⟨g, sft⟩) (g' := g') (by show g.bo ≤ g'.bo; omega))).add (Nat.le_refl _), ?_, ?_⟩
  · show Inv _ g'.bo (st.idg + 1)
    rw [b]
    exact h.inv.ext (h.inv.unnamed (Nat.le_refl _)) (Nat.lt_succ_self _) (Nat.le_succ _) (Nat.le_refl _)
  · show SfRel _ g'.bo (st.idg + 1) _ (sofsHas st.sofs)
    rw [b]
    exact h.sf.ext (Nat.le_refl _) (Nat.le_refl _)

/-- What `forkLoop_rel` says of a lazy need and a `laze`. -/
def ForkLoopOK (rc : Nat) (sft : TreapMap mugF SoftCall) (a : Lazy CSet) (b : Laze CSet) : Prop :=
  ∀ (o o0 o1 : Nat) (g g' : Gen (TreapMap mugF)) (st st' : RSt CSet) (ρ : Nat → Nat → Prop)
    (a0 a1 : Lazy CSet) (b0 b1 : Laze CSet), SInv ρ ⟨g, sft⟩ st → LzRel ρ a b →
    forkLoop rc a o o0 o1 g = some ((a0, a1), g') → lazeBranch b st = some ((b0, b1), st') →
    ∃ ρ', RUp ρ ρ' ⟨g, sft⟩ ⟨g', sft⟩ ∧ SInv ρ' ⟨g', sft⟩ st' ∧ LzRel ρ' a0 b0 ∧ LzRel ρ' a1 b1

/-- What `forkForks_rel` says of the forks. -/
def ForkForksOK (rc : Nat) (sft : TreapMap mugF SoftCall) (f : List (Lazy.ForkE CSet))
    (f' : List ((Nat × Laze CSet) × (Nat × Laze CSet))) : Prop :=
  ∀ (g g' : Gen (TreapMap mugF)) (st st' : RSt CSet) (ρ : Nat → Nat → Prop) (f0 f1 : List (Lazy.ForkE CSet))
    (fs : List (((Nat × Laze CSet) × (Nat × Laze CSet)) × ((Nat × Laze CSet) × (Nat × Laze CSet)))),
    SInv ρ ⟨g, sft⟩ st → FkRel ρ f f' → forkForks rc f g = some ((f0, f1), g') → branchF f' st = some (fs, st') →
    ∃ ρ', RUp ρ ρ' ⟨g, sft⟩ ⟨g', sft⟩ ∧ SInv ρ' ⟨g', sft⟩ st' ∧ FkRel ρ' f0 (fs.map Prod.fst) ∧
      FkRel ρ' f1 (fs.map Prod.snd)

/-- What `forkBonds_rel` says of the bonds. -/
def ForkBondsOK (rc : Nat) (sft : TreapMap mugF SoftCall) (bd : List (Nat × Lazy CSet))
    (b' : List (Nat × Laze CSet)) : Prop :=
  ∀ (g g' : Gen (TreapMap mugF)) (st st' : RSt CSet) (ρ : Nat → Nat → Prop) (c0 c1 : List (Nat × Lazy CSet))
    (bs : List ((Nat × Laze CSet) × (Nat × Laze CSet))),
    SInv ρ ⟨g, sft⟩ st → BdRel ρ bd b' → forkBonds rc bd g = some ((c0, c1), g') → branchB b' st = some (bs, st') →
    ∃ ρ', RUp ρ ρ' ⟨g, sft⟩ ⟨g', sft⟩ ∧ SInv ρ' ⟨g', sft⟩ st' ∧ BdRel ρ' c0 (bs.map Prod.fst) ∧
      BdRel ρ' c1 (bs.map Prod.snd)

/-- The step of `forkLoop_rel`: the sure part by `+fork-sure` (the `laze` keeps its sure part in
both halves), the forks and the bonds by their lemmas. -/
theorem forkLoop_step {rc : Nat} {sft : TreapMap mugF SoftCall} {s : Sure CSet} {f : List (Lazy.ForkE CSet)}
    {bd : List (Nat × Lazy CSet)} (hF : ∀ f', ForkForksOK rc sft f f') (hB : ∀ b', ForkBondsOK rc sft bd b') :
    ∀ b, ForkLoopOK rc sft (Lazy.mk s f bd) b := by
  intro b o o0 o1 g g' st st' ρ a0 a1 b0 b1 hi h hr hs
  cases b with
  | mk s' f' b' =>
  obtain ⟨hn, e1, e2, hf, hb⟩ := lzRel_mk.1 h
  simp only [forkLoop] at hr
  obtain ⟨⟨s0, s1⟩, g1, e3, hr⟩ := st_bind hr
  obtain ⟨⟨f0, f1⟩, g2, e4, hr⟩ := st_bind hr
  obtain ⟨⟨c0, c1⟩, g3, e5, hr⟩ := st_bind hr
  cases st_pure hr
  simp only [lazeBranch] at hs
  obtain ⟨fs, st1, h4, hs⟩ := st_bind hs
  obtain ⟨bs, st2, h5, hs⟩ := st_bind hs
  cases st_pure hs
  obtain ⟨r0, r1, b1'⟩ := forkSure_rel (ρ := ρ) hn e1 e2 e3
  obtain ⟨n0, o0', l0', -, -⟩ := lzRel_mk.1 r0
  obtain ⟨n1, o1', l1', -, -⟩ := lzRel_mk.1 r1
  obtain ⟨ρ1, u1, i1, rf0, rf1⟩ := hF f' g1 g2 st st1 ρ f0 f1 fs (hi.up (StUp.gen b1')) hf e4 h4
  obtain ⟨ρ2, u2, i2, rb0, rb1⟩ := hB b' g2 _ st1 _ ρ1 c0 c1 bs i1 (BdRel.mono u1.le _ _ hb) e5 h5
  exact ⟨ρ2, (RUp.of_up (StUp.gen b1')).trans (u1.trans u2), i2,
    lzRel_mk.2 ⟨n0, o0', l0', FkRel.mono u2.le _ _ rf0, rb0⟩, lzRel_mk.2 ⟨n1, o1', l1', FkRel.mono u2.le _ _ rf1, rb1⟩⟩

/-- The step of `forkForks_rel`: per fork four new blocks against the four identifiers of
`+laze-branch`. -/
theorem forkForks_step {rc : Nat} {sft : TreapMap mugF SoftCall} {oy on : Nat} {y n : Lazy CSet}
    {rest : List (Lazy.ForkE CSet)} (hY : ∀ b, ForkLoopOK rc sft y b) (hN : ∀ b, ForkLoopOK rc sft n b)
    (hR : ∀ f', ForkForksOK rc sft rest f') : ∀ f', ForkForksOK rc sft (((oy, y), (on, n)) :: rest) f' := by
  intro f' g g' st st' ρ f0 f1 fs hi hf hr hs
  simp only [FkRel] at hf
  obtain ⟨iy, y', jn, n', r', rfl, -, -, hy, hn, hrest⟩ := hf
  simp only [forkForks] at hr
  obtain ⟨o0ky, g1, a1, hr⟩ := st_bind hr
  obtain ⟨o1ky, g2, a2, hr⟩ := st_bind hr
  obtain ⟨o0kn, g3, a3, hr⟩ := st_bind hr
  obtain ⟨o1kn, g4, a4, hr⟩ := st_bind hr
  obtain ⟨oi2y, g5, a5, hr⟩ := st_bind hr
  obtain ⟨oi2n, g6, a6, hr⟩ := st_bind hr
  obtain ⟨u7, g7, a7, hr⟩ := st_bind hr
  obtain ⟨u8, g8, a8, hr⟩ := st_bind hr
  obtain ⟨⟨ly0, ly1⟩, g9, a9, hr⟩ := st_bind hr
  obtain ⟨⟨ln0, ln1⟩, g10, a10, hr⟩ := st_bind hr
  obtain ⟨py, g11, a11, hr⟩ := st_bind hr
  obtain ⟨pn, g12, a12, hr⟩ := st_bind hr
  obtain ⟨oi1y, g13, a13, hr⟩ := st_bind hr
  obtain ⟨oi1n, g14, a14, hr⟩ := st_bind hr
  obtain ⟨u15, g15, a15, hr⟩ := st_bind hr
  obtain ⟨u16, g16, a16, hr⟩ := st_bind hr
  obtain ⟨⟨r0, r1⟩, g17, a17, hr⟩ := st_bind hr
  cases st_pure hr
  simp only [branchF] at hs
  obtain ⟨o0y, st1, b1, hs⟩ := st_bind hs
  obtain ⟨o1y, st2, b2, hs⟩ := st_bind hs
  obtain ⟨o0n, st3, b3, hs⟩ := st_bind hs
  obtain ⟨o1n, st4, b4, hs⟩ := st_bind hs
  obtain ⟨⟨y0, y1⟩, st5, b5, hs⟩ := st_bind hs
  obtain ⟨⟨n0, n1⟩, st6, b6, hs⟩ := st_bind hs
  obtain ⟨rr, st7, b7, hs⟩ := st_bind hs
  cases st_pure hs
  obtain ⟨u1, i1⟩ := SInv.oo hi a1 b1
  obtain ⟨u2, i2⟩ := SInv.oo i1 a2 b2
  obtain ⟨u3, i3⟩ := SInv.oo i2 a3 b3
  obtain ⟨u4, i4⟩ := SInv.oo i3 a4 b4
  have U8 : StUp ⟨g4, sft⟩ ⟨g8, sft⟩ := StUp.gen (by
    have := boUp_oo.le _ _ _ a5; have := boUp_oo.le _ _ _ a6
    have := copyTag_bo a7; have := copyTag_bo a8; simp only at *; omega)
  have U4 := ((u1.trans u2).trans u3).trans u4
  obtain ⟨ρ5, u5, i5, ry0, ry1⟩ := hY y' oi2y o0ky o1ky g8 g9 st4 st5 _ ly0 ly1 y0 y1 (i4.up U8)
    (LzRel.mono U4.le _ _ hy) a9 b5
  have hn5 : LzRel ρ5 n n' := LzRel.mono (fun o i h => u5.le o i (U4.le o i h)) n n' hn
  obtain ⟨ρ6, u6, i6, rn0, rn1⟩ := hN n' oi2n o0kn o1kn g9 g10 st5 st6 _ ln0 ln1 n0 n1 i5 hn5 a10 b6
  have U16 : StUp ⟨g10, sft⟩ ⟨g16, sft⟩ := StUp.gen (by
    have := (boUp_proxy _ _).le _ _ _ a11; have := (boUp_proxy _ _).le _ _ _ a12
    have := (emit_bo a13).2; have := (emit_bo a14).2
    have := insertHop_bo a15; have := insertHop_bo a16; simp only at *; omega)
  obtain ⟨ρ7, u7, i7, rf0, rf1⟩ := hR r' g16 _ st6 _ ρ6 r0 r1 rr (i6.up U16)
    (FkRel.mono (fun o i h => u6.le _ _ (u5.le _ _ (U4.le _ _ h))) _ _ hrest) a17 b7
  have L4 : ∀ o i, ext1 (ext1 (ext1 (ext1 ρ o0ky o0y) o1ky o1y) o0kn o0n) o1kn o1n o i → ρ7 o i :=
    fun o i h => u7.le _ _ (u6.le _ _ (u5.le _ _ h))
  have L6 : ∀ o i, ρ6 o i → ρ7 o i := u7.le
  have L5 : ∀ o i, ρ5 o i → ρ7 o i := fun o i h => u7.le _ _ (u6.le _ _ h)
  refine ⟨ρ7, (((U4.trans (RUp.of_up U8)).trans u5).trans u6).trans ((RUp.of_up U16).trans u7), i7, ?_, ?_⟩
  · simp only [List.map_cons, FkRel]
    exact ⟨_, _, _, _, _, rfl, L4 _ _ (Or.inl (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩)))),
      L4 _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)), LzRel.mono L5 _ _ ry0, LzRel.mono L6 _ _ rn0, rf0⟩
  · simp only [List.map_cons, FkRel]
    exact ⟨_, _, _, _, _, rfl, L4 _ _ (Or.inl (Or.inl (Or.inr ⟨rfl, rfl⟩))),
      L4 _ _ (Or.inr ⟨rfl, rfl⟩), LzRel.mono L5 _ _ ry1, LzRel.mono L6 _ _ rn1, rf1⟩

/-- The step of `forkBonds_rel`: per bond two new blocks against the two identifiers of
`+laze-branch`. -/
theorem forkBonds_step {rc : Nat} {sft : TreapMap mugF SoftCall} {ob : Nat} {lb : Lazy CSet}
    {rest : List (Nat × Lazy CSet)} (hL : ∀ b, ForkLoopOK rc sft lb b) (hR : ∀ b', ForkBondsOK rc sft rest b') :
    ∀ b', ForkBondsOK rc sft ((ob, lb) :: rest) b' := by
  intro b' g g' st st' ρ c0 c1 bs hi hb hr hs
  simp only [BdRel] at hb
  obtain ⟨i, l', r', rfl, -, hl, hrest⟩ := hb
  simp only [forkBonds] at hr
  obtain ⟨o0k, g1, a1, hr⟩ := st_bind hr
  obtain ⟨o1k, g2, a2, hr⟩ := st_bind hr
  obtain ⟨oi2, g3, a3, hr⟩ := st_bind hr
  obtain ⟨u4, g4, a4, hr⟩ := st_bind hr
  obtain ⟨⟨l0, l1⟩, g5, a5, hr⟩ := st_bind hr
  obtain ⟨p, g6, a6, hr⟩ := st_bind hr
  obtain ⟨oi1, g7, a7, hr⟩ := st_bind hr
  obtain ⟨u8, g8, a8, hr⟩ := st_bind hr
  obtain ⟨⟨r0, r1⟩, g9, a9, hr⟩ := st_bind hr
  cases st_pure hr
  simp only [branchB] at hs
  obtain ⟨o0, st1, b1, hs⟩ := st_bind hs
  obtain ⟨o1, st2, b2, hs⟩ := st_bind hs
  obtain ⟨⟨m0, m1⟩, st3, b3, hs⟩ := st_bind hs
  obtain ⟨rr, st4, b4, hs⟩ := st_bind hs
  cases st_pure hs
  obtain ⟨u1, i1⟩ := SInv.oo hi a1 b1
  obtain ⟨u2, i2⟩ := SInv.oo i1 a2 b2
  have U4 : StUp ⟨g2, sft⟩ ⟨g4, sft⟩ := StUp.gen (by
    have := boUp_oo.le _ _ _ a3; have := copyTag_bo a4; simp only at *; omega)
  have U2 := u1.trans u2
  obtain ⟨ρ5, u5, i5, rl0, rl1⟩ := hL l' oi2 o0k o1k g4 g5 st2 st3 _ l0 l1 m0 m1 (i2.up U4)
    (LzRel.mono U2.le _ _ hl) a5 b3
  have U8 : StUp ⟨g5, sft⟩ ⟨g8, sft⟩ := StUp.gen (by
    have := (boUp_proxy _ _).le _ _ _ a6; have := (emit_bo a7).2; have := insertHop_bo a8
    simp only at *; omega)
  obtain ⟨ρ9, u9, i9, rb0, rb1⟩ := hR r' g8 _ st3 _ ρ5 r0 r1 rr (i5.up U8)
    (BdRel.mono (fun o i h => u5.le _ _ (U2.le _ _ h)) _ _ hrest) a9 b4
  have L2 : ∀ o i, ext1 (ext1 ρ o0k o0) o1k o1 o i → ρ9 o i := fun o i h => u9.le _ _ (u5.le _ _ h)
  refine ⟨ρ9, ((U2.trans (RUp.of_up U4)).trans u5).trans ((RUp.of_up U8).trans u9), i9, ?_, ?_⟩
  · simp only [List.map_cons, BdRel]
    exact ⟨_, _, _, rfl, L2 _ _ (Or.inl (Or.inr ⟨rfl, rfl⟩)), LzRel.mono u9.le _ _ rl0, rb0⟩
  · simp only [List.map_cons, BdRel]
    exact ⟨_, _, _, rfl, L2 _ _ (Or.inr ⟨rfl, rfl⟩), LzRel.mono u9.le _ _ rl1, rb1⟩

mutual
/-- **`+fork` against `+laze-branch`** (track M8), the loop over the lazy need; the steps are
`forkLoop_step`, `forkForks_step`, `forkBonds_step` (the recursion here only names the parts). -/
theorem forkLoop_rel {rc : Nat} {sft : TreapMap mugF SoftCall} : ∀ (a : Lazy CSet) (b : Laze CSet),
    ForkLoopOK rc sft a b
  | Lazy.mk _ f bd, b => forkLoop_step (fun f' => forkForks_rel f f') (fun b' => forkBonds_rel bd b') b
theorem forkForks_rel {rc : Nat} {sft : TreapMap mugF SoftCall} : ∀ (f : List (Lazy.ForkE CSet))
    (f' : List ((Nat × Laze CSet) × (Nat × Laze CSet))), ForkForksOK rc sft f f'
  | [], f' => by
    intro g g' st st' ρ f0 f1 fs hi hf hr hs
    simp only [FkRel] at hf; subst hf
    simp only [forkForks] at hr
    simp only [branchF] at hs
    cases st_pure hr
    cases st_pure hs
    exact ⟨ρ, RUp.refl, hi, fkRel_nil, fkRel_nil⟩
  | ((_, y), (_, n)) :: rest, f' =>
    forkForks_step (fun b => forkLoop_rel y b) (fun b => forkLoop_rel n b) (fun f' => forkForks_rel rest f') f'
theorem forkBonds_rel {rc : Nat} {sft : TreapMap mugF SoftCall} : ∀ (bd : List (Nat × Lazy CSet))
    (b' : List (Nat × Laze CSet)), ForkBondsOK rc sft bd b'
  | [], b' => by
    intro g g' st st' ρ c0 c1 bs hi hb hr hs
    simp only [BdRel] at hb; subst hb
    simp only [forkBonds] at hr
    simp only [branchB] at hs
    cases st_pure hr
    cases st_pure hs
    exact ⟨ρ, RUp.refl, hi, bdRel_nil, bdRel_nil⟩
  | (_, lb) :: rest, b' => forkBonds_step (fun b => forkLoop_rel lb b) (fun b' => forkBonds_rel rest b') b'
end

/-- **`+fork` against `+laze-branch`** (track M8): the two halves of the goal's lazy need, forked on
the register `rc`, against the two halves of `+laze-branch`, through new pairs of blocks of the
run and identifiers. -/
theorem forkL_rel {ρ : Nat → Nat → Prop} {laz : Lazy CSet} {th : Jmp} {rc : Nat} {lz : Laze CSet}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {n0 n1 : NextL CSet} {l0 l1 : Laze CSet}
    (hi : SInv ρ s st) (h : LzRel ρ laz lz) (hr : liftS (forkL ⟨laz, th⟩ rc) s = some ((n0, n1), s'))
    (hs : lazeBranch lz st = some ((l0, l1), st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' n0.laz l0 ∧ LzRel ρ' n1.laz l1 := by
  obtain ⟨g', e, rfl⟩ := liftS_some hr
  clear hr
  unfold forkL at e
  obtain ⟨o0, g1, a1, e⟩ := st_bind e
  obtain ⟨o1, g2, a2, e⟩ := st_bind e
  split at e
  · cases e
  obtain ⟨⟨c0, c1⟩, g3, a3, e⟩ := st_bind e
  cases st_pure e
  have U : StUp s ⟨g2, s.soft⟩ := StUp.gen (by
    have := boUp_oo.le _ _ _ a1; have := boUp_oo.le _ _ _ a2; omega)
  obtain ⟨ρ', u, i, r0, r1⟩ := forkLoop_rel laz lz _ _ _ g2 _ st st' ρ c0 c1 l0 l1 (hi.up U) h a3 hs
  exact ⟨ρ', (RUp.of_up U).trans u, i, r0, r1⟩

/-- `+id` and `+get-cond` on the state with `soft.gen`: no block. -/
theorem idM_up {s s' : GenSf (TreapMap mugF)} {rid : Nat} (h : liftS (idM : CM (TreapMap mugF) Nat) s = some (rid, s')) :
    StUp s s' := by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  cases e
  exact StUp.gen (Nat.le_refl _)

theorem getCond_up {s s' : GenSf (TreapMap mugF)} {c : TreapMap mugF (Nat × List Nat)}
    (h : liftS (getCond : CM (TreapMap mugF) (TreapMap mugF (Nat × List Nat))) s = some (c, s')) : StUp s s' := by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  cases e
  exact StUp.gen (Nat.le_refl _)

/-- **The simple path of `%6` under `%next`** (`+fork-sure`, no fork in the goal; track M8) against
`sixBranch` under `[%next [sure ~ ~]]`: the two halves of `+fork-sure` (`forkSure_rel`), the
branches, `+sect` (`sectS_rel`), the tail (`six_tail`). -/
theorem six_simple {env : CallEnv} {x : SccLoop.ShapeX}
    {rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rp' rq' rr' : GoalS CSet → SM CSet (Laze CSet)} (hp : SimAt false rp rp') (hup : ∀ g, SoUp (rp' g))
    (hq : SimAt true rq rq') (hrr : SimAt true rr rr') (p : Nomm) {laz : Lazy CSet} {th : Jmp}
    {region : List Nat} {ρ : Nat → Nat → Prop} {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet}
    {nex : NextL CSet} {l lz : Laze CSet} (hi : SInv ρ s st) (h : LzRel ρ laz lz)
    (hr : sixNextSimpleCS env.cod rp rq rr p laz th region s = some (nex, s'))
    (hs : sixBranch (SccLoop.shapeEnvOf x env) rp' rq' rr' p (GoalS.next (Laze.mk lz.sure [] [])) st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  rcases laz with ⟨ls, lf, lb⟩
  have h' := h
  simp only [LzRel] at h'
  obtain ⟨hn, e1, e2, -, -⟩ := h'
  unfold sixNextSimpleCS at hr
  obtain ⟨o0, s1, a1, hr1⟩ := st_bind hr
  obtain ⟨o1, s2, a2, hr2⟩ := st_bind hr1
  obtain ⟨⟨c0, c1⟩, s3, a3, hr3⟩ := st_bind hr2
  clear hr hr1 hr2
  obtain ⟨g3, a3', rfl⟩ := liftS_some a3
  clear a3
  obtain ⟨rid, s4, a4, hr4⟩ := st_bind hr3
  obtain ⟨cB, s5, a5, hr5⟩ := st_bind hr4
  obtain ⟨nex1, s6, a6, hr6⟩ := st_bind hr5
  obtain ⟨cW, s7, a7, hr7⟩ := st_bind hr6
  obtain ⟨nex0, s8, a8, hr8⟩ := st_bind hr7
  obtain ⟨⟨lazy, yes, nuh⟩, s9, a9, hr9⟩ := st_bind hr8
  clear hr3 hr4 hr5 hr6 hr7 hr8
  unfold sixBranch at hs
  obtain ⟨l1, st1, f1, hs1⟩ := st_bind hs
  obtain ⟨l0, st2, f2, hs2⟩ := st_bind hs1
  obtain ⟨lz3, st3, f3, hs3⟩ := st_bind hs2
  clear hs hs1 hs2
  have u1 := (BoUpS.liftS boUp_oo).le _ _ _ a1
  have u2 := (BoUpS.liftS boUp_oo).le _ _ _ a2
  obtain ⟨r0, r1, b3⟩ := forkSure_rel (ρ := ρ) hn e1 e2 a3'
  have U5 : StUp s s5 := ((u1.trans u2).trans (StUp.gen b3)).trans ((idM_up a4).trans (getCond_up a5))
  obtain ⟨ρ1, v1, i1, q1⟩ := hrr (CGoalL.next (Lazy.ofSure c1) (jmp0 o1)) (GoalS.next (Laze.mk lz.sure [] []))
    _ _ _ _ _ _ _ _ (goOK_true _) r1 (hi.up U5) a6 f1
  obtain ⟨ρ2, v2, i2, q0⟩ := hq (CGoalL.next (Lazy.ofSure c0) (jmp0 o0)) (GoalS.next (Laze.mk lz.sure [] []))
    _ _ _ _ _ _ _ _ (goOK_true _) (LzRel.mono v1.le _ _ r0) (i1.up (getCond_up a7)) a8 f2
  obtain ⟨ρ3, v3, i3, q3⟩ := sectS_rel q0 (LzRel.mono v2.le _ _ q1) i2 a9 f3
  obtain ⟨ρ4, v4, i4, q4⟩ := six_tail (env := env) (x := x) hp hup p i3 q3 hr9 hs3
  exact ⟨ρ4, (RUp.of_up U5).trans (((v1.trans (RUp.of_up (getCond_up a7))).trans v2).trans (v3.trans v4)), i4, q4⟩

/-- **The fork path of `%6` under `%next`** (track M8) against `sixFork`: `+fork` against
`+laze-branch` (`forkL_rel`), the branches under the two halves, `+sect`, `+past-fork`, the `brn`
block, `+lazy-shut` (tested on the state before the test on both sides), the test under
`[%next this]`, `+copy`. -/
theorem six_fork {env : CallEnv} {x : SccLoop.ShapeX}
    {rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rp' rq' rr' : GoalS CSet → SM CSet (Laze CSet)} (hp : SimAt true rp rp')
    (hq : SimAt true rq rq') (hrr : SimAt true rr rr') (p : Nomm) {laz : Lazy CSet} {th : Jmp}
    {region : List Nat} {ρ : Nat → Nat → Prop} {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet}
    {nex : NextL CSet} {l lz : Laze CSet} (hi : SInv ρ s st) (h : LzRel ρ laz lz)
    (hr : sixNextForkCS env.cod rp rq rr p laz th region s = some (nex, s'))
    (hs : sixFork (SccLoop.shapeEnvOf x env) rp' rq' rr' p lz st = some (l, st')) :
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
  unfold sixNextForkCS at hr
  obtain ⟨rc, s1, a1, hr1⟩ := st_bind hr
  obtain ⟨⟨n0, n1⟩, s2, a2, hr2⟩ := st_bind hr1
  obtain ⟨rid, s3, a3, hr3⟩ := st_bind hr2
  obtain ⟨cB, s4, a4, hr4⟩ := st_bind hr3
  obtain ⟨nex1, s5, a5, hr5⟩ := st_bind hr4
  obtain ⟨cW, s6, a6, hr6⟩ := st_bind hr5
  obtain ⟨nex0, s7, a7, hr7⟩ := st_bind hr6
  obtain ⟨⟨lazy, yes, nuh⟩, s8, a8, hr8⟩ := st_bind hr7
  obtain ⟨lazy2, s9, a9, hr9⟩ := st_bind hr8
  clear hr hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8
  obtain ⟨g9, a9', rfl⟩ := liftS_some a9
  clear a9
  obtain ⟨a1', ea1, eg9⟩ : ∃ a1', Lazy.pastFork env.cod lazy p = some a1' ∧ (a1', s8.g) = (lazy2, g9) := by
    unfold liftO at a9'
    obtain ⟨a1', h1, h2⟩ := Option.map_eq_some_iff.1 a9'
    exact ⟨a1', h1, h2⟩
  cases eg9
  obtain ⟨o, s10, a10, hr10⟩ := st_bind hr9
  obtain ⟨lazy3, s11, a11, hr11⟩ := st_bind hr10
  obtain ⟨nexCond, s12, a12, hr12⟩ := st_bind hr11
  clear hr9 hr10 hr11
  unfold sixFork at hs
  obtain ⟨⟨k0, k1⟩, st1, f1, hs1⟩ := st_bind hs
  obtain ⟨l1, st2, f2, hs2⟩ := st_bind hs1
  obtain ⟨l0, st3, f3, hs3⟩ := st_bind hs2
  obtain ⟨lz4, st4, f4, hs4⟩ := st_bind hs3
  obtain ⟨lz5, st5, f5, hs5⟩ := st_bind hs4
  clear hs hs1 hs2 hs3 hs4
  obtain ⟨f5', rfl⟩ := shLift_some f5
  clear f5
  obtain ⟨stg, st6, f6, hs6⟩ := st_bind hs5
  clear hs5
  cases f6
  obtain ⟨lc, st7, f7, hs7⟩ := st_bind hs6
  clear hs6
  have u1 := (BoUpS.liftS boUp_re).le _ _ _ a1
  obtain ⟨ρ1, v1, i1, rk0, rk1⟩ := forkL_rel (hi.up u1) h a2 f1
  have U4 := (idM_up a3).trans (getCond_up a4)
  obtain ⟨ρ2, v2, i2, q1⟩ := hrr (CGoalL.next n1.laz n1.th) (GoalS.next k1) _ _ _ _ _ _ _ _ (goOK_true _) rk1
    (i1.up U4) a5 f2
  obtain ⟨ρ3, v3, i3, q0⟩ := hq (CGoalL.next n0.laz n0.th) (GoalS.next k0) _ _ _ _ _ _ _ _ (goOK_true _)
    (LzRel.mono v2.le _ _ rk0) (i2.up (getCond_up a6)) a7 f3
  obtain ⟨ρ4, v4, i4, q4⟩ := sectS_rel q0 (LzRel.mono v3.le _ _ q1) i3 a8 f4
  -- `+past-fork`
  obtain ⟨b1, eb1, rpf⟩ := pastFork_rel (env := SccLoop.shapeEnvOf x env) rfl q4 ea1
  rw [eb1] at f5'
  cases f5'
  -- the `brn` block, `+lazy-shut` on the state before the test
  have U9 : StUp s8 ⟨s8.g, s8.soft⟩ := StUp.gen (Nat.le_refl _)
  have u10 := (BoUpS.liftS (boUp_emit _)).le _ _ _ a10
  have hss : ∀ o i, ρ4 o i → s10.isSoft o = sofsHas st5.sofs i :=
    fun o i h => by rw [u10.sf, U9.sf]; exact i4.sf.eq o i h
  obtain ⟨u11, rl3⟩ := lazyShutS_rel hss rpf a11
  have U11 := (U9.trans u10).trans u11
  -- the test under `[%next this]`
  obtain ⟨ρ5, v5, i5, q5⟩ := hp (CGoalL.next (Lazy.ofSure (lazyReg rc)) (jmp0 o)) (GoalS.next thisL) _ _ _ _ _ _ _ _
    (goOK_true _) (lzRel_this rc) (i4.up U11) a12 f7
  obtain ⟨u, i, r⟩ := copyS_rel i5 q5 (LzRel.mono v5.le _ _ rl3) hr12 hs7
  exact ⟨ρ5, (RUp.of_up u1).trans (v1.trans ((RUp.of_up U4).trans (v2.trans ((RUp.of_up (getCond_up a6)).trans
    (v3.trans (v4.trans ((RUp.of_up U11).trans (v5.trans (RUp.of_up u))))))))), i, r⟩

/-- **`%6` under `[%next laz]`** (track M8): `sixNextLCS` (fuel 3) against `sixShape` (fuel 4), by
induction on the fuel of the run, the fuel of the shape at least it: a leap (`leap_rel`, the rest
under the goal, `copyAll_rel`), a kerf (the test of `+run` against that of `+run-shape`:
`thisOnly_rel`, `lazyBig_rel`, `softFork_rel` with `unsS_rel`; `+kerf` raises `bo-gen` only, the
rest under `this`), the fork path (`six_fork`), the simple path (`six_simple`). -/
theorem six_next {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {x : SccLoop.ShapeX} (hm : MeanOK x env snd)
    {rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rp' rq' rr' : GoalS CSet → SM CSet (Laze CSet)} (hp : SimAt true rp rp') (hup : ∀ g, SoUp (rp' g))
    (hq : SimAt true rq rq') (hrr : SimAt true rr rr') (p q r : Nomm) :
    ∀ (fuel fuel' : Nat), fuel ≤ fuel' → ∀ (laz : Lazy CSet) (th : Jmp) (region : List Nat)
    (ρ : Nat → Nat → Prop) (s s' : GenSf (TreapMap mugF)) (st st' : RSt CSet) (nex : NextL CSet) (l lz : Laze CSet),
    SInv ρ s st → LzRel ρ laz lz →
    sixNextLCS env.cod snd rp rq rr p q r fuel laz th region s = some (nex, s') →
    sixShape (SccLoop.shapeEnvOf x env) rp' rq' rr' p q r fuel' lz st = some (l, st') →
    ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l
  | 0, _, _, laz, th, region, ρ, s, s', st, st', nex, l, lz, hi, h, hr, hs => by
    simp only [sixNextLCS] at hr; cases hr
  | fuel + 1, 0, hle, laz, th, region, ρ, s, s', st, st', nex, l, lz, hi, h, hr, hs => by omega
  | fuel + 1, fuel' + 1, hle, laz, th, region, ρ, s, s', st, st', nex, l, lz, hi, h, hr, hs => by
    simp only [sixNextLCS] at hr
    simp only [sixShape] at hs
    obtain ⟨lep, st1, f1, hs1⟩ := st_bind hs
    clear hs
    obtain ⟨f1', rfl⟩ := shLift_some f1
    clear f1
    cases hl : leap laz q r with
    | none => simp [hl] at hr
    | some res =>
    obtain ⟨res', el, rl⟩ := leap_rel h hl
    rw [el] at f1'
    cases f1'
    rw [hl] at hr
    rcases rl with ⟨rfl, rfl⟩ | ⟨rest, bs, rest', bs', rfl, rfl, rr, rb⟩
    · -- no leap
      dsimp only at hr hs1
      have hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) =
          noneEq (Laze.mk SureO.bunt lz.fork lz.bond) := by
        rcases laz with ⟨ls, lf, lb⟩
        rcases lz with ⟨zs, zf, zb⟩
        obtain ⟨-, -, -, hf, hb⟩ := lzRel_mk.1 h
        exact noneEq_rel _ _ (lzRel_mk.2 ⟨trivial, rfl, rfl, hf, hb⟩)
      rw [hne] at hr
      cases hn : noneEq (Laze.mk SureO.bunt lz.fork lz.bond)
      · rw [hn] at hr hs1
        simp only [Bool.not_false, ↓reduceIte] at hr hs1
        simp only [withSoft] at hr
        obtain ⟨stg, st2, f2, hs2⟩ := st_bind hs1
        clear hs1
        cases f2
        obtain ⟨kerf, st3, f3, hs3⟩ := st_bind hs2
        clear hs2
        have hss : ∀ o i, ρ o i → s.isSoft o = sofsHas st1.sofs i := hi.sf.eq
        have ht := thisOnly_rel _ _ h
        have hbg := lazyBig_rel hss h
        have hc : ((whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess s.isSoft laz) ||
            softFork s.isSoft (unsoundQR snd q r) laz) = kerf ∧ st3 = st1 := by
          rw [ht, hbg]
          cases hw : ((whole q && whole r) || thisOnlyS lz || lazeBig (sofsHas st1.sofs) lz)
          · simp only [hw, Bool.false_eq_true, ↓reduceIte] at f3
            obtain ⟨f3', e3⟩ := shLift_some f3
            exact ⟨by rw [Bool.false_or]; exact softFork_rel hss (unsS_rel hm q r) _ _ h kerf f3', e3⟩
          · simp only [hw, ↓reduceIte] at f3
            cases st_pure f3
            exact ⟨by rw [Bool.true_or], rfl⟩
        obtain ⟨hc, e3⟩ := hc
        subst e3
        rw [hc] at hr
        cases kerf
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr hs3
          exact six_fork hp hq hrr p hi h hr hs3
        · simp only [↓reduceIte] at hr hs3
          obtain ⟨⟨out, pro⟩, s1, e1, hr1⟩ := st_bind hr
          have u1 := (boUpS_kerfS _).le _ _ _ e1
          obtain ⟨ρ', u, i, r'⟩ := six_next hm hp hup hq hrr p q r fuel fuel' (by omega) _ _ _ ρ s1 s' _ st' nex l _
            (hi.up u1) (lzRel_this pro) hr1 hs3
          exact ⟨ρ', (RUp.of_up u1).trans u, i, r'⟩
      · rw [hn] at hr hs1
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr hs1
        exact six_simple hp.pick hup hq hrr p hi h hr hs1
    · -- a leap
      dsimp only at hr hs1
      obtain ⟨nex1, s1, e1, hr1⟩ := st_bind hr
      obtain ⟨l1, st2, f2, hs2⟩ := st_bind hs1
      obtain ⟨ρ1, u1, i1, r1⟩ := six_next hm hp hup hq hrr p q r fuel fuel' (by omega) rest th region ρ s s1 _ st2 nex1 l1
        rest' hi rr e1 f2
      obtain ⟨g', e, rfl⟩ := liftS_some hr1
      obtain ⟨l2, el2, rl2, bo⟩ := copyAll_rel i1.inv (forall2_mono (LzRel.mono u1.le) rb) nex1 nex l1 _ _ r1 e
      obtain ⟨hs', rfl⟩ := shLift_some hs2
      rw [el2] at hs'
      cases hs'
      exact ⟨ρ1, u1.trans (RUp.of_up (StUp.gen bo)), i1.up (StUp.gen bo), rl2⟩
/-- **The block of a memo-keyed call** (`keyBlockS`, track L7): a fresh block that is not soft. -/
theorem keyBlock_up {ρ : Nat → Nat → Prop} {s t s2 : GenSf (TreapMap mugF)} {st : RSt CSet} {b : Bell} {k : Noun}
    {subV : List Nat} {goal : CGoalL CSet} {cb : Nat} (hi : SInv ρ s st) (u : StUp s t)
    (h : keyBlockS b k subV goal t = some (cb, s2)) :
    s.g.bo ≤ cb ∧ RUp ρ ρ s s2 ∧ SInv ρ s2 st ∧ s2.isSoft cb = false := by
  unfold keyBlockS at h
  obtain ⟨nx, t1, a1, h⟩ := st_bind h
  obtain ⟨⟨out, pro⟩, t2, a2, h⟩ := st_bind h
  have u1 := (BoUpS.liftS (boUp_simpleNextL _)).le _ _ _ a1
  have u2 := (boUpS_kerfS _).le _ _ _ a2
  have u3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ h
  obtain ⟨ho1, -⟩ := emitS_fresh h
  have U := (u.trans (u1.trans u2)).trans u3
  have hb := (u.trans (u1.trans u2)).bo
  refine ⟨by omega, RUp.of_up U, hi.up U, ?_⟩
  rw [U.sf]
  cases e : s.isSoft cb with
  | false => rfl
  | true => have := hi.sf.blk cb e; omega

/-- **The memo-keyed direct call** (track L7): never soft (`softTest` is `|` with a key), its block
`keyBlockS` fresh and not soft, the need `memoNeed` on both sides; the rest is `call_tail`. -/
theorem memo_call {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {x : SccLoop.ShapeX} (hm : MeanOK x env snd)
    {p q : Nomm} {sup : Option Nomm} {b : Bell} {kk : Noun} (nxt : Bool)
    (ihp : SimAt true (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup p)
      (runShape (S := CSet) (SccLoop.shapeEnvOf x env) sup p))
    (ihq : SimAt true (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup q)
      (runShape (S := CSet) (SccLoop.shapeEnvOf x env) sup q)) :
    SimAt nxt (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n2 p q (some (b, some kk))))
      (runShape (S := CSet) (SccLoop.shapeEnvOf x env) sup (Nomm.n2 p q (some (b, some kk)))) := by
  intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
  simp only [runShape] at hs
  obtain ⟨pu, st0, f0, hs⟩ := st_bind hs
  obtain ⟨f0', rfl⟩ := shLift_some f0
  have epu : pu = env.pure b := (hm.pure b pu f0').symm
  subst epu
  clear f0 f0'
  -- the call that is not dropped: the block, then `call_tail`
  have keyed : ∀ (bNed : NeedOrd), memoNeed (some kk) (env.need b) = some bNed →
      ∀ (s2 : GenSf (TreapMap mugF)) (subNed : Need) (callBlock : Nat),
      NN subNed → needToOrd subNed = bNed → RUp ρ ρ s s2 → SInv ρ s2 st0 → s2.isSoft callBlock = false →
      (do
        let lf ← (if safeFolFol q then pure noneL
          else runShape (SccLoop.shapeEnvOf x env) sup q (GoalS.next noneL) : SM CSet (Laze CSet))
        let lf ← lazePast (SccLoop.shapeEnvOf x env) lf p
        let ls ← runShape (SccLoop.shapeEnvOf x env) sup p (GoalS.next (nedL bNed))
        shLiftS (lazeCopy ls lf)) st0 = some (l, st') →
      (do
        let nexArg ← withSoft fun sf => if sf callBlock then
            softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ region
          else pure (⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL CSet)
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else runLCS2 env snd sup q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region :
            CMS (TreapMap mugF) (NextL CSet))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexFol.th) region
        liftS (copyL nexSub nexFol.laz)) s2 = some (nex, s') →
      ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
    intro bNed _ s2 subNed callBlock hnn hord hu hi2 hb hs hr
    obtain ⟨nexArg, s3, e3, hr⟩ := st_bind hr
    simp only [withSoft, hb, Bool.false_eq_true, ↓reduceIte] at e3
    cases st_pure e3
    obtain ⟨ρ', u, i, r⟩ := call_tail ihp ihq p q (lzRel_ofSure hnn hord.symm rfl) hi2 hr hs
    exact ⟨ρ', hu.trans u, i, r⟩
  -- the block of the call and the need, under a goal where the call is not dropped
  have notDropped : ∀ (gL' : CGoalL CSet) (bNed : NeedOrd), memoNeed (some kk) (env.need b) = some bNed →
      (do
        let subNed ← liftS (needOrdAllocRegs bNed)
        let callBlock ← keyBlockS b kk (flattenNeed subNed) gL'
        let nexArg ← withSoft fun sf => if sf callBlock then
            softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ region
          else pure (⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL CSet)
        let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
          else runLCS2 env snd sup q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region :
            CMS (TreapMap mugF) (NextL CSet))
        let nexFol ← liftS (pastL env.cod nexFol p region)
        let nexSub ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexFol.th) region
        liftS (copyL nexSub nexFol.laz)) s = some (nex, s') →
      (do
        let lf ← (if safeFolFol q then pure noneL
          else runShape (SccLoop.shapeEnvOf x env) sup q (GoalS.next noneL) : SM CSet (Laze CSet))
        let lf ← lazePast (SccLoop.shapeEnvOf x env) lf p
        let ls ← runShape (SccLoop.shapeEnvOf x env) sup p (GoalS.next (nedL bNed))
        shLiftS (lazeCopy ls lf)) st0 = some (l, st') →
      ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
    intro gL' bNed hmb hr hs
    obtain ⟨subNed, s1, e1, hr1⟩ := st_bind hr
    obtain ⟨callBlock, s2, e2, hr2⟩ := st_bind hr1
    clear hr hr1
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    obtain ⟨hnn, bo1⟩ := needOrdAllocRegs_nn _ _ _ _ e1'
    have hord := needOrdAllocRegs_ord _ _ _ _ e1'
    obtain ⟨hcb, R, I, hb⟩ := keyBlock_up hi (StUp.gen (s := s) (Nat.le_of_eq bo1.symm)) e2
    exact keyed bNed hmb _ subNed _ hnn hord R I hb hs hr2
  rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
  rotate_left 2
  · -- `[%next laz]`
    have hne := noneEq_rel _ _ hg
    by_cases hd : (env.pure b && Lazy.noneEquivalentL laz) = true
    · -- the call is dropped
      have hd' : (env.pure b && noneEq l0) = true := hne ▸ hd
      simp only [runLCS2, callLS, hd, ↓reduceIte] at hr
      simp only [hd', ↓reduceIte] at hs
      exact call_tail (nexArg := ⟨Lazy.ofSure Sure.bunt, th⟩) ihp ihq p q lzRel_none hi hr hs
    · have hd0 : (env.pure b && Lazy.noneEquivalentL laz) = false := by
        cases h : (env.pure b && Lazy.noneEquivalentL laz)
        · rfl
        · exact absurd h hd
      have hd' : (env.pure b && noneEq l0) = false := hne ▸ hd0
      simp only [runLCS2, callLS, hd0, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [hd', Bool.false_eq_true, ↓reduceIte] at hs
      cases hmb : memoNeed (some kk) (env.need b) with
      | none => simp only [hmb] at hr; cases hr
      | some bNed =>
        simp only [hmb] at hr
        refine notDropped _ bNed hmb hr ?_
        cases kk with
        | atom a =>
          have hneed' : (SccLoop.shapeEnvOf x env).need b = some bNed := hmb
          simpa only [hneed', shLift_bind, softTest, Bool.not_false, ↓reduceIte] using hs
        | cell a c =>
          simp only [memoNeed, Option.some.injEq] at hmb
          subst hmb
          simpa only [shLift_bind, softTest, Bool.not_false, ↓reduceIte, pure_bind] using hs
  all_goals
    simp only [runLCS2, callLS] at hr
    cases hmb : memoNeed (some kk) (env.need b) with
    | none => simp only [hmb] at hr; cases hr
    | some bNed =>
      simp only [hmb] at hr
      refine notDropped _ bNed hmb hr ?_
      cases kk with
      | atom a =>
        have hneed' : (SccLoop.shapeEnvOf x env).need b = some bNed := hmb
        simpa only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hneed', shLift_bind, softTest,
          Bool.not_false] using hs
      | cell a c =>
        simp only [memoNeed, Option.some.injEq] at hmb
        subst hmb
        simpa only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, shLift_bind, softTest, Bool.not_false,
          pure_bind] using hs

/-- **The nomms the simulation is proved for.**  `nxt` says whether the goal may be `[%next laz]`
(until track M7 a `%6` was in the fragment only where its goal was `%done` or `%pick`; since track
M8 it is in it under every goal, `six_next`, and no clause reads `nxt` any more).  A `%11` is in it
where `+run` drops the hint (track M6): its body keeps the hint's goal; where `+run` keeps it
(track L7), its body runs under `%next`.  A `%mean` is in it (track M7): its body and its trap run
under `%next`.  Since track L7 the memo-keyed direct call is in it too (`memo_call`), so every nomm
is (`simFrag_true`). -/
def simFrag : Bool → Nomm → Bool
  | _, Nomm.cons p q => simFrag true p && simFrag true q
  | _, Nomm.n0 _ => true
  | _, Nomm.n1 _ => true
  | _, Nomm.n3 p => simFrag true p
  | _, Nomm.n4 p => simFrag true p
  | _, Nomm.n5 p q => simFrag true p && simFrag true q
  | nxt, Nomm.n6 p q r => simFrag nxt p && simFrag nxt q && simFrag nxt r
  | nxt, Nomm.n7 p q => simFrag true p && simFrag nxt q
  | _, Nomm.n10 _ v q => simFrag true v && simFrag true q
  | _, Nomm.n2 p q Option.none => simFrag true p && simFrag true q
  | _, Nomm.n2 p q (some _) => simFrag true p && simFrag true q
  | _, Nomm.n12 p q => simFrag true p && simFrag true q
  | nxt, Nomm.n11s t q _ => simFrag (nxt || hintStatic t) q
  | nxt, Nomm.n11d t h q _ => simFrag true h && simFrag (nxt || hintDynamic t) q
  | _, Nomm.mean p _ q _ _ => simFrag true p && simFrag true q

/-- **Every nomm is in the fragment** (track L7). -/
theorem simFrag_true : ∀ (nxt : Bool) (n : Nomm), simFrag nxt n = true
  | _, Nomm.cons p q => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n0 _ => rfl
  | _, Nomm.n1 _ => rfl
  | _, Nomm.n3 p => by simp only [simFrag, simFrag_true]
  | _, Nomm.n4 p => by simp only [simFrag, simFrag_true]
  | _, Nomm.n5 p q => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n6 p q r => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n7 p q => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n10 _ v q => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n2 p q Option.none => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n2 p q (some _) => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n12 p q => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.n11s _ q _ => by simp only [simFrag, simFrag_true]
  | _, Nomm.n11d _ h q _ => by simp only [simFrag, simFrag_true, Bool.and_self]
  | _, Nomm.mean p _ q _ _ => by simp only [simFrag, simFrag_true, Bool.and_self]

/-- **`+run` against `+run-shape`**, on the fragment: ONE induction on the nomm, over every goal
and `sup`. -/
theorem sim_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (x : SccLoop.ShapeX) (hm : MeanOK x env snd) :
    ∀ (n : Nomm) (nxt : Bool),
    simFrag nxt n = true → ∀ (sup : Option Nomm), CallsOK x env sup n →
    SimAt nxt (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup n)
      (runShape (S := CSet) (SccLoop.shapeEnvOf x env) sup n)
  | Nomm.cons p q, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q true hf.2 sup hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · -- `%pick`
      obtain ⟨gl, s0, e0, hr⟩ := st_bind hr
      cases st_pure e0
      obtain ⟨o1, s1, e1, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e1
      exact pair_tail ihq ihp p lzRel_none lzRel_none hi b1 hr hs
    · -- `%done`
      obtain ⟨gl, s0, e0, hr⟩ := st_bind hr
      obtain ⟨r, s1, e1, e0⟩ := st_bind e0
      obtain ⟨o1, s2, e2, e0⟩ := st_bind e0
      cases st_pure e0
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e2
      obtain ⟨⟨hed, tel, o⟩, s3, e3, hr1⟩ := st_bind hr
      obtain ⟨nexh, s4, e4, hr2⟩ := st_bind hr1
      unfold consNext at hs
      obtain ⟨⟨hed', tel'⟩, st1, f1, hs1⟩ := st_bind hs
      obtain ⟨hed2, st2, f2, hs2⟩ := st_bind hs1
      clear hr hr1 hs hs1
      obtain ⟨g3, e3', rfl⟩ := liftS_some e3
      obtain ⟨f1', rfl⟩ := shLift_some f1
      obtain ⟨h', t', es, rh, rt, b3⟩ := splitL_rel (ρ := ρ) (nex := ⟨Lazy.ofSure (lazyReg r), jmp0 o1⟩) (lzRel_this r) e3'
      rw [es] at f1'
      cases f1'
      have i3 := (hi.up (b1.trans b2)).up (StUp.gen b3)
      obtain ⟨ρ1, le1, i1, r1⟩ := pastS_rel (x := x) rh i3 e4 f2
      obtain ⟨ρ2, le2, i2, r2⟩ := pair_tail ihq ihp p (LzRel.mono le1.le _ _ rt) r1 i1 (StUp.refl _) hr2 hs2
      exact ⟨ρ2, (RUp.of_up ((b1.trans b2).trans (StUp.gen b3))).trans (le1.trans le2), i2, r2⟩
    · -- `[%next laz]`
      obtain ⟨gl, s0, e0, hr⟩ := st_bind hr
      cases st_pure e0
      obtain ⟨⟨hed, tel, o⟩, s3, e3, hr1⟩ := st_bind hr
      obtain ⟨nexh, s4, e4, hr2⟩ := st_bind hr1
      unfold consNext at hs
      obtain ⟨⟨hed', tel'⟩, st1, f1, hs1⟩ := st_bind hs
      obtain ⟨hed2, st2, f2, hs2⟩ := st_bind hs1
      clear hr hr1 hs hs1
      obtain ⟨g3, e3', rfl⟩ := liftS_some e3
      obtain ⟨f1', rfl⟩ := shLift_some f1
      obtain ⟨h', t', es, rh, rt, b3⟩ := splitL_rel (ρ := ρ) (nex := ⟨laz, th⟩) (b := l0) hg e3'
      rw [es] at f1'
      cases f1'
      have i3 := hi.up (StUp.gen b3)
      obtain ⟨ρ1, le1, i1, r1⟩ := pastS_rel (x := x) rh i3 e4 f2
      obtain ⟨ρ2, le2, i2, r2⟩ := pair_tail ihq ihp p (LzRel.mono le1.le _ _ rt) r1 i1 (StUp.refl _) hr2 hs2
      exact ⟨ρ2, (RUp.of_up (StUp.gen b3)).trans (le1.trans le2), i2, r2⟩
  | Nomm.n0 ax, nxt, hf, sup, hc => by
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨g1, hr1, rfl⟩ := liftS_some hr
    clear hr
    have hr := hr1
    clear hr1
    simp only [runLC] at hr
    by_cases h0 : ax = 0
    · rw [if_pos h0] at hs
      cases st_pure hs
      simp only [h0, if_true] at hr
      unfold bombL at hr
      obtain ⟨o, g2, e2, hr⟩ := st_bind hr
      cases st_pure hr
      exact ⟨ρ, RUp.of_up (StUp.gen ((boUp_emit _).le _ _ _ e2)), hi.up (StUp.gen ((boUp_emit _).le _ _ _ e2)), lzRel_none⟩
    · rw [if_neg h0] at hs
      simp only [h0, if_false] at hr
      obtain ⟨nx, g2, e2, hr⟩ := st_bind hr
      obtain ⟨rn, b2⟩ := simpleNextL_rel hg e2
      by_cases h1 : ax = 1
      · rw [if_pos h1] at hs
        cases st_pure hs
        simp only [h1, if_true] at hr
        cases st_pure hr
        exact ⟨ρ, RUp.of_up (StUp.gen b2), hi.up (StUp.gen b2), rn⟩
      · rw [if_neg h1] at hs
        simp only [h1, if_false] at hr
        obtain ⟨ef, rfl⟩ := shLift_some hs
        clear hs
        cases hfr : Lazy.fromL ax nx.laz with
        | none => rw [hfr] at hr; cases hr
        | some lz =>
          rw [hfr] at hr
          cases st_pure hr
          obtain ⟨b1, eb, rb⟩ := fromL_rel _ _ _ rn hfr
          rw [eb] at ef
          cases ef
          exact ⟨ρ, RUp.of_up (StUp.gen b2), hi.up (StUp.gen b2), rb⟩
  | Nomm.n1 k, nxt, hf, sup, hc => by
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runShape] at hs
    cases st_pure hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · simp only [runLCS2] at hr
      obtain ⟨g1, hr1, rfl⟩ := liftS_some hr
      clear hr
      have hr := hr1
      clear hr1
      simp only [runLC] at hr
      split at hr
      · cases st_pure hr
        exact ⟨ρ, RUp.refl, hi, lzRel_none⟩
      · split at hr
        · cases st_pure hr
          exact ⟨ρ, RUp.refl, hi, lzRel_none⟩
        · unfold bombL at hr
          obtain ⟨o, g2, e2, hr⟩ := st_bind hr
          cases st_pure hr
          exact ⟨ρ, RUp.of_up (StUp.gen ((boUp_emit _).le _ _ _ e2)), hi.up (StUp.gen ((boUp_emit _).le _ _ _ e2)), lzRel_none⟩
    · simp only [runLCS2] at hr
      obtain ⟨g1, hr1, rfl⟩ := liftS_some hr
      clear hr
      have hr := hr1
      clear hr1
      simp only [runLC] at hr
      obtain ⟨r, g2, e2, hr⟩ := st_bind hr
      obtain ⟨o, g3, e3, hr⟩ := st_bind hr
      cases st_pure hr
      exact ⟨ρ, RUp.of_up (StUp.gen (Nat.le_trans (boUp_re.le _ _ _ e2) ((boUp_emit _).le _ _ _ e3))), hi.up (StUp.gen (Nat.le_trans (boUp_re.le _ _ _ e2) ((boUp_emit _).le _ _ _ e3))),
        lzRel_none⟩
    · simp only [runLCS2] at hr
      obtain ⟨o, s1, e1, hr⟩ := st_bind hr
      cases st_pure hr
      exact ⟨ρ, RUp.of_up ((boUpS_medeLS _ _ _).le _ _ _ e1), hi.up ((boUpS_medeLS _ _ _).le _ _ _ e1), lzRel_none⟩
  | Nomm.n3 p, nxt, hf, sup, hc => by
    simp only [simFrag] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf sup hc
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · obtain ⟨r, s1, e1, hr⟩ := st_bind hr
      obtain ⟨oc, s2, e2, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e2
      exact ihp.this hi (b1.trans b2) hr hs
    · obtain ⟨⟨o0, o1⟩, s0, e0, hr⟩ := st_bind hr
      obtain ⟨r, s1, e1, hr⟩ := st_bind hr
      obtain ⟨oc, s2, e2, hr⟩ := st_bind hr
      have b0 := (BoUpS.liftS boUp_doneBlocks).le _ _ _ e0
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e2
      exact ihp.this hi (b0.trans (b1.trans b2)) hr hs
    · have hne := noneEq_rel _ _ hg
      dsimp only at hr hs
      by_cases hn : Lazy.noneEquivalentL laz = true
      · rw [if_pos hn] at hr
        rw [if_pos (hne ▸ hn)] at hs
        exact ihp (CGoalL.next laz th) (GoalS.next l0) _ _ _ _ _ _ _ _ (goOK_true _) hg hi hr hs
      · rw [if_neg hn] at hr
        rw [if_neg (fun h => hn (hne ▸ h))] at hs
        obtain ⟨a, s0, e0, hr⟩ := st_bind hr
        have b0 := (boUpS_collapseLazyAtomLS _).le _ _ _ e0
        cases a with
        | none => cases hr
        | some ro =>
          obtain ⟨r, o⟩ := ro
          obtain ⟨⟨z, o'⟩, s1, e1, hr⟩ := st_bind hr
          obtain ⟨r', s2, e2, hr⟩ := st_bind hr
          obtain ⟨oc, s3, e3, hr⟩ := st_bind hr
          have b1 := (BoUpS.liftS (boUp_forl _ _)).le _ _ _ e1
          have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
          have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
          exact ihp.this hi (b0.trans (b1.trans (b2.trans b3))) hr hs
  | Nomm.n4 p, nxt, hf, sup, hc => by
    simp only [simFrag] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf sup hc
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · obtain ⟨pro, s1, e1, hr⟩ := st_bind hr
      obtain ⟨arg, s2, e2, hr⟩ := st_bind hr
      obtain ⟨o', s3, e3, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
      have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
      exact ihp.this hi (b1.trans (b2.trans b3)) hr hs
    · obtain ⟨pro, s1, e1, hr⟩ := st_bind hr
      obtain ⟨arg, s2, e2, hr⟩ := st_bind hr
      obtain ⟨o', s3, e3, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
      have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
      exact ihp.this hi (b1.trans (b2.trans b3)) hr hs
    · obtain ⟨a, s0, e0, hr⟩ := st_bind hr
      have b0 := (boUpS_collapseLazyAtomLS _).le _ _ _ e0
      obtain ⟨⟨pro, th'⟩, s1, e1, hr⟩ := st_bind hr
      have b1 := (boUpS_n4pre a th).le _ _ _ e1
      obtain ⟨arg, s2, e2, hr⟩ := st_bind hr
      obtain ⟨o', s3, e3, hr⟩ := st_bind hr
      have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
      have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
      exact ihp.this hi (b0.trans (b1.trans (b2.trans b3))) hr hs
  | Nomm.n5 p q, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q true hf.2 sup hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨rp, s1, e1, hr⟩ := st_bind hr
    obtain ⟨rq, s2, e2, hr⟩ := st_bind hr
    obtain ⟨o, s3, e3, hr⟩ := st_bind hr
    have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
    have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
    have b3 : StUp s2 s3 := BoUpS.le (by
      have hc := boUpS_collapseLazyAtomLS
      have hfl := boUp_forl
      have hd := boUp_doneBlocks
      bo_up
      all_goals first | exact hc _ | exact hfl _ _ | skip) _ _ _ e3
    exact pair_tail ihq ihp p (lzRel_this rq) (lzRel_this rp) hi (b1.trans (b2.trans b3)) hr hs
  | Nomm.n7 p q, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q nxt hf.2 (some p) hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨nx, s1, e1, hr⟩ := st_bind hr
    obtain ⟨l1, st1, f1, hs⟩ := st_bind hs
    obtain ⟨ρ1, le1, i1, r1⟩ := ihq _ _ _ _ _ _ _ _ _ _ hgo hg hi e1 f1
    obtain ⟨ρ2, le2, i2, r2⟩ := ihp (NextL.goal nx) (GoalS.next l1) _ _ _ _ _ _ _ _ (goOK_true _) r1 i1 hr hs
    exact ⟨ρ2, le1.trans le2, i2, r2⟩
  | Nomm.n2 p q Option.none, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q true hf.2 sup hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2, callLS] at hr
    simp only [runShape] at hs
    obtain ⟨nx, s1, e1, hr1⟩ := st_bind hr
    obtain ⟨⟨out, pro⟩, s2, e2, hr2⟩ := st_bind hr1
    obtain ⟨ra, s3, e3, hr3⟩ := st_bind hr2
    obtain ⟨rb, s4, e4, hr4⟩ := st_bind hr3
    obtain ⟨o, s5, e5, hr5⟩ := st_bind hr4
    have b1 := (simpleNextS_rel hg e1).2
    have b2 := (boUpS_kerfS _).le _ _ _ e2
    have b3 := (BoUpS.liftS boUp_re).le _ _ _ e3
    have b4 := (BoUpS.liftS boUp_re).le _ _ _ e4
    have b5 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e5
    exact pair_tail ihq ihp p (lzRel_this rb) (lzRel_this ra) hi
      (b1.trans (b2.trans (b3.trans (b4.trans b5)))) hr5 hs
  | Nomm.n2 p q (some (b, Option.none)), nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    obtain ⟨hcp, hcq, hns⟩ := hc
    have ihp := sim_run env snd x hm p true hf.1 sup hcp
    have ihq := sim_run env snd x hm q true hf.2 sup hcq
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runShape] at hs
    -- the flag of the callee
    obtain ⟨pu, st0, f0, hs⟩ := st_bind hs
    obtain ⟨f0', rfl⟩ := shLift_some f0
    have epu : pu = env.pure b := (hm.pure b pu f0').symm
    subst epu
    clear f0 f0'
    -- the call that is not dropped, from the block of the call on; the block is soft where `sof`
    have main : ∀ (bNed : NeedOrd) (subNed : Need) (callBlock : Nat) (s2 : GenSf (TreapMap mugF)) (sof : Bool),
        NN subNed → needToOrd subNed = bNed → RUp ρ ρ s s2 → SInv ρ s2 st0 → s.g.bo ≤ callBlock →
        s2.isSoft callBlock = sof →
        (do
          let lf ← (if safeFolFol q then pure noneL
            else runShape (SccLoop.shapeEnvOf x env) sup q (GoalS.next noneL) : SM CSet (Laze CSet))
          let lf ← lazePast (SccLoop.shapeEnvOf x env) lf p
          let ls ← (if !sof then runShape (SccLoop.shapeEnvOf x env) sup p (GoalS.next (nedL bNed)) else do
            let i ← idS
            putSofs i
            runShape (SccLoop.shapeEnvOf x env) sup p (GoalS.next (Laze.mk SureO.bunt [] [(i, nedL bNed)])) :
              SM CSet (Laze CSet))
          shLiftS (lazeCopy ls lf)) st0 = some (l, st') →
        (do
          let nexArg ← withSoft fun sf => if sf callBlock then
              softBond ⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ region
            else pure (⟨Lazy.ofSure ⟨subNed, HoonSet.empty⟩, jmp0 callBlock⟩ : NextL CSet)
          let nexFol ← (if safeFolFol q then pure ⟨Lazy.ofSure Sure.bunt, nexArg.th⟩
            else runLCS2 env snd sup q (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) region :
              CMS (TreapMap mugF) (NextL CSet))
          let nexFol ← liftS (pastL env.cod nexFol p region)
          let nexSub ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexFol.th) region
          liftS (copyL nexSub nexFol.laz)) s2 = some (nex, s') →
        ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
      intro bNed subNed callBlock s2 sof hnn hord hu hi2 hcb hb hs hr
      obtain ⟨nexArg, s3, e3, hr⟩ := st_bind hr
      simp only [withSoft, hb] at e3
      cases sof with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at e3
        simp only [Bool.not_false, ↓reduceIte] at hs
        cases st_pure e3
        obtain ⟨ρ', u, i, r⟩ := call_tail ihp ihq p q (lzRel_ofSure hnn hord.symm rfl) hi2 hr hs
        exact ⟨ρ', hu.trans u, i, r⟩
      | true =>
        -- `+soft-bond`: three hops, the entry moved from the call block to the middle one `om`
        simp only [↓reduceIte] at e3
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
        obtain ⟨hnA, hg3, hsom, R3, I3⟩ := softBond_up hu hi2 (hi.inv.unnamed hcb) hcb hb e3
        generalize hom : s2.g.bo + 1 = om at hnA hsom
        have hsb := hu.bo
        -- the formula, `+past`; on the shape side the identifier comes after them
        obtain ⟨nexFol, s4, e4, hr⟩ := st_bind hr
        obtain ⟨nexFol', s5, e5, hr⟩ := st_bind hr
        obtain ⟨nexSub, s6, e6, hr⟩ := st_bind hr
        obtain ⟨lf, st1, f1, hs⟩ := st_bind hs
        obtain ⟨lf', st2, f2, hs⟩ := st_bind hs
        obtain ⟨ls, st3, f3, hs⟩ := st_bind hs
        obtain ⟨i, st2a, fi, f3⟩ := st_bind f3
        obtain ⟨u5, st2b, fp, f3⟩ := st_bind f3
        simp only [idS, Option.some.injEq, Prod.mk.injEq] at fi
        obtain ⟨rfl, rfl⟩ := fi
        simp only [putSofs, Option.some.injEq, Prod.mk.injEq] at fp
        obtain ⟨-, rfl⟩ := fp
        have q1 : ∃ ρ1, RUp ρ ρ1 s3 s4 ∧ SInv ρ1 s4 st1 ∧ LzRel ρ1 nexFol.laz lf := by
          rcases Bool.eq_false_or_eq_true (safeFolFol q) with hq0 | hq0
          · rw [if_pos hq0] at e4 f1
            exact simAt_const nexArg.th (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) (GoalS.next noneL) region
              _ _ _ _ ρ _ _ (goOK_true _) lzRel_none I3 e4 f1
          · rw [if_neg (by rw [hq0]; exact Bool.false_ne_true)] at e4 f1
            exact ihq (CGoalL.next (Lazy.ofSure Sure.bunt) nexArg.th) (GoalS.next noneL) region
              _ _ _ _ ρ _ _ (goOK_true _) lzRel_none I3 e4 f1
        obtain ⟨ρ1, R4, I4, r4⟩ := q1
        obtain ⟨ρ2, R5, I5, r5⟩ := pastS_rel r4 I4 e5 f2
        have R45 := R4.trans R5
        -- the middle block is still soft and still unnamed: pair it with the new identifier
        have hun : ∀ j, ¬ ρ2 om j := by
          intro j hj
          rcases R45.new _ _ hj with h0 | h0
          · have := (hi.inv.bnd _ _ h0).1
            omega
          · omega
        have hsoft5 : s5.isSoft om = true := by
          rw [R45.sf om (by omega)]
          exact hsom
        have hb5 := R45.bo
        have I6 : SInv (ext1 ρ2 om st2.idg) s5
            { st2 with idg := st2.idg + 1, sofs := HoonSet.put st2.sofs st2.idg } :=
          ⟨I5.inv.ext hun (by omega) (Nat.le_refl _) (Nat.le_refl _),
           I5.sf.soft I5.inv hun (by omega) (Nat.le_refl _) (Nat.le_refl _)
            (fun o' => by by_cases e : o' = om <;> simp [e, hsoft5])
            (fun i' => sofsHas_put _ _ _)⟩
        have rA : LzRel (ext1 ρ2 om st2.idg) nexArg.laz (Laze.mk SureO.bunt [] [(st2.idg, nedL bNed)]) := by
          rw [hnA]
          refine lzRel_mk.2 ⟨trivial, rfl, rfl, fkRel_nil, ?_⟩
          simp only [BdRel]
          exact ⟨_, _, _, rfl, ext1_new _ _ _, lzRel_ofSure hnn hord.symm rfl, rfl⟩
        -- the subject under the bond, `+copy`
        obtain ⟨ρ4, R7, I7, r7⟩ := ihp (CGoalL.next nexArg.laz nexFol'.th)
          (GoalS.next (Laze.mk SureO.bunt [] [(st2.idg, nedL bNed)])) region _ _ _ _ _ _ _ (goOK_true _) rA I6 e6 f3
        obtain ⟨u8, I8, r8⟩ := copyS_rel I7 r7 (LzRel.mono (fun o i h => R7.le _ _ (ext1_le _ _ _ _ _ h)) _ _ r5) hr hs
        exact ⟨ρ4, (((R3.trans R45).add (o := om) (i := st2.idg) (by omega)).trans R7).trans (RUp.of_up u8), I8, r8⟩
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · -- `%pick`
      simp only [runLCS2, callLS] at hr
      cases hneed : env.need b with
      | none => rw [hneed] at hr; cases hr
      | some bNed =>
        rw [hneed] at hr
        have hsoft := hns bNed hneed
        have hneed' : (SccLoop.shapeEnvOf x env).need b = some bNed := hneed
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hneed', shLift_bind, hsoft] at hs
        obtain ⟨subNed, s1, e1, hr1⟩ := st_bind hr
        obtain ⟨callBlock, s2, e2, hr2⟩ := st_bind hr1
        clear hr hr1
        obtain ⟨g1, e1', rfl⟩ := liftS_some e1
        obtain ⟨hnn, bo1⟩ := needOrdAllocRegs_nn _ _ _ _ e1'
        have hord := needOrdAllocRegs_ord _ _ _ _ e1'
        obtain ⟨nx, t1, a1, e2⟩ := st_bind e2
        obtain ⟨⟨out, pro⟩, t2, a2, e2⟩ := st_bind e2
        obtain ⟨o', t3, a3, e2⟩ := st_bind e2
        have u1 := (BoUpS.liftS (boUp_simpleNextL _)).le _ _ _ a1
        have u2 := (boUpS_kerfS _).le _ _ _ a2
        have u3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ a3
        have U2 := (StUp.gen (Nat.le_of_eq bo1.symm)).trans (u1.trans u2)
        obtain ⟨ho1, ho2⟩ := emitS_fresh a3
        obtain ⟨rfl, R, I, hb⟩ := callBlock_up hi (U2.trans u3) (by have := U2.bo; omega) (by omega) e2
        exact main bNed subNed _ _ _ hnn hord R I (by have := U2.bo; omega) hb hs hr2
    · -- `%done`
      simp only [runLCS2, callLS] at hr
      cases hneed : env.need b with
      | none => rw [hneed] at hr; cases hr
      | some bNed =>
        rw [hneed] at hr
        have hsoft := hns bNed hneed
        have hneed' : (SccLoop.shapeEnvOf x env).need b = some bNed := hneed
        simp only [Bool.and_false, Bool.false_eq_true, ↓reduceIte, hneed', shLift_bind, hsoft] at hs
        obtain ⟨subNed, s1, e1, hr1⟩ := st_bind hr
        obtain ⟨callBlock, s2, e2, hr2⟩ := st_bind hr1
        clear hr hr1
        obtain ⟨g1, e1', rfl⟩ := liftS_some e1
        obtain ⟨hnn, bo1⟩ := needOrdAllocRegs_nn _ _ _ _ e1'
        have hord := needOrdAllocRegs_ord _ _ _ _ e1'
        obtain ⟨o', t3, a3, e2⟩ := st_bind e2
        have u3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ a3
        have U2 := StUp.gen (s := s) (Nat.le_of_eq bo1.symm)
        obtain ⟨ho1, ho2⟩ := emitS_fresh a3
        obtain ⟨rfl, R, I, hb⟩ := callBlock_up hi (U2.trans u3) (by have := U2.bo; omega) (by omega) e2
        exact main bNed subNed _ _ _ hnn hord R I (by have := U2.bo; omega) hb hs hr2
    · -- `[%next laz]`
      have hne := noneEq_rel _ _ hg
      by_cases hd : (env.pure b && Lazy.noneEquivalentL laz) = true
      · -- the call is dropped
        have hd' : (env.pure b && noneEq l0) = true := hne ▸ hd
        simp only [runLCS2, callLS, hd, ↓reduceIte] at hr
        simp only [hd', ↓reduceIte] at hs
        exact call_tail (nexArg := ⟨Lazy.ofSure Sure.bunt, th⟩) ihp ihq p q lzRel_none hi hr hs
      · have hd0 : (env.pure b && Lazy.noneEquivalentL laz) = false := by
          cases h : (env.pure b && Lazy.noneEquivalentL laz)
          · rfl
          · exact absurd h hd
        have hd' : (env.pure b && noneEq l0) = false := hne ▸ hd0
        simp only [runLCS2, callLS, hd0, Bool.false_eq_true, ↓reduceIte] at hr
        cases hneed : env.need b with
        | none => rw [hneed] at hr; cases hr
        | some bNed =>
          rw [hneed] at hr
          have hsoft := hns bNed hneed
          have hneed' : (SccLoop.shapeEnvOf x env).need b = some bNed := hneed
          simp only [hd', Bool.false_eq_true, ↓reduceIte, hneed', shLift_bind, hsoft] at hs
          obtain ⟨subNed, s1, e1, hr1⟩ := st_bind hr
          obtain ⟨callBlock, s2, e2, hr2⟩ := st_bind hr1
          clear hr hr1
          obtain ⟨g1, e1', rfl⟩ := liftS_some e1
          obtain ⟨hnn, bo1⟩ := needOrdAllocRegs_nn _ _ _ _ e1'
          have hord := needOrdAllocRegs_ord _ _ _ _ e1'
          obtain ⟨nx, t1, a1, e2⟩ := st_bind e2
          obtain ⟨⟨out, pro⟩, t2, a2, e2⟩ := st_bind e2
          obtain ⟨o', t3, a3, e2⟩ := st_bind e2
          have u1 := (BoUpS.liftS (boUp_simpleNextL _)).le _ _ _ a1
          have u2 := (boUpS_kerfS _).le _ _ _ a2
          have u3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ a3
          have U2 := (StUp.gen (Nat.le_of_eq bo1.symm)).trans (u1.trans u2)
          obtain ⟨ho1, ho2⟩ := emitS_fresh a3
          obtain ⟨rfl, R, I, hb⟩ := callBlock_up hi (U2.trans u3) (by have := U2.bo; omega) (by omega) e2
          exact main bNed subNed _ _ _ hnn hord R I (by have := U2.bo; omega) hb hs hr2
  | Nomm.n2 p q (some (b, some kk)), nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    exact memo_call hm nxt (sim_run env snd x hm p true hf.1 sup hc.1) (sim_run env snd x hm q true hf.2 sup hc.2.1)
  | Nomm.n6 p q r, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p nxt hf.1.1 sup hc.1
    have ihq := sim_run env snd x hm q nxt hf.1.2 sup hc.2.1
    have ihr := sim_run env snd x hm r nxt hf.2 sup hc.2.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · exact six_branch ihp.pick (runShape_up _ p sup) ihq ihr p hgo hg hi hr hs
    · exact six_branch ihp.pick (runShape_up _ p sup) ihq ihr p hgo hg hi hr hs
    · -- `[%next laz]` (track M8)
      cases nxt
      · exact absurd rfl (hgo rfl laz th)
      · exact six_next hm ihp (runShape_up _ p sup) ihq ihr p q r 3 sixFuel (by decide) laz th region ρ s s' st st'
          nex l l0 hi hg hr hs
  | Nomm.n10 a v q, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihv := sim_run env snd x hm v true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q true hf.2 sup hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨next, s1, e1, hr1⟩ := st_bind hr
    obtain ⟨⟨don, rec, o⟩, s2, e2, hr2⟩ := st_bind hr1
    obtain ⟨nexR, s3, e3, hr3⟩ := st_bind hr2
    obtain ⟨⟨don', rec'⟩, st1, f1, hs1⟩ := st_bind hs
    obtain ⟨rec2, st2, f2, hs2⟩ := st_bind hs1
    clear hr hr1 hr2 hs hs1
    obtain ⟨g1, e1', rfl⟩ := liftS_some e1
    obtain ⟨g2, e2', rfl⟩ := liftS_some e2
    obtain ⟨f1', rfl⟩ := shLift_some f1
    obtain ⟨rn, b1⟩ := simpleNextL_rel hg e1'
    obtain ⟨d', r', ei, rd, rr, b2⟩ := intoL_rel rn e2'
    rw [ei] at f1'
    cases f1'
    have i2 := hi.up (StUp.gen (g' := g2) (Nat.le_trans b1 b2))
    obtain ⟨ρ1, le1, i1, r1⟩ := pastS_rel (x := x) rr i2 e3 f2
    obtain ⟨ρ2, le2, i2', r2⟩ := pair_tail ihv ihq q (LzRel.mono le1.le _ _ rd) r1 i1 (StUp.refl _) hr3 hs2
    exact ⟨ρ2, (RUp.of_up (StUp.gen (g' := g2) (Nat.le_trans b1 b2))).trans (le1.trans le2), i2', r2⟩
  | Nomm.n11s t q body, nxt, hf, sup, hc => by
    simp only [CallsOK, CallsAll] at hc
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    cases ht : hintStatic t with
    | false =>
      simp only [simFrag, ht, Bool.or_false] at hf
      have ihq := sim_run env snd x hm q nxt hf sup hc
      simp only [runLCS2, ht, Bool.not_false, if_true] at hr
      simp only [runShape, ht, Bool.not_false, if_true] at hs
      exact ihq gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    | true =>
      -- the kept static hint (track L7): `+past-if`, the body under `%next`, `+lazy-bound` against
      -- the identifier of the bond (the first half of `%mean`)
      simp only [simFrag, ht, Bool.or_true] at hf
      have ihq := sim_run env snd x hm q true hf sup hc
      simp only [runLCS2, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [runShape, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨gol, st1, f1, hs⟩ := st_bind hs
      obtain ⟨lf, st2, f2, hs⟩ := st_bind hs
      obtain ⟨i, st3, f3, hs⟩ := st_bind hs
      simp only [idS, Option.some.injEq, Prod.mk.injEq] at f3
      obtain ⟨rfl, rfl⟩ := f3
      cases st_pure hs
      obtain ⟨nx, s2, e2, hr⟩ := st_bind hr
      obtain ⟨nx2, s3, e3, hr⟩ := st_bind hr
      obtain ⟨epil, s4, e4, hr⟩ := st_bind hr
      obtain ⟨nf1, s5, e5, hr⟩ := st_bind hr
      obtain ⟨nf2, s6, e6, hr⟩ := st_bind hr
      obtain ⟨prol, s7, e7, hr⟩ := st_bind hr
      cases st_pure hr
      obtain ⟨rn, u2⟩ := simpleNextS_rel hg e2
      obtain ⟨ρ1, R3, I3, r3⟩ := pastIfS_rel (hm.sound q) rn (hi.up u2) e3 f1
      have u4 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e4
      obtain ⟨ρ2, R5, I5, r5⟩ := ihq (CGoalL.next nx2.laz (jmp0 epil)) (GoalS.next gol) region _ _ _ _ _ _ _
        (goOK_true _) r3 (I3.up u4) e5 f2
      obtain ⟨R6, I6, r6, -⟩ := lazyBoundS_rel r5 I5 e6
      have u7 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e7
      exact ⟨_, ((RUp.of_up u2).trans (R3.trans ((RUp.of_up u4).trans (R5.trans R6)))).trans (RUp.of_up u7),
        I6.up u7, r6⟩
  | Nomm.n11d t h q body, nxt, hf, sup, hc => by
    simp only [CallsOK, CallsAll] at hc
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    cases ht : hintDynamic t with
    | false =>
      simp only [simFrag, ht, Bool.or_false, Bool.and_eq_true] at hf
      have ihh := sim_run env snd x hm h true hf.1 sup hc.1
      have ihq := sim_run env snd x hm q nxt hf.2 sup hc.2
      simp only [runLCS2, ht, Bool.not_false, if_true] at hr
      simp only [runShape, ht, Bool.not_false, if_true] at hs
      obtain ⟨nexF, s1, e1, hr1⟩ := st_bind hr
      obtain ⟨lf, st1, f1, hs1⟩ := st_bind hs
      rcases Bool.eq_false_or_eq_true (safeNomm h) with hh | hh
      · rw [if_pos hh] at hr1 hs1
        cases st_pure hr1
        cases st_pure hs1
        exact ihq gL gS region s _ st _ ρ _ _ hgo hg hi e1 f1
      · rw [if_neg (by rw [hh]; exact Bool.false_ne_true)] at hr1 hs1
        obtain ⟨nex2', s2, e2, hr2⟩ := st_bind hr1
        obtain ⟨nex1, s3, e3, hr3⟩ := st_bind hr2
        obtain ⟨l2', st2, f2, hs2⟩ := st_bind hs1
        obtain ⟨l1, st3, f3, hs3⟩ := st_bind hs2
        exact pair_steps ihq ihh hgo hg lzRel_none hi e1 e2 e3 hr3 f1 f2 f3 hs3
    | true =>
      -- the kept dynamic hint (track L7): as the kept static hint, then the clue under one register
      -- (`[%next this]`, `SimAt.this`) and `+copy`
      simp only [simFrag, ht, Bool.or_true, Bool.and_eq_true] at hf
      have ihh := sim_run env snd x hm h true hf.1 sup hc.1
      have ihq := sim_run env snd x hm q true hf.2 sup hc.2
      simp only [runLCS2, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hr
      simp only [runShape, ht, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨gol, st1, f1, hs⟩ := st_bind hs
      obtain ⟨lf, st2, f2, hs⟩ := st_bind hs
      obtain ⟨i, st3, f3, hs⟩ := st_bind hs
      simp only [idS, Option.some.injEq, Prod.mk.injEq] at f3
      obtain ⟨rfl, rfl⟩ := f3
      obtain ⟨lt, st4, f4, hs⟩ := st_bind hs
      obtain ⟨nx, s2, e2, hr⟩ := st_bind hr
      obtain ⟨nx2, s3, e3, hr⟩ := st_bind hr
      obtain ⟨toke, s4, e4, hr⟩ := st_bind hr
      obtain ⟨epil, s4', e4', hr⟩ := st_bind hr
      obtain ⟨nf1, s5, e5, hr⟩ := st_bind hr
      obtain ⟨nf2, s6, e6, hr⟩ := st_bind hr
      obtain ⟨prol, s7, e7, hr⟩ := st_bind hr
      obtain ⟨nt, s8, e8, hr⟩ := st_bind hr
      obtain ⟨rn, u2⟩ := simpleNextS_rel hg e2
      obtain ⟨ρ1, R3, I3, r3⟩ := pastIfS_rel (hm.sound q) rn (hi.up u2) e3 f1
      have u4 := (BoUpS.liftS boUp_re).le _ _ _ e4
      have u4' := (BoUpS.liftS (boUp_emit _)).le _ _ _ e4'
      obtain ⟨ρ2, R5, I5, r5⟩ := ihq (CGoalL.next nx2.laz (jmp0 epil)) (GoalS.next gol) region _ _ _ _ _ _ _
        (goOK_true _) r3 (I3.up (u4.trans u4')) e5 f2
      obtain ⟨R6, I6, r6, -⟩ := lazyBoundS_rel r5 I5 e6
      have u7 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e7
      obtain ⟨ρ4, R8, I8, r8⟩ := SimAt.this ihh I6 u7 e8 f4
      obtain ⟨u9, I9, r9⟩ := copyS_rel I8 r8 (LzRel.mono (fun o i h => R8.le _ _ h) _ _ r6) hr hs
      exact ⟨ρ4, (((RUp.of_up u2).trans (R3.trans ((RUp.of_up (u4.trans u4')).trans (R5.trans R6)))).trans R8).trans
        (RUp.of_up u9), I9, r9⟩
  | Nomm.n12 p q, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q true hf.2 sup hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨nx, s1, e1, hr1⟩ := st_bind hr
    obtain ⟨⟨out, pro⟩, s2, e2, hr2⟩ := st_bind hr1
    obtain ⟨ra, s3, e3, hr3⟩ := st_bind hr2
    obtain ⟨rb, s4, e4, hr4⟩ := st_bind hr3
    obtain ⟨o, s5, e5, hr5⟩ := st_bind hr4
    have b1 := (simpleNextS_rel hg e1).2
    have b2 := (boUpS_kerfS _).le _ _ _ e2
    have b3 := (BoUpS.liftS boUp_re).le _ _ _ e3
    have b4 := (BoUpS.liftS boUp_re).le _ _ _ e4
    have b5 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e5
    exact pair_tail ihq ihp p (lzRel_this ra) (lzRel_this rb) hi
      (b1.trans (b2.trans (b3.trans (b4.trans b5)))) hr5 hs
  | Nomm.mean p b q body k, nxt, hf, sup, hc => by
    simp only [simFrag, Bool.and_eq_true] at hf
    simp only [CallsOK, CallsAll] at hc
    have ihp := sim_run env snd x hm p true hf.1 sup hc.1
    have ihq := sim_run env snd x hm q true hf.2 sup hc.2
    intro gL gS region s s' st st' ρ nex l hgo hg hi hr hs
    simp only [runShape] at hs
    -- `+run-shape`: the body under `+laze-past-if`, the identifier of the bond, the need of the trap
    obtain ⟨gol, st1, f1, hs⟩ := st_bind hs
    obtain ⟨lf, st2, f2, hs⟩ := st_bind hs
    obtain ⟨i, st3, f3, hs⟩ := st_bind hs
    obtain ⟨kon, st4, f4, hs⟩ := st_bind hs
    obtain ⟨ned, st5, f5, hs⟩ := st_bind hs
    obtain ⟨sn, st6, f6, hs⟩ := st_bind hs
    simp only [idS, Option.some.injEq, Prod.mk.injEq] at f3
    obtain ⟨rfl, hst3⟩ := f3
    obtain ⟨f4', h4⟩ := shLift_some f4
    subst st4
    obtain ⟨f6', h6⟩ := shLift_some f6
    subst st6
    -- `+mean-konst` and the need of the trap's arm, as the two runs read them (`MeanOK.pure`)
    have hK : (meanKonst env b k = Option.none ∧ env.need b = some ned ∧ st5 = st3) ∨
        (∃ n, meanKonst env b k = some n ∧ ned = NeedOrd.none ∧ st5 = st3) := by
      cases kon with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at f5
        obtain ⟨f5', h5⟩ := shLift_some f5
        refine Or.inl ⟨?_, f5', h5⟩
        cases k with
        | none => rfl
        | some n => simp [meanKonst, hm.pure b false f4']
      | true =>
        simp only [↓reduceIte] at f5
        have e5 := st_pure f5
        simp only [Prod.mk.injEq] at e5
        cases k with
        | none => simp [meanKonstS] at f4'
        | some n => exact Or.inr ⟨n, by simp [meanKonst, hm.pure b true f4'], e5.1, e5.2⟩
    have hsn : snd p ned = sn := hm.sound p ned sn f6'
    simp only [runLCS2] at hr
    rcases hK with ⟨hK1, hK2, h5⟩ | ⟨n, hK1, rfl, h5⟩
    all_goals subst st5
    all_goals simp only [hK1] at hr
    all_goals try simp only [hK2] at hr
    all_goals
      -- `+run`: the body, `+lazy-bound`, the block `prol`
      obtain ⟨subNed, s1, e1, hr⟩ := st_bind hr
      obtain ⟨g1, e1', rfl⟩ := liftS_some e1
      obtain ⟨nx, s2, e2, hr⟩ := st_bind hr
      obtain ⟨nx2, s3, e3, hr⟩ := st_bind hr
      obtain ⟨epil, s4, e4, hr⟩ := st_bind hr
      obtain ⟨nf1, s5, e5, hr⟩ := st_bind hr
      obtain ⟨nf2, s6, e6, hr⟩ := st_bind hr
      obtain ⟨prol, s7, e7, hr⟩ := st_bind hr
      obtain ⟨hnn, bo1⟩ := needOrdAllocRegs_nn _ _ _ _ e1'
      have hord := needOrdAllocRegs_ord _ _ _ _ e1'
      have U1 : StUp s ⟨g1, s.soft⟩ := StUp.gen (Nat.le_of_eq bo1.symm)
      obtain ⟨rn, u2⟩ := simpleNextS_rel hg e2
      obtain ⟨ρ1, R3, I3, r3⟩ := pastIfS_rel (hm.sound q) rn (hi.up (U1.trans u2)) e3 f1
      have u4 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e4
      obtain ⟨ρ2, R5, I5, r5⟩ := ihq (CGoalL.next nx2.laz (jmp0 epil)) (GoalS.next gol) region _ _ _ _ _ _ _
        (goOK_true _) r3 (I3.up u4) e5 f2
      obtain ⟨R6, I6, r6, bo6⟩ := lazyBoundS_rel r5 I5 e6
      rw [hst3] at I6
      obtain ⟨ho7, bo7⟩ := emitS_fresh e7
      have u7 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e7
      have R06 : RUp ρ (ext1 ρ2 s5.g.bo st2.idg) s s6 :=
        (RUp.of_up (U1.trans u2)).trans (R3.trans ((RUp.of_up u4).trans (R5.trans R6)))
      -- the trap under the need of the arm, `+copy`
      have tail : ∀ (ρ4 : Nat → Nat → Prop) (s8 : GenSf (TreapMap mugF)) (st7 : RSt CSet) (nexArg : NextL CSet)
          (la : Laze CSet), RUp (ext1 ρ2 s5.g.bo st2.idg) ρ4 s6 s8 → SInv ρ4 s8 st7 → LzRel ρ4 nexArg.laz la →
          (do
            let nexTrap ← runLCS2 env snd sup p (CGoalL.next nexArg.laz nexArg.th) region
            liftS (copyL nexTrap nf2.laz)) s8 = some (nex, s') →
          (do
            let lt ← runShape (SccLoop.shapeEnvOf x env) sup p (GoalS.next la)
            shLiftS (lazeCopy lt (Laze.mk SureO.bunt [] [(st2.idg, lf)]))) st7 = some (l, st') →
          ∃ ρ', RUp ρ ρ' s s' ∧ SInv ρ' s' st' ∧ LzRel ρ' nex.laz l := by
        intro ρ4 s8 st7 nexArg la R8 I8 rA hr hs
        obtain ⟨nexTrap, s9, e9, hr⟩ := st_bind hr
        obtain ⟨lt, st8, f8, hs⟩ := st_bind hs
        obtain ⟨ρ5, R9, I9, r9⟩ := ihp (CGoalL.next nexArg.laz nexArg.th) (GoalS.next la) region _ _ _ _ _ _ _
          (goOK_true _) rA I8 e9 f8
        obtain ⟨u10, I10, r10⟩ := copyS_rel I9 r9 (LzRel.mono (fun o i h => R9.le _ _ (R8.le _ _ h)) _ _ r6) hr hs
        exact ⟨ρ5, ((R06.trans R8).trans R9).trans (RUp.of_up u10), I10, r10⟩
      obtain ⟨nexArg, s8, e8, hr⟩ := st_bind hr
      obtain ⟨la, st7, f7, hs⟩ := st_bind hs
      cases sn with
      | true =>
        -- `+sound` keeps the need: the trap under it, no bond
        simp only [↓reduceIte] at f7
        cases st_pure f7
        simp only [hsn, ↓reduceIte] at e8
        cases st_pure e8
        exact tail _ _ _ _ _ (RUp.of_up u7) (I6.up u7) (lzRel_ofSure hnn hord.symm rfl) hr hs
      | false =>
        -- the soft trap: `+soft-new` at `prol`, `+soft-bond`, its middle hop paired at once with `j`
        simp only [Bool.false_eq_true, ↓reduceIte] at f7
        obtain ⟨j, st6a, fj, f7⟩ := st_bind f7
        obtain ⟨u, st6b, fp, f7⟩ := st_bind f7
        simp only [idS, Option.some.injEq, Prod.mk.injEq] at fj
        obtain ⟨rfl, rfl⟩ := fj
        simp only [putSofs, Option.some.injEq, Prod.mk.injEq] at fp
        obtain ⟨-, rfl⟩ := fp
        cases st_pure f7
        simp only [hsn, Bool.false_eq_true, ↓reduceIte] at e8
        obtain ⟨u0, s7a, a8, e8⟩ := st_bind e8
        simp only [softNew, Option.some.injEq, Prod.mk.injEq] at a8
        obtain ⟨-, rfl⟩ := a8
        obtain ⟨-, Ra, Ia, hpa⟩ := callBlock_up (sof := true) (cb := prol) I6 u7 (by omega) (by omega) rfl
        obtain ⟨hnA, hg8, hsom, R8, I8⟩ := softBond_up Ra Ia (I6.inv.unnamed (by omega)) (by omega) hpa e8
        have hg8' : s8.g.bo = s7.g.bo + 3 := hg8
        have hun8 : ∀ j, ¬ ext1 ρ2 s5.g.bo st2.idg (s7.g.bo + 1) j := Ia.inv.unnamed (Nat.le_succ _)
        have I9 : SInv (ext1 (ext1 ρ2 s5.g.bo st2.idg) (s7.g.bo + 1) st3.idg) s8
            { st3 with idg := st3.idg + 1, sofs := HoonSet.put st3.sofs st3.idg } :=
          ⟨I8.inv.ext hun8 (by omega) (Nat.le_refl _) (Nat.le_refl _),
           I8.sf.soft I8.inv hun8 (by omega) (Nat.le_refl _) (Nat.le_refl _)
            (fun o' => by by_cases e : o' = s7.g.bo + 1 <;> simp [e, hsom])
            (fun i' => sofsHas_put _ _ _)⟩
        refine tail _ _ _ _ _ (R8.add (o := s7.g.bo + 1) (i := st3.idg) (by omega)) I9 ?_ hr hs
        rw [hnA]
        refine lzRel_mk.2 ⟨trivial, rfl, rfl, fkRel_nil, ?_⟩
        simp only [BdRel]
        exact ⟨_, _, _, rfl, ext1_new _ _ _, lzRel_ofSure hnn hord.symm rfl, rfl⟩

end Comp

namespace SccLoop

open Nock Formalization.Hoon Formalization.SkaModel.Comp Formalization.Compiler

/-- **`CollapseAgree`** (on the fragment `simFrag` until track L7; every nomm is in it now,
`simFrag_true`): `+shape-collapse` of the lazy need of a member's `%done` run is `+laze-collapse` of
the `laze` of its `+run-shape`, under `CallsOK` and `MeanOK`. -/
theorem collapseAgree_frag (x : ShapeX) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (m : MemInfo)
    (hc : CallsOK x env Option.none m.nm) (hm : MeanOK x env snd) :
    CollapseAgree x env snd m := by
  intro nex g1 l st hrun hrs
  have h0 : Comp.SInv (fun _ _ => False) (GenSf.ofGen (Map := TreapMap mugF) gen0) (rsSt0 (S := CSet)) :=
    ⟨⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩,
     ⟨fun _ _ h => h.elim, fun o h => by simp [GenSf.isSoft, GenSf.ofGen, HoonMap.get_empty] at h,
      fun i h => by
        simp only [sofsHas, rsSt0, List.contains_eq_mem, decide_eq_true_eq] at h
        exact absurd h (HoonSet.mem_empty i)⟩⟩
  obtain ⟨ρ', -, -, r⟩ := sim_run env snd x hm m.nm false (simFrag_true false m.nm) Option.none hc CGoalL.done GoalS.done [] _ _ _ _ _ _ _ (goOK_done _) trivial h0 hrun hrs
  unfold shapeColT lazeCollapseT
  rw [l2i_rel _ _ r]
  exact shapeCol_rel r _ m.cape

/-- **The shape equation of `member` on the fragment**, in the form `finalStill_of` asks it of the
configuration `cfgRealSS2`: where the `%done` compile and the `%must` compile of a member both answer
at a view, they have the same `need-new` (until track L7 for a member whose nomm is in `simFrag`; now
every nomm is, `simFrag_true`).  (A compile that does not
answer reads as `[%none ~]` in `compRealS2`: that both answer is not proved here.) -/
theorem compRealS2_shape_frag (r : RealCfg) (x : ShapeX) (snd : Nomm → NeedOrd → Bool) (b : Noun)
    (vn vs : Noun → NeedOrd)
    (hc : CallsOK x (envView r.env r.scc vn vs) Option.none (r.info b).nm)
    (hmo : MeanOK x (envView r.env r.scc vn vs) snd) {od om : Out NeedOrd}
    (hd : memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b) = some od)
    (hm : sweepM { r with laze := lazeReal x } Mode.must (envView r.env r.scc vn vs) (r.info b) = some om) :
    (compRealS2 { r with laze := lazeReal x } snd b Mode.done vn vs).nn =
      (compRealS2 { r with laze := lazeReal x } snd b Mode.must vn vs).nn := by
  show ((memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn =
    ((sweepM { r with laze := lazeReal x } Mode.must (envView r.env r.scc vn vs) (r.info b)).getD
      ⟨NeedOrd.none, NeedOrd.none⟩).nn
  rw [hd, hm]
  exact shape_of_collapse hd hm (collapseAgree_frag x _ snd _ hc hmo)

end SccLoop
end SkaModel
end Formalization

#check @Formalization.SkaModel.Comp.RUp
#check @Formalization.SkaModel.Comp.RUp.add
#check @Formalization.SkaModel.Comp.callBlock_up
#check @Formalization.SkaModel.Comp.pastIfS_rel
#check @Formalization.SkaModel.Comp.SofAgreeAt
#check @Formalization.SkaModel.Comp.sofAgreeAt_of_B
#check @Formalization.SkaModel.Comp.Inv.ext
#check @Formalization.SkaModel.Comp.SfRel.soft
#print axioms Formalization.SkaModel.Comp.sim_run
#print axioms Formalization.SkaModel.SccLoop.collapseAgree_frag
#print axioms Formalization.SkaModel.Comp.pastIfS_rel
#check @Formalization.SkaModel.Comp.softBond_up
#check @Formalization.SkaModel.Comp.lazyBoundS_rel
#check @Formalization.SkaModel.Comp.MeanOK
#print axioms Formalization.SkaModel.Comp.softBond_up
#print axioms Formalization.SkaModel.Comp.lazyBoundS_rel
#check @Formalization.SkaModel.Comp.softFork_rel
#check @Formalization.SkaModel.Comp.unsS_rel
#check @Formalization.SkaModel.Comp.sectS_rel
#check @Formalization.SkaModel.Comp.forkSure_rel
#check @Formalization.SkaModel.Comp.NCopy.nn
#print axioms Formalization.SkaModel.Comp.softFork_rel
#print axioms Formalization.SkaModel.Comp.unsS_rel
#print axioms Formalization.SkaModel.Comp.sectS_rel
#print axioms Formalization.SkaModel.Comp.forkSure_rel
#check @Formalization.SkaModel.Comp.forkL_rel
#check @Formalization.SkaModel.Comp.forkLoop_rel
#check @Formalization.SkaModel.Comp.six_tail
#check @Formalization.SkaModel.Comp.six_simple
#check @Formalization.SkaModel.Comp.six_fork
#check @Formalization.SkaModel.Comp.six_next
#check @Formalization.SkaModel.Comp.SInv.oo
#print axioms Formalization.SkaModel.Comp.forkL_rel
#print axioms Formalization.SkaModel.Comp.six_next
#check @Formalization.SkaModel.Comp.memo_call
#check @Formalization.SkaModel.Comp.keyBlock_up
#check @Formalization.SkaModel.Comp.simFrag_true
#check @Formalization.SkaModel.SccLoop.collapseAgree_frag
#check @Formalization.SkaModel.SccLoop.compRealS2_shape_frag
#print axioms Formalization.SkaModel.Comp.memo_call
#print axioms Formalization.SkaModel.Comp.simFrag_true
#print axioms Formalization.SkaModel.SccLoop.compRealS2_shape_frag
