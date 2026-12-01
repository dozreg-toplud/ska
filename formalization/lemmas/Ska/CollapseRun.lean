import lemmas.Ska.CollapseArms

/-! # `+run` against `+run-shape`: the simulation, and `CollapseAgree` on a fragment (track M3)

**`SimAt R R'`**: wherever the run `R` of `runLCS2` on a goal and the run `R'` of `runShape` on a
related goal both answer, from states that bound a one to one correspondence `ρ` of lazy blocks and
identifiers (`Inv`), the lazy need and the `laze` they return are related (`LzRel`) through a
correspondence that extends `ρ` and is bounded by the new states.

**`sim_run`**: `SimAt (runLCS2 env snd sup n) (runShape (shapeEnvOf x env) sup n)` for every nomm
`n` of the fragment `simFrag` (cons, `%0`, `%1`, `%2` with no known callee, `%3`, `%4`, `%5`, `%7`, `%10`, `%12`) (ONE induction on the nomm, every goal and `sup`), and
**`collapseAgree_frag`**: `CollapseAgree x env snd m` where `m.nm` is in the fragment.

The steps of `+run` that only emit code (`+mede`, `+collapse-lazy-atom`, `+forl`, the blocks of a
`%done`) matter here only in that they do not lower `bo-gen`: `BoUp` / `BoUpS` and the tactic
`bo_up`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Compiler Hoon Pill

/-! ## Steps that do not lower `bo-gen` -/

/-- A step of `CM` that does not lower `bo-gen`. -/
structure BoUp {α : Type} (m : CM (TreapMap mugF) α) : Prop where
  le : ∀ g a g', m g = some (a, g') → g.bo ≤ g'.bo

/-- A step of `CMS` that does not lower `bo-gen`. -/
structure BoUpS {α : Type} (m : CMS (TreapMap mugF) α) : Prop where
  le : ∀ s a s', m s = some (a, s') → s.g.bo ≤ s'.g.bo

theorem BoUp.pure {α : Type} (a : α) : BoUp (pure a) := ⟨fun g a' g' h => by cases st_pure h; exact Nat.le_refl _⟩

theorem BoUp.crash {α : Type} : BoUp (fun _ => Option.none : CM (TreapMap mugF) α) := ⟨fun g a g' h => by cases h⟩

theorem BoUp.bind {α β : Type} {m : CM (TreapMap mugF) α} {f : α → CM (TreapMap mugF) β} (hm : BoUp m)
    (hf : ∀ a, BoUp (f a)) : BoUp (m >>= f) := ⟨fun g b g' h => by
  obtain ⟨a, g1, e1, e2⟩ := st_bind h
  exact Nat.le_trans (hm.le _ _ _ e1) ((hf a).le _ _ _ e2)⟩

theorem boUp_re : BoUp (re : CM (TreapMap mugF) Nat) := ⟨fun g a g' h => Nat.le_of_eq (re_bo h).symm⟩
theorem boUp_oo : BoUp (oo : CM (TreapMap mugF) Nat) := ⟨fun g a g' h => by rw [(oo_bo h).2]; omega⟩
theorem boUp_emit (b : Blob) : BoUp (emit b : CM (TreapMap mugF) Nat) := ⟨fun g a g' h => by rw [(emit_bo h).2]; omega⟩
theorem boUp_setTag (o : Nat) (r : List Nat) : BoUp (setTag o r : CM (TreapMap mugF) Unit) :=
  ⟨fun g a g' h => Nat.le_of_eq (setTag_bo h).symm⟩
theorem boUp_addOps (o : Nat) (ops : List Pole) : BoUp (addOps o ops : CM (TreapMap mugF) Unit) :=
  ⟨fun g a g' h => Nat.le_of_eq (addOps_bo h).symm⟩
theorem boUp_get : BoUp (get : CM (TreapMap mugF) (Gen (TreapMap mugF))) := ⟨fun g a g' h => by
  cases h; exact Nat.le_refl _⟩
theorem boUp_proxy (r o : Nat) : BoUp (proxy r o : CM (TreapMap mugF) Nat) := ⟨fun g a g' h => by
  unfold proxy at h
  dsimp only at h
  split at h
  · cases h; exact Nat.le_refl _
  · obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.1 h
    cases e; exact Nat.le_refl _⟩

theorem BoUpS.pure {α : Type} (a : α) : BoUpS (pure a) := ⟨fun s a' s' h => by cases st_pure h; exact Nat.le_refl _⟩

theorem BoUpS.crash {α : Type} : BoUpS (fun _ => Option.none : CMS (TreapMap mugF) α) := ⟨fun s a s' h => by cases h⟩

theorem BoUpS.bind {α β : Type} {m : CMS (TreapMap mugF) α} {f : α → CMS (TreapMap mugF) β} (hm : BoUpS m)
    (hf : ∀ a, BoUpS (f a)) : BoUpS (m >>= f) := ⟨fun s b s' h => by
  obtain ⟨a, s1, e1, e2⟩ := st_bind h
  exact Nat.le_trans (hm.le _ _ _ e1) ((hf a).le _ _ _ e2)⟩

theorem BoUpS.liftS {α : Type} {m : CM (TreapMap mugF) α} (hm : BoUp m) : BoUpS (liftS m) := ⟨fun s a s' h => by
  obtain ⟨g', e, rfl⟩ := liftS_some h
  exact hm.le _ _ _ e⟩

theorem BoUpS.withSoft {α : Type} {k : (Nat → Bool) → CMS (TreapMap mugF) α} (hk : ∀ sf, BoUpS (k sf)) :
    BoUpS (withSoft k) := ⟨fun s a s' h => (hk _).le _ _ _ h⟩

theorem boUpS_get : BoUpS (get : CMS (TreapMap mugF) (GenSf (TreapMap mugF))) := ⟨fun s a s' h => by
  cases h; exact Nat.le_refl _⟩

theorem boUpS_softAsk (o src : Nat) (ned : Need) : BoUpS (softAsk o src ned : CMS (TreapMap mugF) Unit) :=
  ⟨fun s a s' h => by
    unfold softAsk at h
    split at h
    · cases h; exact Nat.le_refl _
    · obtain ⟨c, -, e⟩ := Option.map_eq_some_iff.1 h
      cases e; exact Nat.le_refl _⟩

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

/-- **The simulation of one run**: related goals, a bounded one to one correspondence; the
results are related through an extension of it, bounded by the new states. -/
def SimAt (R : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (R' : GoalS CSet → SM CSet (Laze CSet)) :
    Prop :=
  ∀ (gL : CGoalL CSet) (gS : GoalS CSet) (region : List Nat) (s s' : GenSf (TreapMap mugF)) (st st' : RSt CSet)
    (ρ : Nat → Nat → Prop) (nex : NextL CSet) (l : Laze CSet), GoRel ρ gL gS → Inv ρ s.g.bo st.idg →
    R gL region s = some (nex, s') → R' gS st = some (l, st') →
    ∃ ρ', (∀ o i, ρ o i → ρ' o i) ∧ Inv ρ' s'.g.bo st'.idg ∧ LzRel ρ' nex.laz l

/-- The run of a subformula under one register: the goal `[%next this]` of `+run-shape`. -/
theorem SimAt.this {R : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {R' : GoalS CSet → SM CSet (Laze CSet)} (h : SimAt R R') {r : Nat} {th : Jmp} {region : List Nat}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {ρ : Nat → Nat → Prop} {nex : NextL CSet} {l : Laze CSet}
    {B : Nat} (hi : Inv ρ B st.idg) (hB : B ≤ s.g.bo)
    (hr : R (CGoalL.next (Lazy.ofSure (lazyReg r)) th) region s = some (nex, s'))
    (hs : R' (GoalS.next thisL) st = some (l, st')) :
    ∃ ρ', (∀ o i, ρ o i → ρ' o i) ∧ Inv ρ' s'.g.bo st'.idg ∧ LzRel ρ' nex.laz l :=
  h (CGoalL.next (Lazy.ofSure (lazyReg r)) th) (GoalS.next thisL) _ _ _ _ _ _ _ _ (lzRel_this r)
    (hi.mono hB (Nat.le_refl _)) hr hs

/-- **The tail of every case with two subformulas**: the first under its goal, `+past` by the
second, the second under its goal, `+copy`. -/
theorem pair_tail {env : CallEnv} {x : SccLoop.ShapeX}
    {rA rB : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)}
    {rA' rB' : GoalS CSet → SM CSet (Laze CSet)} (hA : SimAt rA rA') (hB : SimAt rB rB') (nomB : Nomm)
    {region : List Nat} {lzA lzB : Lazy CSet} {thA : Jmp} {mA mB : Laze CSet} {ρ : Nat → Nat → Prop}
    {s s' : GenSf (TreapMap mugF)} {st st' : RSt CSet} {nex : NextL CSet} {l : Laze CSet} {B : Nat}
    (ra : LzRel ρ lzA mA) (rb : LzRel ρ lzB mB) (hi : Inv ρ B st.idg) (hB' : B ≤ s.g.bo)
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
    ∃ ρ', (∀ o i, ρ o i → ρ' o i) ∧ Inv ρ' s'.g.bo st'.idg ∧ LzRel ρ' nex.laz l := by
  obtain ⟨nex2, s1, e1, hr1⟩ := st_bind hr
  obtain ⟨nex2', s2, e2, hr2⟩ := st_bind hr1
  obtain ⟨nex1, s3, e3, hr3⟩ := st_bind hr2
  obtain ⟨l2, st1, f1, hs1⟩ := st_bind hs
  obtain ⟨l2', st2, f2, hs2⟩ := st_bind hs1
  obtain ⟨l1, st3, f3, hs3⟩ := st_bind hs2
  clear hr hr1 hr2 hs hs1 hs2
  obtain ⟨ρ1, le1, i1, r1⟩ := hA (CGoalL.next lzA thA) (GoalS.next mA) _ _ _ _ _ _ _ _ ra (hi.mono hB' (Nat.le_refl _)) e1 f1
  obtain ⟨g2, e2', rfl⟩ := liftS_some e2
  obtain ⟨ρ2, le2, i2, r2⟩ := pastL_rel (env := SccLoop.shapeEnvOf x env) rfl r1 i1 e2' f2
  have rb2 : LzRel ρ2 lzB mB := LzRel.mono (fun o i h => le2 _ _ (le1 _ _ h)) _ _ rb
  obtain ⟨ρ3, le3, i3, r3⟩ := hB (CGoalL.next lzB _) (GoalS.next mB) _ _ _ _ _ _ _ _ rb2 i2 e3 f3
  obtain ⟨g4, e4, rfl⟩ := liftS_some hr3
  obtain ⟨c', ec, rc, bo⟩ := copyL_rel i3 r3 (LzRel.mono le3 _ _ r2) e4
  obtain ⟨el, rfl⟩ := shLift_some hs3
  rw [ec] at el
  cases el
  exact ⟨ρ3, fun o i h => le3 _ _ (le2 _ _ (le1 _ _ h)), i3.mono bo (Nat.le_refl _), rc⟩

/-- The registers of `%4` on `%next`: the atom's register and block. -/
theorem boUpS_n4pre (a : Option (Nat × Nat)) (th : Jmp) : BoUpS (match a with
    | some x => pure x
    | Option.none => do
        let r ← liftS re
        if th.args = [] then pure (r, th.there) else fun _ => Option.none : CMS (TreapMap mugF) (Nat × Nat)) := by
  bo_up

/-- The nomms the simulation is proved for. -/
def simFrag : Nomm → Bool
  | Nomm.cons p q => simFrag p && simFrag q
  | Nomm.n0 _ => true
  | Nomm.n1 _ => true
  | Nomm.n3 p => simFrag p
  | Nomm.n4 p => simFrag p
  | Nomm.n5 p q => simFrag p && simFrag q
  | Nomm.n7 p q => simFrag p && simFrag q
  | Nomm.n10 _ v q => simFrag v && simFrag q
  | Nomm.n2 p q Option.none => simFrag p && simFrag q
  | Nomm.n12 p q => simFrag p && simFrag q
  | _ => false

/-- **`+run` against `+run-shape`**, on the fragment: ONE induction on the nomm, over every goal
and `sup`. -/
theorem sim_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (x : SccLoop.ShapeX) : ∀ (n : Nomm), simFrag n = true →
    ∀ (sup : Option Nomm), SimAt (runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup n)
      (runShape (S := CSet) (SccLoop.shapeEnvOf x env) sup n)
  | Nomm.cons p q, hf, sup => by
    simp only [simFrag, Bool.and_eq_true] at hf
    have ihp := sim_run env snd x p hf.1 sup
    have ihq := sim_run env snd x q hf.2 sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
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
      obtain ⟨g4, e4', rfl⟩ := liftS_some e4
      obtain ⟨f1', rfl⟩ := shLift_some f1
      obtain ⟨h', t', es, rh, rt, b3⟩ := splitL_rel (ρ := ρ) (nex := ⟨Lazy.ofSure (lazyReg r), jmp0 o1⟩) (lzRel_this r) e3'
      rw [es] at f1'
      cases f1'
      have i3 := hi.mono (Nat.le_trans b1 (Nat.le_trans b2 b3)) (Nat.le_refl _)
      obtain ⟨ρ1, le1, i1, r1⟩ := pastL_rel (env := SccLoop.shapeEnvOf x env) rfl rh i3 e4' f2
      obtain ⟨ρ2, le2, i2, r2⟩ := pair_tail ihq ihp p (LzRel.mono le1 _ _ rt) r1 i1 (Nat.le_refl _) hr2 hs2
      exact ⟨ρ2, fun o i h => le2 _ _ (le1 _ _ h), i2, r2⟩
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
      obtain ⟨g4, e4', rfl⟩ := liftS_some e4
      obtain ⟨f1', rfl⟩ := shLift_some f1
      obtain ⟨h', t', es, rh, rt, b3⟩ := splitL_rel (ρ := ρ) (nex := ⟨laz, th⟩) (b := l0) hg e3'
      rw [es] at f1'
      cases f1'
      have i3 := hi.mono b3 (Nat.le_refl _)
      obtain ⟨ρ1, le1, i1, r1⟩ := pastL_rel (env := SccLoop.shapeEnvOf x env) rfl rh i3 e4' f2
      obtain ⟨ρ2, le2, i2, r2⟩ := pair_tail ihq ihp p (LzRel.mono le1 _ _ rt) r1 i1 (Nat.le_refl _) hr2 hs2
      exact ⟨ρ2, fun o i h => le2 _ _ (le1 _ _ h), i2, r2⟩
  | Nomm.n0 ax, hf, sup => by
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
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
      exact ⟨ρ, fun _ _ h => h, hi.mono ((boUp_emit _).le _ _ _ e2) (Nat.le_refl _), lzRel_none⟩
    · rw [if_neg h0] at hs
      simp only [h0, if_false] at hr
      obtain ⟨nx, g2, e2, hr⟩ := st_bind hr
      obtain ⟨rn, b2⟩ := simpleNextL_rel hg e2
      by_cases h1 : ax = 1
      · rw [if_pos h1] at hs
        cases st_pure hs
        simp only [h1, if_true] at hr
        cases st_pure hr
        exact ⟨ρ, fun _ _ h => h, hi.mono b2 (Nat.le_refl _), rn⟩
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
          exact ⟨ρ, fun _ _ h => h, hi.mono b2 (Nat.le_refl _), rb⟩
  | Nomm.n1 k, hf, sup => by
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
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
        exact ⟨ρ, fun _ _ h => h, hi, lzRel_none⟩
      · split at hr
        · cases st_pure hr
          exact ⟨ρ, fun _ _ h => h, hi, lzRel_none⟩
        · unfold bombL at hr
          obtain ⟨o, g2, e2, hr⟩ := st_bind hr
          cases st_pure hr
          exact ⟨ρ, fun _ _ h => h, hi.mono ((boUp_emit _).le _ _ _ e2) (Nat.le_refl _), lzRel_none⟩
    · simp only [runLCS2] at hr
      obtain ⟨g1, hr1, rfl⟩ := liftS_some hr
      clear hr
      have hr := hr1
      clear hr1
      simp only [runLC] at hr
      obtain ⟨r, g2, e2, hr⟩ := st_bind hr
      obtain ⟨o, g3, e3, hr⟩ := st_bind hr
      cases st_pure hr
      exact ⟨ρ, fun _ _ h => h, hi.mono (Nat.le_trans (boUp_re.le _ _ _ e2) ((boUp_emit _).le _ _ _ e3)) (Nat.le_refl _),
        lzRel_none⟩
    · simp only [runLCS2] at hr
      obtain ⟨o, s1, e1, hr⟩ := st_bind hr
      cases st_pure hr
      exact ⟨ρ, fun _ _ h => h, hi.mono ((boUpS_medeLS _ _ _).le _ _ _ e1) (Nat.le_refl _), lzRel_none⟩
  | Nomm.n3 p, hf, sup => by
    simp only [simFrag] at hf
    have ihp := sim_run env snd x p hf sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · obtain ⟨r, s1, e1, hr⟩ := st_bind hr
      obtain ⟨oc, s2, e2, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e2
      exact ihp.this hi (Nat.le_trans b1 b2) hr hs
    · obtain ⟨⟨o0, o1⟩, s0, e0, hr⟩ := st_bind hr
      obtain ⟨r, s1, e1, hr⟩ := st_bind hr
      obtain ⟨oc, s2, e2, hr⟩ := st_bind hr
      have b0 := (BoUpS.liftS boUp_doneBlocks).le _ _ _ e0
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e2
      exact ihp.this hi (Nat.le_trans b0 (Nat.le_trans b1 b2)) hr hs
    · have hne := noneEq_rel _ _ hg
      dsimp only at hr hs
      by_cases hn : Lazy.noneEquivalentL laz = true
      · rw [if_pos hn] at hr
        rw [if_pos (hne ▸ hn)] at hs
        exact ihp (CGoalL.next laz th) (GoalS.next l0) _ _ _ _ _ _ _ _ hg hi hr hs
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
          exact ihp.this hi (Nat.le_trans b0 (Nat.le_trans b1 (Nat.le_trans b2 b3))) hr hs
  | Nomm.n4 p, hf, sup => by
    simp only [simFrag] at hf
    have ihp := sim_run env snd x p hf sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    rcases gL with ⟨z, o⟩ | _ | ⟨laz, th⟩ <;> rcases gS with _ | _ | l0 <;> try (exact False.elim hg)
    · obtain ⟨pro, s1, e1, hr⟩ := st_bind hr
      obtain ⟨arg, s2, e2, hr⟩ := st_bind hr
      obtain ⟨o', s3, e3, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
      have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
      exact ihp.this hi (Nat.le_trans b1 (Nat.le_trans b2 b3)) hr hs
    · obtain ⟨pro, s1, e1, hr⟩ := st_bind hr
      obtain ⟨arg, s2, e2, hr⟩ := st_bind hr
      obtain ⟨o', s3, e3, hr⟩ := st_bind hr
      have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
      have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
      have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
      exact ihp.this hi (Nat.le_trans b1 (Nat.le_trans b2 b3)) hr hs
    · obtain ⟨a, s0, e0, hr⟩ := st_bind hr
      have b0 := (boUpS_collapseLazyAtomLS _).le _ _ _ e0
      obtain ⟨⟨pro, th'⟩, s1, e1, hr⟩ := st_bind hr
      have b1 := (boUpS_n4pre a th).le _ _ _ e1
      obtain ⟨arg, s2, e2, hr⟩ := st_bind hr
      obtain ⟨o', s3, e3, hr⟩ := st_bind hr
      have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
      have b3 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e3
      exact ihp.this hi (Nat.le_trans b0 (Nat.le_trans b1 (Nat.le_trans b2 b3))) hr hs
  | Nomm.n5 p q, hf, sup => by
    simp only [simFrag, Bool.and_eq_true] at hf
    have ihp := sim_run env snd x p hf.1 sup
    have ihq := sim_run env snd x q hf.2 sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨rp, s1, e1, hr⟩ := st_bind hr
    obtain ⟨rq, s2, e2, hr⟩ := st_bind hr
    obtain ⟨o, s3, e3, hr⟩ := st_bind hr
    have b1 := (BoUpS.liftS boUp_re).le _ _ _ e1
    have b2 := (BoUpS.liftS boUp_re).le _ _ _ e2
    have b3 : s2.g.bo ≤ s3.g.bo := BoUpS.le (by
      have hc := boUpS_collapseLazyAtomLS
      have hfl := boUp_forl
      have hd := boUp_doneBlocks
      bo_up
      all_goals first | exact hc _ | exact hfl _ _ | skip) _ _ _ e3
    exact pair_tail ihq ihp p (lzRel_this rq) (lzRel_this rp) hi (Nat.le_trans b1 (Nat.le_trans b2 b3)) hr hs
  | Nomm.n7 p q, hf, sup => by
    simp only [simFrag, Bool.and_eq_true] at hf
    have ihp := sim_run env snd x p hf.1 sup
    have ihq := sim_run env snd x q hf.2 (some p)
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨nx, s1, e1, hr⟩ := st_bind hr
    obtain ⟨l1, st1, f1, hs⟩ := st_bind hs
    obtain ⟨ρ1, le1, i1, r1⟩ := ihq _ _ _ _ _ _ _ _ _ _ hg hi e1 f1
    obtain ⟨ρ2, le2, i2, r2⟩ := ihp (NextL.goal nx) (GoalS.next l1) _ _ _ _ _ _ _ _ r1 i1 hr hs
    exact ⟨ρ2, fun o i h => le2 _ _ (le1 _ _ h), i2, r2⟩
  | Nomm.n2 p q Option.none, hf, sup => by
    simp only [simFrag, Bool.and_eq_true] at hf
    have ihp := sim_run env snd x p hf.1 sup
    have ihq := sim_run env snd x q hf.2 sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
    simp only [runLCS2, callLS] at hr
    simp only [runShape] at hs
    obtain ⟨nx, s1, e1, hr1⟩ := st_bind hr
    obtain ⟨⟨out, pro⟩, s2, e2, hr2⟩ := st_bind hr1
    obtain ⟨ra, s3, e3, hr3⟩ := st_bind hr2
    obtain ⟨rb, s4, e4, hr4⟩ := st_bind hr3
    obtain ⟨o, s5, e5, hr5⟩ := st_bind hr4
    have b1 : s.g.bo ≤ s1.g.bo := by
      obtain ⟨g1, e1', rfl⟩ := liftS_some e1
      exact (simpleNextL_rel hg e1').2
    have b2 := (boUpS_kerfS _).le _ _ _ e2
    have b3 := (BoUpS.liftS boUp_re).le _ _ _ e3
    have b4 := (BoUpS.liftS boUp_re).le _ _ _ e4
    have b5 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e5
    exact pair_tail ihq ihp p (lzRel_this rb) (lzRel_this ra) hi
      (Nat.le_trans b1 (Nat.le_trans b2 (Nat.le_trans b3 (Nat.le_trans b4 b5)))) hr5 hs
  | Nomm.n2 _ _ (some _), hf, _ => by simp [simFrag] at hf
  | Nomm.n6 _ _ _, hf, _ => by simp [simFrag] at hf
  | Nomm.n10 a v q, hf, sup => by
    simp only [simFrag, Bool.and_eq_true] at hf
    have ihv := sim_run env snd x v hf.1 sup
    have ihq := sim_run env snd x q hf.2 sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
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
    obtain ⟨g3, e3', rfl⟩ := liftS_some e3
    obtain ⟨f1', rfl⟩ := shLift_some f1
    obtain ⟨rn, b1⟩ := simpleNextL_rel hg e1'
    obtain ⟨d', r', ei, rd, rr, b2⟩ := intoL_rel rn e2'
    rw [ei] at f1'
    cases f1'
    have i2 := hi.mono (Nat.le_trans b1 b2) (Nat.le_refl _)
    obtain ⟨ρ1, le1, i1, r1⟩ := pastL_rel (env := SccLoop.shapeEnvOf x env) rfl rr i2 e3' f2
    obtain ⟨ρ2, le2, i2', r2⟩ := pair_tail ihv ihq q (LzRel.mono le1 _ _ rd) r1 i1 (Nat.le_refl _) hr3 hs2
    exact ⟨ρ2, fun o i h => le2 _ _ (le1 _ _ h), i2', r2⟩
  | Nomm.n11s _ _ _, hf, _ => by simp [simFrag] at hf
  | Nomm.n11d _ _ _ _, hf, _ => by simp [simFrag] at hf
  | Nomm.n12 p q, hf, sup => by
    simp only [simFrag, Bool.and_eq_true] at hf
    have ihp := sim_run env snd x p hf.1 sup
    have ihq := sim_run env snd x q hf.2 sup
    intro gL gS region s s' st st' ρ nex l hg hi hr hs
    simp only [runLCS2] at hr
    simp only [runShape] at hs
    obtain ⟨nx, s1, e1, hr1⟩ := st_bind hr
    obtain ⟨⟨out, pro⟩, s2, e2, hr2⟩ := st_bind hr1
    obtain ⟨ra, s3, e3, hr3⟩ := st_bind hr2
    obtain ⟨rb, s4, e4, hr4⟩ := st_bind hr3
    obtain ⟨o, s5, e5, hr5⟩ := st_bind hr4
    have b1 : s.g.bo ≤ s1.g.bo := by
      obtain ⟨g1, e1', rfl⟩ := liftS_some e1
      exact (simpleNextL_rel hg e1').2
    have b2 := (boUpS_kerfS _).le _ _ _ e2
    have b3 := (BoUpS.liftS boUp_re).le _ _ _ e3
    have b4 := (BoUpS.liftS boUp_re).le _ _ _ e4
    have b5 := (BoUpS.liftS (boUp_emit _)).le _ _ _ e5
    exact pair_tail ihq ihp p (lzRel_this ra) (lzRel_this rb) hi
      (Nat.le_trans b1 (Nat.le_trans b2 (Nat.le_trans b3 (Nat.le_trans b4 b5)))) hr5 hs
  | Nomm.mean _ _ _ _ _, hf, _ => by simp [simFrag] at hf

end Comp

namespace SccLoop

open Nock Formalization.Hoon Formalization.SkaModel.Comp Formalization.Compiler

/-- **`CollapseAgree` on the fragment**: where the nomm of a member is in `simFrag`,
`+shape-collapse` of the lazy need of its `%done` run is `+laze-collapse` of the `laze` of its
`+run-shape`. -/
theorem collapseAgree_frag (x : ShapeX) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (m : MemInfo)
    (hf : simFrag m.nm = true) : CollapseAgree x env snd m := by
  intro nex g1 l st hrun hrs
  have h0 : Comp.Inv (fun _ _ => False) (GenSf.ofGen (Map := TreapMap mugF) gen0).g.bo (rsSt0 (S := CSet)).idg :=
    ⟨fun _ _ h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩
  obtain ⟨ρ', -, -, r⟩ := sim_run env snd x m.nm hf Option.none CGoalL.done GoalS.done [] _ _ _ _ _ _ _ trivial h0 hrun hrs
  exact shapeCol_rel r m.fuel m.cape

/-- **The shape equation of `member` on the fragment**, in the form `finalStill_of` asks it of the
configuration `cfgRealSS2`: where the `%done` compile and the `%must` compile of a member whose nomm
is in `simFrag` both answer at a view, they have the same `need-new`.  (A compile that does not
answer reads as `[%none ~]` in `compRealS2`: that both answer is not proved here.) -/
theorem compRealS2_shape_frag (r : RealCfg) (x : ShapeX) (snd : Nomm → NeedOrd → Bool) (b : Noun)
    (vn vs : Noun → NeedOrd) (hf : simFrag (r.info b).nm = true) {od om : Out NeedOrd}
    (hd : memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b) = some od)
    (hm : sweepM { r with laze := lazeReal x } Mode.must (envView r.env r.scc vn vs) (r.info b) = some om) :
    (compRealS2 { r with laze := lazeReal x } snd b Mode.done vn vs).nn =
      (compRealS2 { r with laze := lazeReal x } snd b Mode.must vn vs).nn := by
  show ((memDoneMS2 (envView r.env r.scc vn vs) snd (r.info b)).getD ⟨NeedOrd.none, NeedOrd.none⟩).nn =
    ((sweepM { r with laze := lazeReal x } Mode.must (envView r.env r.scc vn vs) (r.info b)).getD
      ⟨NeedOrd.none, NeedOrd.none⟩).nn
  rw [hd, hm]
  exact shape_of_collapse hd hm (collapseAgree_frag x _ snd _ hf)

end SccLoop
end SkaModel
end Formalization
