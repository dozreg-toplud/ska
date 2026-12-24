import lemmas.Link.ModelAux
import lemmas.Link.ModelEq.Gate
import lemmas.Link.SfForm
import lemmas.Link.Mold.Soft
import lemmas.Link.Mold.Lazy
import lemmas.Link.Mold.OnceUsesUp
import lemmas.Link.Mold.PoleList
import lemmas.Link.Mold.SoftSplit
import lemmas.Link.Mold.Meet
import lemmas.Run.Model.Ska.CoerceLazy

/-!
# `+coerce-sure`, `+coerce-lazy`, `+lax-open` (helper k21)

The models of `lemmas/Run/Model/Ska/CoerceLazy.lean`, restated for the scripts of the pill link: the fold of the
looks of `+coerce-sure` by the step of its gate (`coerceLokStep`), the fold of `+coerce-lazy` as `foldlM`, the mode
of `gen` through `+soft-ask` and `sure-loop`, and the arm `+coerce-sure` split into its steps (`coerceLazyS_cases`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The folds -/

/-- The gate of the `+roll` of `+coerce-sure` over the looks (Hoon 6911), in the order of its tests. -/
def coerceLokStep (less : Cape) (ned : Need) (axe : Nat) (acc : S) : Option S :=
  (axeInLessCape axe less).bind fun inLess =>
    if inLess then some acc else (axeInNeed axe ned).map fun inNed => if inNed then acc else HoonSet.put acc axe

theorem coerceLok_foldlM (lok : S) (less : Cape) (ned : Need) :
    coerceLok lok less ned = (looks lok).foldlM (fun s axe => coerceLokStep less ned axe s) HoonSet.empty := by
  rw [coerceLok_eq]
  exact foldl_bind (fun axe s => coerceLokStep less ned axe s) (looks lok) (some HoonSet.empty)

/-- The gate of the `+roll` of `+lax-open` (Hoon 6241): one look into the need of the entry. -/
def laxOpenStep (ned : Need) (axe : Nat) (t : Need) (lop : List Pole) : Need × List Pole := laxOpenPath ned t axe lop

theorem laxOpen_step (ned t : Need) (L : List Nat) :
    laxOpen ned t L = L.foldl (fun p axe => laxOpenStep ned axe p.1 p.2) (t, []) := rfl

/-! ## The step equations of the two walks at a soft label or a plain one -/

/-- The axis of `.up` never is 0: what `+peg` and `+cap` assert of it. -/
def UpOk (up : Option (Nat × Nat × Nat)) : Prop := ∀ u, up = some u → u.2.1 ≠ 0

theorem upOk_none : UpOk Option.none := by intro u h; cases h
theorem upOk_mk (r a p : Nat) (h : a ≠ 0) : UpOk (some (r, a, p)) := by intro u hu; cases hu; exact h
theorem upOk_down {up : Option (Nat × Nat × Nat)} (h : UpOk up) (a : Nat) (ha : a ≠ 0) : UpOk (upDownS up a) := by
  intro u hu
  simp only [upDownS, Option.map_eq_some_iff] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact Nat.pos_iff_ne_zero.mp (Hoon.pegF_pos _ (Nat.pos_iff_ne_zero.mpr (h v hv)) _ (Nat.pos_iff_ne_zero.mpr ha))

/-- The test `askWhole`, by the two calls of `+uses-up` that the Hoon makes, in their order. -/
theorem askWhole_true {sof : Option SoftPart} {h t tp tq : Need} (e : askWhole sof h t tp tq = true) :
    ∃ p, sof = some p ∧ (usesUp h tp = true ∨ (usesUp h tp = false ∧ usesUp t tq = true)) := by
  -- (`usesUp` is generalized: a `simp` that sees it makes the constants of its `match`, which the tables make too)
  unfold askWhole at e
  generalize usesUp h tp = a at *
  generalize usesUp t tq = b at *
  cases sof with
  | none => cases e
  | some p => exact ⟨p, rfl, by cases a <;> cases b <;> first | (cases e; done) | simp⟩

theorem askWhole_none {h t tp tq : Need} : ¬ askWhole Option.none h t tp tq = true := fun e => by cases e

theorem askWhole_false {p : SoftPart} {h t tp tq : Need} (e : ¬ askWhole (some p) h t tp tq = true) :
    usesUp h tp = false ∧ usesUp t tq = false := by
  unfold askWhole at e
  generalize usesUp h tp = a at *
  generalize usesUp t tq = b at *
  cases a <;> cases b <;> first | exact absurd rfl e | exact ⟨rfl, rfl⟩

/-- `sure-loop` at a `%none` part of the input need, a plain label. -/
theorem sureNoneS_none {o : Nat} {up : Option (Nat × Nat × Nat)} {tgt : Need} {s : GenSf (TreapMap Hoon.mugF)}
    {rs : Unit × GenSf (TreapMap Hoon.mugF)} (h : sureNoneS o Option.none up tgt s = some rs) :
    (tgt = Need.none ∧ rs = ((), s)) ∨ (tgt ≠ Need.none ∧ ∃ r a pos, up = some (r, a, pos) ∧
      liftS (do let ops ← kernNeed r (fromPath tgt a); addOps o ops) s = some rs) := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [if_pos ht] at h; exact Or.inl ⟨ht, (Option.some.inj h).symm⟩
  · rw [if_neg ht] at h
    rcases up with _ | ⟨r, a, pos⟩
    · cases h
    · exact Or.inr ⟨ht, r, a, pos, rfl, h⟩

/-- `sure-loop` at a `%none` part of the input need, a soft label. -/
theorem sureNoneS_some {o : Nat} {p : SoftPart} {up : Option (Nat × Nat × Nat)} {tgt : Need}
    {s : GenSf (TreapMap Hoon.mugF)} {rs : Unit × GenSf (TreapMap Hoon.mugF)}
    (h : sureNoneS o (some p) up tgt s = some rs) :
    (tgt = Need.none ∧ rs = ((), s)) ∨ (tgt ≠ Need.none ∧ ∃ r a pos, up = some (r, a, pos) ∧
      softAsk o r (fromPath tgt a) pos s = some rs) := by
  unfold sureNoneS at h
  by_cases ht : tgt = Need.none
  · rw [if_pos ht] at h; exact Or.inl ⟨ht, (Option.some.inj h).symm⟩
  · rw [if_neg ht] at h
    rcases up with _ | ⟨r, a, pos⟩
    · cases h
    · exact Or.inr ⟨ht, r, a, pos, rfl, h⟩

/-- A `CM` step in `CMS`, by its result. -/
theorem liftS_step {α : Type} {m : CM (TreapMap Hoon.mugF) α} {s s' : GenSf (TreapMap Hoon.mugF)} {a : α} :
    liftS m s = some (a, s') ↔ ∃ g', m s.g = some (a, g') ∧ s' = ⟨g', s.soft, s.sofp⟩ := by
  constructor
  · intro h
    obtain ⟨⟨a', g'⟩, h1, h2⟩ := Option.map_eq_some_iff.mp h
    cases h2
    exact ⟨g', h1, rfl⟩
  · rintro ⟨g', h1, rfl⟩
    exact Option.map_eq_some_iff.mpr ⟨(a, g'), h1, rfl⟩

/-- **`+coerce-sure` by its steps.** -/
theorem coerceLazyS_cases {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    {s : GenSf (TreapMap Hoon.mugF)} {r : Unit × GenSf (TreapMap Hoon.mugF)}
    (h : coerceLazyS ned o sur less s = some r) :
    ∃ lok tgt lop g1 g2, coerceLok sur.lok less ned = some lok ∧
      sureRequireLook ⟨(laxOpen ned sur.ned (looks lok)).1, lok⟩ s.g = some ((tgt, lop), g1) ∧
      ((HoonMap.get s.sofp o = Option.none ∧
          addOps o ((laxOpen ned sur.ned (looks lok)).2 ++ lop) g1 = some ((), g2) ∧
          sureLoopS o o Option.none Option.none 1 ned tgt ⟨g2, s.soft, s.sofp⟩ = some r) ∨
       (∃ p, HoonMap.get s.sofp o = some p ∧ softSaneV s o sur = some true ∧
          (laxOpen ned sur.ned (looks lok)).2 ++ lop = [] ∧ addOps p.o [] g1 = some ((), g2) ∧
          sureLoopS o p.o (some p) Option.none 1 ned tgt ⟨g2, s.soft, s.sofp⟩ = some r)) := by
  obtain ⟨g, soft, sofp⟩ := s
  cases hp : HoonMap.get sofp o with
  | none =>
    simp only [coerceLazyS, sofpGet, bind, StateT.bind, hp, Option.bind_some, pure, StateT.pure, Bool.not_true, Bool.false_eq_true,
      if_false, Option.isSome_none, Bool.false_and] at h
    obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨tgt, lop⟩, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨u, s3⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g0, h1', e1⟩ := liftS_step.mp h1
    obtain ⟨lok', h1'', e1'⟩ := Option.map_eq_some_iff.mp h1'
    cases e1'; cases e1
    obtain ⟨g1, h2', e2⟩ := liftS_step.mp h2
    cases e2
    obtain ⟨g2, h3', e3⟩ := liftS_step.mp h3
    cases e3
    exact ⟨lok, tgt, lop, g1, g2, h1'', h2', Or.inl ⟨rfl, h3', h4⟩⟩
  | some p =>
    simp only [coerceLazyS, sofpGet, bind, StateT.bind, hp, Option.bind_some, softSane_eqV] at h
    obtain ⟨⟨b, s0⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb', e0⟩ := Option.map_eq_some_iff.mp hb
    cases e0
    cases b with
    | false => simp [crashS] at h
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false, Option.isSome_some, Bool.true_and, bind, StateT.bind] at h
    obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨tgt, lop⟩, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g0, h1', e1⟩ := liftS_step.mp h1
    obtain ⟨lok', h1'', e1'⟩ := Option.map_eq_some_iff.mp h1'
    cases e1'; cases e1
    obtain ⟨g1, h2', e2⟩ := liftS_step.mp h2
    cases e2
    by_cases hl : (laxOpen ned sur.ned (looks lok)).2 ++ lop = []
    · simp only [hl, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, if_false, StateT.bind] at h
      obtain ⟨⟨u, s3⟩, h3, h4⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g2, h3', e3⟩ := liftS_step.mp h3
      cases e3
      exact ⟨lok, tgt, lop, g1, g2, h1'', h2', Or.inr ⟨p, rfl, hb', hl, h3', h4⟩⟩
    · simp [hl, crashS] at h

/-! ## The mode of `gen` -/

instance keepsDropS_sureNoneS (o : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    KeepsDropS (sureNoneS o sof up tgt : CMS (TreapMap Hoon.mugF) Unit) := by
  unfold sureNoneS; keeps_dropS

instance keepsDropS_sureLoopS (o blk : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (x : Nat) (ned tgt : Need) :
    KeepsDropS (sureLoopS o blk sof up x ned tgt : CMS (TreapMap Hoon.mugF) Unit) := by
  fun_induction sureLoopS (Map := TreapMap Hoon.mugF) o blk sof up x ned tgt <;> keeps_dropS

instance keepsDrop_lookPathH (ned : Need) (axe : Nat) (lop : List Pole) :
    KeepsDrop (lookPath ned axe lop : CM (TreapMap Hoon.mugF) _) := by
  fun_induction lookPath ned axe lop <;> keeps_drop

instance keepsDrop_sureRequireLookH (sur : Sure S) :
    KeepsDrop (sureRequireLook sur : CM (TreapMap Hoon.mugF) _) := by
  unfold sureRequireLook
  have hp : KeepsDrop (pure (sur.ned, []) : CM (TreapMap Hoon.mugF) (Need × List Pole)) := inferInstance
  revert hp
  generalize (pure (sur.ned, []) : CM (TreapMap Hoon.mugF) (Need × List Pole)) = acc
  generalize looks sur.lok = L
  intro hp
  induction L generalizing acc with
  | nil => exact hp
  | cons a L ih =>
    rw [List.foldl_cons]
    refine ih _ ?_
    haveI := hp
    keeps_drop

/-- `+coerce-sure` keeps the mode, from the same of `+sure-require-look`. -/
theorem coerceLazyS_drop {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    (hs : ∀ (u : Sure S), KeepsDrop (sureRequireLook u : CM (TreapMap Hoon.mugF) _))
    {s : GenSf (TreapMap Hoon.mugF)} {r : Unit × GenSf (TreapMap Hoon.mugF)}
    (h : coerceLazyS ned o sur less s = some r) : r.2.g.drop = s.g.drop := by
  obtain ⟨lok, tgt, lop, g1, g2, -, h2, (⟨-, h3, h4⟩ | ⟨p, -, -, -, h3, h4⟩)⟩ := coerceLazyS_cases h
  · exact (drop_ofS h4).trans ((drop_of h3).trans ((hs _).keeps _ _ h2))
  · exact (drop_ofS h4).trans ((drop_of h3).trans ((hs _).keeps _ _ h2))

/-- `+coerce-lazy` over its entries as one `foldlM` on the state (the `+roll`). -/
theorem coerceLazyLS_eq (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) (s : GenSf (TreapMap Hoon.mugF)) :
    coerceLazyLS ned less o laz s = (coerceLazyS ned o laz.sure less s).bind fun p =>
      laz.ents.foldlM (fun (p : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => coerceLazyS ned e.o e.sure less p.2) p := by
  have hw : ∀ (L : List (LazyEnt S)) (p : Unit × GenSf (TreapMap Hoon.mugF)),
      walkEntsS (fun o s => coerceLazyS ned o s less) L p.2 =
        L.foldlM (fun (p : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => coerceLazyS ned e.o e.sure less p.2) p := by
    intro L
    induction L with
    | nil => intro p; rfl
    | cons e L ih =>
      intro p
      simp only [walkEntsS, bind, StateT.bind, List.foldlM_cons]
      congr 1
      funext q
      exact ih q
  simp only [coerceLazyLS, bind, StateT.bind]
  congr 1
  funext p
  exact hw laz.ents p

end Link
end Formalization

#print axioms Formalization.Link.coerceLok_foldlM
#print axioms Formalization.Link.coerceLazyS_cases
#print axioms Formalization.Link.coerceLazyLS_eq
