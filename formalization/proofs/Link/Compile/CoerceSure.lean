import proofs.Link.Support.ModelAux
import proofs.Link.Restated.Gate
import proofs.Link.Support.SfForm
import proofs.Link.Molds.Soft
import proofs.Link.Molds.Lazy
import proofs.Link.Support.OnceUsesUp
import proofs.Link.Molds.PoleList
import proofs.Link.Run.SoftSplit
import proofs.Link.Run.Meet
import proofs.Model.Ska.CoerceLazy

/-!
# `+coerce-sure`, `+coerce-lazy`, `+lax-open`

The models of `proofs/Model/Ska/CoerceLazy.lean`, restated for the scripts of the pill link: the fold of the
looks of `+coerce-sure` by the step of its gate (`coerceLokStep`), the fold of `+coerce-lazy` as `foldlM`, the mode
of `gen` through `+soft-ask` and `sure-loop`, and the arm `+coerce-sure` split into its steps (`coerceLazyS_cases`).
-/

set_option autoImplicit false

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-! ## The folds -/

/-- The gate of the `+roll` of `+coerce-sure` over the looks, in the order of its tests. -/
def coerceLokStep (less : Cape) (ned : Need) (axe : Nat) (acc : S) : Option S :=
  (axeInLessCape axe less).bind fun inLess =>
    if inLess then some acc else (axeInNeed axe ned).map fun inNed => if inNed then acc else HoonSet.put acc axe

theorem coerceLok_foldlM (lok : S) (less : Cape) (ned : Need) :
    coerceLok lok less ned = (looks lok).foldlM (fun s axe => coerceLokStep less ned axe s) HoonSet.empty := by
  rw [coerceLok_eq]
  exact foldl_bind (fun axe s => coerceLokStep less ned axe s) (looks lok) (some HoonSet.empty)

/-- The gate of the `+roll` of `+lax-open`: one look into the need of the entry. -/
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
  · rw [ite_eq_left ht] at h; exact Or.inl ⟨ht, (Option.some.inj h).symm⟩
  · rw [ite_eq_right ht] at h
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
  · rw [ite_eq_left ht] at h; exact Or.inl ⟨ht, (Option.some.inj h).symm⟩
  · rw [ite_eq_right ht] at h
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

/-- **`+coerce-sure` by its steps.**  `bot` and `kon` are the need and the conses of `+whole-pre`; the end of the arm is
`coerceKon` (`coerceKon_open`). -/
theorem coerceLazyS_cases {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    {s : GenSf (TreapMap Hoon.mugF)} {r : (Need × List Pole) × GenSf (TreapMap Hoon.mugF)}
    (h : coerceLazyS ned o sur less s = some r) :
    ∃ lok tgt lop bot kon g1 g2 g3 s4, coerceLok sur.lok less ned = some lok ∧
      sureRequireLook ⟨(laxOpen ned sur.ned (looks lok)).1, lok⟩ s.g = some ((tgt, lop), g1) ∧
      ((HoonMap.get s.sofp o = Option.none ∧
          addOps o ((laxOpen ned sur.ned (looks lok)).2 ++ lop) g1 = some ((), g2) ∧
          wholePre ned tgt [] g2 = some ((bot, kon), g3) ∧
          sureLoopS o o Option.none Option.none 1 bot tgt ⟨g3, s.soft, s.sofp⟩ = some ((), s4) ∧
          coerceKon Option.none ned bot kon s4 = some r) ∨
       (∃ p, HoonMap.get s.sofp o = some p ∧ softSaneV s o sur = some true ∧
          (laxOpen ned sur.ned (looks lok)).2 ++ lop = [] ∧ addOps p.o [] g1 = some ((), g2) ∧
          wholePre ned tgt [] g2 = some ((bot, kon), g3) ∧
          sureLoopS o p.o (some p) Option.none 1 bot tgt ⟨g3, s.soft, s.sofp⟩ = some ((), s4) ∧
          coerceKon (some p) ned bot kon s4 = some r)) := by
  obtain ⟨g, soft, sofp⟩ := s
  cases hp : HoonMap.get sofp o with
  | none =>
    simp only [coerceLazyS, sofpGet, bind, StateT.bind, hp, Option.bind_some, pure, StateT.pure, Bool.not_true, Bool.false_eq_true,
      ite_false, Option.isSome_none, Bool.false_and] at h
    obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨tgt, lop⟩, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨u, s3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨bot, kon⟩, s3'⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨u', s4⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g0, h1', e1⟩ := liftS_step.mp h1
    obtain ⟨lok', h1'', e1'⟩ := Option.map_eq_some_iff.mp h1'
    cases e1'; cases e1
    obtain ⟨g1, h2', e2⟩ := liftS_step.mp h2
    cases e2
    obtain ⟨g2, h3', e3⟩ := liftS_step.mp h3
    cases e3
    obtain ⟨g3, h4', e4⟩ := liftS_step.mp h4
    cases e4
    exact ⟨lok, tgt, lop, bot, kon, g1, g2, g3, s4, h1'', h2', Or.inl ⟨rfl, h3', h4', h5, h6⟩⟩
  | some p =>
    simp only [coerceLazyS, sofpGet, bind, StateT.bind, hp, Option.bind_some, softSane_eqV] at h
    obtain ⟨⟨b, s0⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b1, hb', e0⟩ := Option.map_eq_some_iff.mp hb
    cases e0
    cases b with
    | false => simp [crashS] at h
    | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, Option.isSome_some, Bool.true_and, bind, StateT.bind] at h
    obtain ⟨⟨lok, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨⟨tgt, lop⟩, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g0, h1', e1⟩ := liftS_step.mp h1
    obtain ⟨lok', h1'', e1'⟩ := Option.map_eq_some_iff.mp h1'
    cases e1'; cases e1
    obtain ⟨g1, h2', e2⟩ := liftS_step.mp h2
    cases e2
    by_cases hl : (laxOpen ned sur.ned (looks lok)).2 ++ lop = []
    · simp only [hl, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, StateT.bind] at h
      obtain ⟨⟨u, s3⟩, h3, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨⟨bot, kon⟩, s3'⟩, h4, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨⟨u', s4⟩, h5, h6⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g2, h3', e3⟩ := liftS_step.mp h3
      cases e3
      obtain ⟨g3, h4', e4⟩ := liftS_step.mp h4
      cases e4
      exact ⟨lok, tgt, lop, bot, kon, g1, g2, g3, s4, h1'', h2', Or.inr ⟨p, rfl, hb', hl, h3', h4', h5, h6⟩⟩
    · simp [hl, crashS] at h

/-- The end of `+coerce-sure` in the mode `%run`: no cons; the conses handed back; or the conses in front of the head
block of the call that the soft label belongs to. -/
theorem coerceKon_open {sof : Option SoftPart} {top bot : Need} {kon : List Pole} {s : GenSf (TreapMap Hoon.mugF)}
    {r : (Need × List Pole) × GenSf (TreapMap Hoon.mugF)} (h : coerceKon sof top bot kon s = some r) (hd : s.g.drop = false) :
    (kon = [] ∧ r = ((top, []), s)) ∨ (kon ≠ [] ∧ sof = Option.none ∧ r = ((bot, kon), s)) ∨
      (kon ≠ [] ∧ ∃ p c g', sof = some p ∧ HoonMap.get s.soft p.o = some c ∧ addOps c.head kon s.g = some ((), g') ∧
        r = ((top, []), ⟨g', s.soft, s.sofp⟩)) := by
  obtain ⟨g, soft, sofp⟩ := s
  dsimp only at hd
  cases kon with
  | nil =>
    simp [coerceKon, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure] at h
    exact Or.inl ⟨rfl, h.symm⟩
  | cons k ks =>
    cases sof with
    | none =>
      simp [coerceKon, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hd] at h
      exact Or.inr (Or.inl ⟨by simp, rfl, h.symm⟩)
    | some p =>
      simp only [coerceKon, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hd,
        Option.bind_some, List.isEmpty_cons, Bool.or_false, Bool.false_eq_true, ite_false] at h
      obtain ⟨⟨l, s1⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c, hc, e1⟩ := Option.map_eq_some_iff.mp h1
      cases e1
      obtain ⟨⟨u, s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨g', h2', e2⟩ := liftS_step.mp h2
      cases e2
      cases h
      exact Or.inr (Or.inr ⟨by simp, p, c, g', rfl, hc, h2', rfl⟩)

/-! ## A cons behind a list of ops -/

/-- `+weld` with one `%con` behind, written out as a list of one item (`+whole-need`). -/
theorem weldCon_link (lib : Lib) (l : List Pole) (h t w : Nat) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (listNoun Pole.toNoun l) (C (C (A 0x6e6f63) (C (A h) (C (A t) (A w)))) (A 0))) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ [Pole.con h t w]))) :=
  weld_link lib Pole.toNoun l [Pole.con h t w] c gul tr

/-- The same with one `%mov` behind (the walk of `+coerce-soft`). -/
theorem weldMov_link (lib : Lib) (l : List Pole) (r w : Nat) (c gul : Noun) (tr : Trace) :
    minkR lib gul tr (C Pill.weld.battery (C (C (listNoun Pole.toNoun l) (C (C (A 0x766f6d) (C (A r) (A w))) (A 0))) c)) Pill.weld.battery
      = some (Tone.zero (listNoun Pole.toNoun (l ++ [Pole.mov r w]))) :=
  weld_link lib Pole.toNoun l [Pole.mov r w] c gul tr

/-! ## The mode of `gen` -/

instance keepsDropS_sureNoneS (o : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (tgt : Need) :
    KeepsDropS (sureNoneS o sof up tgt : CMS (TreapMap Hoon.mugF) Unit) := by
  unfold sureNoneS; keeps_drop_soft

instance keepsDropS_sureLoopS (o blk : Nat) (sof : Option SoftPart) (up : Option (Nat × Nat × Nat)) (x : Nat) (ned tgt : Need) :
    KeepsDropS (sureLoopS o blk sof up x ned tgt : CMS (TreapMap Hoon.mugF) Unit) := by
  fun_induction sureLoopS (Map := TreapMap Hoon.mugF) o blk sof up x ned tgt <;> keeps_drop_soft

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

instance keepsDrop_wholeNeed : ∀ ned : Need, KeepsDrop (wholeNeed ned : CM (TreapMap Hoon.mugF) (Need × List Pole)) := by
  intro ned
  induction ned with
  | pair p q ihp ihq => haveI := ihp; haveI := ihq; unfold wholeNeed; keeps_drop
  | _ => unfold wholeNeed; keeps_drop

instance keepsDrop_wholePre : ∀ (ned tar : Need) (kon : List Pole),
    KeepsDrop (wholePre ned tar kon : CM (TreapMap Hoon.mugF) (Need × List Pole)) := by
  intro ned
  induction ned with
  | pair p q ihp ihq =>
    intro tar kon
    haveI := ihp; haveI := ihq
    cases tar <;> unfold wholePre <;> dsimp only <;> keeps_drop
  | _ => intro tar kon; unfold wholePre; keeps_drop

instance keepsDropS_coerceKon (sof : Option SoftPart) (top bot : Need) (kon : List Pole) :
    KeepsDropS (coerceKon sof top bot kon : CMS (TreapMap Hoon.mugF) (Need × List Pole)) := by
  constructor
  intro s r h
  cases hd : s.g.drop with
  | true =>
    simp [coerceKon, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, hd] at h
    rw [← h, hd]
  | false =>
    rcases coerceKon_open h hd with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, p, c, g', -, -, ha, rfl⟩
    · exact hd
    · exact hd
    · exact (drop_of ha).trans hd

instance keepsDropS_konAdd (o : Nat) (kon : List Pole) : KeepsDropS (konAdd o kon : CMS (TreapMap Hoon.mugF) Unit) := by
  cases kon with
  | nil => exact keepsDropS_pure ()
  | cons k ks => exact (inferInstance : KeepsDropS (liftS (addOps o (k :: ks)) : CMS (TreapMap Hoon.mugF) Unit))

/-- `+coerce-sure` keeps the mode, from the same of `+sure-require-look`. -/
theorem coerceLazyS_drop {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    (hs : ∀ (u : Sure S), KeepsDrop (sureRequireLook u : CM (TreapMap Hoon.mugF) _))
    {s : GenSf (TreapMap Hoon.mugF)} {r : (Need × List Pole) × GenSf (TreapMap Hoon.mugF)}
    (h : coerceLazyS ned o sur less s = some r) : r.2.g.drop = s.g.drop := by
  obtain ⟨lok, tgt, lop, bot, kon, g1, g2, g3, s4, -, h2, (⟨-, h3, h4, h5, h6⟩ | ⟨p, -, -, -, h3, h4, h5, h6⟩)⟩ :=
    coerceLazyS_cases h
  · exact (drop_ofS h6).trans ((drop_ofS h5).trans ((drop_of h4).trans ((drop_of h3).trans ((hs _).keeps _ _ h2))))
  · exact (drop_ofS h6).trans ((drop_ofS h5).trans ((drop_of h4).trans ((drop_of h3).trans ((hs _).keeps _ _ h2))))

/-- The gate of the `+roll` of `+coerce-lazy` keeps the mode. -/
theorem coerceEntS_drop {ned : Need} {o : Nat} {sur : Sure S} {less : Cape}
    (hs : ∀ (u : Sure S), KeepsDrop (sureRequireLook u : CM (TreapMap Hoon.mugF) _))
    {s : GenSf (TreapMap Hoon.mugF)} {r : Unit × GenSf (TreapMap Hoon.mugF)}
    (h : coerceEntS ned less o sur s = some r) : r.2.g.drop = s.g.drop := by
  obtain ⟨⟨⟨n, kon⟩, s1⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  have h2' : konAdd o kon s1 = some r := h2
  exact (drop_ofS h2').trans (coerceLazyS_drop hs h1)

/-- The walk of `+coerce-lazy` over the entries keeps the mode. -/
theorem foldlM_drop_ent {ned : Need} {less : Cape} [hs : ∀ (u : Sure S), KeepsDrop (sureRequireLook u : CM (TreapMap Hoon.mugF) _)] :
    ∀ {L : List (LazyEnt S)} {p r : Unit × GenSf (TreapMap Hoon.mugF)},
      L.foldlM (fun (q : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => coerceEntS ned less e.o e.sure q.2) p = some r →
      r.2.g.drop = p.2.g.drop := by
  intro L
  induction L with
  | nil => intro p r h; cases h; rfl
  | cons e L ih =>
    intro p r h
    rw [List.foldlM_cons] at h
    obtain ⟨q, h1, h2⟩ := Option.bind_eq_some_iff.mp h
    exact (ih h2).trans (coerceEntS_drop hs h1)

/-- `+coerce-lazy` over its entries as one `foldlM` on the state (the `+roll`): the entries are met from the need that the
block of the sure need produced, and the conses of that block go to its front last. -/
theorem coerceLazyLS_eq (ned : Need) (less : Cape) (o : Nat) (laz : Lazy S) (s : GenSf (TreapMap Hoon.mugF)) :
    coerceLazyLS ned less o laz s = (coerceLazyS ned o laz.sure less s).bind fun p =>
      (laz.ents.foldlM (fun (q : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => coerceEntS p.1.1 less e.o e.sure q.2)
        ((), p.2)).bind fun q => konAdd o p.1.2 q.2 := by
  have hw : ∀ (n : Need) (L : List (LazyEnt S)) (p : Unit × GenSf (TreapMap Hoon.mugF)),
      walkEntsS (coerceEntS n less) L p.2 =
        L.foldlM (fun (p : Unit × GenSf (TreapMap Hoon.mugF)) (e : LazyEnt S) => coerceEntS n less e.o e.sure p.2) p := by
    intro n L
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
  rw [hw p.1.1 laz.ents ((), p.2)]

end Link
end Formalization
