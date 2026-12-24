import lemmas.Fin.FinShapeOwn
import lemmas.Fin.FinKeep
import lemmas.RunS.RunLerfSoft

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The frame of the arms that consume a lazy need (track FIN, run thirteen, task 3)

`+kerf`, `+mede` and `+collapse-lazy-atom` walk a lazy need (`+walk-lazy`) with a gate that, at a soft label,
asks the block of the call for the noun and RETIRES the label (`+soft-end`).  For the walk of `+run-shape` against
`+run` (`FinShapeWalk.lean`) what matters of such an arm is its frame `Frm` (of `FinShapeInto.lean`): `bo-gen`
does not go down, the soft labels stay below it, a label that is no label of an entry of the need names what it
named, a block that was no soft label is none after.

* `BoM m`: a step of `CM` does not lower `bo-gen`.  `SfM L m`: a step of `CMS` does not lower `bo-gen` and
  changes `sofp.gen` only by retiring labels of `L`.  Both compose (`pure`, `bind`, `ite`).
* `kernGateS_sf`, `collapseGateS_sf`, `medeGateS_sf`: the three gates are `SfM [o]` at the label `o` they are
  run at; `walkLazyS_sf`: the walk is `SfM` of the base block and the labels of the entries.
* **`kerfS_frm`, `medeLS_frm`, `collapse_frm`**: the frames of the three arms.  The walk of
  `+collapse-lazy-atom` stands on the block of the goal's jump too, so its frame asks that this block be no soft
  label.
* `meet_bo` (`+meet`, `+whole-into`, `+meet-lax` only raise `bo-gen`), `lerfGateS_sf`, **`lerfS_frm`**: the
  frame of `+lerf` where it answers a need, and the block it makes is below `bo-gen` and no soft label.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

theorem labOK_none {st : GenSf TM} (h : LabOK st) (lb : Nat) (hl : st.g.bo ≤ lb) :
    HoonMap.get st.sofp lb = Option.none := by
  cases hs : HoonMap.get st.sofp lb with
  | none => rfl
  | some q => exact absurd (h lb q hs) (Nat.not_lt.2 hl)

/-! ## Steps of `CM` that do not lower `bo-gen` -/

/-- A step of `CM` that does not lower `bo-gen`. -/
def BoM {α : Type} (m : CM TM α) : Prop := ∀ g a g', m g = some (a, g') → g.bo ≤ g'.bo

theorem BoM.pure {α : Type} (a : α) : BoM (Pure.pure a : CM TM α) := fun g b g' h => by
  have h' : some (a, g) = some (b, g') := h
  cases h'
  exact Nat.le_refl _

theorem BoM.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : BoM m) (hf : ∀ a, BoM (f a)) :
    BoM (m >>= f) := fun g b g' h => by
  obtain ⟨a, g1, e1, e2⟩ := bindC_some h
  exact Nat.le_trans (hm g a g1 e1) (hf a g1 b g' e2)

theorem BoM.ite {α : Type} {c : Prop} [Decidable c] {a b : CM TM α} (ha : BoM a) (hb : BoM b) :
    BoM (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem BoM.ofRe {α : Type} {m : CM TM α} (h : ReM m) : BoM m := fun g a g' e =>
  Nat.le_of_eq (h g a g' e).bo.symm

theorem BoM.addOps (o : Nat) (ops : List Pole) : BoM (addOps o ops : CM TM Unit) := fun g a g' e =>
  Nat.le_of_eq (addOps_bo e).symm

theorem BoM.emit (b : Blob) : BoM (emit b : CM TM Nat) := fun g a g' e => by
  have := (emit_inv e).2
  omega

theorem BoM.proxy (r o : Nat) : BoM (proxy r o : CM TM Nat) := fun g a g' e => by
  unfold Comp.proxy at e
  dsimp only at e
  split at e
  · cases e
    exact Nat.le_refl _
  · obtain ⟨tag, _, e'⟩ := Option.map_eq_some_iff.1 e
    cases e'
    exact Nat.le_refl _

theorem BoM.kernNeed (r : Nat) (ned : Need) : BoM (kernNeed r ned : CM TM (List Pole)) :=
  BoM.ofRe (kernLoop_reM ned r [])

theorem BoM.crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) : BoM (crashNeed o atom ned : CM TM Unit) := by
  cases atom with
  | inr p => exact BoM.addOps _ _
  | inl n => exact BoM.bind (BoM.ofRe ReM.re) fun _ => BoM.addOps _ _

/-- `+collapse`'s head step: the block handed back is the target or a new block. -/
theorem collapseHead_inv {nedSure : Need} {there0 r there : Nat} {g g' : Gen TM}
    (h : collapseHead nedSure there0 g = some ((r, there), g')) :
    g.bo ≤ g'.bo ∧ (there = there0 ∨ g.bo ≤ there) := by
  cases nedSure with
  | this r' =>
    have h' : some ((r', there0), g) = some ((r, there), g') := h
    cases h'
    exact ⟨Nat.le_refl _, Or.inl rfl⟩
  | lax gr r' hh t =>
    unfold collapseHead at h
    obtain ⟨u, g1, e1, h⟩ := bindC_some h
    have h' : some ((r', there0), g1) = some ((r, there), g') := h
    cases h'
    exact ⟨Nat.le_of_eq (addOps_bo e1).symm, Or.inl rfl⟩
  | none =>
    unfold collapseHead at h
    obtain ⟨r', g1, e1, h⟩ := bindC_some h
    have h' : some ((r', there0), g1) = some ((r, there), g') := h
    cases h'
    exact ⟨Nat.le_of_eq (re_inv e1).symm, Or.inl rfl⟩
  | pair p q =>
    unfold collapseHead at h
    obtain ⟨r', g1, e1, h⟩ := bindC_some h
    obtain ⟨o, g2, e2, h⟩ := bindC_some h
    have h' : some ((r', o), g2) = some ((r, there), g') := h
    cases h'
    have b1 := re_inv e1
    obtain ⟨rfl, b2⟩ := emit_inv e2
    exact ⟨by omega, Or.inr (Nat.le_of_eq b1.symm)⟩
  | both r' hh t =>
    unfold collapseHead at h
    obtain ⟨o, g2, e2, h⟩ := bindC_some h
    have h' : some ((r', o), g2) = some ((r, there), g') := h
    cases h'
    obtain ⟨rfl, b2⟩ := emit_inv e2
    exact ⟨by omega, Or.inr (Nat.le_refl _)⟩

theorem forl_bo (r o : Nat) : BoM (forl r o : CM TM (Nat × Nat)) := by
  unfold forl
  exact BoM.bind (BoM.ofRe ReM.re) fun _ => BoM.bind (BoM.ofRe ReM.re) fun _ => BoM.bind (BoM.emit _) fun _ =>
    BoM.bind (BoM.emit _) fun _ => BoM.bind (BoM.emit _) fun _ => BoM.pure _

theorem doneBlocks_bo : BoM (doneBlocks : CM TM (Nat × Nat)) := by
  unfold doneBlocks
  exact BoM.bind (BoM.ofRe ReM.re) fun _ => BoM.bind (BoM.ofRe ReM.re) fun _ => BoM.bind (BoM.emit _) fun _ =>
    BoM.bind (BoM.emit _) fun _ => BoM.pure _

/-! ## Steps of `CMS` that only retire labels -/

/-- **No call is opened** between two states: a block with no entry in `soft.gen` has none after. -/
def KsS (s s' : GenSf TM) : Prop := ∀ x, HoonMap.get s.soft x = Option.none → HoonMap.get s'.soft x = Option.none

theorem KsS.refl (s : GenSf TM) : KsS s s := fun _ h => h

theorem KsS.trans {s s1 s2 : GenSf TM} (h : KsS s s1) (h' : KsS s1 s2) : KsS s s2 := fun x hx => h' x (h x hx)

theorem KsS.of_eq {s s' : GenSf TM} (h : s'.soft = s.soft) : KsS s s' := fun x hx => by rw [h]; exact hx

/-- No call is open at a block at or above `bo-gen`. -/
def SoftTop (s : GenSf TM) : Prop := ∀ x, s.g.bo ≤ x → HoonMap.get s.soft x = Option.none

theorem SoftTop.step {s s' : GenSf TM} (h : SoftTop s) (hk : KsS s s') (hbo : s.g.bo ≤ s'.g.bo) : SoftTop s' :=
  fun x hx => hk x (h x (Nat.le_trans hbo hx))

/-- A step of `CMS` that does not lower `bo-gen`, changes `sofp.gen` only by retiring labels of `L`, and opens no
call in `soft.gen` (a block with no entry there has none after it). -/
def SfM {α : Type} (L : List Nat) (m : CMS TM α) : Prop :=
  ∀ s a s', m s = some (a, s') → s.g.bo ≤ s'.g.bo ∧
    (∀ lb, HoonMap.get s'.sofp lb = HoonMap.get s.sofp lb ∨ (lb ∈ L ∧ HoonMap.get s'.sofp lb = Option.none)) ∧
    ∀ x, HoonMap.get s.soft x = Option.none → HoonMap.get s'.soft x = Option.none

theorem SfM.pure {α : Type} {L : List Nat} (a : α) : SfM L (Pure.pure a : CMS TM α) := fun s b s' h => by
  have h' : some (a, s) = some (b, s') := h
  cases h'
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl, fun _ h => h⟩

theorem SfM.bind {α β : Type} {L : List Nat} {m : CMS TM α} {f : α → CMS TM β} (hm : SfM L m)
    (hf : ∀ a, SfM L (f a)) : SfM L (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, e1, e2⟩ := bind_some h
  obtain ⟨b1, k1, t1⟩ := hm s a s1 e1
  obtain ⟨b2, k2, t2⟩ := hf a s1 b s' e2
  refine ⟨Nat.le_trans b1 b2, fun lb => ?_, fun x h => t2 x (t1 x h)⟩
  rcases k2 lb with h2 | ⟨m2, h2⟩
  · rcases k1 lb with h1 | ⟨m1, h1⟩
    · exact Or.inl (h2.trans h1)
    · exact Or.inr ⟨m1, h2.trans h1⟩
  · exact Or.inr ⟨m2, h2⟩

theorem SfM.crash {α : Type} {L : List Nat} : SfM L (crashS : CMS TM α) := fun _ _ _ h => by cases h

theorem SfM.ite {α : Type} {L : List Nat} {c : Prop} [Decidable c] {a b : CMS TM α} (ha : SfM L a)
    (hb : SfM L b) : SfM L (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha
  · rw [if_neg h]; exact hb

theorem SfM.mono {α : Type} {L L' : List Nat} {m : CMS TM α} (h : SfM L m) (hL : ∀ x ∈ L, x ∈ L') :
    SfM L' m := fun s a s' e => by
  obtain ⟨b, k, t⟩ := h s a s' e
  refine ⟨b, fun lb => ?_, t⟩
  rcases k lb with h1 | ⟨m1, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hL lb m1, h1⟩

theorem SfM.lift {α : Type} {L : List Nat} {m : CM TM α} (h : BoM m) : SfM L (liftS m) := fun s a s' e => by
  obtain ⟨g1, e1, rfl⟩ := liftS_inv e
  exact ⟨h s.g a g1 e1, fun _ => Or.inl rfl, fun _ h => h⟩

theorem SfM.ofKe {α : Type} {L : List Nat} {m : CMS TM α} (h : KeM m) : SfM L m := fun s a s' e => by
  have k := h s a s' e
  exact ⟨Nat.le_of_eq k.bo.symm, fun _ => Or.inl (by rw [k.sofp]), k.soft0⟩

theorem SfM.get {L : List Nat} : SfM L (MonadState.get : CMS TM (GenSf TM)) := fun s a s' h => by
  have h' : some (s, s) = some (a, s') := h
  cases h'
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl, fun _ h => h⟩

theorem SfM.sofpGet {L : List Nat} (l : Nat) : SfM L (sofpGet l : CMS TM (Option SoftPart)) := fun s a s' h => by
  have h' : some (HoonMap.get s.sofp l, s) = some (a, s') := h
  cases h'
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl, fun _ h => h⟩

theorem SfM.softHead {L : List Nat} (o : Nat) : SfM L (softHead o : CMS TM Nat) := fun s a s' h => by
  obtain ⟨c, _, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl, fun _ h => h⟩

theorem SfM.softEnd (l : Nat) : SfM [l] (softEnd l : CMS TM Unit) := fun s a s' h => by
  have h' : some ((), ({ s with sofp := HoonMap.del s.sofp l } : GenSf TM)) = some (a, s') := h
  cases h'
  refine ⟨Nat.le_refl _, fun lb => ?_, fun _ h => h⟩
  show HoonMap.get (HoonMap.del s.sofp l) lb = HoonMap.get s.sofp lb ∨ _
  rw [HoonMap.get_del]
  by_cases hl : lb = l
  · rw [if_pos hl]; exact Or.inr ⟨by rw [hl]; exact List.mem_singleton.2 rfl, rfl⟩
  · rw [if_neg hl]; exact Or.inl rfl

theorem SfM.softLookA {L : List Nat} (sof : Option SoftPart) (lok : LS) :
    SfM L (softLookA sof lok : CMS TM Unit) := by
  unfold Comp.softLookA
  cases sof with
  | none => exact SfM.pure _
  | some p =>
    dsimp only
    cases softLook p lok with
    | none => exact SfM.crash
    | some b =>
      cases b with
      | true => exact SfM.pure _
      | false => exact SfM.crash

theorem SfM.softAsk {L : List Nat} (l src : Nat) (ned : Need) (x : Nat) :
    SfM L (softAsk l src ned x : CMS TM Unit) := SfM.ofKe (KeM.softAsk l src ned x)

theorem crashNeedS_sf {L : List Nat} (o : Nat) (atom : Sum Nat Nat) (ned : Need) (x : Nat) :
    SfM L (crashNeedS o atom ned x : CMS TM Unit) := by
  unfold crashNeedS
  refine SfM.bind (SfM.sofpGet _) fun sof => ?_
  cases atom with
  | inr p =>
    cases sof with
    | some sp => exact SfM.softAsk _ _ _ _
    | none => exact SfM.lift (BoM.crashNeed _ _ _)
  | inl n =>
    refine SfM.bind (SfM.lift (BoM.ofRe ReM.re)) fun r => ?_
    cases sof with
    | some sp =>
      exact SfM.bind (SfM.softHead _) fun h => SfM.bind (SfM.lift (BoM.addOps _ _)) fun _ => SfM.softAsk _ _ _ _
    | none => exact SfM.lift (BoM.addOps _ _)

/-! ## The three gates -/

/-- The gate of `+kern` only retires the label it is run at. -/
theorem kernGateS_sf (r o oLaz : Nat) (sur : Sure LS) : SfM [oLaz] (kernGateS r o oLaz sur : CMS TM Unit) := by
  unfold kernGateS
  refine SfM.bind (SfM.sofpGet _) fun sof => ?_
  refine SfM.bind (SfM.softLookA _ _) fun _ => ?_
  refine SfM.bind (SfM.lift (BoM.ofRe (sureRequireLook_reM sur))) fun x => ?_
  obtain ⟨ned, lop⟩ := x
  dsimp only
  refine SfM.ite ?_ ?_
  · cases sof with
    | none => exact SfM.pure _
    | some sp => exact SfM.softEnd _
  · cases sof with
    | some sp =>
      dsimp only
      refine SfM.ite SfM.crash ?_
      exact SfM.bind (SfM.lift (BoM.proxy _ _)) fun src => SfM.bind (SfM.softAsk _ _ _ _) fun _ => SfM.softEnd _
    | none =>
      dsimp only
      refine SfM.lift ?_
      refine BoM.bind (BoM.addOps _ _) fun _ => ?_
      refine BoM.bind (BoM.ite (BoM.pure _) (BoM.proxy _ _)) fun src => ?_
      exact BoM.bind (BoM.kernNeed _ _) fun ops => BoM.addOps _ _

/-- The gate of `+collapse-lazy-atom` only retires the label it is run at. -/
theorem collapseGateS_sf (r o oLaz : Nat) (sur : Sure LS) :
    SfM [oLaz] (collapseGateS r o oLaz sur : CMS TM Unit) := by
  unfold collapseGateS
  refine SfM.bind (SfM.sofpGet _) fun sof => ?_
  refine SfM.bind (SfM.softLookA _ _) fun _ => ?_
  refine SfM.bind (SfM.lift (BoM.ofRe (sureRequireLook_reM sur))) fun x => ?_
  obtain ⟨ned, lop⟩ := x
  dsimp only
  refine SfM.ite ?_ ?_
  · cases sof with
    | none => exact SfM.pure _
    | some sp => exact SfM.softEnd _
  · cases sof with
    | some sp =>
      dsimp only
      refine SfM.ite SfM.crash ?_
      exact SfM.bind (SfM.lift (BoM.proxy _ _)) fun src => SfM.bind (SfM.softAsk _ _ _ _) fun _ => SfM.softEnd _
    | none =>
      dsimp only
      refine SfM.bind (SfM.lift (BoM.addOps _ _)) fun _ => ?_
      have tail : SfM [oLaz] (do
          let src ← liftS (if oLaz = o then Pure.pure r else proxy r oLaz : CM TM Nat)
          crashNeedS oLaz (Sum.inr src) ned 1 : CMS TM Unit) :=
        SfM.bind (SfM.lift (BoM.ite (BoM.pure _) (BoM.proxy _ _))) fun src => crashNeedS_sf _ _ _ _
      cases ned with
      | this r' =>
        dsimp only
        refine SfM.ite (SfM.pure _) (SfM.lift ?_)
        exact BoM.bind (BoM.ite (BoM.pure _) (BoM.proxy _ _)) fun src => BoM.addOps _ _
      | lax g r' h t =>
        dsimp only
        refine SfM.ite (SfM.pure _) (SfM.lift ?_)
        exact BoM.bind (BoM.ite (BoM.pure _) (BoM.proxy _ _)) fun src => BoM.addOps _ _
      | none => exact tail
      | pair p q => exact tail
      | both r' h t => exact tail

theorem medeLoopS_sf (L : List Nat) (o blk : Nat) (soft : Bool) :
    ∀ (ned : Need) (som : Noun) (x : Nat), SfM L (medeLoopS o blk soft som ned x : CMS TM Unit)
  | Need.none, som, x => by rw [medeLoopS]; exact SfM.pure _
  | Need.this r, som, x => by rw [medeLoopS]; exact SfM.lift (BoM.addOps _ _)
  | Need.lax g r h t, som, x => by rw [medeLoopS]; exact SfM.lift (BoM.addOps _ _)
  | Need.pair p q, Noun.atom n, x => by rw [medeLoopS]; exact crashNeedS_sf _ _ _ _
  | Need.pair p q, Noun.cell a b, x => by
    rw [medeLoopS]
    exact SfM.bind (medeLoopS_sf L o blk soft p a _) fun _ => medeLoopS_sf L o blk soft q b _
  | Need.both r h t, Noun.atom n, x => by rw [medeLoopS]; exact crashNeedS_sf _ _ _ _
  | Need.both r h t, Noun.cell a b, x => by
    rw [medeLoopS]
    exact SfM.bind (SfM.lift (BoM.addOps _ _)) fun _ =>
      SfM.bind (medeLoopS_sf L o blk soft h a _) fun _ => medeLoopS_sf L o blk soft t b _

/-- The gate of `+mede` only retires the label it is run at. -/
theorem medeGateS_sf (som : Noun) (o : Nat) (sur : Sure LS) : SfM [o] (medeGateS som o sur : CMS TM Unit) := by
  unfold medeGateS
  refine SfM.bind (SfM.sofpGet _) fun sof => ?_
  refine SfM.bind (SfM.softLookA _ _) fun _ => ?_
  refine SfM.bind (SfM.lift (BoM.ofRe (sureRequireLook_reM sur))) fun x => ?_
  obtain ⟨ned, lop⟩ := x
  dsimp only
  refine SfM.ite SfM.crash ?_
  refine SfM.bind (SfM.lift (BoM.addOps _ _)) fun _ => ?_
  refine SfM.bind (medeLoopS_sf _ _ _ _ _ _ _) fun _ => ?_
  cases sof with
  | none => exact SfM.pure _
  | some sp => exact SfM.softEnd _

/-! ## `+walk-lazy` -/

theorem walkEntsS_sf {f : Nat → Sure LS → CMS TM Unit} (hf : ∀ o s, SfM [o] (f o s)) :
    ∀ ents : List (LazyEnt LS), SfM (ents.map (·.o)) (walkEntsS f ents)
  | [] => by rw [walkEntsS]; exact SfM.pure _
  | e :: rest => by
    rw [walkEntsS]
    exact SfM.bind ((hf e.o e.sure).mono fun x hx => by
        rw [List.mem_singleton.1 hx]; exact List.mem_cons_self) fun _ =>
      (walkEntsS_sf hf rest).mono fun x hx => List.mem_cons_of_mem _ hx

theorem walkLazyS_sf {f : Nat → Sure LS → CMS TM Unit} (hf : ∀ o s, SfM [o] (f o s)) (o : Nat) (laz : Lazy LS) :
    SfM (o :: laz.ents.map (·.o)) (walkLazyS f o laz) := by
  unfold walkLazyS
  exact SfM.bind ((hf o laz.sure).mono fun x hx => by
      rw [List.mem_singleton.1 hx]; exact List.mem_cons_self) fun _ =>
    (walkEntsS_sf hf laz.ents).mono fun x hx => List.mem_cons_of_mem _ hx

/-! ## The frames of the three arms -/

/-- The frame from "only retires labels of `L`", where a label of `L` is the label of an entry or no soft
label. -/
theorem frm_of_sf {L : List Nat} {ze : List (LazyEnt LS)} {s s' : GenSf TM} (hlab : LabOK s)
    (hbo : s.g.bo ≤ s'.g.bo)
    (hs : ∀ lb, HoonMap.get s'.sofp lb = HoonMap.get s.sofp lb ∨ (lb ∈ L ∧ HoonMap.get s'.sofp lb = Option.none))
    (hL : ∀ lb ∈ L, (∃ x ∈ ze, x.o = lb) ∨ HoonMap.get s.sofp lb = Option.none) : Frm ze s s' := by
  refine ⟨hbo, fun l q hq => ?_, fun lb _ hno => ?_, fun lb _ hn => ?_⟩
  · rcases hs l with h | ⟨_, h⟩
    · rw [h] at hq
      exact Nat.lt_of_lt_of_le (hlab l q hq) hbo
    · rw [h] at hq
      cases hq
  · rcases hs lb with h | ⟨hm, h⟩
    · exact h
    · rcases hL lb hm with ⟨x, hx, e⟩ | hn
      · exact absurd e (hno x hx)
      · rw [h, hn]
  · rcases hs lb with h | ⟨_, h⟩
    · rw [h, hn]
    · exact h

theorem kernS_sf (o : Nat) (laz : Lazy LS) : SfM (o :: laz.ents.map (·.o)) (kernS o laz : CMS TM Nat) := by
  unfold kernS
  refine SfM.bind (SfM.lift (BoM.ofRe ReM.re)) fun r => ?_
  refine SfM.bind SfM.get fun s => ?_
  refine SfM.ite (SfM.pure _) ?_
  exact SfM.bind (walkLazyS_sf (kernGateS_sf r o) o laz) fun _ => SfM.pure _

/-- **The frame of `+kerf`**: the block it makes is the next one. -/
theorem kerfS_frm {nex : NextL LS} {st st' : GenSf TM} {o r : Nat} (hlab : LabOK st)
    (hrun : kerfS nex st = some ((o, r), st')) :
    Frm nex.laz.ents st st' ∧ o = st.g.bo ∧ st.g.bo < st'.g.bo ∧ HoonMap.get st'.sofp o = Option.none ∧
      KsS st st' := by
  unfold kerfS at hrun
  obtain ⟨o', sA, eE, hrun⟩ := bind_some hrun
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨r', sB, eK, hrun⟩ := bind_some hrun
  have hrun' : some ((o', r'), sB) = some ((o, r), st') := hrun
  cases hrun'
  obtain ⟨rfl, hb⟩ := emit_inv eEm
  obtain ⟨hb2, hs, hks⟩ := kernS_sf _ _ _ _ _ eK
  have hb2' : gA.bo ≤ st'.g.bo := hb2
  have hno : HoonMap.get st'.sofp st.g.bo = Option.none := by
    rcases hs st.g.bo with h | ⟨_, h⟩
    · rw [h]; exact labOK_none hlab _ (Nat.le_refl _)
    · exact h
  refine ⟨frm_of_sf hlab (by omega) hs fun lb hm => ?_, rfl, by omega, hno, hks⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact Or.inr (labOK_none hlab _ (Nat.le_refl _))
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact Or.inl ⟨x, hx, e⟩

/-- **The frame of `+mede`.** -/
theorem medeLS_frm {th : Jmp} {som : Noun} {laz : Lazy LS} {st st' : GenSf TM} {o : Nat} (hlab : LabOK st)
    (hrun : medeLS th som laz st = some (o, st')) :
    Frm laz.ents st st' ∧ o = st.g.bo ∧ st.g.bo < st'.g.bo ∧ HoonMap.get st'.sofp o = Option.none ∧
      KsS st st' := by
  unfold medeLS at hrun
  obtain ⟨o', sA, eE, hrun⟩ := bind_some hrun
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨rfl, hb⟩ := emit_inv eEm
  have tail : SfM (st.g.bo :: laz.ents.map (·.o)) (do
      let s ← (MonadState.get : CMS TM (GenSf TM))
      if s.g.drop then Pure.pure st.g.bo else do
        walkLazyS (medeGateS som) st.g.bo laz
        Pure.pure st.g.bo : CMS TM Nat) :=
    SfM.bind SfM.get fun s => SfM.ite (SfM.pure _)
      (SfM.bind (walkLazyS_sf (medeGateS_sf som) _ laz) fun _ => SfM.pure _)
  have ho : o = st.g.bo := by
    obtain ⟨s, s1, e1, hrun⟩ := bind_some hrun
    by_cases hd : s.g.drop = true
    · rw [if_pos hd] at hrun
      have hrun' : some (st.g.bo, s1) = some (o, st') := hrun
      cases hrun'
      rfl
    · rw [if_neg hd] at hrun
      obtain ⟨u, s2, e2, hrun⟩ := bind_some hrun
      have hrun' : some (st.g.bo, s2) = some (o, st') := hrun
      cases hrun'
      rfl
  obtain ⟨hb2, hs, hks⟩ := tail _ _ _ hrun
  have hb2' : gA.bo ≤ st'.g.bo := hb2
  have hno : HoonMap.get st'.sofp st.g.bo = Option.none := by
    rcases hs st.g.bo with h | ⟨_, h⟩
    · rw [h]; exact labOK_none hlab _ (Nat.le_refl _)
    · exact h
  refine ⟨frm_of_sf hlab (by omega) hs fun lb hm => ?_, ho, by omega, by rw [ho]; exact hno, hks⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact Or.inr (labOK_none hlab _ (Nat.le_refl _))
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact Or.inl ⟨x, hx, e⟩

set_option maxHeartbeats 800000 in
/-- **The frame of `+collapse-lazy-atom`**, where the block of the goal's jump is no soft label. -/
theorem collapse_frm {nex : NextL LS} {st st' : GenSf TM} {a : Option (Nat × Nat)} (hlab : LabOK st)
    (hth : HoonMap.get st.sofp nex.th.there = Option.none)
    (hrun : collapseLazyAtomLS nex st = some (a, st')) : Frm nex.laz.ents st st' ∧ KsS st st' := by
  have triv : ∀ g' : Gen TM, st.g.bo ≤ g'.bo → Frm nex.laz.ents st ({ st with g := g' } : GenSf TM) :=
    fun g' hb => frm_of_sf (L := []) hlab hb (fun _ => Or.inl rfl) (fun lb hm => absurd hm List.not_mem_nil)
  unfold collapseLazyAtomLS at hrun
  by_cases ha : nex.th.args ≠ []
  · rw [if_pos ha] at hrun
    cases hrun
  · rw [if_neg ha] at hrun
    by_cases hn : noneEquivalentL nex.laz = true
    · rw [if_pos hn] at hrun
      have hrun' : some ((Option.none : Option (Nat × Nat)), st) = some (a, st') := hrun
      cases hrun'
      exact ⟨triv st.g (Nat.le_refl _), KsS.refl _⟩
    · rw [if_neg hn] at hrun
      obtain ⟨⟨nedSure, lop⟩, s1, e1, hrun⟩ := bind_some hrun
      obtain ⟨g1, f1, rfl⟩ := liftS_inv e1
      have b1 := (sureRequireLook_reM _ _ _ _ f1).bo
      obtain ⟨u, s2, e2, hrun⟩ := bind_some hrun
      obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
      have b2 : g2.bo = g1.bo := addOps_bo f2
      obtain ⟨⟨r, there⟩, s3, e3, hrun⟩ := bind_some hrun
      obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
      obtain ⟨b3', hthere'⟩ := collapseHead_inv f3
      have b3 : g2.bo ≤ g3.bo := b3'
      have hthere : there = nex.th.there ∨ g2.bo ≤ there := hthere'
      clear b3' hthere'
      obtain ⟨s, s4, e4, hrun⟩ := bind_some hrun
      have e4' : some (({ ({ ({ st with g := g1 } : GenSf TM) with g := g2 } : GenSf TM) with g := g3 } : GenSf TM),
          ({ ({ ({ st with g := g1 } : GenSf TM) with g := g2 } : GenSf TM) with g := g3 } : GenSf TM)) =
          some (s, s4) := e4
      cases e4'
      by_cases hd : g3.drop = true
      · rw [if_pos hd] at hrun
        have hrun' : some (some (r, there),
            ({ ({ ({ st with g := g1 } : GenSf TM) with g := g2 } : GenSf TM) with g := g3 } : GenSf TM)) =
            some (a, st') := hrun
        cases hrun'
        exact ⟨triv g3 (by omega), KsS.refl _⟩
      · rw [if_neg hd] at hrun
        obtain ⟨u2, s5, e5, hrun⟩ := bind_some hrun
        have hrun' : some (some (r, there), s5) = some (a, st') := hrun
        cases hrun'
        obtain ⟨hb5, hs, hks⟩ := walkLazyS_sf (collapseGateS_sf r there) there _ _ _ _ e5
        have hb5' : g3.bo ≤ st'.g.bo := hb5
        refine ⟨frm_of_sf hlab (by omega) hs fun lb hm => ?_, hks⟩
        rcases List.mem_cons.1 hm with rfl | hm
        · rcases hthere with rfl | hge
          · exact Or.inr hth
          · exact Or.inr (labOK_none hlab _ (by omega))
        · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
          exact Or.inl ⟨x, hx, e⟩


/-! ## `+meet` only raises `bo-gen` -/

theorem BoM.fail {α : Type} : BoM ((fun _ => Option.none) : CM TM α) := fun _ _ _ h => by cases h

theorem BoM.oo : BoM (Comp.oo : CM TM Nat) := fun g a g' e => by
  have e' : some (g.bo, ({ g with bo := g.bo + 1 } : Gen TM)) = some (a, g') := e
  cases e'
  exact Nat.le_succ _

theorem BoM.copyTag (frm : Nat) (tos : List Nat) : BoM (Comp.copyTag frm tos : CM TM Unit) := fun g a g' e => by
  unfold Comp.copyTag at e
  split at e
  · cases e
    exact Nat.le_refl _
  · obtain ⟨tag, _, e'⟩ := Option.map_eq_some_iff.1 e
    cases e'
    exact Nat.le_refl _

theorem BoM.insertHop (a o1 o2 : Nat) : BoM (Comp.insertHop a o1 o2 : CM TM Unit) := fun g u g' e => by
  unfold Comp.insertHop at e
  split at e
  · cases e
    exact Nat.le_refl _
  · cases hb : HoonMap.get g.blocks a with
    | none => rw [hb] at e; cases e
    | some b =>
      rw [hb] at e
      simp only [Option.bind_some] at e
      split at e
      · split at e
        · cases e
        · cases e
          exact Nat.le_refl _
      · cases e

theorem BoM.forkNeed (n : Need) (o o0 o1 : Nat) : BoM (Comp.forkNeed n o o0 o1 : CM TM (Need × Need)) :=
  fun g a g' e => by
    obtain ⟨n0, n1⟩ := a
    have := (forkNeed_ord e).2.2
    omega

theorem meetMoves_bo (o : Nat) : ∀ (t l : Need), BoM (meetMoves o l t : CM TM (List Pole)) := by
  intro t
  induction t with
  | none => intro l; cases l <;> exact BoM.pure _
  | both rt th tt _ _ =>
    intro l
    cases l <;> first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
  | this rt =>
    intro l
    cases l with
    | this rl => simp only [meetMoves]; exact BoM.bind (BoM.proxy _ _) fun _ => BoM.pure _
    | none => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | pair _ _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | both _ _ _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | lax _ _ _ _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
  | pair tp tq ihp ihq =>
    intro l
    cases l with
    | pair lp lq =>
      simp only [meetMoves]
      exact BoM.bind (ihp lp) fun _ => BoM.bind (ihq lq) fun _ => BoM.pure _
    | none => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | this _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | both _ _ _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | lax _ _ _ _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
  | lax gt rt th tt ihh iht =>
    intro l
    cases l with
    | this rl => simp only [meetMoves]; exact BoM.bind (BoM.proxy _ _) fun _ => BoM.pure _
    | pair lp lq =>
      simp only [meetMoves]
      exact BoM.bind (ihh lp) fun _ => BoM.bind (iht lq) fun _ => BoM.pure _
    | lax gl rl lh lt =>
      simp only [meetMoves]
      exact BoM.bind (BoM.proxy _ _) fun _ => BoM.bind (BoM.proxy _ _) fun _ => BoM.bind (ihh lh) fun _ =>
        BoM.bind (iht lt) fun _ => BoM.pure _
    | none => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)
    | both _ _ _ => first | exact BoM.fail | (simp only [meetMoves]; exact BoM.fail)

/-- The three arms of `+meet`, by induction on the measure of their definition. -/
theorem meet_bo_all : ∀ n : Nat,
    (∀ (o : Nat) (l t : Need), 3 * Need.lsize l + 2 ≤ n → BoM (meet o l t : CM TM Unit)) ∧
    (∀ (o : Nat) (l : Need) (d : Nat), 3 * Need.lsize l + 1 ≤ n → BoM (wholeInto o l d : CM TM Unit)) ∧
    (∀ (o gl r : Nat) (h tt t : Need), 3 * Need.lsize (Need.lax gl r h tt) ≤ n →
      BoM (meetLax o gl r h tt t : CM TM Unit))
  | 0 => ⟨fun _ _ _ h => by omega, fun _ _ _ h => by omega,
      fun _ _ _ _ _ _ h => by simp only [Need.lsize] at h; omega⟩
  | n + 1 => by
    obtain ⟨ihM, ihW, ihL⟩ := meet_bo_all n
    refine ⟨?_, ?_, ?_⟩
    · intro o l t hn
      rw [meet.eq_def]
      by_cases ht : t = Need.none
      · rw [if_pos ht]; exact BoM.pure _
      rw [if_neg ht]
      by_cases hmv : movable (needToOrd l) (needToOrd t) = true
      · rw [if_pos hmv]
        exact BoM.bind (meetMoves_bo o t l) fun _ => BoM.addOps _ _
      rw [if_neg hmv]
      cases l with
      | none => exact BoM.fail
      | both _ _ _ => exact BoM.fail
      | lax gl r h tt => exact ihL o gl r h tt t (by omega)
      | this r =>
        exact BoM.bind (BoM.proxy _ _) fun _ => BoM.bind (BoM.kernNeed _ _) fun _ => BoM.addOps _ _
      | pair p q =>
        have hp : 3 * Need.lsize p + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        have hq : 3 * Need.lsize q + 2 ≤ n := by simp only [Need.lsize] at hn; omega
        cases t with
        | none => exact (ht rfl).elim
        | this rt => exact ihW o (Need.pair p q) rt (by omega)
        | pair tp tq => exact BoM.bind (ihM o p tp hp) fun _ => ihM o q tq hq
        | both rt th tt =>
          exact BoM.bind (ihW o (Need.pair p q) rt (by omega)) fun _ => BoM.bind (ihM o p th hp) fun _ =>
            ihM o q tt hq
        | lax g r th tt =>
          exact BoM.bind (BoM.addOps _ _) fun _ => BoM.bind (ihM o p th hp) fun _ => ihM o q tt hq
    · intro o l d hn
      cases l with
      | none => rw [wholeInto]; exact BoM.fail
      | both _ _ _ => rw [wholeInto]; exact BoM.fail
      | lax g r h tt => rw [wholeInto]; exact ihL o g r h tt (Need.this d) (by omega)
      | this r => rw [wholeInto]; exact BoM.bind (BoM.proxy _ _) fun _ => BoM.addOps _ _
      | pair p q =>
        rw [wholeInto]
        exact BoM.bind (BoM.ofRe ReM.re) fun h => BoM.bind (BoM.ofRe ReM.re) fun t =>
          BoM.bind (BoM.addOps _ _) fun _ =>
          BoM.bind (ihW o p h (by simp only [Need.lsize] at hn; omega)) fun _ =>
            ihW o q t (by simp only [Need.lsize] at hn; omega)
    · intro o gl r h tt t hn
      rw [meetLax]
      refine BoM.bind BoM.oo fun o0 => BoM.bind BoM.oo fun o1 => BoM.bind BoM.oo fun oin =>
        BoM.bind (BoM.copyTag _ _) fun _ => ?_
      refine BoM.bind (BoM.forkNeed _ _ _ _) fun x => ?_
      obtain ⟨t0, t1⟩ := x
      refine BoM.bind (BoM.proxy _ _) fun p => BoM.bind (BoM.emit _) fun oif =>
        BoM.bind (BoM.insertHop _ _ _) fun _ => ?_
      exact BoM.bind (ihM o0 (Need.this r) t0 (by simp only [Need.lsize] at hn ⊢; omega)) fun _ =>
        ihM o1 (Need.pair h tt) t1 (by simp only [Need.lsize] at hn ⊢; omega)

/-- **`+meet` only raises `bo-gen`.** -/
theorem meet_bo (o : Nat) (l t : Need) : BoM (meet o l t : CM TM Unit) :=
  (meet_bo_all _).1 o l t (Nat.le_refl _)

theorem alloc_bo (lo : NeedOrd) : BoM (needOrdAllocRegs lo : CM TM Need) := fun g a g' e =>
  Nat.le_of_eq (allocRegs_ord lo e).2.symm

theorem copyNeed_bo (l r : Need) (ops : List Pole) : BoM (copyNeed l r ops : CM TM (Need × List Pole)) :=
  fun g a g' h => by
    obtain ⟨a', s', e, ⟨k, _, rfl⟩, _⟩ := Total.copyNeed_keeps l r ops g
    rw [h] at e
    cases e
    exact Nat.le_refl _

/-! ## `+lerf` -/

/-- The gate of `+lerf` only retires the label it is run at. -/
theorem lerfGateS_sf (l : Need) (oLaz : Nat) (sur : Sure LS) : SfM [oLaz] (lerfGateS l oLaz sur : CMS TM Unit) := by
  unfold lerfGateS
  refine SfM.bind (SfM.sofpGet _) fun sof => ?_
  refine SfM.bind (SfM.softLookA _ _) fun _ => ?_
  refine SfM.bind (SfM.lift (BoM.ofRe (sureRequireLook_reM sur))) fun x => ?_
  obtain ⟨t, lop⟩ := x
  dsimp only
  refine SfM.ite ?_ ?_
  · cases sof with
    | none => exact SfM.pure _
    | some sp => exact SfM.softEnd _
  · cases sof with
    | some sp =>
      dsimp only
      refine SfM.ite SfM.crash ?_
      exact SfM.bind (SfM.lift (meetMoves_bo _ _ _)) fun ops => SfM.bind (SfM.lift (BoM.addOps _ _)) fun _ =>
        SfM.softEnd _
    | none =>
      dsimp only
      refine SfM.lift ?_
      exact BoM.bind (BoM.addOps _ _) fun _ => meet_bo _ _ _

set_option maxHeartbeats 800000 in
/-- **The frame of `+lerf`** where it answers a need: the block it makes is below `bo-gen` after and no soft
label.  (Where it answers `~` the state is the state before: `lerfS_none`.) -/
theorem lerfS_frm {nex nx : NextL LS} {q r : Nomm} {st st' : GenSf TM} (hlab : LabOK st)
    (hrun : lerfS nex q r st = some (some nx, st')) :
    Frm nex.laz.ents st st' ∧ nx.th.there < st'.g.bo ∧ HoonMap.get st'.sofp nx.th.there = Option.none ∧
      KsS st st' := by
  unfold lerfS at hrun
  dsimp only at hrun
  obtain ⟨lo, s0, e0, hrun⟩ := bind_some hrun
  obtain ⟨g0, f0, rfl⟩ := liftS_inv e0
  have hg0 := liftO_state f0
  subst hg0
  obtain ⟨ok, s1, e1, hrun⟩ := bind_some hrun
  have hs1 := lazySoftOk_state lo _ _ _ _ e1
  rw [hs1] at hrun
  by_cases hk : (!ok) = true
  · rw [if_pos hk] at hrun
    have hrun' : some ((Option.none : Option (NextL LS)), ({ st with g := st.g } : GenSf TM)) =
        some (some nx, st') := hrun
    cases hrun'
  rw [if_neg hk] at hrun
  obtain ⟨l, s2, e2, hrun⟩ := bind_some hrun
  obtain ⟨g2, f2, rfl⟩ := liftS_inv e2
  have b2 : g2.bo = st.g.bo := (allocRegs_ord lo f2).2
  obtain ⟨o, s3, e3, hrun⟩ := bind_some hrun
  obtain ⟨g3, f3, rfl⟩ := liftS_inv e3
  obtain ⟨rfl, b3'⟩ := emit_inv f3
  have b3 : g3.bo = g2.bo + 1 := b3'
  have rest : SfM (g2.bo :: nex.laz.ents.map (·.o)) (do
      let x ← liftS (copyNeed nex.laz.sure.ned l [])
      liftS (addOps g2.bo x.2)
      Pure.pure (some (⟨⟨⟨x.1, nex.laz.sure.lok⟩, []⟩, jmp0 g2.bo⟩ : NextL LS)) :
        CMS TM (Option (NextL LS))) :=
    SfM.bind (SfM.lift (copyNeed_bo _ _ _)) fun x => SfM.bind (SfM.lift (BoM.addOps _ _)) fun _ => SfM.pure _
  have restInv : ∀ sX : GenSf TM, (do
      let x ← liftS (copyNeed nex.laz.sure.ned l [])
      liftS (addOps g2.bo x.2)
      Pure.pure (some (⟨⟨⟨x.1, nex.laz.sure.lok⟩, []⟩, jmp0 g2.bo⟩ : NextL LS)) :
        CMS TM (Option (NextL LS))) sX = some (some nx, st') → nx.th.there = g2.bo := fun sX h => by
    obtain ⟨x, sc, ec, h⟩ := bind_some h
    obtain ⟨u2, sd, ed, h⟩ := bind_some h
    have h' : some (some (⟨⟨⟨x.1, nex.laz.sure.lok⟩, []⟩, jmp0 g2.bo⟩ : NextL LS), sd) = some (some nx, st') := h
    cases h'
    rfl
  have tail := SfM.bind (L := g2.bo :: nex.laz.ents.map (·.o)) SfM.get fun (s : GenSf TM) =>
    SfM.ite (c := s.g.drop = true) rest
      (SfM.bind (walkLazyS_sf (lerfGateS_sf l) g2.bo ⟨Sure.bunt, nex.laz.ents⟩) fun _ => rest)
  have hnx : nx.th.there = g2.bo := by
    obtain ⟨s, sa, ea, hr⟩ := bind_some hrun
    by_cases hd : s.g.drop = true
    · rw [if_pos hd] at hr
      exact restInv _ hr
    · rw [if_neg hd] at hr
      obtain ⟨u, sb, eb, hr⟩ := bind_some hr
      exact restInv _ hr
  obtain ⟨hb4, hs, hks⟩ := tail _ _ _ hrun
  have hb4' : g3.bo ≤ st'.g.bo := hb4
  have hno : HoonMap.get st'.sofp g2.bo = Option.none := by
    rcases hs g2.bo with h | ⟨_, h⟩
    · rw [h]; exact labOK_none hlab _ (by omega)
    · exact h
  refine ⟨frm_of_sf (s := st) hlab (by omega) hs fun lb hm => ?_, by rw [hnx]; omega, by rw [hnx]; exact hno, hks⟩
  rcases List.mem_cons.1 hm with e | hm
  · rw [e]; exact Or.inr (labOK_none hlab _ (by omega))
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact Or.inl ⟨x, hx, e⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms meet_bo
open Formalization.SkaModel.RunSpec.Drv in
#print axioms lerfS_frm
open Formalization.SkaModel.RunSpec.Drv in
#print axioms kerfS_frm
open Formalization.SkaModel.RunSpec.Drv in
#print axioms medeLS_frm
open Formalization.SkaModel.RunSpec.Drv in
#print axioms collapse_frm
