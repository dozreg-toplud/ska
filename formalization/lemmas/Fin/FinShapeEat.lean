import lemmas.Fin.FinShapeOwn
import lemmas.Fin.FinKeep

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

/-- A step of `CMS` that does not lower `bo-gen` and changes `sofp.gen` only by retiring labels of `L`. -/
def SfM {α : Type} (L : List Nat) (m : CMS TM α) : Prop :=
  ∀ s a s', m s = some (a, s') → s.g.bo ≤ s'.g.bo ∧
    ∀ lb, HoonMap.get s'.sofp lb = HoonMap.get s.sofp lb ∨ (lb ∈ L ∧ HoonMap.get s'.sofp lb = Option.none)

theorem SfM.pure {α : Type} {L : List Nat} (a : α) : SfM L (Pure.pure a : CMS TM α) := fun s b s' h => by
  have h' : some (a, s) = some (b, s') := h
  cases h'
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl⟩

theorem SfM.bind {α β : Type} {L : List Nat} {m : CMS TM α} {f : α → CMS TM β} (hm : SfM L m)
    (hf : ∀ a, SfM L (f a)) : SfM L (m >>= f) := fun s b s' h => by
  obtain ⟨a, s1, e1, e2⟩ := bind_some h
  obtain ⟨b1, k1⟩ := hm s a s1 e1
  obtain ⟨b2, k2⟩ := hf a s1 b s' e2
  refine ⟨Nat.le_trans b1 b2, fun lb => ?_⟩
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
  obtain ⟨b, k⟩ := h s a s' e
  refine ⟨b, fun lb => ?_⟩
  rcases k lb with h1 | ⟨m1, h1⟩
  · exact Or.inl h1
  · exact Or.inr ⟨hL lb m1, h1⟩

theorem SfM.lift {α : Type} {L : List Nat} {m : CM TM α} (h : BoM m) : SfM L (liftS m) := fun s a s' e => by
  obtain ⟨g1, e1, rfl⟩ := liftS_inv e
  exact ⟨h s.g a g1 e1, fun _ => Or.inl rfl⟩

theorem SfM.ofKe {α : Type} {L : List Nat} {m : CMS TM α} (h : KeM m) : SfM L m := fun s a s' e => by
  have k := h s a s' e
  exact ⟨Nat.le_of_eq k.bo.symm, fun _ => Or.inl (by rw [k.sofp])⟩

theorem SfM.get {L : List Nat} : SfM L (MonadState.get : CMS TM (GenSf TM)) := fun s a s' h => by
  have h' : some (s, s) = some (a, s') := h
  cases h'
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl⟩

theorem SfM.sofpGet {L : List Nat} (l : Nat) : SfM L (sofpGet l : CMS TM (Option SoftPart)) := fun s a s' h => by
  have h' : some (HoonMap.get s.sofp l, s) = some (a, s') := h
  cases h'
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl⟩

theorem SfM.softHead {L : List Nat} (o : Nat) : SfM L (softHead o : CMS TM Nat) := fun s a s' h => by
  obtain ⟨c, _, e⟩ := Option.map_eq_some_iff.1 h
  cases e
  exact ⟨Nat.le_refl _, fun _ => Or.inl rfl⟩

theorem SfM.softEnd (l : Nat) : SfM [l] (softEnd l : CMS TM Unit) := fun s a s' h => by
  have h' : some ((), ({ s with sofp := HoonMap.del s.sofp l } : GenSf TM)) = some (a, s') := h
  cases h'
  refine ⟨Nat.le_refl _, fun lb => ?_⟩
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
    Frm nex.laz.ents st st' ∧ o = st.g.bo ∧ st.g.bo < st'.g.bo ∧ HoonMap.get st'.sofp o = Option.none := by
  unfold kerfS at hrun
  obtain ⟨o', sA, eE, hrun⟩ := bind_some hrun
  obtain ⟨gA, eEm, rfl⟩ := liftS_inv eE
  obtain ⟨r', sB, eK, hrun⟩ := bind_some hrun
  have hrun' : some ((o', r'), sB) = some ((o, r), st') := hrun
  cases hrun'
  obtain ⟨rfl, hb⟩ := emit_inv eEm
  obtain ⟨hb2, hs⟩ := kernS_sf _ _ _ _ _ eK
  have hb2' : gA.bo ≤ st'.g.bo := hb2
  have hno : HoonMap.get st'.sofp st.g.bo = Option.none := by
    rcases hs st.g.bo with h | ⟨_, h⟩
    · rw [h]; exact labOK_none hlab _ (Nat.le_refl _)
    · exact h
  refine ⟨frm_of_sf hlab (by omega) hs fun lb hm => ?_, rfl, by omega, hno⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact Or.inr (labOK_none hlab _ (Nat.le_refl _))
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact Or.inl ⟨x, hx, e⟩

/-- **The frame of `+mede`.** -/
theorem medeLS_frm {th : Jmp} {som : Noun} {laz : Lazy LS} {st st' : GenSf TM} {o : Nat} (hlab : LabOK st)
    (hrun : medeLS th som laz st = some (o, st')) :
    Frm laz.ents st st' ∧ o = st.g.bo ∧ st.g.bo < st'.g.bo ∧ HoonMap.get st'.sofp o = Option.none := by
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
  obtain ⟨hb2, hs⟩ := tail _ _ _ hrun
  have hb2' : gA.bo ≤ st'.g.bo := hb2
  have hno : HoonMap.get st'.sofp st.g.bo = Option.none := by
    rcases hs st.g.bo with h | ⟨_, h⟩
    · rw [h]; exact labOK_none hlab _ (Nat.le_refl _)
    · exact h
  refine ⟨frm_of_sf hlab (by omega) hs fun lb hm => ?_, ho, by omega, by rw [ho]; exact hno⟩
  rcases List.mem_cons.1 hm with rfl | hm
  · exact Or.inr (labOK_none hlab _ (Nat.le_refl _))
  · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
    exact Or.inl ⟨x, hx, e⟩

set_option maxHeartbeats 800000 in
/-- **The frame of `+collapse-lazy-atom`**, where the block of the goal's jump is no soft label. -/
theorem collapse_frm {nex : NextL LS} {st st' : GenSf TM} {a : Option (Nat × Nat)} (hlab : LabOK st)
    (hth : HoonMap.get st.sofp nex.th.there = Option.none)
    (hrun : collapseLazyAtomLS nex st = some (a, st')) : Frm nex.laz.ents st st' := by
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
      exact triv st.g (Nat.le_refl _)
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
        exact triv g3 (by omega)
      · rw [if_neg hd] at hrun
        obtain ⟨u2, s5, e5, hrun⟩ := bind_some hrun
        have hrun' : some (some (r, there), s5) = some (a, st') := hrun
        cases hrun'
        obtain ⟨hb5, hs⟩ := walkLazyS_sf (collapseGateS_sf r there) there _ _ _ _ e5
        have hb5' : g3.bo ≤ st'.g.bo := hb5
        refine frm_of_sf hlab (by omega) hs fun lb hm => ?_
        rcases List.mem_cons.1 hm with rfl | hm
        · rcases hthere with rfl | hge
          · exact Or.inr hth
          · exact Or.inr (labOK_none hlab _ (by omega))
        · obtain ⟨x, hx, e⟩ := List.mem_map.1 hm
          exact Or.inl ⟨x, hx, e⟩

end Drv
end Formalization.SkaModel.RunSpec

open Formalization.SkaModel.RunSpec.Drv in
#print axioms kerfS_frm
open Formalization.SkaModel.RunSpec.Drv in
#print axioms medeLS_frm
open Formalization.SkaModel.RunSpec.Drv in
#print axioms collapse_frm
