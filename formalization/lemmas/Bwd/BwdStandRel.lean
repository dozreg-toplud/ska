import lemmas.Bwd.BwdBlurTone
import lemmas.Bwd.BwdMackNode
import lemmas.Bwd.BwdNeedDetS
import lemmas.Bwd.BwdMinkStop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `ToneRel` backward: the relation of the simulation and the instance of the class (track BWD, run seven)

The backward clause of this track ended in the coarse likeness (`blur`); the contract asks `ToneRel`.  This file
has the two pieces that carry `ToneRel` through the chain of `BwdLiftContract.lean`.

## A STATEMENT THAT IS FALSE (do not state it again)

The plan of the rework (report of track BWD, section 19.4) had as its key lemma

    FrameRel lib N f m → standT lib N f = standT lib N m

("a frame that stands for a frame of `+mink` is alike to it under `standT`") at the table `N := ν st` of a state
of the contract's oracle.  IT IS FALSE THERE.  `standT lib N f` is the SET of the frames `f` stands for.  The case
`meaf` needs: any two traps that fit the bell `a`, have its formula as their head and split alike by the need
`N a false` have the same `+mack` ((M), `hotMack`).  That is a fact of a bell OF THE CODE TABLE at the need the
analysis gave it.  But `ContractBwd` quantifies over every oracle (`σ Inv ν O`) with `N ≤ ν st` only: `ν st` may
give a bell `a` OUTSIDE the code a need (say `%none`, no argument) under which two traps `[a.fol t1]`, `[a.fol
t2]` of different `+mack` split alike.  The entry frame `[%meaf a ~]` then stands for `[%mean [a.fol t1]]` and for
`[%mean [a.fol t2]]`, and its set is not the set of either.  (The contract is not at risk: such a frame is only
passed through from the entry trace.)  So no likeness under `standT` / `standO` at the table of an oracle state
can be derived from `ToneRel` there.  What replaces it:

* **The relation of the simulation** (`StandsFor`, the `T` of `OracleSimES`): the answer of the contract's
  oracle stands, AT THE TABLE OF THE STATE BEHIND THE ANSWER, for every tone that the answer of the reference
  stands for at the table `N0` of the entry.  It is not an equivalence and it asks nothing of a frame that is
  passed through.  `toneSimS_standsFor`; at an answer: `standsFor_of_toneRel` (an indirect call),
  `standsFor_call` (a call: `OracleBwd.call` at EVERY trace the code trace stands for, which is why (NEED-DET) is
  not needed there).
* **The instance of the class** (`blurStandH`): a HYBRID.  A frame is `Tame` when it is alike under `standT` to a
  frame with a stop tag (it stands for exactly the frames of one class).  A tame frame is read as before (its
  set; as a frame of an outcome: a member of the set, `standO`); ANY OTHER FRAME IS READ AS ITSELF.  The four
  laws need no input.  The read-off has no condition on the table: `standHO_stands`: two frames alike as frames
  of an outcome stand for the same frames; `toneRel_of_alike`: so a tone alike to one that stands for `r` stands
  for `r`.
* `alike_of_toneSame`: two tones that are `ToneSame` are alike at the instance (so `NeedDetS` gives the oracle of
  the converse its clauses at this instance).
* `mink_app`: `+mink` from the trace `t` is `+mink` from the empty trace with `t` under the crash.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

variable {lib : Lib} {N : Needs}

/-! ## 1. Frames: targets, composition -/

/-- A frame that some frame stands for has a stop tag. -/
theorem frameRel_target_stop {f e : Frame} (h : FrameRel lib N f e) : stopTag e.1 = true := by
  cases h with
  | same hs => exact hs
  | meaf _ _ _ _ _ _ => rfl
  | meac _ => rfl
  | mear _ => rfl

/-- A frame with a stop tag stands for itself. -/
theorem frameRel_self {g : Frame} (hs : stopTag g.1 = true) : FrameRel lib N g g :=
  (FrameRel.same hs : FrameRel lib N (g.1, g.2) (g.1, g.2))

/-- **Composition**: what stands for a frame stands for all that frame stands for (the second at any table: a
frame that is stood for has a stop tag, and such a frame stands for a frame by `same` or `mear` only). -/
theorem frameRel_fwd {N' : Needs} {f g m : Frame} (h1 : FrameRel lib N' f g) (h2 : FrameRel lib N g m) :
    FrameRel lib N' f m := by
  have hs := frameRel_target_stop h1
  cases h2 with
  | same _ => exact h1
  | meaf _ _ _ _ _ _ => exact absurd (show stopTag Tag.meaf = true from hs) (by decide)
  | meac _ => exact absurd (show stopTag Tag.meac = true from hs) (by decide)
  | mear hm => exact h1.same_right (FrameSame.mean hm)

/-- Between frames with stop tags the relation is symmetric. -/
theorem frameRel_symm_stop {f g : Frame} (h : FrameRel lib N f g) (hs : stopTag f.1 = true) :
    FrameRel lib N g f := by
  cases h with
  | same hs' => exact FrameRel.same hs'
  | meaf _ _ _ _ _ _ => exact absurd (show stopTag Tag.meaf = true from hs) (by decide)
  | meac _ => exact absurd (show stopTag Tag.meac = true from hs) (by decide)
  | mear hm => exact FrameRel.mear hm.symm

/-- The frames a trace stands for stand for themselves. -/
theorem forall2_target_self {N' : Needs} : ∀ {t tm : Trace}, Forall2 (FrameRel lib N) t tm →
    Forall2 (FrameRel lib N') tm tm
  | _, _, Forall2.nil => Forall2.nil
  | _, _, Forall2.cons h1 h2 => Forall2.cons (frameRel_self (frameRel_target_stop h1)) (forall2_target_self h2)

/-- **Composition on tones.** -/
theorem toneRel_fwd {N' : Needs} {a b r : Tone} (h1 : ToneRel lib N' a b) (h2 : ToneRel lib N b r) :
    ToneRel lib N' a r := by
  cases h1 with
  | zero p => cases h2; exact ToneRel.zero p
  | one p => cases h2; exact ToneRel.one p
  | two hl =>
    cases h2 with
    | two hl' =>
      exact ToneRel.two (Forall2.trans' (R := FrameRel lib N') (S := FrameRel lib N) (U := FrameRel lib N')
        (fun _ _ _ x y => frameRel_fwd x y) hl hl')

/-! ## 2. The hybrid instance -/

/-- A frame that is alike, as a frame of a trace register under `standT`, to a frame with a stop tag: it stands
for exactly the frames that frame stands for. -/
def Tame (lib : Lib) (N : Needs) (f : Frame) : Prop :=
  ∃ m : Frame, stopTag m.1 = true ∧ standT lib N f = standT lib N m

theorem Tame.of_stop {f : Frame} (hs : stopTag f.1 = true) : Tame lib N f := ⟨f, hs, rfl⟩

theorem tame_congr {f g : Frame} (h : standT lib N f = standT lib N g) : Tame lib N f ↔ Tame lib N g :=
  ⟨fun ⟨m, hs, e⟩ => ⟨m, hs, h.symm.trans e⟩, fun ⟨m, hs, e⟩ => ⟨m, hs, h.trans e⟩⟩

/-- **What the law reads of a frame of a trace register, at the hybrid instance**: `standT`, and the frame
itself unless it is tame. -/
noncomputable def standH (lib : Lib) (N : Needs) (f : Frame) : ((Frame → Prop) × Frame) × Option Frame :=
  open Classical in (standT lib N f, if Tame lib N f then none else some f)

/-- **What the law says of a frame of an outcome, at the hybrid instance**: a frame of `+mink` that it stands
for (`standO`) when it is tame, else the frame itself. -/
noncomputable def standHO (lib : Lib) (N : Needs) (f : Frame) : Frame :=
  open Classical in if Tame lib N f then standO lib N f else f

theorem standH_fst {f g : Frame} (h : standH lib N f = standH lib N g) : standT lib N f = standT lib N g :=
  congrArg Prod.fst h

/-- **Law `law`.** -/
theorem standH_law (a b : Frame) (h : standH lib N a = standH lib N b) : standHO lib N a = standHO lib N b := by
  have h1 := standH_fst h
  have h2 : (standH lib N a).2 = (standH lib N b).2 := congrArg Prod.snd h
  unfold standHO
  by_cases ta : Tame lib N a
  · have tb := (tame_congr h1).1 ta
    rw [if_pos ta, if_pos tb]
    exact standO_law a b h1
  · have tb : ¬ Tame lib N b := fun tb => ta ((tame_congr h1).2 tb)
    simp only [standH, if_neg ta, if_neg tb] at h2
    rw [if_neg ta, if_neg tb]
    exact Option.some.inj h2

theorem standH_T : ∀ {t t' : Trace}, t.map (standH lib N) = t'.map (standH lib N) →
    t.map (standT lib N) = t'.map (standT lib N)
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: t, b :: t', h => by
    simp only [List.map_cons, List.cons.injEq] at h ⊢
    exact ⟨standH_fst h.1, standH_T h.2⟩

/-- **The hybrid instance of the class**, at the traces that stand. -/
theorem blurStandH (lib : Lib) (N : Needs) : BlurAt (standH lib N) (standHO lib N) (Stands lib N) :=
  ⟨standH_law, fun _ _ _ ht h => Stands.push_stop ht h, fun _ _ h => standT_same (standH_T h),
   fun _ _ h => Stands.tail h⟩

/-- A frame alike under `standT` to a frame with a stop tag is alike to it at the hybrid instance: the form of
the three node facts. -/
theorem standH_of_standT {f m : Frame} (hs : stopTag m.1 = true) (h : standT lib N f = standT lib N m) :
    standH lib N f = standH lib N m := by
  unfold standH
  rw [if_pos ⟨m, hs, h⟩, if_pos ⟨m, hs, rfl⟩, h]

/-! ## 3. The read-off -/

/-- **Two frames alike as frames of an outcome stand for the same frames** (one direction is all that is
read). -/
theorem standHO_stands {f g m : Frame} (h : standHO lib N f = standHO lib N g) (hg : FrameRel lib N g m) :
    FrameRel lib N f m := by
  have picked : ∀ {x : Frame}, Tame lib N x → FrameRel lib N x (standO lib N x) := by
    rintro x ⟨m1, hs1, e1⟩
    exact pickFrame_spec ⟨m1, ((standT_iff.1 e1).1 _).2 (frameRel_self hs1)⟩
  unfold standHO at h
  by_cases tg : Tame lib N g
  · rw [if_pos tg] at h
    have hge := picked tg
    obtain ⟨m0, hs0, e0⟩ := tg
    have hgm0 : ∀ x, FrameRel lib N g x ↔ FrameRel lib N m0 x := (standT_iff.1 e0).1
    have hem0 : FrameRel lib N (standO lib N g) m0 := frameRel_symm_stop ((hgm0 _).1 hge) hs0
    have hem : FrameRel lib N (standO lib N g) m := frameRel_fwd hem0 ((hgm0 _).1 hg)
    by_cases tf : Tame lib N f
    · rw [if_pos tf] at h
      have hfe := picked tf
      rw [h] at hfe
      exact frameRel_fwd hfe hem
    · rw [if_neg tf] at h
      rw [h]
      exact hem
  · rw [if_neg tg] at h
    by_cases tf : Tame lib N f
    · rw [if_pos tf] at h
      have hfe := picked tf
      rw [h] at hfe
      exact absurd (Tame.of_stop (frameRel_target_stop hfe)) tg
    · rw [if_neg tf] at h
      rw [h]
      exact hg

/-- The read-off on traces. -/
theorem standHO_standsT : ∀ {t t' tm : Trace}, t.map (standHO lib N) = t'.map (standHO lib N) →
    Forall2 (FrameRel lib N) t' tm → Forall2 (FrameRel lib N) t tm
  | [], [], _, _, h => h
  | [], _ :: _, _, h, _ => by cases h
  | _ :: _, [], _, h, _ => by cases h
  | a :: t, b :: t', _, h, Forall2.cons h1 h2 => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact Forall2.cons (standHO_stands h.1 h1) (standHO_standsT h.2 h2)

/-- **The read-off on tones: a tone alike, at the hybrid instance, to a tone that stands for `r` stands for
`r`.** -/
theorem toneRel_of_alike {a b r : Tone}
    (h : blurO (standHO lib N) (some a) = blurO (standHO lib N) (some b)) (hr : ToneRel lib N b r) :
    ToneRel lib N a r := by
  cases hr with
  | zero p =>
    cases a with
    | zero q => have e : (some (Tone.zero q) : Option Tone) = some (Tone.zero p) := h; cases e; exact ToneRel.zero p
    | one q => have e : (some (Tone.one q) : Option Tone) = some (Tone.zero p) := h; cases e
    | two t => have e : (some (Tone.two (t.map (standHO lib N))) : Option Tone) = some (Tone.zero p) := h; cases e
  | one p =>
    cases a with
    | zero q => have e : (some (Tone.zero q) : Option Tone) = some (Tone.one p) := h; cases e
    | one q => have e : (some (Tone.one q) : Option Tone) = some (Tone.one p) := h; cases e; exact ToneRel.one p
    | two t => have e : (some (Tone.two (t.map (standHO lib N))) : Option Tone) = some (Tone.one p) := h; cases e
  | @two ti tm hl =>
    cases a with
    | zero q => have e : (some (Tone.zero q) : Option Tone) = some (Tone.two (ti.map (standHO lib N))) := h; cases e
    | one q => have e : (some (Tone.one q) : Option Tone) = some (Tone.two (ti.map (standHO lib N))) := h; cases e
    | two t =>
      have e : (some (Tone.two (t.map (standHO lib N))) : Option Tone) =
          some (Tone.two (ti.map (standHO lib N))) := h
      injection e with e
      injection e with e
      exact ToneRel.two (standHO_standsT e hl)

/-! ## 4. `ToneSame` is alike at the instance -/

theorem standH_of_same {f g : Frame} (h : FrameSame lib f g) : standH lib N f = standH lib N g := by
  cases h with
  | refl => rfl
  | mean hm => exact standH_of_standT rfl (standT_cold hm)

theorem map_of_forall2 {α β : Type} {φ : α → β} : ∀ {l l' : List α}, Forall2 (fun a b => φ a = φ b) l l' →
    l.map φ = l'.map φ
  | _, _, Forall2.nil => rfl
  | _, _, Forall2.cons h1 h2 => by rw [List.map_cons, List.map_cons, h1, map_of_forall2 h2]

/-- Two traces that are `FrameSame` frame by frame are alike as trace registers at the hybrid instance. -/
theorem standH_of_sameT {t t' : Trace} (h : Forall2 (FrameSame lib) t t') :
    t.map (standH lib N) = t'.map (standH lib N) :=
  map_of_forall2 (h.imp fun _ _ => standH_of_same)

/-- **Two tones that are `ToneSame` are alike as outcomes at the hybrid instance.** -/
theorem alike_of_toneSame {r' r : Tone} (h : ToneSame lib r' r) :
    blurO (standHO lib N) (some r') = blurO (standHO lib N) (some r) := by
  cases h with
  | refl => rfl
  | two hl =>
    show some (Tone.two _) = some (Tone.two _)
    rw [BlurAt.lawT (blurStandH lib N) (standH_of_sameT hl)]

/-! ## 5. The relation of the simulation -/

section
variable {τ : Type}

/-- **The relation of the simulation, indexed by the state behind the answer**: `a` (the answer of the
contract's oracle, or the outcome of the run under it) and `b` (the answer of the reference, or the outcome of
the run under the oracle of the converse) are of one kind, equal unless both are crashes; and `a` stands, at the
table of the state, for every tone that `b` stands for at the table `N0` of the entry. -/
def StandsFor (lib : Lib) (N0 : Needs) (ν : τ → Needs) (s : τ) (a b : Tone) : Prop :=
  (match a, b with
    | Tone.two _, Tone.two _ => True
    | a, b => a = b) ∧
  (N0 ≤ ν s → ∀ r, ToneRel lib N0 b r → ToneRel lib (ν s) a r)

/-- **It is a relation the simulation takes.** -/
theorem toneSimS_standsFor (lib : Lib) (N0 : Needs) (ν : τ → Needs) : ToneSimS (StandsFor lib N0 ν) where
  refl := by
    intro s a
    refine ⟨?_, fun hN r hr => hr.mono hN⟩
    cases a <;> first | rfl | trivial
  zero := by
    intro s p b h
    cases b with
    | zero q => exact (h.1 : Tone.zero p = Tone.zero q).symm
    | one q => exact absurd (h.1 : Tone.zero p = Tone.one q) (by intro e; cases e)
    | two t => exact absurd (h.1 : Tone.zero p = Tone.two t) (by intro e; cases e)
  nz := by
    intro s a p h
    cases a with
    | zero q => exact (h.1 : Tone.zero q = Tone.zero p)
    | one q => exact absurd (h.1 : Tone.one q = Tone.zero p) (by intro e; cases e)
    | two t => exact absurd (h.1 : Tone.two t = Tone.zero p) (by intro e; cases e)
  app := by
    intro s t a b h
    cases a with
    | zero p =>
      cases b with
      | zero q => exact h
      | one q => exact absurd (h.1 : Tone.zero p = Tone.one q) (by intro e; cases e)
      | two u => exact absurd (h.1 : Tone.zero p = Tone.two u) (by intro e; cases e)
    | one p =>
      cases b with
      | zero q => exact absurd (h.1 : Tone.one p = Tone.zero q) (by intro e; cases e)
      | one q => exact h
      | two u => exact absurd (h.1 : Tone.one p = Tone.two u) (by intro e; cases e)
    | two x =>
      cases b with
      | zero q => exact absurd (h.1 : Tone.two x = Tone.zero q) (by intro e; cases e)
      | one q => exact absurd (h.1 : Tone.two x = Tone.one q) (by intro e; cases e)
      | two y =>
        refine ⟨trivial, fun hN r hr => ?_⟩
        have hr' : ToneRel lib N0 (Tone.two (y ++ t)) r := hr
        cases hr' with
        | @two _ tm hl =>
          have h1 := Forall2.take y.length hl
          have h2 := Forall2.drop y.length hl
          rw [List.take_left'  rfl] at h1
          rw [List.drop_left' rfl] at h2
          have h3 := h.2 hN _ (ToneRel.two h1)
          cases h3 with
          | two h3 =>
            have h4 := Forall2.append h3 (h2.imp fun _ _ => FrameRel.mono hN)
            rw [List.take_append_drop] at h4
            exact ToneRel.two h4

/-- At an answer that stands for the answer of the reference (an indirect call). -/
theorem standsFor_of_toneRel {N0 : Needs} {ν : τ → Needs} {s : τ} {a b : Tone} (h : ToneRel lib (ν s) a b) :
    StandsFor lib N0 ν s a b := by
  refine ⟨?_, fun _ r hr => toneRel_fwd h hr⟩
  cases h <;> first | rfl | trivial

/-- **At the answer of a call**: the reference from the code trace `t` returns `rr.app t` (`rr` its outcome
from the empty trace), and the answer of the contract's oracle stands for `rr.app tmc` at EVERY trace `tmc` of
`+mink` that `t` stands for at `N0`. -/
theorem standsFor_call {N0 : Needs} {ν : τ → Needs} {s : τ} {ton rr : Tone} {t : Trace}
    (hst : Stands lib N0 t)
    (hall : ∀ tmc, Forall2 (FrameRel lib N0) t tmc → ToneRel lib (ν s) ton (rr.app tmc)) :
    StandsFor lib N0 ν s ton (rr.app t) := by
  obtain ⟨tm0, htm0⟩ := hst
  cases rr with
  | zero p => exact standsFor_of_toneRel (hall tm0 htm0)
  | one p => exact standsFor_of_toneRel (hall tm0 htm0)
  | two q =>
    constructor
    · have h0 : ToneRel lib (ν s) ton (Tone.two (q ++ tm0)) := hall tm0 htm0
      cases h0
      trivial
    · intro _ r hr
      have hr' : ToneRel lib N0 (Tone.two (q ++ t)) r := hr
      cases hr' with
      | @two _ tm hl =>
        have h1 := Forall2.take q.length hl
        have h2 := Forall2.drop q.length hl
        rw [List.take_left' rfl] at h1
        rw [List.drop_left' rfl] at h2
        have h0 : ToneRel lib (ν s) ton (Tone.two (q ++ tm.drop q.length)) := hall _ h2
        have h3 : Forall2 (FrameRel lib N0) (q ++ tm.drop q.length) (tm.take q.length ++ tm.drop q.length) :=
          Forall2.append h1 (forall2_target_self h2)
        rw [List.take_append_drop] at h3
        exact toneRel_fwd h0 (ToneRel.two h3)

end

/-! ## 6. `+mink` from a trace -/

/-- **`+mink` from the trace `t` is `+mink` from the empty trace, with `t` under the crash.** -/
theorem mink_app {gul : Noun} {t : Trace} {s f : Noun} {r : Tone} :
    Mink lib gul t s f r ↔ ∃ r0, Mink lib gul [] s f r0 ∧ r = r0.app t := by
  constructor
  · rintro ⟨n, hn⟩
    rw [minkF_trace] at hn
    obtain ⟨r0, h0, e⟩ := Option.map_eq_some_iff.1 hn
    exact ⟨r0, ⟨n, h0⟩, e.symm⟩
  · rintro ⟨r0, ⟨n, h0⟩, e⟩
    refine ⟨n, ?_⟩
    rw [minkF_trace, h0, e]
    rfl

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.blurStandH
#print axioms Formalization.SkaModel.RunSpec.standHO_stands
#print axioms Formalization.SkaModel.RunSpec.toneRel_of_alike
#print axioms Formalization.SkaModel.RunSpec.alike_of_toneSame
#print axioms Formalization.SkaModel.RunSpec.toneSimS_standsFor
#print axioms Formalization.SkaModel.RunSpec.standsFor_call
#print axioms Formalization.SkaModel.RunSpec.mink_app
