import proofs.Sound.Workers.FrameMap
namespace Formalization.SkaModel.Worker
open Nock Opt Comp
set_option autoImplicit false
variable {Map : Type → Type} [HoonMap Map] {bl : Map Blob} {ks : List Nat}
open RunSpec
variable {l : Masks} {N M K : Needs} {lib : Lib} {τ : Type} {ν : τ → Needs} {st : τ}
  {a b r : Tone} {t tm : Trace} {F : Frame → Frame}

theorem onTone_wrap (l : Masks) (a : Tone) : onTone (projectFrame l) (onTone wrap a) = a := by
  cases a <;> simp [onTone,(project_ok l).trace]

/-- The outcome of a run using the pulled-back oracle, projected to
the caller's representation, stands for all reference outcomes that
the source run stands for. -/
def Carries (lib : Lib) (l : Masks) (N : Needs) (ν : τ → Needs) (s : τ) (a b : Tone) : Prop :=
  (match a, b with
   | Tone.two _, Tone.two _ => True
   | a, b => a = b) ∧
  (Pushes lib (projectFrame l) N (ν s) → ∀ r, ToneRel lib N b r →
    ToneRel lib (ν s) (onTone (projectFrame l) a) r)

theorem carries_sim (lib : Lib) (l : Masks) (N : Needs) (ν : τ → Needs) :
    ToneSimS (Carries lib l N ν) where
  refl _ a := ⟨by cases a <;> first | rfl | trivial,fun hp _ hr => hp.tone hr⟩
  zero := by
    rintro s p b ⟨e,_⟩
    cases b <;> exact Eq.symm e
  nz := by
    rintro s a p ⟨e,_⟩
    cases a <;> exact e
  app := by
    intro s t a b h
    have e := h.1
    cases a <;> cases b <;> first | exact h | cases e
    rename_i x y
    refine ⟨trivial,fun hp r hr => ?_⟩
    change ToneRel lib N (.two (y ++ t)) r at hr
    cases hr with
    | two hl =>
      have h1 := Forall2.take y.length hl
      have h2 := Forall2.drop y.length hl
      rw [List.take_left' rfl] at h1
      rw [List.drop_left' rfl] at h2
      have h3 := h.2 hp _ (ToneRel.two h1)
      cases h3 with
      | two h3 =>
        have h4 := Forall2.append h3 (hp.trace h2)
        rw [List.take_append_drop,← List.map_append] at h4
        exact .two h4

theorem carries_rel (h : ToneRel lib (ν st) a b) :
    Carries lib l N ν st (onTone wrap a) b := by
  refine ⟨?_,fun _ r hr => ?_⟩
  · cases h <;> first | rfl | trivial
  · rw [onTone_wrap]; exact toneRel_fwd h hr

theorem carries_call {rr : Tone} (hst : Stands lib N t)
    (hall : ∀ tm, Forall2 (FrameRel lib N) t tm → ToneRel lib (ν st) a (rr.app tm)) :
    Carries lib l N ν st (onTone wrap a) (rr.app t) := by
  obtain ⟨tm0,htm0⟩ := hst
  cases rr with
  | zero | one => exact carries_rel (hall tm0 htm0)
  | two q =>
    constructor
    · have h0 : ToneRel lib (ν st) a (.two (q ++ tm0)) := hall tm0 htm0
      cases h0; trivial
    · intro _ r hr
      rw [onTone_wrap]
      change ToneRel lib N (.two (q ++ t)) r at hr
      cases hr with
      | @two _ tm hl =>
        have h1 := Forall2.take q.length hl
        have h2 := Forall2.drop q.length hl
        rw [List.take_left' rfl] at h1
        rw [List.drop_left' rfl] at h2
        have h3 := Forall2.append h1 (forall2_target_self h2)
        rw [List.take_append_drop] at h3
        exact toneRel_fwd (hall _ h2) (.two h3)

structure Boundary (l : Masks) (N M : Needs) (code : Bell → Option Nomm)
    (need : Bell → Option NeedOrd) : Prop where
  table : CutTable l N M
  args : ∀ b nd, need b = some nd → N b false = some nd
  mono : ∀ b nm, code b = some nm → ∃ nd, N b true = some nd

variable {code : Bell → Option Nomm} {need : Bell → Option NeedOrd}

theorem Boundary.argsFor_call (h : Boundary l N M code need) (hle : M ≤ K)
    {bell : Bell} {mode : Bool} {x : Noun} {vs : List Noun} (ha : argsFor N bell mode x = some vs) :
    argsFor K bell mode x = some (projected l bell mode vs) := by
  have eq := h.table bell mode x
  rw [ha,Option.map_some] at eq
  obtain ⟨nd,hn,hx⟩ := Option.bind_eq_some_iff.mp eq
  unfold argsFor
  rw [hle _ _ _ hn,Option.bind_some]
  exact hx

theorem Boundary.frames (h : Boundary l N M code need) (hle : M ≤ K) :
    Pushes lib (projectFrame l) N K :=
  fun _ _ e => FrameRel.mono hle (h.table.push e)
