import lemmas.Ska.OptMiddleAgr
import lemmas.Ska.RawInvOut
import lemmas.Ska.RawInvCLIJ
import lemmas.Ska.DefFirstRunSoft
import lemmas.Ska.DownParVSteps
import lemmas.Ska.CompFrame

/-! # The plain code's frame from liveness (track S12, README Gaps 38)

Two programs that hold the same blocks `bl` at the labels below `bo`, where every jump of `bl`
stays, run alike from a label `o` below `bo` on registers that agree on the registers live at `o`
(`Raw.Live bl o`): `goJ_live`.  The proof is a lock-step simulation on the paths of `execBlob`
(`Path.Step`, `run_iff_path`), with the relation `LiveCfg` (the same position; at a block's entry
the registers agree on what is live there and the arguments pass the same units, inside a block
on what is live at that point, `LiveAt`).  An op is the one place where the registers that agree
grow: its sources agree, so after a step its destination agrees too (`execPole_agrR`; the
destination need not agree before, unlike `Opt.execPole_agr`).

`PlainFrame` (`Glue/SoftContractFallState.lean`) is then a theorem of three static facts of the
state, `PlainLive`: the entry below `bo`, `JmpLt`, and every register live at the entry in the
unproxied blocks a register of the code's need (`plainFrame_of`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path Raw Comp

section Frame
variable {Map : Type → Type} [HoonMap Map] {σ : Type}

/-! ## An op on registers that agree on its sources -/

/-- (track S12) **Two runs of an op that end alike**: both crash, or both give the same tone, trace
and state, and after a step (`%0`) registers that agree on `T`. -/
def StepAg (T : Nat → Prop) : Option (Tone × Map (Option Noun) × Trace × σ) →
    Option (Tone × Map (Option Noun) × Trace × σ) → Prop
  | Option.none, Option.none => True
  | some (a, R, t, s), some (a', R', t', s') => a = a' ∧ t = t' ∧ s = s' ∧ ∀ n, a = Tone.zero n → Agr T R R'
  | _, _ => False

theorem StepAg.mk' {T : Nat → Prop} {a : Tone} {R R' : Map (Option Noun)} {t : Trace} {s : σ}
    (h : ∀ n, a = Tone.zero n → Agr T R R') : StepAg T (some (a, R, t, s)) (some (a, R', t, s)) := by
  show a = a ∧ t = t ∧ s = s ∧ ∀ n, a = Tone.zero n → Agr T R R'
  exact ⟨rfl, rfl, rfl, h⟩

theorem StepAg.none' {T : Nat → Prop} :
    StepAg T (Option.none : Option (Tone × Map (Option Noun) × Trace × σ)) Option.none := trivial

theorem agr_put_dst {S : Nat → Prop} {R R' : Map (Option Noun)} (h : Agr S R R') (d : Nat) (u : Option Noun) :
    Agr (fun k => S k ∨ some d = some k) (HoonMap.put R d u) (HoonMap.put R' d u) := by
  intro k hk
  simp only [HoonMap.get_put]
  split
  · rfl
  · rename_i hne
    exact h k (hk.resolve_right fun e => hne (by simp only [Option.some.injEq] at e; omega))

theorem agr_noDst {S : Nat → Prop} {R R' : Map (Option Noun)} (h : Agr S R R') :
    Agr (fun k => S k ∨ (Option.none : Option Nat) = some k) R R' :=
  fun k hk => h k (hk.resolve_right fun e => by cases e)

theorem afterCall_agrR (st : σ) {S : Nat → Prop} {R R' : Map (Option Noun)} (t : Trace) (d : Nat)
    (h : Agr S R R') (ton : Tone) :
    StepAg (fun k => S k ∨ some d = some k) (afterCall st R t d ton) (afterCall st R' t d ton) := by
  cases ton with
  | zero p => exact StepAg.mk' fun _ _ => agr_put_dst h d _
  | one b => exact StepAg.mk' fun _ e => by cases e
  | two tr => exact StepAg.mk' fun _ e => by cases e

/-- The end of a case of `execPole_agrR`. -/
macro "stepag" : tactic => `(tactic| first
  | exact StepAg.none'
  | exact StepAg.mk' (fun _ _ => agr_put_dst ‹_› _ _)
  | exact StepAg.mk' (fun _ _ => agr_noDst ‹_›)
  | exact StepAg.mk' (fun _ e => Tone.noConfusion e))

/-- (track S12) **An op whose sources lie in `S`**, on registers that agree on `S`, ends alike, and after
a step the registers agree on `S` and the op's destination (`Opt.execPole_agr` asks the destination
too). -/
theorem execPole_agrR (lib : Lib) (O : Oracle σ) (gul : Noun) (st : σ) (p : Pole) {S : Nat → Prop}
    {R R' : Map (Option Noun)} (t : Trace) (h : Agr S R R') (hr : ∀ k ∈ srcs p, S k) :
    StepAg (fun k => S k ∨ aliasDst p = some k) (execPole lib O gul st p R t)
      (execPole lib O gul st p R' t) := by
  have call : ∀ (v : List Nat) (a : Bell) (mono : Bool) (d : Nat), (∀ k ∈ v, S k) →
      StepAg (fun k => S k ∨ some d = some k) ((v.mapM (read · R)).bind fun vs =>
          (O.call st a mono vs t gul).bind fun (ton, st') => afterCall st' R t d ton)
        ((v.mapM (read · R')).bind fun vs =>
          (O.call st a mono vs t gul).bind fun (ton, st') => afterCall st' R' t d ton) := by
    intro v a mono d hv
    rw [h.mapM v hv]
    cases v.mapM (read · R) with
    | none => exact StepAg.none'
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a mono vs t gul with
      | none => exact StepAg.none'
      | some r => exact afterCall_agrR r.2 t d h r.1
  have call1 : ∀ (s : Nat) (a : Bell) (d : Nat), S s →
      StepAg (fun k => S k ∨ some d = some k) ((read s R).bind fun vs =>
          (O.call st a true [vs] t gul).bind fun (ton, st') => afterCall st' R t d ton)
        ((read s R').bind fun vs =>
          (O.call st a true [vs] t gul).bind fun (ton, st') => afterCall st' R' t d ton) := by
    intro s a d hv
    rw [h.rd hv]
    cases read s R with
    | none => exact StepAg.none'
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a true [vs] t gul with
      | none => exact StepAg.none'
      | some r => exact afterCall_agrR r.2 t d h r.1
  cases p with
  | imm n d => exact StepAg.mk' fun _ _ => agr_put_dst h d _
  | mov s d =>
    simp only [execPole, localPole, move]
    rw [← h s (hr s (by simp [srcs]))]
    cases HoonMap.get R s <;> simp only [Option.map_none, Option.map_some, Option.bind_none,
      Option.bind_some] <;> stepag
  | inc s d =>
    simp only [execPole, localPole, h.rd (hr s (by simp [srcs]))]
    cases read s R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some] <;> stepag
  | con a b d =>
    simp only [execPole, localPole, h.rd (hr a (by simp [srcs])), h.rd (hr b (by simp [srcs]))]
    cases read a R <;> cases read b R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hed s d =>
    simp only [execPole, localPole, h.rd (hr s (by simp [srcs]))]
    cases read s R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some, Option.map_none] <;> stepag
  | tal s d =>
    simp only [execPole, localPole, h.rd (hr s (by simp [srcs]))]
    cases read s R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some, Option.map_none] <;> stepag
  | cel q =>
    simp only [execPole, localPole, h.rd (hr q (by simp [srcs]))]
    cases read q R with
    | none => stepag
    | some v => cases v <;> simp only [Option.bind_some, Option.map_some] <;> stepag
  | lob q =>
    simp only [execPole, localPole, h.rd (hr q (by simp [srcs]))]
    cases read q R with
    | none => stepag
    | some v =>
      by_cases hv : v = A 0 ∨ v = A 1 <;> simp only [Option.bind_some, hv, if_true, if_false,
        Option.map_some] <;> stepag
  | equ a b =>
    simp only [execPole, localPole, h.rd (hr a (by simp [srcs])), h.rd (hr b (by simp [srcs]))]
    cases read a R <;> cases read b R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hsp n f => exact StepAg.mk' fun _ _ => agr_noDst h
  | hse n f => exact StepAg.mk' fun _ _ => agr_noDst h
  | hdp n q f =>
    simp only [execPole, localPole]
    split
    · rw [h.rd (hr q (by simp [srcs]))]
      cases read q R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some] <;> stepag
    · stepag
  | hde n q f =>
    simp only [execPole, localPole]
    split
    · cases popTrace t <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
        Option.map_some] <;> stepag
    · stepag
  | hmp a v f =>
    simp only [execPole, localPole, h.mapM v (fun k hk => hr k (by simpa [srcs] using hk))]
    cases v.mapM (read · R) <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hme a v f =>
    simp only [execPole, localPole]
    cases popTrace t <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | hcp n f => exact StepAg.mk' fun _ _ => agr_noDst h
  | hce n f =>
    simp only [execPole, localPole]
    cases popTrace t <;> simp only [Option.bind_none, Option.bind_some, Option.map_none,
      Option.map_some] <;> stepag
  | spy e q d =>
    simp only [execPole, localPole]
    split
    · stepag
    · rw [h.rd (hr e (by simp [srcs])), h.rd (hr q (by simp [srcs]))]
      cases read e R <;> cases read q R <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
      all_goals try stepag
      rename_i ref pax
      cases lib.slam gul (C ref pax) <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
      · stepag
      rename_i res
      cases scryDecode res <;> simp only [Option.bind_none, Option.bind_some, Option.map_none]
      · stepag
      rename_i dr
      cases dr <;> simp only [Option.map_some] <;> stepag
  | nok u f d =>
    simp only [execPole, h.rd (hr u (by simp [srcs])), h.rd (hr f (by simp [srcs]))]
    cases read u R <;> cases read f R <;> simp only [Option.bind_none, Option.bind_some]
    all_goals try stepag
    rename_i vu vf
    cases O.nok st vu vf gul <;> simp only [Option.bind_none, Option.bind_some]
    · stepag
    rename_i r; obtain ⟨ton, st'⟩ := r
    cases ton <;> simp only <;> stepag
  | cal a v d => exact call v a false d (fun k hk => hr k (by simpa [srcs] using hk))
  | caf a v d n => exact call v a false d (fun k hk => hr k (by simpa [srcs] using hk))
  | cam a v d k => exact call v a false d (fun k' hk => hr k' (by simpa [srcs] using hk))
  | csl a s d => exact call1 s a d (hr s (by simp [srcs]))
  | csf a s d n => exact call1 s a d (hr s (by simp [srcs]))
  | csm a s d k => exact call1 s a d (hr s (by simp [srcs]))

end Frame

end Glue
end SkaModel
end Formalization
