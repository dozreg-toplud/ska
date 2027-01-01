import proofs.Sound.Run.Run
import proofs.Sound.Interpreter.Parts

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The parts of a product behind a call: what the laws use of `runOps`

`+eval-blob` takes the product of a `%cal` or `%caf` apart and hands the parts to the `%rtl` ops right behind the
call (`rtlLoop`, `takeCall`, `takeParts` of `proofs/Model/Ska/Interp.lean`; their equations are in
`proofs/Sound/Interpreter/Parts.lean`).  This file has

1. `runOps_cons`, the one equation of `runOps` for every op, and its forms for a call and for any other op;
2. the append law: a body in two parts runs as the first and then the second, when the second does not begin with a
   `%rtl` (`runOps_append`).  A body that begins with `%rtl` is the rest of a call, and the call takes those ops
   with it. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel

open Nock

namespace RunSpec

open Formalization.SkaModel.Comp

variable {σ : Type}

/-- **The one equation of `runOps` for every op**: the op, and when it returned `[%0 ~]` what `+eval-blob` does
behind it (`takeParts` with the entries of `rets.cache` in the state the op left), then the ops left. -/
theorem runOps_cons (O : Oracle σ) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (p : Pole) (rest : List Pole) :
    runOps O scry st regs tr (p :: rest) =
      (execPole libT O scry st p regs tr).bind fun x =>
        match x.1 with
        | Tone.zero _ => (takeParts (O.rets x.2.2.2) p x.2.1 rest).bind fun y =>
            runOps O scry x.2.2.2 y.1 x.2.2.1 y.2
        | _ => some x := by
  rw [runOps]
  cases execPole libT O scry st p regs tr with
  | none => rfl
  | some x =>
    obtain ⟨ton, regs', tr', st'⟩ := x
    simp only [Option.bind_some]
    cases ton with
    | one b => rfl
    | two b => rfl
    | zero v =>
      simp only
      cases p <;> simp only [takeParts, Option.bind_some]
      all_goals
        cases takeCall ((O.rets st' _).getD Rets.one) _ regs' rest with
        | none => simp
        | some y => simp

/-- An op that is not a `%cal` or `%caf`: the op, then the ops left. -/
theorem runOps_cons_plain (O : Oracle σ) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) {p : Pole}
    (hp : p.partsOf = none) (rest : List Pole) :
    runOps O scry st regs tr (p :: rest) =
      (execPole libT O scry st p regs tr).bind fun x =>
        match x.1 with
        | Tone.zero _ => runOps O scry x.2.2.2 x.2.1 x.2.2.1 rest
        | _ => some x := by
  rw [runOps_cons]
  congr 1; funext x
  cases x.1 <;> simp [takeParts_none _ hp]

theorem runOps_nil (O : Oracle σ) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) :
    runOps O scry st regs tr [] = some (Tone.zero (A 0), regs, tr, st) := by
  rw [runOps]

theorem runOps_append_le (O : Oracle σ) (scry : Noun) {body : List Pole} (hb : rtlHead body = false) :
    ∀ (n : Nat) (K : List Pole), K.length ≤ n → ∀ (st : σ) (m : Regs) (tr : Trace),
      runOps O scry st m tr (K ++ body) =
        (runOps O scry st m tr K).bind fun x =>
          match x.1 with
          | Tone.zero _ => runOps O scry x.2.2.2 x.2.1 x.2.2.1 body
          | _ => some x
  | _, [], _, st, m, tr => by simp [runOps_nil]
  | 0, p :: K, hn, st, m, tr => by simp at hn
  | n + 1, p :: K, hn, st, m, tr => by
    simp only [List.cons_append, runOps_cons]
    cases execPole libT O scry st p m tr with
    | none => rfl
    | some y =>
      obtain ⟨ton, regs', tr', st'⟩ := y
      simp only [Option.bind_some]
      cases ton with
      | one b => rfl
      | two b => rfl
      | zero v =>
        simp only
        rw [takeParts_append _ _ hb]
        cases hy : takeParts (O.rets st') p regs' K with
        | none => rfl
        | some y =>
          simp only [Option.map_some, Option.bind_some]
          exact runOps_append_le O scry hb n y.2
            (Nat.le_trans (takeParts_length hy) (Nat.le_of_succ_le_succ hn)) st' y.1 tr'

/-- **The append law.**  A body in two parts, the second not beginning with a `%rtl`: the second runs when the
first returns `[%0 ~]`.  (A second part that begins with `%rtl` is the rest of a call at the end of the first
part, and the call takes those ops with it.) -/
theorem runOps_append (O : Oracle σ) (scry : Noun) (K : List Pole) {body : List Pole} (hb : rtlHead body = false)
    (st : σ) (m : Regs) (tr : Trace) :
    runOps O scry st m tr (K ++ body) =
      (runOps O scry st m tr K).bind fun x =>
        match x.1 with
        | Tone.zero _ => runOps O scry x.2.2.2 x.2.1 x.2.2.1 body
        | _ => some x :=
  runOps_append_le O scry hb K.length K (Nat.le_refl _) st m tr

theorem runOps_append_or_le (O : Oracle σ) (scry : Noun) {body : List Pole} :
    ∀ (n : Nat) (K : List Pole), K.length ≤ n → (endsPlain K = true ∨ rtlHead body = false) →
      ∀ (st : σ) (m : Regs) (tr : Trace),
      runOps O scry st m tr (K ++ body) =
        (runOps O scry st m tr K).bind fun x =>
          match x.1 with
          | Tone.zero _ => runOps O scry x.2.2.2 x.2.1 x.2.2.1 body
          | _ => some x
  | _, [], _, _, st, m, tr => by simp [runOps_nil]
  | 0, p :: K, hn, _, st, m, tr => by simp at hn
  | n + 1, p :: K, hn, hb, st, m, tr => by
    simp only [List.cons_append, runOps_cons]
    cases execPole libT O scry st p m tr with
    | none => rfl
    | some y =>
      obtain ⟨ton, regs', tr', st'⟩ := y
      simp only [Option.bind_some]
      cases ton with
      | one b => rfl
      | two b => rfl
      | zero v =>
        simp only
        rw [takeParts_append_or _ _ K hb]
        cases hy : takeParts (O.rets st') p regs' K with
        | none => rfl
        | some y =>
          simp only [Option.map_some, Option.bind_some]
          refine runOps_append_or_le O scry n y.2
            (Nat.le_trans (takeParts_length hy) (Nat.le_of_succ_le_succ hn)) ?_ st' y.1 tr'
          rcases hb with hb | hb
          · refine Or.inl ?_
            cases K with
            | nil =>
              have := takeParts_length hy
              cases hy2 : y.2 with
              | nil => rfl
              | cons q l => rw [hy2] at this; simp at this
            | cons q K =>
              exact endsPlain_suffix (by rw [endsPlain_cons_cons] at hb; exact hb) (takeParts_suffix hy)
          · exact Or.inr hb

/-- **The append law, under either condition**: the first part does not end in a `%cal`, a `%caf` or a `%rtl`, or
the second part does not begin with a `%rtl`. -/
theorem runOps_append_or (O : Oracle σ) (scry : Noun) (K : List Pole) {body : List Pole}
    (h : endsPlain K = true ∨ rtlHead body = false) (st : σ) (m : Regs) (tr : Trace) :
    runOps O scry st m tr (K ++ body) =
      (runOps O scry st m tr K).bind fun x =>
        match x.1 with
        | Tone.zero _ => runOps O scry x.2.2.2 x.2.1 x.2.2.1 body
        | _ => some x :=
  runOps_append_or_le O scry K.length K (Nat.le_refl _) h st m tr

/-- **The append law for a first part that does not end in a call.** -/
theorem runOps_append_end (O : Oracle σ) (scry : Noun) (K : List Pole) (hK : endsPlain K = true) (body : List Pole)
    (st : σ) (m : Regs) (tr : Trace) :
    runOps O scry st m tr (K ++ body) =
      (runOps O scry st m tr K).bind fun x =>
        match x.1 with
        | Tone.zero _ => runOps O scry x.2.2.2 x.2.1 x.2.2.1 body
        | _ => some x :=
  runOps_append_or O scry K (Or.inl hK) st m tr

/-- A call of a callee whose entry of `rets.cache` is `sap`, in front of the ops `rest`: the call, then the parts,
then the ops that the `%rtl` loop left. -/
theorem runOps_cal (O : Oracle σ) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (a : Bell) (v : List Nat)
    (d : Nat) (rest : List Pole) :
    runOps O scry st regs tr (Pole.cal a v d :: rest) =
      (execPole libT O scry st (Pole.cal a v d) regs tr).bind fun x =>
        match x.1 with
        | Tone.zero _ => (takeCall ((O.rets x.2.2.2 a).getD Rets.one) d x.2.1 rest).bind fun y =>
            runOps O scry x.2.2.2 y.1 x.2.2.1 y.2
        | _ => some x := by
  rw [runOps_cons]; rfl

theorem runOps_caf (O : Oracle σ) (scry : Noun) (st : σ) (regs : Regs) (tr : Trace) (a : Bell) (v : List Nat)
    (d : Nat) (n : Ring) (rest : List Pole) :
    runOps O scry st regs tr (Pole.caf a v d n :: rest) =
      (execPole libT O scry st (Pole.caf a v d n) regs tr).bind fun x =>
        match x.1 with
        | Tone.zero _ => (takeCall ((O.rets x.2.2.2 a).getD Rets.one) d x.2.1 rest).bind fun y =>
            runOps O scry x.2.2.2 y.1 x.2.2.1 y.2
        | _ => some x := by
  rw [runOps_cons]; rfl

end RunSpec

end Formalization.SkaModel
