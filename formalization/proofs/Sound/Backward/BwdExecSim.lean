import proofs.Sound.Interpreter.Interp
import proofs.Sound.Interpreter.MinkTrace
import proofs.Sound.Interpreter.Parts

/-!
# A run does not see the state of its oracle

The laws of `proofs/Sound/Run` are stated for an oracle that returns its state unchanged (`OracleAtA`: `sameAnswer ..
(some (r, st))`).  The oracle of the contract (`proofs/Sound/Interpreter/Contract.lean`: `OracleSteps`, `OracleFwdAt`,
`OracleBwd`) moves from state to state.  This file is the bridge between the two, a fact of the interpreter alone,
with no law opened:

* `ToneSim T`: what the simulation takes of a relation `T` on tones: it is reflexive, a product is related to
  itself only, and it goes under the trace of the caller (`Tone.app`, the crash of a `%nok`).
* The simulation: from two states related by `I`, the oracle `B` answers every call that `A` answers at a
  trace of `P`, with a tone related by `T`, into related states.
* `ToneSimS`, `OracleSimES`, `execEntry_simES`: the relation on tones INDEXED BY THE STATE of `A` behind the answer;
  the run concludes it at its final state.  No monotony in the state: a product is related to itself only, and an
  answer that is not a product ends the run at once with the state it returned.  `execEntry_simE` is the case of a
  relation that does not read the state.
* `OracleSimE`, `execEntry_simE`: the same AT ONE SCRY GATE (a parameter: a run passes one gate to all its calls) and
  with an ESCAPE: at a call `B` may answer a fixed tone `e` that is not a product, in the place of a related tone; the
  run under `B` then returns `e`.  (For the converse: `B` = the reference
  at the calls on a subject that fits, `e` at the others.)

Both runs carry the SAME trace at every call (the same code pushes the same frames, and an answer that is not a
product ends the run), so the oracles are asked at one trace; `P` is what the interpreter alone knows of that
trace: it is closed under a push of any frame and under a pop.

A product may come back in parts: `+eval-blob` reads the shape of the callee in the state behind the call and takes
the product apart by it.  So where `B` answers a call by arguments with a related tone, the two states behind the
answer have the same shape for the bell called (`(~(gut by rets.cache) b ~)`; the clause of `call`).  A call by
subject and an indirect call leave the product whole, and nothing is asked there.

`Oracle.escAt G e B`, `OracleSimE.escAt`: a simulation that holds only at the traces of a set `G` that is NOT
closed under a push (the traces that stand for a trace of `+mink`) is a simulation at every trace into `B` with
the escape at a trace outside `G`.

"Equal after a map of the frames of a crash trace" is one such `T` for every map of frames; with
`blurFrame` of `proofs/Sound/Run/Run.lean` it is the relation "equal up to the content of mean frames" of the laws
(`blur (some x) = some (x.mapTr blurFrame)`, by cases).  `toneSim_eq`: equality is one.
-/

namespace Formalization
namespace SkaModel

open Nock
open Lean.Order

variable {Map : Type → Type} [HoonMap Map]
variable {σ τ : Type}

/-- **What the simulation takes of the relation on tones.** -/
structure ToneSim (T : Tone → Tone → Prop) : Prop where
  refl : ∀ a, T a a
  /-- a product is related to itself only: the run goes on with it -/
  zero : ∀ p b, T (Tone.zero p) b → b = Tone.zero p
  nz : ∀ a p, T a (Tone.zero p) → a = Tone.zero p
  /-- the crash of a `%nok` goes on top of the trace of the caller -/
  app : ∀ t a b, T a b → T (Tone.app t a) (Tone.app t b)

/-- **The same for a relation indexed by the state BEHIND the answer**: the laws of `ToneSim` at every state.  No
monotony in the state is asked: an answer that is not a product ends the run at once, with the state it returned
(`execBlob_simES`). -/
structure ToneSimS (T : σ → Tone → Tone → Prop) : Prop where
  refl : ∀ s a, T s a a
  zero : ∀ s p b, T s (Tone.zero p) b → b = Tone.zero p
  nz : ∀ s a p, T s a (Tone.zero p) → a = Tone.zero p
  app : ∀ s t a b, T s a b → T s (Tone.app t a) (Tone.app t b)

theorem ToneSimS.at {T : σ → Tone → Tone → Prop} (h : ToneSimS T) (s : σ) : ToneSim (T s) :=
  ⟨h.refl s, h.zero s, h.nz s, h.app s⟩

theorem ToneSim.toS {T : Tone → Tone → Prop} (h : ToneSim T) : ToneSimS (fun (_ : σ) => T) :=
  ⟨fun _ => h.refl, fun _ => h.zero, fun _ => h.nz, fun _ => h.app⟩

/-- **`OracleSimE` with the relation on tones indexed by the state of `A` behind the answer.** -/
structure OracleSimES (T : σ → Tone → Tone → Prop) (P : Trace → Prop) (I : σ → τ → Prop) (E : Prop) (e : Tone)
    (g : Noun) (A : Oracle σ) (B : Oracle τ) : Prop where
  call : ∀ s q b m vals t ton s', I s q → P t → A.call s b m vals t g = some (ton, s') →
    (∃ ton' q', B.call q b m vals t g = some (ton', q') ∧ T s' ton ton' ∧
      (m = false → (A.rets s' b).getD Rets.one = (B.rets q' b).getD Rets.one) ∧ I s' q') ∨
    (E ∧ ∃ q', B.call q b m vals t g = some (e, q'))
  nok : ∀ s q u f ton s', I s q → A.nok s u f g = some (ton, s') →
    ∃ ton' q', B.nok q u f g = some (ton', q') ∧ T s' ton ton' ∧ I s' q'

/-- **`B` answers what `A` answers, or (under `E`) escapes, at the scry gate `g`**, ONE
gate (a run passes the same gate to every call), and at a call `B` may answer the tone `e` in the place of a
related one, when `E` holds.  The run under `B` then ends with `e` (`execEntry_simE`).  An oracle that is the
reference at the calls it knows and `e` at the others is of this kind. -/
structure OracleSimE (T : Tone → Tone → Prop) (P : Trace → Prop) (I : σ → τ → Prop) (E : Prop) (e : Tone)
    (g : Noun) (A : Oracle σ) (B : Oracle τ) : Prop where
  call : ∀ s q b m vals t ton s', I s q → P t → A.call s b m vals t g = some (ton, s') →
    (∃ ton' q', B.call q b m vals t g = some (ton', q') ∧ T ton ton' ∧
      (m = false → (A.rets s' b).getD Rets.one = (B.rets q' b).getD Rets.one) ∧ I s' q') ∨
    (E ∧ ∃ q', B.call q b m vals t g = some (e, q'))
  nok : ∀ s q u f ton s', I s q → A.nok s u f g = some (ton, s') →
    ∃ ton' q', B.nok q u f g = some (ton', q') ∧ T ton ton' ∧ I s' q'

theorem toneSim_eq : ToneSim (fun a b : Tone => a = b) where
  refl := fun _ => rfl
  zero := fun _ _ h => h.symm
  nz := fun _ _ h => h
  app := fun _ _ _ h => by rw [h]

section
variable {T : Tone → Tone → Prop} {P : Trace → Prop} {I : σ → τ → Prop} {A : Oracle σ} {B : Oracle τ}
variable {E : Prop} {e : Tone}
variable {TS : σ → Tone → Tone → Prop}

theorem OracleSimE.toS {g : Noun} (h : OracleSimE T P I E e g A B) : OracleSimES (fun _ => T) P I E e g A B :=
  ⟨h.call, h.nok⟩

/-! ## One op -/

/-- An op that does not leave the function leaves a trace of `P`. -/
theorem localPole_trace (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (lib : Lib) (scry : Noun) (p : Pole) (regs : Map (Option Noun)) (t : Trace) (hP : P t)
    {ton : Tone} {regs' : Map (Option Noun)} {t' : Trace}
    (h : localPole lib scry p regs t = some (ton, regs', t')) : P t' := by
  have pop : ∀ {r : Map (Option Noun)}, ((popTrace t).bind fun u => some (Tone.zero (A 0), r, u)) = some (ton, regs', t') →
      P t' := by
    intro r h
    cases t with
    | nil => cases h
    | cons f u => cases h; exact hpop _ _ hP
  cases p with
  | imm n d => simp only [localPole] at h; cases h; exact hP
  | mov s d =>
    simp only [localPole] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact hP
  | inc s d =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases v <;> (cases h <;> exact hP)
  | con a b d =>
    simp only [localPole] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact hP
  | hed s d =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases v <;> (cases h <;> exact hP)
  | tal s d =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases v <;> (cases h <;> exact hP)
  | cel q =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    cases v <;> (cases h <;> exact hP)
  | lob q =>
    simp only [localPole] at h
    obtain ⟨v, _, h⟩ := Option.bind_eq_some_iff.1 h
    split at h <;> (cases h; exact hP)
  | equ l r =>
    simp only [localPole] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact hP
  | hsp n f => simp only [localPole] at h; cases h; exact hP
  | hse n f => simp only [localPole] at h; cases h; exact hP
  | hdp n q f => simp only [localPole] at h; cases h; exact hP
  | hde n q f => simp only [localPole] at h; cases h; exact hP
  | htp n q f =>
    simp only [localPole] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact hpush _ _ hP
  | hmp a v f =>
    simp only [localPole] at h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h; cases h; exact hpush _ _ hP
  | hcp n f => simp only [localPole] at h; cases h; exact hpush _ _ hP
  | hte => simp only [localPole] at h; exact pop h
  | spy e q d =>
    simp only [localPole] at h
    split at h
    · cases h; exact hP
    · obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨dr, _, h⟩ := Option.bind_eq_some_iff.1 h
      cases dr with
      | block => cases h; exact hP
      | hunk => cases h; exact hpush _ _ hP
      | val v => cases h; exact hP
  | rtl i d => simp only [localPole] at h; cases h
  | nok u f d => simp only [localPole] at h; cases h
  | cal a v d => simp only [localPole] at h; cases h
  | caf a v d n => simp only [localPole] at h; cases h
  | cam a v d k => simp only [localPole] at h; cases h
  | csl a s d => simp only [localPole] at h; cases h
  | csf a s d n => simp only [localPole] at h; cases h
  | csm a s d k => simp only [localPole] at h; cases h

/-- After a call: related answers leave the same registers and the same trace, and related tones. -/
theorem afterCall_sim (hT : ToneSim T) (s' : σ) (q' : τ) (regs : Map (Option Noun)) (t : Trace) (d : Nat)
    {ton ton' : Tone} (hTT : T ton ton') {r : Tone} {regs' : Map (Option Noun)} {t' : Trace} {s2 : σ}
    (hr : afterCall s' regs t d ton = some (r, regs', t', s2)) :
    ∃ r', afterCall q' regs t d ton' = some (r', regs', t', q') ∧ T r r' ∧ s2 = s' ∧ t' = t := by
  cases ton with
  | zero p =>
    rw [hT.zero p ton' hTT]
    cases hr
    exact ⟨_, rfl, hT.refl _, rfl, rfl⟩
  | one b =>
    cases hr
    cases ton' with
    | zero p' => cases hT.nz _ _ hTT
    | one b' => exact ⟨_, rfl, hTT, rfl, rfl⟩
    | two tr' => exact ⟨_, rfl, hTT, rfl, rfl⟩
  | two tr =>
    cases hr
    cases ton' with
    | zero p' => cases hT.nz _ _ hTT
    | one b' => exact ⟨_, rfl, hTT, rfl, rfl⟩
    | two tr' => exact ⟨_, rfl, hTT, rfl, rfl⟩

/-- The escape goes through `afterCall` as it is. -/
theorem afterCall_esc {e : Tone} (he : ∀ p, e ≠ Tone.zero p) (q : τ) (regs : Map (Option Noun)) (t : Trace)
    (d : Nat) : afterCall q regs t d e = some (e, regs, t, q) := by
  cases e with
  | zero p => exact absurd rfl (he p)
  | one b => rfl
  | two tr => rfl

/-- What `+eval-blob` does behind an op reads the table of shapes at the bell of the op only. -/
theorem takeParts_congr {R R' : Bell → Option Rets} {p : Pole}
    (h : ∀ x, p.partsOf = some x → (R x.1).getD Rets.one = (R' x.1).getD Rets.one) (regs : Map (Option Noun))
    (bod : List Pole) : takeParts R p regs bod = takeParts R' p regs bod := by
  rw [takeParts_eq, takeParts_eq]
  cases hp : p.partsOf with
  | none => rfl
  | some x => simp only; rw [h x hp]

/-- **One op**: where it returns under `A` it returns under `B`: the same registers and trace, a related
tone, and the same shape for the bell whose product may be taken apart, or (under `E`) the escape. -/
theorem execPole_simES (hT : ToneSimS TS) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (he : ∀ p, e ≠ Tone.zero p) (lib : Lib) (scry : Noun) (h : OracleSimES TS P I E e scry A B) {s : σ} {q : τ}
    (hI : I s q) (p : Pole) (regs : Map (Option Noun)) (t : Trace) (hP : P t)
    {ton : Tone} {regs' : Map (Option Noun)} {t' : Trace} {s' : σ}
    (hr : execPole lib A scry s p regs t = some (ton, regs', t', s')) :
    (∃ ton' q', execPole lib B scry q p regs t = some (ton', regs', t', q') ∧ TS s' ton ton' ∧
      (∀ x, p.partsOf = some x → (A.rets s' x.1).getD Rets.one = (B.rets q' x.1).getD Rets.one) ∧
      I s' q' ∧ P t') ∨
    (E ∧ ∃ regs2 t2 q', execPole lib B scry q p regs t = some (e, regs2, t2, q')) := by
  have call : ∀ (a : Bell) (m : Bool) (vs : List Noun) (d : Nat),
      ((A.call s a m vs t scry).bind fun (x : Tone × σ) => afterCall x.2 regs t d x.1) = some (ton, regs', t', s') →
      (∃ ton' q', ((B.call q a m vs t scry).bind fun (x : Tone × τ) => afterCall x.2 regs t d x.1) =
        some (ton', regs', t', q') ∧ TS s' ton ton' ∧
        (m = false → (A.rets s' a).getD Rets.one = (B.rets q' a).getD Rets.one) ∧ I s' q' ∧ P t') ∨
      (E ∧ ∃ regs2 t2 q', ((B.call q a m vs t scry).bind fun (x : Tone × τ) => afterCall x.2 regs t d x.1) =
        some (e, regs2, t2, q')) := by
    intro a m vs d hc
    obtain ⟨⟨tn, s1⟩, hA, hc⟩ := Option.bind_eq_some_iff.1 hc
    rcases h.call s q a m vs t tn s1 hI hP hA with ⟨tn', q1, hB, hTT, hsh, hI1⟩ | ⟨hE, q1, hB⟩
    · obtain ⟨r', hB2, hT2, e1, e2⟩ := afterCall_sim (hT.at s1) s1 q1 regs t d hTT hc
      subst e1; subst e2
      exact Or.inl ⟨r', q1, by rw [hB]; exact hB2, hT2, hsh, hI1, hP⟩
    · exact Or.inr ⟨hE, regs, t, q1, by rw [hB]; exact afterCall_esc he q1 regs t d⟩
  cases p with
  | nok u f d =>
    refine Or.inl ?_
    simp only [execPole] at hr ⊢
    obtain ⟨vu, hu, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨vf, hf, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨⟨tn, s1⟩, hA, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨tn', q1, hB, hTT, hI1⟩ := h.nok s q vu vf tn s1 hI hA
    rw [hu]; simp only [Option.bind_some]; rw [hf]; simp only [Option.bind_some]; rw [hB]
    simp only [Option.bind_some]
    cases tn with
    | zero v =>
      rw [hT.zero _ v tn' hTT]
      cases hr
      exact ⟨_, q1, rfl, hT.refl _ _, fun x hx => (by simp [Pole.partsOf] at hx), hI1, hP⟩
    | one b =>
      cases hr
      cases tn' with
      | zero p' => cases hT.nz _ _ _ hTT
      | one b' => exact ⟨_, q1, rfl, hTT, fun x hx => (by simp [Pole.partsOf] at hx), hI1, hP⟩
      | two tr' => exact ⟨_, q1, rfl, hT.app _ t _ _ hTT, fun x hx => (by simp [Pole.partsOf] at hx), hI1, hP⟩
    | two tr =>
      cases hr
      cases tn' with
      | zero p' => cases hT.nz _ _ _ hTT
      | one b' => exact ⟨_, q1, rfl, hT.app _ t _ _ hTT, fun x hx => (by simp [Pole.partsOf] at hx), hI1, hP⟩
      | two tr' => exact ⟨_, q1, rfl, hT.app _ t _ _ hTT, fun x hx => (by simp [Pole.partsOf] at hx), hI1, hP⟩
  | cal a v d =>
    simp only [execPole] at hr ⊢
    obtain ⟨vs, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [hv]
    rcases call a false vs d hr with ⟨ton', q', h1, h2, h3, h4⟩ | hy
    · exact Or.inl ⟨ton', q', h1, h2, fun x hx => (by
        simp only [Pole.partsOf, Option.some.injEq] at hx; subst hx; exact h3 rfl), h4⟩
    · exact Or.inr hy
  | caf a v d n =>
    simp only [execPole] at hr ⊢
    obtain ⟨vs, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [hv]
    rcases call a false vs d hr with ⟨ton', q', h1, h2, h3, h4⟩ | hy
    · exact Or.inl ⟨ton', q', h1, h2, fun x hx => (by
        simp only [Pole.partsOf, Option.some.injEq] at hx; subst hx; exact h3 rfl), h4⟩
    · exact Or.inr hy
  | cam a v d k =>
    simp only [execPole] at hr ⊢
    obtain ⟨vs, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [hv]
    rcases call a false vs d hr with ⟨ton', q', h1, h2, -, h4⟩ | hy
    · exact Or.inl ⟨ton', q', h1, h2, fun x hx => (by simp [Pole.partsOf] at hx), h4⟩
    · exact Or.inr hy
  | csl a x d =>
    simp only [execPole] at hr ⊢
    obtain ⟨vs, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [hv]
    rcases call a true [vs] d hr with ⟨ton', q', h1, h2, -, h4⟩ | hy
    · exact Or.inl ⟨ton', q', h1, h2, fun x hx => (by simp [Pole.partsOf] at hx), h4⟩
    · exact Or.inr hy
  | csf a x d n =>
    simp only [execPole] at hr ⊢
    obtain ⟨vs, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [hv]
    rcases call a true [vs] d hr with ⟨ton', q', h1, h2, -, h4⟩ | hy
    · exact Or.inl ⟨ton', q', h1, h2, fun x hx => (by simp [Pole.partsOf] at hx), h4⟩
    · exact Or.inr hy
  | csm a x d k =>
    simp only [execPole] at hr ⊢
    obtain ⟨vs, hv, hr⟩ := Option.bind_eq_some_iff.1 hr
    rw [hv]
    rcases call a true [vs] d hr with ⟨ton', q', h1, h2, -, h4⟩ | hy
    · exact Or.inl ⟨ton', q', h1, h2, fun x hx => (by simp [Pole.partsOf] at hx), h4⟩
    · exact Or.inr hy
  | _ =>
    refine Or.inl ?_
    simp only [execPole] at hr ⊢
    obtain ⟨⟨ton0, regs0, t0⟩, hl, hx⟩ := Option.map_eq_some_iff.1 hr
    cases hx
    exact ⟨_, q, by rw [hl]; rfl, hT.refl _ _, fun x hx => (by simp [Pole.partsOf] at hx), hI,
      localPole_trace hpush hpop lib scry _ regs t hP hl⟩

/-! ## A block, by fixpoint induction -/

section
variable {lib : Lib} {c : Straight Map} {scry : Noun}

private theorem hop_sim {R : Tone × σ → Tone → τ → Prop}
    (f : σ → Map (Option Noun) → Trace → Blob → List (Option Nat) → Option (Tone × σ))
    (hf : ∀ s regs t b params r, f s regs t b params = some r → ∀ q, I s q → P t →
      ∃ ton' q', execBlob lib B c scry q regs t b params = some (ton', q') ∧ R r ton' q')
    (s : σ) (regs : Map (Option Noun)) (t : Trace) (j : Jmp) (r : Tone × σ)
    (hr : (HoonMap.get c.blocks j.there >>= fun b' => f s regs t b' j.args) = some r) (q : τ) (hI : I s q)
    (hP : P t) :
    ∃ ton' q', (HoonMap.get c.blocks j.there >>= fun b' => execBlob lib B c scry q regs t b' j.args) =
      some (ton', q') ∧ R r ton' q' := by
  cases ep : HoonMap.get c.blocks j.there with
  | none => rw [ep] at hr; cases hr
  | some b' =>
    rw [ep] at hr
    exact hf s regs t b' j.args r hr q hI hP

/-- **A block**: where it returns under `A` it returns under `B`: a related tone and related states, or (under
`E`) the escape. -/
theorem execBlob_simES (hT : ToneSimS TS) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (he : ∀ p, e ≠ Tone.zero p) (h : OracleSimES TS P I E e scry A B) :
    ∀ (s : σ) (regs : Map (Option Noun)) (t : Trace) (b : Blob) (params : List (Option Nat)) (r : Tone × σ),
      execBlob lib A c scry s regs t b params = some r → ∀ q, I s q → P t →
      ∃ ton' q', execBlob lib B c scry q regs t b params = some (ton', q') ∧
        ((TS r.2 r.1 ton' ∧ I r.2 q') ∨ (E ∧ ton' = e)) := by
  refine execBlob.fixpoint_induct lib A c scry
    (fun f => ∀ s regs t b params r, f s regs t b params = some r → ∀ q, I s q → P t →
      ∃ ton' q', execBlob lib B c scry q regs t b params = some (ton', q') ∧
        ((TS r.2 r.1 ton' ∧ I r.2 q') ∨ (E ∧ ton' = e))) ?_ ?_
  · exact admissible_pi_apply _ fun s => admissible_pi_apply _ fun regs => admissible_pi_apply _ fun t =>
      admissible_pi_apply _ fun b => admissible_pi_apply _ fun params => admissible_pi _ fun r =>
        Option.admissible_eq_some _ r
  · intro f hf s regs t b params r hr q hI hP
    obtain ⟨par, body, fin⟩ := b
    have hop := fun (j : Jmp) (hr : (HoonMap.get c.blocks j.there >>= fun b' => f s regs t b' j.args) = some r) =>
      hop_sim (R := fun r ton' q' => (TS r.2 r.1 ton' ∧ I r.2 q') ∨ (E ∧ ton' = e)) f hf s regs t j r hr q hI hP
    have tailc : ∀ (a : Bell) (m : Bool) (vs : List Noun), A.call s a m vs t scry = some r →
        ∃ ton' q', B.call q a m vs t scry = some (ton', q') ∧ ((TS r.2 r.1 ton' ∧ I r.2 q') ∨ (E ∧ ton' = e)) := by
      intro a m vs hc
      obtain ⟨tn, s1⟩ := r
      rcases h.call s q a m vs t tn s1 hI hP hc with ⟨tn', q1, hB, hTT, -, hI1⟩ | ⟨hE, q1, hB⟩
      · exact ⟨tn', q1, hB, Or.inl ⟨hTT, hI1⟩⟩
      · exact ⟨e, q1, hB, Or.inr ⟨hE, rfl⟩⟩
    rw [execBlob]
    by_cases hp : params ≠ [] ∨ par ≠ []
    · simp only [hp, ite_true] at hr ⊢
      cases ep : evalPass params par regs with
      | none => rw [ep] at hr; cases hr
      | some regs' =>
        rw [ep] at hr
        exact hf s regs' t _ [] r hr q hI hP
    · simp only [hp, ite_false] at hr ⊢
      cases body with
      | cons p rest =>
        simp only at hr ⊢
        cases ep : execPole lib A scry s p regs t with
        | none => rw [ep] at hr; cases hr
        | some x =>
          rw [ep] at hr
          obtain ⟨ton, regs', t', s'⟩ := x
          rcases execPole_simES hT hpush hpop he lib scry h hI p regs t hP ep with
            ⟨ton', q', hB, hTT, hsh, hI', hP'⟩ | ⟨hE, regs2, t2, q', hB⟩
          · rw [hB]
            cases ton with
            | zero v =>
              rw [hT.zero _ v ton' hTT]
              have hr' : (takeParts (A.rets s') p regs' rest).bind
                  (fun y => f s' y.1 t' ⟨par, y.2, fin⟩ []) = some r := hr
              obtain ⟨y, hy, hr'⟩ := Option.bind_eq_some_iff.1 hr'
              have hy' : takeParts (B.rets q') p regs' rest = some y := by rw [← takeParts_congr hsh]; exact hy
              show ∃ ton' q'', (takeParts (B.rets q') p regs' rest).bind
                  (fun y => execBlob lib B c scry q' y.1 t' ⟨par, y.2, fin⟩ []) = some (ton', q'') ∧
                  ((TS r.2 r.1 ton' ∧ I r.2 q'') ∨ (E ∧ ton' = e))
              rw [hy']
              exact hf s' y.1 t' ⟨par, y.2, fin⟩ [] r hr' q' hI' hP'
            | one x =>
              cases hr
              cases ton' with
              | zero p' => cases hT.nz _ _ _ hTT
              | one b' => exact ⟨_, q', rfl, Or.inl ⟨hTT, hI'⟩⟩
              | two tr' => exact ⟨_, q', rfl, Or.inl ⟨hTT, hI'⟩⟩
            | two x =>
              cases hr
              cases ton' with
              | zero p' => cases hT.nz _ _ _ hTT
              | one b' => exact ⟨_, q', rfl, Or.inl ⟨hTT, hI'⟩⟩
              | two tr' => exact ⟨_, q', rfl, Or.inl ⟨hTT, hI'⟩⟩
          · rw [hB]
            refine ⟨e, q', ?_, Or.inr ⟨hE, rfl⟩⟩
            cases e with
            | zero p' => exact absurd rfl (he p')
            | one b' => rfl
            | two tr' => rfl
      | nil =>
        simp only at hr ⊢
        cases fin with
        | lti n x z o =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v => rw [ep] at hr; exact hop _ hr
        | clq x z o =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v => rw [ep] at hr; exact hop _ hr
        | eqq l x z o =>
          simp only at hr ⊢
          cases ep : SkaModel.read l regs with
          | none => rw [ep] at hr; cases hr
          | some v =>
            rw [ep] at hr
            cases ep2 : SkaModel.read x regs with
            | none => rw [ep2] at hr; cases hr
            | some w => rw [ep2] at hr; exact hop _ hr
        | brn x z o =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v =>
            rw [ep] at hr
            have hr' : (if v = Noun.atom 0 then (HoonMap.get c.blocks z.there >>= fun b' => f s regs t b' z.args)
                else if v = Noun.atom 1 then (HoonMap.get c.blocks o.there >>= fun b' => f s regs t b' o.args)
                else some (Tone.two t, s)) = some r := hr
            show ∃ ton' q', (if v = Noun.atom 0 then
                  (HoonMap.get c.blocks z.there >>= fun b' => execBlob lib B c scry q regs t b' z.args)
                else if v = Noun.atom 1 then
                  (HoonMap.get c.blocks o.there >>= fun b' => execBlob lib B c scry q regs t b' o.args)
                else some (Tone.two t, q)) = some (ton', q') ∧ ((TS r.2 r.1 ton' ∧ I r.2 q') ∨ (E ∧ ton' = e))
            by_cases c0 : v = Noun.atom 0
            · rw [ite_eq_left c0] at hr'; simp only [ite_eq_left c0]
              exact hop z hr'
            · rw [ite_eq_right c0] at hr'; simp only [ite_eq_right c0]
              by_cases c1 : v = Noun.atom 1
              · rw [ite_eq_left c1] at hr'; simp only [ite_eq_left c1]
                exact hop o hr'
              · rw [ite_eq_right c1] at hr'; simp only [ite_eq_right c1]
                cases hr'
                exact ⟨_, q, rfl, Or.inl ⟨hT.refl _ _, hI⟩⟩
        | brz x z o =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v => rw [ep] at hr; exact hop _ hr
        | hop j => exact hop j hr
        | jmp a v =>
          simp only at hr ⊢
          cases ep : v.mapM (SkaModel.read · regs) with
          | none => rw [ep] at hr; cases hr
          | some vs => rw [ep] at hr; exact tailc a false vs hr
        | jmf a v x =>
          simp only at hr ⊢
          cases ep : v.mapM (SkaModel.read · regs) with
          | none => rw [ep] at hr; cases hr
          | some vs => rw [ep] at hr; exact tailc a false vs hr
        | jsp a x =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v => rw [ep] at hr; exact tailc a true [v] hr
        | jsf a x y =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v => rw [ep] at hr; exact tailc a true [v] hr
        | don x =>
          simp only at hr ⊢
          cases ep : SkaModel.read x regs with
          | none => rw [ep] at hr; cases hr
          | some v => rw [ep] at hr; cases hr; exact ⟨_, q, rfl, Or.inl ⟨hT.refl _ _, hI⟩⟩
        | dox v x =>
          simp only at hr ⊢
          cases ep : v.mapM (SkaModel.read · regs) with
          | none => rw [ep] at hr; cases hr
          | some vs =>
            rw [ep] at hr
            simp only [Option.bind_eq_bind, Option.bind_some] at hr ⊢
            cases ew : x.box vs with
            | none => rw [ew] at hr; cases hr
            | some w => rw [ew] at hr; cases hr; exact ⟨_, q, rfl, Or.inl ⟨hT.refl _ _, hI⟩⟩
        | bom x => cases hr; exact ⟨_, q, rfl, Or.inl ⟨hT.refl _ _, hI⟩⟩

end

/-- **A run does not see the state of its oracle, with an escape, the relation indexed by the final state of `A`**: where the code, entered at block 0, returns
under `A`, it returns under `B`: a related tone and related states, or (under `E`) the escape `e`. -/
theorem execEntry_simES (hT : ToneSimS TS) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (he : ∀ p, e ≠ Tone.zero p) {gul : Noun} (h : OracleSimES TS P I E e gul A B) (lib : Lib) (c : Straight Map)
    (args : List Noun) (t : Trace)
    {s : σ} {q : τ} {ton : Tone} {s' : σ} (hI : I s q) (hP : P t)
    (hrun : execEntry lib A s c args t gul = some (ton, s')) :
    ∃ ton' q', execEntry lib B q c args t gul = some (ton', q') ∧ ((TS s' ton ton' ∧ I s' q') ∨ (E ∧ ton' = e)) := by
  unfold execEntry at hrun ⊢
  cases ep : HoonMap.get c.blocks 0 with
  | none => rw [ep] at hrun; cases hrun
  | some b =>
    rw [ep] at hrun
    exact execBlob_simES hT hpush hpop he h s (regsOf args) t b [] (ton, s') hrun q hI hP

/-- **A run does not see the state of its oracle, with an escape**: `execEntry_simES` at a relation that does not
read the state. -/
theorem execEntry_simE (hT : ToneSim T) (hpush : ∀ t f, P t → P (f :: t)) (hpop : ∀ t f, P (f :: t) → P t)
    (he : ∀ p, e ≠ Tone.zero p) {gul : Noun} (h : OracleSimE T P I E e gul A B) (lib : Lib) (c : Straight Map)
    (args : List Noun) (t : Trace)
    {s : σ} {q : τ} {ton : Tone} {s' : σ} (hI : I s q) (hP : P t)
    (hrun : execEntry lib A s c args t gul = some (ton, s')) :
    ∃ ton' q', execEntry lib B q c args t gul = some (ton', q') ∧ ((T ton ton' ∧ I s' q') ∨ (E ∧ ton' = e)) :=
  execEntry_simES hT.toS hpush hpop he h.toS lib c args t hI hP hrun

/-- **`B` with the escape at every call at a trace outside `G`.** -/
noncomputable def Oracle.escAt (G : Trace → Prop) (e : Tone) (B : Oracle τ) : Oracle τ :=
  ⟨fun q b m vals t gul => open Classical in if G t then B.call q b m vals t gul else some (e, q), B.nok, B.rets⟩

theorem Oracle.escAt_in {G : Trace → Prop} {t : Trace} (h : G t) (q : τ) (b : Bell) (m : Bool)
    (vals : List Noun) (gul : Noun) : (B.escAt G e).call q b m vals t gul = B.call q b m vals t gul :=
  ite_eq_left h

theorem Oracle.escAt_out {G : Trace → Prop} {t : Trace} (h : ¬ G t) (q : τ) (b : Bell) (m : Bool)
    (vals : List Noun) (gul : Noun) : (B.escAt G e).call q b m vals t gul = some (e, q) :=
  ite_eq_right h

/-- **A simulation at the traces of `G` is a simulation at every trace into the oracle that escapes outside
`G`.**  So a run under `A` is followed by a run under `B.escAt G e` whatever its traces are
(`execEntry_simE` at `P` = all traces); that the escape for a trace is not taken is then a fact of the code
alone, about a run under `B`. -/
theorem OracleSimE.escAt {G : Trace → Prop} {g : Noun} (h : OracleSimE T G I E e g A B) :
    OracleSimE T (fun _ => True) I True e g A (B.escAt G e) where
  call := by
    intro s q b m vals t ton s' hI _ hA
    by_cases hG : G t
    · rw [Oracle.escAt_in hG]
      rcases h.call s q b m vals t ton s' hI hG hA with hl | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr ⟨trivial, hr⟩
    · exact Or.inr ⟨trivial, q, Oracle.escAt_out hG q b m vals g⟩
  nok := h.nok

theorem OracleSimES.escAt {G : Trace → Prop} {g : Noun} (h : OracleSimES TS G I E e g A B) :
    OracleSimES TS (fun _ => True) I True e g A (B.escAt G e) where
  call := by
    intro s q b m vals t ton s' hI _ hA
    by_cases hG : G t
    · rw [Oracle.escAt_in hG]
      rcases h.call s q b m vals t ton s' hI hG hA with hl | ⟨_, hr⟩
      · exact Or.inl hl
      · exact Or.inr ⟨trivial, hr⟩
    · exact Or.inr ⟨trivial, q, Oracle.escAt_out hG q b m vals g⟩
  nok := h.nok

end

end SkaModel
end Formalization
