import proofs.Sound.Interpreter.MinkExec

/-!
# A formula that ends in a tail call (track P)

A Hoon loop `|-  ..  $(a b)` compiles to a chain of pushes (`8`) and
compositions (`7`) that ends in `[9 2 c]`: the trap is pulled again on the
core that `c` builds.  To link such a loop to a model whose own termination
is not known beforehand, two facts are needed of one turn of it:

* what the turn computes: `tailCore f s`, the core of the next turn (`none`
  where a push crashes), with `nock s f = nock core arm` (`nock_tail`);
* that the next turn is a strictly smaller evaluation, for an induction on
  the pill's evaluation: `tail_fu`, on `Fu n s f X`, "Nock computes `X` from
  `[s f]` within `n` levels".  `Fu` is the fuel of the model of `+mink`
  (`minkF`, no scry gate), for which both directions against `nock` exist
  (`fu_of_nock`, `nock_of_fu`).
-/

namespace Formalization
namespace Hoon

open Nock SkaModel

/-- `f` is a chain of pushes and compositions that ends in `[9 2 c]`. -/
inductive TailShape : Noun → Prop
  | op7 {b c : Noun} : TailShape c → TailShape (C (A 7) (C b c))
  | op8 {b c : Noun} : TailShape c → TailShape (C (A 8) (C b c))
  | call {c : Noun} : TailShape (C (A 9) (C (A 2) c))

/-- The core whose arm `2` the chain `f` pulls at its end, on the subject
`s`; `none` where a push crashes (or `f` is no such chain). -/
def tailCore : Noun → Noun → Option Noun
  | Noun.cell (Noun.atom 7) (Noun.cell b c), s => (nock s b).bind fun s' => tailCore c s'
  | Noun.cell (Noun.atom 8) (Noun.cell b c), s => (nock s b).bind fun v => tailCore c (C v s)
  | Noun.cell (Noun.atom 9) (Noun.cell (Noun.atom 2) c), s => nock s c
  | _, _ => none

theorem tailCore_op7 (b c s : Noun) :
    tailCore (C (A 7) (C b c)) s = (nock s b).bind fun s' => tailCore c s' := by
  rw [tailCore]

theorem tailCore_op8 (b c s : Noun) :
    tailCore (C (A 8) (C b c)) s = (nock s b).bind fun v => tailCore c (C v s) := by
  rw [tailCore]

theorem tailCore_call (c s : Noun) : tailCore (C (A 9) (C (A 2) c)) s = nock s c := by
  rw [tailCore]

/-- **A chain runs as its last call does.** -/
theorem nock_tail {f : Noun} (h : TailShape f) : ∀ s : Noun,
    nock s f = (tailCore f s).bind fun core => (slot? 2 core).bind fun arm => nock core arm := by
  induction h with
  | op7 _ ih =>
    intro s
    rw [nock_op7, tailCore_op7]
    cases nock s _ with
    | none => rfl
    | some s' => exact ih s'
  | op8 _ ih =>
    intro s
    rw [nock_op8, tailCore_op8]
    cases nock s _ with
    | none => rfl
    | some v => exact ih _
  | call => intro s; rw [nock_op9, tailCore_call]

/-! ## Evaluations with a size -/

/-- A `Lib` for the fuel: with no scry gate none of its fields is read. -/
def libZ : Lib := ⟨fun _ _ => none, fun _ => none, fun _ _ => none, fun _ => A 0⟩

/-- Nock computes `X` from `[s f]` within `n` levels of recursion. -/
def Fu (n : Nat) (s f X : Noun) : Prop := minkF libZ (A 0) n [] s f = some (Tone.zero X)

theorem nock_of_fu {n : Nat} {s f X : Noun} (h : Fu n s f X) : nock s f = some X :=
  nock_of_eval (eval_of_minkF_nil libZ n [] s f X h)

theorem fu_of_nock {s f X : Noun} (h : nock s f = some X) : ∃ n, Fu n s f X := by
  obtain ⟨n, hn⟩ := mink_of_evalH libZ (A 0) (SkaModel.Eval.toEvalH (eval_of_nock h))
  exact ⟨n, hn []⟩

theorem fu_op7 {n : Nat} {s b c X : Noun} (h : Fu n s (C (A 7) (C b c)) X) :
    ∃ k s', n = k + 1 ∧ nock s b = some s' ∧ Fu k s' c X := by
  cases n with
  | zero => simp [Fu, minkF] at h
  | succ k =>
    have h' : tbind (minkF libZ (A 0) k [] s b) (fun s' => minkF libZ (A 0) k [] s' c) = some (Tone.zero X) := h
    rcases tbind_eq_some h' with ⟨p, h1, h2⟩ | ⟨-, h2⟩
    · exact ⟨k, p, rfl, nock_of_fu h1, h2⟩
    · exact absurd rfl (h2 X)

theorem fu_op8 {n : Nat} {s b c X : Noun} (h : Fu n s (C (A 8) (C b c)) X) :
    ∃ k v, n = k + 1 ∧ nock s b = some v ∧ Fu k (C v s) c X := by
  cases n with
  | zero => simp [Fu, minkF] at h
  | succ k =>
    have h' : tbind (minkF libZ (A 0) k [] s b) (fun v => minkF libZ (A 0) k [] (C v s) c) = some (Tone.zero X) := h
    rcases tbind_eq_some h' with ⟨p, h1, h2⟩ | ⟨-, h2⟩
    · exact ⟨k, p, rfl, nock_of_fu h1, h2⟩
    · exact absurd rfl (h2 X)

theorem fu_op9 {n : Nat} {s c X : Noun} {ax : Nat} (h : Fu n s (C (A 9) (C (A ax) c)) X) :
    ∃ k core arm, n = k + 1 ∧ nock s c = some core ∧ slot? ax core = some arm ∧ Fu k core arm X := by
  cases n with
  | zero => simp [Fu, minkF] at h
  | succ k =>
    have h' : tbind (minkF libZ (A 0) k [] s c) (fun core =>
        match slot? ax core with
        | none => some (Tone.two [])
        | some arm => minkF libZ (A 0) k [] core arm) = some (Tone.zero X) := h
    rcases tbind_eq_some h' with ⟨p, h1, h2⟩ | ⟨-, h2⟩
    · cases e : slot? ax p with
      | none => rw [e] at h2; cases h2
      | some arm => rw [e] at h2; exact ⟨k, p, arm, rfl, nock_of_fu h1, e, h2⟩
    · exact absurd rfl (h2 X)

/-- An evaluation of a branch `[6 b c d]` holds a smaller one of the branch taken. -/
theorem fu_op6 {n : Nat} {s b c d X : Noun} (h : Fu n s (C (A 6) (C b (C c d))) X) :
    ∃ k, n = k + 1 ∧ ((nock s b = some (A 0) ∧ Fu k s c X) ∨ (nock s b = some (A 1) ∧ Fu k s d X)) := by
  cases n with
  | zero => simp [Fu, minkF] at h
  | succ k =>
    have h' : tbind (minkF libZ (A 0) k [] s b) (fun t =>
        match t with
        | Noun.atom 0 => minkF libZ (A 0) k [] s c
        | Noun.atom 1 => minkF libZ (A 0) k [] s d
        | _ => some (Tone.two [])) = some (Tone.zero X) := h
    rcases tbind_eq_some h' with ⟨p, h1, h2⟩ | ⟨-, h2⟩
    · refine ⟨k, rfl, ?_⟩
      split at h2
      · exact Or.inl ⟨nock_of_fu h1, h2⟩
      · exact Or.inr ⟨nock_of_fu h1, h2⟩
      · cases h2
    · exact absurd rfl (h2 X)

/-- **An evaluation of a chain holds a strictly smaller one of its last call.** -/
theorem tail_fu {f : Noun} (h : TailShape f) : ∀ (s : Noun) (n : Nat) (X : Noun), Fu n s f X →
    ∃ core arm n', tailCore f s = some core ∧ slot? 2 core = some arm ∧ n' < n ∧ Fu n' core arm X := by
  induction h with
  | op7 _ ih =>
    intro s n X hf
    obtain ⟨k, s', rfl, hb, hc⟩ := fu_op7 hf
    obtain ⟨core, arm, n', h1, h2, h3, h4⟩ := ih s' k X hc
    exact ⟨core, arm, n', by rw [tailCore_op7, hb]; exact h1, h2, by omega, h4⟩
  | op8 _ ih =>
    intro s n X hf
    obtain ⟨k, v, rfl, hb, hc⟩ := fu_op8 hf
    obtain ⟨core, arm, n', h1, h2, h3, h4⟩ := ih _ k X hc
    exact ⟨core, arm, n', by rw [tailCore_op8, hb]; exact h1, h2, by omega, h4⟩
  | call =>
    intro s n X hf
    obtain ⟨k, core, arm, rfl, hc, ha, hx⟩ := fu_op9 hf
    exact ⟨core, arm, k, by rw [tailCore_call, hc], ha, by omega, hx⟩

end Hoon
end Formalization
