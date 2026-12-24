import lemmas.RunS.RunCallN
import lemmas.RunS.RunHint
import lemmas.Ska.MinkTrace

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The plain interpreter does not read the content of mean frames

Track RN1, round of 2026-12-16 (Fable), for `[%mean p b q body k]` with a constant or a deferred trap
(SPEC-CASES 6.9, sub-forms 2 and 3).

The code pushes `[%meac n]` or `[%meaf b args]` where the plain interpreter pushes `[%mean trap]`.  (RUN) is
stated up to the content of mean frames (`blur`).  So the hinted formula is run by the code in one trace and by
the plain interpreter in another, and the two traces are the same up to the content of mean frames.

`nommF_blur`: the plain interpreter of the model, run in two such traces on the same subject and nomm, gives
outcomes that `blur` equates: the same product, the same block, or two crashes whose traces are the same up to
the content of mean frames.  It reads its trace nowhere: it pushes frames on it, and hands it back at a crash.
Proved from the model (`nommStep`, and `minkF_trace` for the indirect call); no premise.

Contents: `blur_two`, `blur_tbind`, `blur_app`, `nommF_blur`, `blurFrame_mean`, `blurFrame_meac`,
`blurFrame_meaf`, `nommF_blur_top`.
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp

/-- Two crashes whose traces are the same up to the content of mean frames are the same up to it. -/
theorem blur_two {t t' : Trace} (h : t.map blurT = t'.map blurT) :
    RunSpec.blur (some (Tone.two t)) = RunSpec.blur (some (Tone.two t')) := by
  show some (Tone.two (t.map blurF)) = some (Tone.two (t'.map blurF))
  rw [blurF_of_blurT h]

/-- `blur` goes through `tbind`. -/
theorem blur_tbind {a b : Option Tone} {k k' : Noun → Option Tone} (h : RunSpec.blur a = RunSpec.blur b)
    (hk : ∀ v, RunSpec.blur (k v) = RunSpec.blur (k' v)) :
    RunSpec.blur (tbind a k) = RunSpec.blur (tbind b k') := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some tb => cases tb <;> simp [RunSpec.blur] at h
  | some ta =>
    cases b with
    | none => cases ta <;> simp [RunSpec.blur] at h
    | some tb =>
      rcases blur_cases h with ⟨v, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨t, t', rfl, rfl⟩
      · exact hk v
      · rfl
      · exact h

/-- An outcome of `+mink` from the empty trace, put under two traces that are the same up to the content of
mean frames. -/
theorem blur_app {t t' : Trace} (h : t.map blurT = t'.map blurT) (x : Option Tone) :
    RunSpec.blur (x.map (Tone.app t)) = RunSpec.blur (x.map (Tone.app t')) := by
  cases x with
  | none => rfl
  | some r =>
    cases r with
    | zero v => rfl
    | one v => rfl
    | two tr =>
      show RunSpec.blur (some (Tone.two (tr ++ t))) = RunSpec.blur (some (Tone.two (tr ++ t')))
      exact blur_two (by rw [List.map_append, List.map_append, h])

set_option maxHeartbeats 1600000 in
/-- **The plain interpreter does not read the content of mean frames**: in two traces that are the same up to
that content, on the same subject and nomm and with the same fuel, its outcomes are the same up to that
content. -/
theorem nommF_blur (code : Bell → Option Nomm) (gul : Noun) :
    ∀ (n : Nat) (t t' : Trace) (s : Noun) (nm : Nomm), t.map blurT = t'.map blurT →
      RunSpec.blur (nommF libT gul code n t s nm) = RunSpec.blur (nommF libT gul code n t' s nm) := by
  intro n
  induction n with
  | zero => intro t t' s nm _; rfl
  | succ n ih =>
    intro t t' s nm h
    rw [nommF_succ]
    cases nm with
    | cons p q =>
      exact blur_tbind (ih t t' s p h) fun a => blur_tbind (ih t t' s q h) fun b => rfl
    | n0 axis =>
      simp only [nommStep]
      cases slot? axis s with
      | none => exact blur_two h
      | some p => rfl
    | n1 k => rfl
    | n2 p q info =>
      cases info with
      | none =>
        refine blur_tbind (ih t t' s p h) fun s' => blur_tbind (ih t t' s q h) fun f' => ?_
        show RunSpec.blur (minkF libT gul n t s' f') = RunSpec.blur (minkF libT gul n t' s' f')
        rw [minkF_trace libT gul n t, minkF_trace libT gul n t']
        exact blur_app h _
      | some bk =>
        obtain ⟨b, k⟩ := bk
        refine blur_tbind (ih t t' s p h) fun s' => blur_tbind (ih t t' s q h) fun _ => ?_
        show RunSpec.blur ((code b).bind fun nb => nommF libT gul code n t s' nb) =
          RunSpec.blur ((code b).bind fun nb => nommF libT gul code n t' s' nb)
        cases code b with
        | none => rfl
        | some nb => exact ih t t' s' nb h
    | n3 p => exact blur_tbind (ih t t' s p h) fun _ => rfl
    | n4 p =>
      refine blur_tbind (ih t t' s p h) fun x => ?_
      cases x with
      | atom a => rfl
      | cell a b => exact blur_two h
    | n5 p q => exact blur_tbind (ih t t' s p h) fun a => blur_tbind (ih t t' s q h) fun b => rfl
    | n6 p q r =>
      refine blur_tbind (ih t t' s p h) fun x => ?_
      rcases x with (_ | _ | a) | ⟨a, b⟩
      · exact ih t t' s q h
      · exact ih t t' s r h
      · exact blur_two h
      · exact blur_two h
    | n7 p q => exact blur_tbind (ih t t' s p h) fun s' => ih t t' s' q h
    | n10 a v q =>
      simp only [nommStep]
      by_cases ha : a = 0
      · rw [if_pos ha, if_pos ha]; exact blur_two h
      · rw [if_neg ha, if_neg ha]
        refine blur_tbind (ih t t' s q h) fun x => blur_tbind (ih t t' s v h) fun y => ?_
        cases edit? a y x with
        | none => exact blur_two h
        | some r => rfl
    | n11s tag q body => exact blur_tbind (ih t t' s q h) fun _ => rfl
    | n11d tag hh q body =>
      refine blur_tbind (ih t t' s hh h) fun c => blur_tbind (ih _ _ s q ?_) fun _ => rfl
      cases stopTag tag
      · exact h
      · show ((tag, c) :: t).map blurT = ((tag, c) :: t').map blurT
        rw [List.map_cons, List.map_cons, h]
    | n12 p q =>
      refine blur_tbind (ih t t' s p h) fun r => blur_tbind (ih t t' s q h) fun path => ?_
      by_cases hg : gul = A 0
      · simp only [if_pos hg]; exact blur_two h
      · simp only [if_neg hg]
        cases libT.slam gul (C r path) with
        | none => rfl
        | some res =>
          show RunSpec.blur ((scryDecode res).bind _) = RunSpec.blur ((scryDecode res).bind _)
          cases scryDecode res with
          | none => rfl
          | some d =>
            cases d with
            | block => rfl
            | hunk => exact blur_two (by rw [List.map_cons, List.map_cons, h])
            | val v => rfl
    | mean p b q body k =>
      refine blur_tbind (ih t t' s p h) fun trap => blur_tbind (ih _ _ s q ?_) fun _ => rfl
      rw [List.map_cons, List.map_cons, h]

theorem blurFrame_mean (x : Noun) : blurFrame (Tag.mean, x) = (Tag.mean, A 0) := by
  simp [blurFrame]

theorem blurFrame_meac (x : Noun) : blurFrame (Tag.meac, x) = (Tag.mean, A 0) := by
  simp [blurFrame]

theorem blurFrame_meaf (x : Noun) : blurFrame (Tag.meaf, x) = (Tag.mean, A 0) := by
  simp [blurFrame]

/-- The case that `%mean` uses: two traces whose top frames are mean frames of any content, over the same
trace. -/
theorem nommF_blur_top (code : Bell → Option Nomm) (gul : Noun) (n : Nat) (t : Trace) (s : Noun) (nm : Nomm)
    (f f' : Frame) (h : blurT f = blurT f') :
    RunSpec.blur (nommF libT gul code n (f :: t) s nm) = RunSpec.blur (nommF libT gul code n (f' :: t) s nm) :=
  nommF_blur code gul n _ _ s nm (by rw [List.map_cons, List.map_cons, h])

/-! ## The reference over answers does not read the content of mean frames -/

set_option maxHeartbeats 1600000 in
/-- **The reference over answers does not read the content of mean frames, where the answers below its fuel do
not** (the twin of `nommF_blur`): `htr`, a direct call answered the same up to that content in two traces that are
the same up to it; `hmk`, an indirect call answered from a trace as from the empty trace.  Both are asked BELOW the
fuel only, so the fact can be proved of answers that are themselves a reference (`CallAns.ref`, `CallAns.cap`) by
induction on the fuel.  The frame of `%mean` (`ans.frm`) is the same on both sides: nothing is asked of it. -/
theorem nommA_blur_lt (gul : Noun) (ans : CallAns) :
    ∀ (n : Nat), (∀ m, m < n → ∀ b x t t', t.map blurT = t'.map blurT →
        RunSpec.blur (ans.ask m t x b) = RunSpec.blur (ans.ask m t' x b)) →
      (∀ m, m < n → ∀ t u f, ans.askN m t u f = (ans.askN m [] u f).map (Tone.app t)) →
      ∀ (t t' : Trace) (s : Noun) (nm : Nomm), t.map blurT = t'.map blurT →
        RunSpec.blur (nommA libT gul ans n t s nm) = RunSpec.blur (nommA libT gul ans n t' s nm) := by
  intro n
  induction n with
  | zero => intro _ _ t t' s nm _; rfl
  | succ n ih =>
    intro htr hmk t t' s nm h
    have ih := ih (fun m hm => htr m (Nat.lt_succ_of_lt hm)) (fun m hm => hmk m (Nat.lt_succ_of_lt hm))
    show RunSpec.blur (nommStepA libT gul (ans.ask n) (nommA libT gul ans n) (ans.askN n) ans.frm t s nm) =
      RunSpec.blur (nommStepA libT gul (ans.ask n) (nommA libT gul ans n) (ans.askN n) ans.frm t' s nm)
    cases nm with
    | cons p q =>
      exact blur_tbind (ih t t' s p h) fun a => blur_tbind (ih t t' s q h) fun b => rfl
    | n0 axis =>
      simp only [nommStepA]
      cases slot? axis s with
      | none => exact blur_two h
      | some p => rfl
    | n1 k => rfl
    | n2 p q info =>
      cases info with
      | none =>
        refine blur_tbind (ih t t' s p h) fun s' => blur_tbind (ih t t' s q h) fun f' => ?_
        show RunSpec.blur (ans.askN n t s' f') = RunSpec.blur (ans.askN n t' s' f')
        rw [hmk n (Nat.lt_succ_self n) t, hmk n (Nat.lt_succ_self n) t']
        exact blur_app h _
      | some bk =>
        obtain ⟨b, k⟩ := bk
        refine blur_tbind (ih t t' s p h) fun s' => blur_tbind (ih t t' s q h) fun _ => ?_
        exact htr n (Nat.lt_succ_self n) b s' t t' h
    | n3 p => exact blur_tbind (ih t t' s p h) fun _ => rfl
    | n4 p =>
      refine blur_tbind (ih t t' s p h) fun x => ?_
      cases x with
      | atom a => rfl
      | cell a b => exact blur_two h
    | n5 p q => exact blur_tbind (ih t t' s p h) fun a => blur_tbind (ih t t' s q h) fun b => rfl
    | n6 p q r =>
      refine blur_tbind (ih t t' s p h) fun x => ?_
      rcases x with (_ | _ | a) | ⟨a, b⟩
      · exact ih t t' s q h
      · exact ih t t' s r h
      · exact blur_two h
      · exact blur_two h
    | n7 p q => exact blur_tbind (ih t t' s p h) fun s' => ih t t' s' q h
    | n10 a v q =>
      simp only [nommStepA]
      by_cases ha : a = 0
      · rw [if_pos ha, if_pos ha]; exact blur_two h
      · rw [if_neg ha, if_neg ha]
        refine blur_tbind (ih t t' s q h) fun x => blur_tbind (ih t t' s v h) fun y => ?_
        cases edit? a y x with
        | none => exact blur_two h
        | some r => rfl
    | n11s tag q body => exact blur_tbind (ih t t' s q h) fun _ => rfl
    | n11d tag hh q body =>
      refine blur_tbind (ih t t' s hh h) fun c => blur_tbind (ih _ _ s q ?_) fun _ => rfl
      cases stopTag tag
      · exact h
      · show ((tag, c) :: t).map blurT = ((tag, c) :: t').map blurT
        rw [List.map_cons, List.map_cons, h]
    | n12 p q =>
      refine blur_tbind (ih t t' s p h) fun r => blur_tbind (ih t t' s q h) fun path => ?_
      by_cases hg : gul = A 0
      · simp only [if_pos hg]; exact blur_two h
      · simp only [if_neg hg]
        cases libT.slam gul (C r path) with
        | none => rfl
        | some res =>
          show RunSpec.blur ((scryDecode res).bind _) = RunSpec.blur ((scryDecode res).bind _)
          cases scryDecode res with
          | none => rfl
          | some d =>
            cases d with
            | block => rfl
            | hunk => exact blur_two (by rw [List.map_cons, List.map_cons, h])
            | val v => rfl
    | mean p b q body k =>
      refine blur_tbind (ih t t' s p h) fun trap => blur_tbind (ih _ _ s q ?_) fun _ => rfl
      rw [List.map_cons, List.map_cons, h]

/-- **The reference over the answers that the oracle of the code stands for does not read the content of mean
frames** (fields `tr`, `mkTr` of `OracleAtA`), at every fuel. -/
theorem nommA_blur {σ : Type} {O : Oracle σ} {ans : CallAns} {gul : Noun} {code : Bell → Option Nomm}
    {env : CallEnv} {n k : Nat} (hO : OracleAtA O ans gul code env n k) (m : Nat) (t t' : Trace) (s : Noun)
    (nm : Nomm) (h : t.map blurT = t'.map blurT) :
    RunSpec.blur (nommA libT gul ans m t s nm) = RunSpec.blur (nommA libT gul ans m t' s nm) :=
  nommA_blur_lt gul ans m (fun m' _ b x t t' h => hO.tr m' b x t t' h) (fun m' _ t u f => hO.mkTr m' t u f)
    t t' s nm h

/-- The case that `%mean` uses (the twin of `nommF_blur_top`): two traces whose top frames are mean frames of any
content, over the same trace. -/
theorem nommA_blur_top {σ : Type} {O : Oracle σ} {ans : CallAns} {gul : Noun} {code : Bell → Option Nomm}
    {env : CallEnv} {n k : Nat} (hO : OracleAtA O ans gul code env n k) (m : Nat) (t : Trace) (s : Noun)
    (nm : Nomm) (f f' : Frame) (h : blurT f = blurT f') :
    RunSpec.blur (nommA libT gul ans m (f :: t) s nm) = RunSpec.blur (nommA libT gul ans m (f' :: t) s nm) :=
  nommA_blur hO m _ _ s nm (by rw [List.map_cons, List.map_cons, h])

end Formalization.SkaModel.RunSpec
