import proofs.Sound.Backward.BwdTraceIn

/-! # The library read as its scry call: the executor and the reference grow with it

Route (B) of the backward bridge (`BwdAbs.lean`) needs "the reference over total answers returns" (`nommO_retL` below).
At the scry gate `A 0` that is so; at another gate the reference makes the scry call of `%12` (a direct Nock call
of the gate; `lib.slam` only names it), which need not return.  The lift of route (B) to every gate makes that
call total too, in a LIBRARY: the executor (`localPole`, `Pole.spy`), `minkStep`, `nommStep` and `nommO` read the
library ONLY as `(lib.slam gul (C ref pax)).bind scryDecode` (`scryAt`).  This file has the four statements that
the lift itself (`BwdLift.lean`) rests on:

1. `execEntry_lib_mono`, `Run_lib_mono`: THE EXECUTOR GROWS WITH THE LIBRARY.  A run that returns at a library
   returns the same at every library that answers more scry calls (`ScryLe`); the oracle is not touched.
2. `nommO_badL`: THE REFERENCE COMES BACK, across two libraries: where the answers and the
   scry call at `lib'` are those at `lib` or are `Bad` (a class of outcomes that holds no product), the outcome
   of the reference at `lib'` is that at `lib`, or is `Bad`.  The fake of the scry call falls into the two
   classes that exist: a fake hunk IS a crash, a fake block IS a block.
3. `nommO_retL`: TOTALITY at a library whose scry call is total, at every gate;
   `nommF_lib`, `minkF_lib`: the reference with fuel grows with the library.
4. `totL k lib`: the two total libraries (`k`: `false` a block, `true` a hunk where the call of `lib` does not
   return or does not decode), with `scryLe_totL`, `totL_total`, `totL_fake_block`, `totL_fake_crash`.
5. `minkF_gate0`, `frameRel_lib`, `stands_lib`: THE RENDERER'S `+mack` DOES NOT READ THE SCRY CALL, so the
   relation of frames (`FrameRel`: `MackRel`, `MackSame`) is the same at every two libraries.

`LibAt` is a class with no field; the forms of `proofs/Sound/Compile` that take the library from the section
(`runOps`, `blockStep`, `runFrom`, `Run`) are written here at a NAMED library with the instance given (`@runFrom lib
⟨⟩`), since two instances in one context are not told apart by the name of the library (`LibAt` has an `outParam`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. The scry call of a library -/

/-- **What the scry call of a library answers**, decoded: `none` where the call does not return or its product
is not of the three forms. -/
def scryAt (lib : Lib) (g x : Noun) : Option ScryRes := (lib.slam g x).bind scryDecode

/-- **The order of libraries**: `lib'` answers every scry call that `lib` answers, with the same answer. -/
def ScryLe (lib lib' : Lib) : Prop := ∀ g x d, scryAt lib g x = some d → scryAt lib' g x = some d

theorem slam_bind {α : Type} (lib : Lib) (g x : Noun) (k : ScryRes → Option α) :
    ((lib.slam g x).bind fun res => (scryDecode res).bind k) = (scryAt lib g x).bind k := by
  unfold scryAt
  cases lib.slam g x <;> rfl

/-- The tail of `%12` grows with the library. -/
theorem scryTail_le {α : Type} {lib lib' : Lib} (hl : ScryLe lib lib') (gul x : Noun) (c : Option α)
    (k : ScryRes → Option α) :
    OptLe (if gul = A 0 then c else (lib.slam gul x).bind fun res => (scryDecode res).bind k)
      (if gul = A 0 then c else (lib'.slam gul x).bind fun res => (scryDecode res).bind k) := by
  by_cases hg : gul = A 0
  · rw [ite_eq_left hg, ite_eq_left hg]; exact OptLe.refl _
  · rw [ite_eq_right hg, ite_eq_right hg, slam_bind, slam_bind]
    intro a h
    obtain ⟨d, hd, hk⟩ := Option.bind_eq_some_iff.1 h
    exact Option.bind_eq_some_iff.2 ⟨d, hl _ _ _ hd, hk⟩

/-! ## 2. The reference with fuel grows with the library -/

theorem minkStep_lib {lib lib' : Lib} (hl : ScryLe lib lib') (gul : Noun)
    {go go' : Trace → Noun → Noun → Option Tone} (h : ∀ t s f, OptLe (go t s f) (go' t s f)) (trace : Trace)
    (s f : Noun) : OptLe (minkStep lib gul go trace s f) (minkStep lib' gul go' trace s f) := by
  unfold minkStep
  split
  all_goals first
    | exact OptLe.refl _
    | skip
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => h _ _ _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · refine OptLe.tbind (h _ _ _) fun t => ?_
    split
    · exact h _ _ _
    · exact h _ _ _
    · exact OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => h _ _ _
  · exact OptLe.tbind (h _ _ _) fun _ => h _ _ _
  · refine OptLe.tbind (h _ _ _) fun core => ?_
    split
    · exact OptLe.refl _
    · exact h _ _ _
  · split
    · exact OptLe.refl _
    · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => OptLe.refl _
  · exact OptLe.tbind (h _ _ _) fun _ => OptLe.tbind (h _ _ _) fun _ => scryTail_le hl gul _ _ _

/-- **`+mink` with fuel grows with the library.** -/
theorem minkF_lib {lib lib' : Lib} (hl : ScryLe lib lib') (gul : Noun) :
    ∀ (n : Nat) (t : Trace) (s f : Noun), OptLe (minkF lib gul n t s f) (minkF lib' gul n t s f)
  | 0, _, _, _ => fun _ h => by simp [minkF] at h
  | n + 1, t, s, f => minkStep_lib hl gul (fun t s f => minkF_lib hl gul n t s f) t s f

theorem nommStep_lib {lib lib' : Lib} (hl : ScryLe lib lib') (gul : Noun) (code : Bell → Option Nomm)
    {go go' : Trace → Noun → Nomm → Option Tone} {mk mk' : Trace → Noun → Noun → Option Tone}
    (hg : ∀ t s n, OptLe (go t s n) (go' t s n)) (hm : ∀ t s f, OptLe (mk t s f) (mk' t s f))
    (t : Trace) (s : Noun) (nm : Nomm) :
    OptLe (nommStep lib gul code go mk t s nm) (nommStep lib' gul code go' mk' t s nm) := by
  cases nm with
  | cons p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n0 _ => exact OptLe.refl _
  | n1 _ => exact OptLe.refl _
  | n2 p q info =>
    cases info with
    | none => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => hm _ _ _
    | some i =>
      exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ =>
        OptLe.bind (OptLe.refl _) fun _ => hg _ _ _
  | n3 p => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n4 p => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n5 p q => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n6 p q r =>
    refine OptLe.tbind (hg _ _ _) fun v => ?_
    split
    · exact hg _ _ _
    · exact hg _ _ _
    · exact OptLe.refl _
  | n7 p q => exact OptLe.tbind (hg _ _ _) fun _ => hg _ _ _
  | n10 a v q =>
    simp only [nommStep]
    split
    · exact OptLe.refl _
    · exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11s _ q _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n11d _ h q _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _
  | n12 p q =>
    exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => scryTail_le hl gul _ _ _
  | mean p _ q _ _ => exact OptLe.tbind (hg _ _ _) fun _ => OptLe.tbind (hg _ _ _) fun _ => OptLe.refl _

/-- **The reference with fuel grows with the library.** -/
theorem nommF_lib {lib lib' : Lib} (hl : ScryLe lib lib') (gul : Noun) (code : Bell → Option Nomm) :
    ∀ (n : Nat) (t : Trace) (s : Noun) (nm : Nomm),
      OptLe (nommF lib gul code n t s nm) (nommF lib' gul code n t s nm)
  | 0, _, _, _ => fun _ h => by simp [nommF] at h
  | n + 1, t, s, nm => nommStep_lib hl gul code (fun t s nm => nommF_lib hl gul code n t s nm)
      (fun t s f => minkF_lib hl gul n t s f) t s nm

/-! ## 3. The executor grows with the library -/

theorem localPole_lib {lib lib' : Lib} (hl : ScryLe lib lib') (scry : Noun) (pl : Pole) (regs : Regs) (tr : Trace)
    (x : Tone × Regs × Trace) (h : localPole lib scry pl regs tr = some x) :
    localPole lib' scry pl regs tr = some x := by
  cases pl with
  | spy e p d =>
    simp only [localPole] at h ⊢
    by_cases hs : scry = A 0
    · rw [ite_eq_left hs] at h ⊢; exact h
    · rw [ite_eq_right hs] at h ⊢
      obtain ⟨ref, he, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨pax, hp, h⟩ := Option.bind_eq_some_iff.1 h
      refine Option.bind_eq_some_iff.2 ⟨ref, he, Option.bind_eq_some_iff.2 ⟨pax, hp, ?_⟩⟩
      rw [slam_bind] at h ⊢
      obtain ⟨dr, hd, h⟩ := Option.bind_eq_some_iff.1 h
      exact Option.bind_eq_some_iff.2 ⟨dr, hl _ _ _ hd, h⟩
  | _ => exact h

theorem execPole_lib {lib lib' : Lib} (hl : ScryLe lib lib') (O : Oracle σ) (scry : Noun) (pl : Pole) (st : σ)
    (regs : Regs) (tr : Trace) (x : Tone × Regs × Trace × σ) (h : execPole lib O scry st pl regs tr = some x) :
    execPole lib' O scry st pl regs tr = some x := by
  cases pl with
  | spy e p d =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact Option.map_eq_some_iff.2 ⟨y, localPole_lib hl scry _ regs tr y hy, rfl⟩
  | _ => exact h

theorem runOps_lib_le {lib lib' : Lib} (hl : ScryLe lib lib') (O : Oracle σ) (scry : Noun) :
    ∀ (n : Nat) (ps : List Pole), ps.length ≤ n → ∀ (st : σ) (regs : Regs) (tr : Trace) (x : Tone × Regs × Trace × σ),
      @runOps lib ⟨⟩ σ O scry st regs tr ps = some x → @runOps lib' ⟨⟩ σ O scry st regs tr ps = some x
  | _, [], _, st, regs, tr, x, h => by
    rw [@runOps_nil lib ⟨⟩] at h
    rw [@runOps_nil lib' ⟨⟩]
    exact h
  | 0, p :: rest, hn, _, _, _, _, _ => absurd hn (by simp)
  | n + 1, p :: rest, hn, st, regs, tr, x, h => by
    rw [@runOps_cons lib ⟨⟩] at h
    rw [@runOps_cons lib' ⟨⟩]
    simp only [libT] at h ⊢
    cases hp : execPole lib O scry st p regs tr with
    | none => rw [hp] at h; cases h
    | some y =>
      rw [hp] at h
      rw [execPole_lib hl O scry p st regs tr y hp]
      obtain ⟨ton, regs', tr', st'⟩ := y
      cases ton with
      | zero v =>
        simp only [Option.bind_some] at h ⊢
        cases htp : takeParts (O.rets st') p regs' rest with
        | none => rw [htp] at h; cases h
        | some z =>
          rw [htp] at h
          simp only [Option.bind_some] at h ⊢
          exact runOps_lib_le hl O scry n z.2
            (Nat.le_trans (takeParts_length htp) (Nat.le_of_succ_le_succ hn)) st' z.1 tr' x h
      | one v => exact h
      | two v => exact h

/-- The ops of a block return the same at a library that answers more scry calls.  By the length of the ops: a call
that returns hands the parts of its product to the `%rtl` ops right behind it. -/
theorem runOps_lib {lib lib' : Lib} (hl : ScryLe lib lib') (O : Oracle σ) (scry : Noun)
    (ps : List Pole) (st : σ) (regs : Regs) (tr : Trace) (x : Tone × Regs × Trace × σ)
    (h : @runOps lib ⟨⟩ σ O scry st regs tr ps = some x) : @runOps lib' ⟨⟩ σ O scry st regs tr ps = some x :=
  runOps_lib_le hl O scry ps.length ps (Nat.le_refl _) st regs tr x h

theorem blockStep_lib {lib lib' : Lib} (hl : ScryLe lib lib') (O : Oracle σ) (scry : Noun) (b : Blob)
    (rqs : List Req) (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) (x : BOut σ)
    (h : @blockStep lib ⟨⟩ σ O scry b rqs st regs tr j = some x) :
    @blockStep lib' ⟨⟩ σ O scry b rqs st regs tr j = some x := by
  unfold blockStep at h ⊢
  cases hp : evalPass j.args b.par regs with
  | none => simp only [hp] at h; cases h
  | some regs1 =>
    simp only [hp, Option.bind_some] at h ⊢
    cases hq : List.foldlM fillReq regs1 rqs with
    | none => simp only [hq] at h ⊢; exact h
    | some regs2 =>
      simp only [hq] at h ⊢
      cases ho : @runOps lib ⟨⟩ σ O scry st regs2 tr b.body with
      | none => simp only [ho] at h; cases h
      | some y =>
        simp only [ho, Option.bind_some] at h
        rw [runOps_lib hl O scry b.body st regs2 tr y ho]
        simp only [Option.bind_some]
        exact h

/-- **A run that returns at a library returns the same at a library that answers more scry calls.** -/
theorem runFrom_lib {lib lib' : Lib} (hl : ScryLe lib lib') (O : Oracle σ) (scry : Noun) (bl : TM Blob)
    (rq : List Req) :
    ∀ (st : σ) (regs : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      @runFrom lib ⟨⟩ σ O bl rq scry st regs tr j = some r → @runFrom lib' ⟨⟩ σ O bl rq scry st regs tr j = some r := by
  apply @runFrom_induct lib ⟨⟩
  intro st regs trace j b x r hb hx hrec
  rw [@runFrom_eq lib' ⟨⟩, hb]
  simp only [Option.bind_some]
  rw [blockStep_lib hl O scry b _ st regs trace j x hx]
  simp only [Option.bind_some]
  cases x with
  | inl r' => simp only [runCont]; rw [hrec]
  | inr y => obtain ⟨st', regs', tr', j'⟩ := y; exact hrec.2

/-- **THE EXECUTOR GROWS WITH THE LIBRARY**: a straight that returns at a library returns the same at every
library that answers more scry calls.  The oracle is the same on both sides. -/
theorem execEntry_lib_mono {lib lib' : Lib} (hl : ScryLe lib lib') (O : Oracle σ) (st : σ) (c : Straight TM)
    (vals : List Noun) (t : Trace) (gul : Noun) (r : Tone × σ) (h : execEntry lib O st c vals t gul = some r) :
    execEntry lib' O st c vals t gul = some r := by
  have e := @execEntry_runFrom lib ⟨⟩ σ O st c vals t gul
  have e' := @execEntry_runFrom lib' ⟨⟩ σ O st c vals t gul
  simp only [libT] at e e'
  rw [e] at h
  rw [e']
  exact runFrom_lib hl O gul c.blocks [] _ _ _ _ r h

/-- **The same for the closed code of a state of the walk** (`Run`). -/
theorem Run_lib_mono {lib lib' : Lib} (hl : ScryLe lib lib') (w : World σ) (s : GenSf TM) (t : Jmp)
    (rq : List Req) (gul : Noun) (mine : Rets) (r : Tone) (h : @Run lib ⟨⟩ σ w s t rq gul mine = some r) :
    @Run lib' ⟨⟩ σ w s t rq gul mine = some r := by
  unfold Run at h ⊢
  obtain ⟨⟨s1, rq1, store1⟩, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨g1, hg, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
  exact Option.bind_eq_some_iff.2 ⟨(s1, rq1, store1), hx, Option.bind_eq_some_iff.2 ⟨g1, hg,
    Option.map_eq_some_iff.2 ⟨y, runFrom_lib hl _ _ _ _ _ _ _ _ y hy, rfl⟩⟩⟩

/-! ## 4. The reference over answers across two libraries -/

/-- **THE REFERENCE COMES BACK** (across two libraries).  Where the answers of `ask'`, `mk'` are
those of `ask`, `mk` or are `Bad`, and the scry call of `lib'` at the gate is that of `lib`, or `lib` does not
answer it and `lib'` answers a block (when every block is `Bad`) or a hunk (when every crash is `Bad`): the
outcome of the reference at `lib'` over `ask'`, `mk'` is that of the reference at `lib` over `ask`, `mk`, or is
`Bad`. -/
theorem nommO_badL (lib lib' : Lib) (gul : Noun) {Bad : Tone → Prop} (hB : ∀ v, ¬ Bad (Tone.zero v))
    (hl : ∀ x, scryAt lib' gul x = scryAt lib gul x ∨ (scryAt lib gul x = none ∧
      ((scryAt lib' gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
        (scryAt lib' gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t)))))
    {ask ask' : Trace → Noun → Bell → Option Tone} {mk mk' : Trace → Noun → Noun → Option Tone}
    (ha : ∀ t s b r, ask' t s b = some r → ask t s b = some r ∨ Bad r)
    (hm : ∀ t s f r, mk' t s f = some r → mk t s f = some r ∨ Bad r) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun) (r : Tone), nommO lib' gul ask' mk' t s nm = some r →
      nommO lib gul ask mk t s nm = some r ∨ Bad r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun b r h => Or.inl h) h) h
  | n0 ax => intro t s r h; simp only [nommO] at h ⊢; exact Or.inl h
  | n1 k => intro t s r h; simp only [nommO] at h ⊢; exact Or.inl h
  | n2 p q info ihp ihq =>
    intro t s r h
    cases info with
    | none =>
      simp only [nommO] at h ⊢
      exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun f' r h => hm t a f' r h) h) h
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO] at h ⊢
      exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun _ r h => ha t a b r h) h) h
  | n3 p ih =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ih t s) (fun a r h => Or.inl h) h
  | n4 p ih =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ih t s) (fun a r h => Or.inl h) h
  | n5 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun b r h => Or.inl h) h) h
  | n6 p q r0 ihp ihq ihr =>
    intro t s r h
    simp only [nommO] at h ⊢
    refine tbind_bad hB (ihp t s) (fun v r h => ?_) h
    cases v with
    | cell a b => exact Or.inl h
    | atom n =>
      cases n with
      | zero => exact ihq t s r h
      | succ n =>
        cases n with
        | zero => exact ihr t s r h
        | succ n => exact Or.inl h
  | n7 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun a r h => ihq t a r h) h
  | n10 a v q ihv ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    by_cases h0 : a = 0
    · simp only [ite_eq_left h0] at h ⊢
      exact Or.inl h
    · simp only [ite_eq_right h0] at h ⊢
      exact tbind_bad hB (ihq t s) (fun tt r h => tbind_bad hB (ihv t s) (fun x r h => Or.inl h) h) h
  | n11s tag q body ih =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ih t s) (fun a r h => Or.inl h) h
  | n11d tag hh q body ihh ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihh t s) (fun c r h => tbind_bad hB (ihq _ s) (fun b r h => Or.inl h) h) h
  | n12 p q ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    refine tbind_bad hB (ihp t s) (fun a r h => tbind_bad hB (ihq t s) (fun b r h => ?_) h) h
    by_cases hg : gul = A 0
    · rw [ite_eq_left hg] at h ⊢; exact Or.inl h
    · rw [ite_eq_right hg, slam_bind] at h
      rw [ite_eq_right hg, slam_bind]
      rcases hl (C a b) with e | ⟨-, ⟨e, hbad⟩ | ⟨e, hbad⟩⟩
      · rw [e] at h; exact Or.inl h
      · rw [e] at h; cases h; exact Or.inr (hbad _)
      · rw [e] at h; cases h; exact Or.inr (hbad _)
  | mean p b q body k ihp ihq =>
    intro t s r h
    simp only [nommO] at h ⊢
    exact tbind_bad hB (ihp t s) (fun c r h => tbind_bad hB (ihq _ s) (fun b r h => Or.inl h) h) h

/-- **TOTALITY at a library whose scry call is total, at every gate**: over answers that always return, the
reference returns. -/
theorem nommO_retL (lib : Lib) (gul : Noun) (hs : ∀ x, ∃ d, scryAt lib gul x = some d)
    {ask : Trace → Noun → Bell → Option Tone} {mk : Trace → Noun → Noun → Option Tone}
    (ha : ∀ t s b, ∃ r, ask t s b = some r) (hm : ∀ t s f, ∃ r, mk t s f = some r) :
    ∀ (nm : Nomm) (t : Trace) (s : Noun), ∃ r, nommO lib gul ask mk t s nm = some r := by
  intro nm
  induction nm with
  | cons p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq t s) fun _ => ⟨_, rfl⟩
  | n0 ax =>
    intro t s
    simp only [nommO]
    cases slot? ax s <;> exact ⟨_, rfl⟩
  | n1 k => intro t s; exact ⟨_, rfl⟩
  | n2 p q info ihp ihq =>
    intro t s
    cases info with
    | none =>
      simp only [nommO]
      exact tbind_returns (ihp t s) fun s' => tbind_returns (ihq t s) fun f' => hm t s' f'
    | some i =>
      obtain ⟨b, k⟩ := i
      simp only [nommO]
      exact tbind_returns (ihp t s) fun s' => tbind_returns (ihq t s) fun _ => ha t s' b
  | n3 p ih =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ih t s) fun _ => ⟨_, rfl⟩
  | n4 p ih =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ih t s) fun x => by cases x <;> exact ⟨_, rfl⟩
  | n5 p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq t s) fun _ => ⟨_, rfl⟩
  | n6 p q r ihp ihq ihr =>
    intro t s
    simp only [nommO]
    refine tbind_returns (ihp t s) fun v => ?_
    cases v with
    | cell a b => exact ⟨_, rfl⟩
    | atom n =>
      cases n with
      | zero => exact ihq t s
      | succ n =>
        cases n with
        | zero => exact ihr t s
        | succ n => exact ⟨_, rfl⟩
  | n7 p q ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun s' => ihq t s'
  | n10 a v q ihv ihq =>
    intro t s
    simp only [nommO]
    split
    · exact ⟨_, rfl⟩
    · exact tbind_returns (ihq t s) fun tt => tbind_returns (ihv t s) fun x => by
        cases edit? a x tt <;> exact ⟨_, rfl⟩
  | n11s tag q body ih =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ih t s) fun _ => ⟨_, rfl⟩
  | n11d tag hh q body ihh ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihh t s) fun _ => tbind_returns (ihq _ s) fun _ => ⟨_, rfl⟩
  | n12 p q ihp ihq =>
    intro t s
    simp only [nommO]
    refine tbind_returns (ihp t s) fun a => tbind_returns (ihq t s) fun b => ?_
    by_cases hg : gul = A 0
    · exact ⟨_, ite_eq_left hg⟩
    · rw [ite_eq_right hg, slam_bind]
      obtain ⟨d, hd⟩ := hs (C a b)
      rw [hd]
      cases d <;> exact ⟨_, rfl⟩
  | mean p b q body k ihp ihq =>
    intro t s
    simp only [nommO]
    exact tbind_returns (ihp t s) fun _ => tbind_returns (ihq _ s) fun _ => ⟨_, rfl⟩

/-! ## 5. The two total libraries -/

/-- **A library whose scry call is total**: the call of `lib` where it returns a noun of the three forms; else a
block (`k = false`: the atom `0`) or a hunk (`k = true`: `[0 0]`).  The other fields are those of `lib`. -/
noncomputable def totL (k : Bool) (lib : Lib) : Lib :=
  { lib with slam := fun g x => if (scryAt lib g x).isSome then lib.slam g x
      else some (if k then C (A 0) (A 0) else A 0) }

theorem scryAt_totL_some {k : Bool} {lib : Lib} {g x : Noun} {d : ScryRes} (h : scryAt lib g x = some d) :
    scryAt (totL k lib) g x = some d := by
  have e : (totL k lib).slam g x = lib.slam g x := by
    show (if (scryAt lib g x).isSome then lib.slam g x else _) = _
    rw [h]; rfl
  unfold scryAt at h ⊢
  rw [e]; exact h

theorem scryAt_totL_none {k : Bool} {lib : Lib} {g x : Noun} (h : scryAt lib g x = none) :
    scryAt (totL k lib) g x = some (if k then ScryRes.hunk else ScryRes.block) := by
  have e : (totL k lib).slam g x = some (if k then C (A 0) (A 0) else A 0) := by
    show (if (scryAt lib g x).isSome then lib.slam g x else _) = _
    rw [h]; rfl
  unfold scryAt
  rw [e]
  cases k <;> rfl

/-- The library is below its totalizations. -/
theorem scryLe_totL (k : Bool) (lib : Lib) : ScryLe lib (totL k lib) := fun _ _ _ h => scryAt_totL_some h

/-- The scry call of a totalization is total. -/
theorem totL_total (k : Bool) (lib : Lib) (g x : Noun) : ∃ d, scryAt (totL k lib) g x = some d := by
  cases h : scryAt lib g x with
  | none => exact ⟨_, scryAt_totL_none h⟩
  | some d => exact ⟨d, scryAt_totL_some h⟩

/-- The hypothesis of `nommO_badL` at the totalization by a block, for a class that holds every block. -/
theorem totL_fake_block (lib : Lib) (gul : Noun) {Bad : Tone → Prop} (hb : ∀ p, Bad (Tone.one p)) (x : Noun) :
    scryAt (totL false lib) gul x = scryAt lib gul x ∨ (scryAt lib gul x = none ∧
      ((scryAt (totL false lib) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
        (scryAt (totL false lib) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t)))) := by
  cases h : scryAt lib gul x with
  | none => exact Or.inr ⟨rfl, Or.inl ⟨scryAt_totL_none h, hb⟩⟩
  | some d => exact Or.inl (scryAt_totL_some h)

/-- The same at the totalization by a hunk, for a class that holds every crash. -/
theorem totL_fake_crash (lib : Lib) (gul : Noun) {Bad : Tone → Prop} (hb : ∀ t, Bad (Tone.two t)) (x : Noun) :
    scryAt (totL true lib) gul x = scryAt lib gul x ∨ (scryAt lib gul x = none ∧
      ((scryAt (totL true lib) gul x = some ScryRes.block ∧ ∀ p, Bad (Tone.one p)) ∨
        (scryAt (totL true lib) gul x = some ScryRes.hunk ∧ ∀ t, Bad (Tone.two t)))) := by
  cases h : scryAt lib gul x with
  | none => exact Or.inr ⟨rfl, Or.inr ⟨scryAt_totL_none h, hb⟩⟩
  | some d => exact Or.inl (scryAt_totL_some h)

/-! ## 6. The renderer's `+mack` does not read the scry call

`+mack` of a trap is `+mink` with no scry gate (`A 0`), and at the gate `A 0` the case of `%12` crashes before the
scry call.  So `MackRel`, `MackSame`, hence `FrameRel` and "the trace stands" (`Stands`), are the same at every
two libraries: a relation of frames got at a total library is the relation at the real one. -/

theorem minkStep_gate0 (lib lib' : Lib) (go : Trace → Noun → Noun → Option Tone) (trace : Trace) (s f : Noun) :
    minkStep lib (A 0) go trace s f = minkStep lib' (A 0) go trace s f := by
  unfold minkStep
  split
  all_goals first
    | rfl
    | simp only [ite_eq_left (rfl : A 0 = A 0)]

/-- **`+mink` with no scry gate is the same at every library.** -/
theorem minkF_gate0 (lib lib' : Lib) : ∀ (n : Nat), minkF lib (A 0) n = minkF lib' (A 0) n
  | 0 => rfl
  | n + 1 => by
    funext t s f
    show minkStep lib (A 0) (minkF lib (A 0) n) t s f = minkStep lib' (A 0) (minkF lib' (A 0) n) t s f
    rw [minkF_gate0 lib lib' n]
    exact minkStep_gate0 lib lib' _ t s f

theorem mink_gate0 (lib lib' : Lib) (t : Trace) (s f : Noun) (r : Tone) :
    Mink lib (A 0) t s f r ↔ Mink lib' (A 0) t s f r := by
  unfold Mink
  constructor
  · rintro ⟨n, h⟩; exact ⟨n, by rw [← minkF_gate0 lib lib' n]; exact h⟩
  · rintro ⟨n, h⟩; exact ⟨n, by rw [minkF_gate0 lib lib' n]; exact h⟩

theorem mackRel_lib (lib lib' : Lib) {trap n : Noun} (h : MackRel lib trap n) : MackRel lib' trap n := by
  obtain ⟨a, b, e, hm⟩ := h
  exact ⟨a, b, e, (mink_gate0 lib lib' _ _ _ _).1 hm⟩

theorem mackSame_lib (lib lib' : Lib) {trap' trap : Noun} (h : MackSame lib trap' trap) :
    MackSame lib' trap' trap := by
  obtain ⟨a', b', a, b, e', e, hz, hr⟩ := h
  refine ⟨a', b', a, b, e', e, fun n => ?_, ?_⟩
  · rw [← mink_gate0 lib lib', ← mink_gate0 lib lib']; exact hz n
  · constructor
    · rintro ⟨r, h⟩
      obtain ⟨r2, h2⟩ := hr.1 ⟨r, (mink_gate0 lib lib' _ _ _ _).2 h⟩
      exact ⟨r2, (mink_gate0 lib lib' _ _ _ _).1 h2⟩
    · rintro ⟨r, h⟩
      obtain ⟨r2, h2⟩ := hr.2 ⟨r, (mink_gate0 lib lib' _ _ _ _).2 h⟩
      exact ⟨r2, (mink_gate0 lib lib' _ _ _ _).1 h2⟩

/-- **A frame that stands for a frame of `+mink` at a library stands for it at every library.**  (By the
constructors as they are found: the premises that read the library are `MackRel` and `MackSame` only.) -/
theorem frameRel_lib (lib lib' : Lib) {N : Needs} {fi fm : Frame} (h : FrameRel lib N fi fm) :
    FrameRel lib' N fi fm := by
  cases h
  all_goals
    constructor
    all_goals first
      | assumption
      | exact mackRel_lib lib lib' (by assumption)
      | exact mackSame_lib lib lib' (by assumption)

theorem forall2_frameRel_lib (lib lib' : Lib) {N : Needs} {t tm : Trace} (h : Forall2 (FrameRel lib N) t tm) :
    Forall2 (FrameRel lib' N) t tm := by
  induction h with
  | nil => exact Forall2.nil
  | cons hf _ ih => exact Forall2.cons (frameRel_lib lib lib' hf) ih

/-- **"The trace stands" is the same at every two libraries.** -/
theorem stands_lib (lib lib' : Lib) {N : Needs} {t : Trace} : Stands lib N t ↔ Stands lib' N t :=
  ⟨fun ⟨tm, h⟩ => ⟨tm, forall2_frameRel_lib lib lib' h⟩, fun ⟨tm, h⟩ => ⟨tm, forall2_frameRel_lib lib' lib h⟩⟩

end Formalization.SkaModel.RunSpec
