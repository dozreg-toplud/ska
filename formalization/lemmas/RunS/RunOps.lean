import lemmas.RunS.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # What an op writes, and an op under two renamings (track RN1, 2026-12-11)

Facts about one op, a body and a terminator of the interpreter of the model that do not depend on where the
registers lie.

1. An op writes its destination only, and an op that goes on has written it (`Wrote`, `execPole_wrote`,
   `runOps_wrote`).
2. The passing of arguments writes the parameters only, a terminator leaves the store, and a block step leaves
   a register that the block does not define and that no request at it names (`Keeps`, `blockStep_keep`).
3. One store, two renamings: an op, a body, a terminator, a block renamed by `u` and by `u'` do the same on a
   store on which no register read can tell `u` from `u'`, when the two agree on every register written and on
   the arguments of the jumps (`execPole_ren2`, `runOps_ren2`, `finStep_ren2`, `blockStep_ren2`).  This is how a block that reads a register through a proxy runs the same
   after `+sect` gave the proxy another definition that holds the same noun.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. An op writes its destination only -/

theorem get_store_self (m : Regs) (d : Nat) (v : Noun) : HoonMap.get (store d v m) d = some (some v) := by
  unfold store; rw [HoonMap.get_put, if_pos rfl]

/-- What an op with the tone `t` made of the store `m`: it wrote its destination, or it left the store and did not
go on with a destination unwritten. -/
def Wrote (p : Pole) (m : Regs) (t : Tone) (a : Regs) : Prop :=
  (a = m ∧ ∀ z, t = Tone.zero z → Opt.aliasDst p = none) ∨ ∃ d u, Opt.aliasDst p = some d ∧ a = HoonMap.put m d u

theorem localPole_wrote {scry : Noun} {p : Pole} {m : Regs} {tr : Trace} {t : Tone} {a : Regs} {tr' : Trace}
    (h : localPole libT scry p m tr = some (t, a, tr')) : Wrote p m t a := by
  cases p with
  | imm n d =>
    simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
  | mov s d =>
    simp only [localPole, move] at h
    cases e : HoonMap.get m s with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.map_some, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inr ⟨d, w, rfl, h.2.1.symm⟩
  | inc s d =>
    simp only [localPole] at h
    cases e : read s m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases w with
      | atom k =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
      | cell _ _ =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | con hh tt d =>
    simp only [localPole] at h
    cases e : read hh m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases e2 : read tt m with
      | none => rw [e2] at h; cases h
      | some w2 =>
        rw [e2] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
  | hed s d =>
    simp only [localPole] at h
    cases e : read s m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases w with
      | atom k => cases h
      | cell _ _ =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
  | tal s d =>
    simp only [localPole] at h
    cases e : read s m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases w with
      | atom k => cases h
      | cell _ _ =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
  | cel s =>
    simp only [localPole] at h
    cases e : read s m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases w <;> (simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩)
  | lob s =>
    simp only [localPole] at h
    cases e : read s m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some] at h
      split at h <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩)
  | equ l r =>
    simp only [localPole] at h
    cases e : read l m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases e2 : read r m with
      | none => rw [e2] at h; cases h
      | some w2 =>
        rw [e2] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hsp _ _ => simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hse _ _ => simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hdp n s _ =>
    simp only [localPole] at h
    split at h
    · cases e : read s m with
      | none => rw [e] at h; cases h
      | some w =>
        rw [e] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hde n _ _ =>
    simp only [localPole] at h
    split at h
    · cases e : popTrace tr with
      | none => rw [e] at h; cases h
      | some w =>
        rw [e] at h
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hmp aa v _ =>
    simp only [localPole] at h
    cases e : v.mapM (read · m) with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hme _ _ _ =>
    simp only [localPole] at h
    cases e : popTrace tr with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hcp _ _ => simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hce _ _ =>
    simp only [localPole] at h
    cases e : popTrace tr with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | spy e s d =>
    simp only [localPole] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
    · cases e1 : read e m with
      | none => rw [e1] at h; cases h
      | some w =>
        rw [e1] at h
        cases e2 : read s m with
        | none => rw [e2] at h; cases h
        | some w2 =>
          rw [e2] at h
          simp only [Option.bind_some] at h
          cases e3 : libT.slam scry (C w w2) with
          | none => rw [e3] at h; cases h
          | some w3 =>
            rw [e3] at h
            simp only [Option.bind_some] at h
            cases e4 : scryDecode w3 with
            | none => rw [e4] at h; cases h
            | some w4 =>
              rw [e4] at h
              cases w4 with
              | block => simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
              | hunk => simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
              | val z =>
                simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
                exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
  | nok _ _ _ => cases h
  | cal _ _ _ => cases h
  | caf _ _ _ _ => cases h
  | cam _ _ _ _ => cases h
  | csl _ _ _ => cases h
  | csf _ _ _ _ => cases h
  | csm _ _ _ _ => cases h

theorem afterCall_wrote {p : Pole} {st : σ} {m : Regs} {tr : Trace} {d : Nat} (hpd : Opt.aliasDst p = some d)
    {ton : Tone} {t : Tone} {a : Regs} {tr' : Trace} {st' : σ}
    (h : afterCall st m tr d ton = some (t, a, tr', st')) : Wrote p m t a := by
  cases ton with
  | zero pp =>
    simp only [afterCall, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inr ⟨d, _, hpd, h.2.1.symm⟩
  | one b =>
    simp only [afterCall, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2.1.symm, fun z hz => by rw [← h.1] at hz; cases hz⟩
  | two b =>
    simp only [afterCall, Option.some.injEq, Prod.mk.injEq] at h
    exact Or.inl ⟨h.2.1.symm, fun z hz => by rw [← h.1] at hz; cases hz⟩

/-- **What an op made of the store.** -/
theorem execPole_wrote {O : Oracle σ} {scry : Noun} {st : σ} {p : Pole} {m : Regs} {tr : Trace} {t : Tone}
    {a : Regs} {tr' : Trace} {st' : σ} (h : execPole libT O scry st p m tr = some (t, a, tr', st')) :
    Wrote p m t a := by
  have hloc : ∀ q : Pole, q = p →
      (localPole libT scry q m tr).map (fun (y : Tone × Regs × Trace) => (y.1, y.2.1, y.2.2, st)) =
        some (t, a, tr', st') → Wrote p m t a := by
    intro q hq h'
    subst hq
    cases e : localPole libT scry q m tr with
    | none => rw [e] at h'; cases h'
    | some y =>
      obtain ⟨t1, a1, tr1⟩ := y
      rw [e] at h'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
      obtain ⟨rfl, rfl, rfl, _⟩ := h'
      exact localPole_wrote e
  have hcall : ∀ (vs : Option (List Noun)) (b : Bool) (ar : Bell) (d : Nat), Opt.aliasDst p = some d →
      (vs.bind fun vs => (O.call st ar b vs tr scry).bind fun (y : Tone × σ) => afterCall y.2 m tr d y.1) =
        some (t, a, tr', st') → Wrote p m t a := by
    intro vs b ar d hpd h'
    cases vs with
    | none => cases h'
    | some vs =>
      simp only [Option.bind_some] at h'
      cases e : O.call st ar b vs tr scry with
      | none => rw [e] at h'; cases h'
      | some y => rw [e] at h'; exact afterCall_wrote hpd h'
  cases p with
  | nok u f d =>
    simp only [execPole] at h
    cases e : read u m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      cases e2 : read f m with
      | none => rw [e2] at h; cases h
      | some w2 =>
        rw [e2] at h
        simp only [Option.bind_some] at h
        cases e3 : O.nok st w w2 scry with
        | none => rw [e3] at h; cases h
        | some y =>
          obtain ⟨ton, st1⟩ := y
          rw [e3] at h
          cases ton with
          | zero pp =>
            simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            exact Or.inr ⟨d, _, rfl, h.2.1.symm⟩
          | one b =>
            simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            exact Or.inl ⟨h.2.1.symm, fun z hz => by rw [← h.1] at hz; cases hz⟩
          | two b =>
            simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            exact Or.inl ⟨h.2.1.symm, fun z hz => by rw [← h.1] at hz; cases hz⟩
  | cal ar v d => exact hcall _ false ar d rfl h
  | caf ar v d _ => exact hcall _ false ar d rfl h
  | cam ar v d _ => exact hcall _ false ar d rfl h
  | csl ar s d =>
    simp only [execPole] at h
    exact hcall ((read s m).map fun v => [v]) true ar d rfl (by
      cases e : read s m with
      | none => rw [e] at h; cases h
      | some w => rw [e] at h; exact h)
  | csf ar s d _ =>
    simp only [execPole] at h
    exact hcall ((read s m).map fun v => [v]) true ar d rfl (by
      cases e : read s m with
      | none => rw [e] at h; cases h
      | some w => rw [e] at h; exact h)
  | csm ar s d _ =>
    simp only [execPole] at h
    exact hcall ((read s m).map fun v => [v]) true ar d rfl (by
      cases e : read s m with
      | none => rw [e] at h; cases h
      | some w => rw [e] at h; exact h)
  | imm _ _ => exact hloc _ rfl h
  | mov _ _ => exact hloc _ rfl h
  | inc _ _ => exact hloc _ rfl h
  | con _ _ _ => exact hloc _ rfl h
  | hed _ _ => exact hloc _ rfl h
  | tal _ _ => exact hloc _ rfl h
  | cel _ => exact hloc _ rfl h
  | lob _ => exact hloc _ rfl h
  | equ _ _ => exact hloc _ rfl h
  | hsp _ _ => exact hloc _ rfl h
  | hse _ _ => exact hloc _ rfl h
  | hdp _ _ _ => exact hloc _ rfl h
  | hde _ _ _ => exact hloc _ rfl h
  | hmp _ _ _ => exact hloc _ rfl h
  | hme _ _ _ => exact hloc _ rfl h
  | hcp _ _ => exact hloc _ rfl h
  | hce _ _ => exact hloc _ rfl h
  | spy _ _ _ => exact hloc _ rfl h

/-- An op leaves every register but its destination. -/
theorem Wrote.get {p : Pole} {m : Regs} {t : Tone} {a : Regs} (h : Wrote p m t a) (x : Nat)
    (hx : Opt.aliasDst p ≠ some x) : HoonMap.get a x = HoonMap.get m x := by
  rcases h with ⟨rfl, _⟩ | ⟨d, u, hd, rfl⟩
  · rfl
  · rw [HoonMap.get_put, if_neg (fun e => hx (by rw [hd, e]))]

/-- A register with something in it has something in it after an op. -/
theorem Wrote.mono {p : Pole} {m : Regs} {t : Tone} {a : Regs} (h : Wrote p m t a) (x : Nat)
    (hx : (HoonMap.get m x).isSome = true) : (HoonMap.get a x).isSome = true := by
  rcases h with ⟨rfl, _⟩ | ⟨d, u, hd, rfl⟩
  · exact hx
  · rw [HoonMap.get_put]; split
    · rfl
    · exact hx

/-- An op that goes on has written its destination. -/
theorem Wrote.dst {p : Pole} {m : Regs} {z : Noun} {a : Regs} (h : Wrote p m (Tone.zero z) a) (d : Nat)
    (hd : Opt.aliasDst p = some d) : (HoonMap.get a d).isSome = true := by
  rcases h with ⟨_, h0⟩ | ⟨d', u, hd', rfl⟩
  · rw [h0 z rfl] at hd; cases hd
  · rw [hd] at hd'; cases hd'
    rw [HoonMap.get_put, if_pos rfl]; rfl

/-- **A body leaves every register that is the destination of none of its ops**, a register with something in it
has something in it after, **and a body that goes on has written the destination of each of its ops.** -/
theorem runOps_wrote {O : Oracle σ} {scry : Noun} :
    ∀ (ops : List Pole) (st : σ) (m : Regs) (tr : Trace) (t : Tone) (a : Regs) (tr' : Trace) (st' : σ),
      runOps O scry st m tr ops = some (t, a, tr', st') →
      (∀ x, x ∉ ops.filterMap Opt.aliasDst → HoonMap.get a x = HoonMap.get m x) ∧
      (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
      (∀ z, t = Tone.zero z → ∀ d ∈ ops.filterMap Opt.aliasDst, (HoonMap.get a d).isSome = true)
  | [], st, m, tr, t, a, tr', st', h => by
    simp only [runOps, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    exact ⟨fun _ _ => rfl, fun _ hx => hx, fun _ _ d hd => by cases hd⟩
  | p :: rest, st, m, tr, t, a, tr', st', h => by
    simp only [runOps] at h
    cases e : execPole libT O scry st p m tr with
    | none => rw [e] at h; cases h
    | some y =>
      obtain ⟨t1, a1, tr1, st1⟩ := y
      rw [e] at h
      simp only [Option.bind_some] at h
      have W := execPole_wrote e
      have hsub : ∀ x, x ∉ (p :: rest).filterMap Opt.aliasDst →
          Opt.aliasDst p ≠ some x ∧ x ∉ rest.filterMap Opt.aliasDst := fun x hx =>
        ⟨fun e' => hx (by simp [List.filterMap_cons, e']), fun e' => hx (by
          rw [List.filterMap_cons]; split
          · exact e'
          · exact List.mem_cons_of_mem _ e')⟩
      cases t1 with
      | zero v =>
        obtain ⟨g1, g2, g3⟩ := runOps_wrote rest st1 a1 tr1 t a tr' st' h
        refine ⟨fun x hx => (g1 x (hsub x hx).2).trans (W.get x (hsub x hx).1),
          fun x hx => g2 x (W.mono x hx), fun z hz d hd => ?_⟩
        rw [List.filterMap_cons] at hd
        cases ea : Opt.aliasDst p with
        | none => rw [ea] at hd; exact g3 z hz d hd
        | some d' =>
          rw [ea] at hd
          rcases List.mem_cons.1 hd with rfl | hd
          · exact g2 d (W.dst d ea)
          · exact g3 z hz d hd
      | one b =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, _⟩ := h
        exact ⟨fun x hx => W.get x (hsub x hx).1, fun x hx => W.mono x hx, fun z hz => by cases hz⟩
      | two b =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, _⟩ := h
        exact ⟨fun x hx => W.get x (hsub x hx).1, fun x hx => W.mono x hx, fun z hz => by cases hz⟩

/-! ## 2. What a block step leaves alone -/

/-- The passing of arguments writes the parameters only. -/
theorem evalPassLoop_get : ∀ (args : List (Option Nat)) (par : List Nat) (m m' : Regs),
    evalPassLoop args par m = some m' → ∀ x, x ∉ par → HoonMap.get m' x = HoonMap.get m x
  | [], par, m, m', h, x, _ => by
    simp only [evalPassLoop] at h
    split at h
    · cases h; rfl
    · cases h
  | _ :: _, [], _, _, h, _, _ => by simp [evalPassLoop] at h
  | a :: args, p :: par, m, m', h, x, hx => by
    have hxp : x ≠ p := fun e => hx (by simp [e])
    have hxr : x ∉ par := fun e => hx (by simp [e])
    cases a with
    | none =>
      have h' : evalPassLoop args par (poison p m) = some m' := h
      rw [evalPassLoop_get args par _ m' h' x hxr]
      show HoonMap.get (HoonMap.put m p none) x = _
      rw [HoonMap.get_put, if_neg hxp]
    | some r =>
      have h0 : (move r p m).bind (evalPassLoop args par) = some m' := h
      cases e : move r p m with
      | none => rw [e] at h0; cases h0
      | some m1 =>
        rw [e] at h0
        have h' : evalPassLoop args par m1 = some m' := h0
        rw [evalPassLoop_get args par _ m' h' x hxr]
        unfold move at e
        cases eg : HoonMap.get m r with
        | none => rw [eg] at e; cases e
        | some u =>
          rw [eg] at e
          have e' : some (HoonMap.put m p u) = some m1 := e
          cases e'
          rw [HoonMap.get_put, if_neg hxp]

theorem evalPass_get (args : List (Option Nat)) (par : List Nat) (m m' : Regs) (h : evalPass args par m = some m')
    (x : Nat) (hx : x ∉ par) : HoonMap.get m' x = HoonMap.get m x := by
  unfold evalPass at h
  split at h
  · exact evalPassLoop_get args par m m' h x hx
  · cases h

/-- A terminator leaves the store as it is. -/
theorem finStep_store {O : Oracle σ} {scry : Noun} {fin : Termin} {st : σ} {m : Regs} {tr : Trace} {st' : σ}
    {m' : Regs} {tr' : Trace} {j' : Jmp} (h : finStep O scry fin st m tr = some (.inr (st', m', tr', j'))) :
    m' = m := by
  cases fin with
  | lti n r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
  | clq r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
  | eqq l r z o =>
    simp only [finStep] at h
    cases hl : read l m with
    | none => rw [hl] at h; cases h
    | some x =>
      rw [hl] at h; simp only [Option.bind_some] at h
      cases hr : read r m with
      | none => rw [hr] at h; cases h
      | some y =>
        rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
        exact h.2.1.symm
  | brn r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some] at h
      split at h
      · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
      · split at h
        · simp only [Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h; exact h.2.1.symm
        · cases h
  | brz r z o =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
      exact h.2.1.symm
  | hop t =>
    simp only [finStep, Option.some.injEq, Sum.inr.injEq, Prod.mk.injEq] at h
    exact h.2.1.symm
  | jmp a v =>
    simp only [finStep] at h
    cases hv : List.mapM (fun x => read x m) v with
    | none => rw [hv] at h; cases h
    | some vs =>
      rw [hv] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a false vs tr scry <;> rw [hc] at h <;> cases h
  | jmf a v n =>
    simp only [finStep] at h
    cases hv : List.mapM (fun x => read x m) v with
    | none => rw [hv] at h; cases h
    | some vs =>
      rw [hv] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a false vs tr scry <;> rw [hc] at h <;> cases h
  | jsp a r =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a true [v] tr scry <;> rw [hc] at h <;> cases h
  | jsf a r n =>
    simp only [finStep] at h
    cases hr : read r m with
    | none => rw [hr] at h; cases h
    | some v =>
      rw [hr] at h; simp only [Option.bind_some] at h
      cases hc : O.call st a true [v] tr scry <;> rw [hc] at h <;> cases h
  | don r =>
    simp only [finStep] at h
    cases hr : read r m <;> rw [hr] at h <;> cases h
  | bom o => cases h

/-- The block defines no register `x`: `x` is no parameter of it and the destination of none of its ops. -/
def Keeps (x : Nat) (b : Blob) : Prop := x ∉ b.par ∧ x ∉ b.body.filterMap Opt.aliasDst

/-- A block whose ops name registers below `x` only, and that has no parameter `x`, defines no `x`. -/
theorem Keeps.of_lt {x : Nat} {b : Blob} (hp : x ∉ b.par) (hb : ∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, r < x) :
    Keeps x b :=
  ⟨hp, fun h => by
    obtain ⟨p, hpm, hd⟩ := List.mem_filterMap.1 h
    exact Nat.lt_irrefl x (hb p hpm x (aliasDst_mem hd))⟩

/-- **A block step leaves a register that the block does not define and that no request at it names.** -/
theorem blockStep_keep {O : Oracle σ} {scry : Noun} {b : Blob} {rqs : List Req} {st : σ} {m : Regs} {tr : Trace}
    {j : Jmp} {x : Nat} (hk : Keeps x b) (hrq : ∀ q ∈ rqs, x ∉ flattenNeed q.sur.ned)
    {st' : σ} {m' : Regs} {tr' : Trace} {j' : Jmp}
    (h : blockStep O scry b rqs st m tr j = some (.inr (st', m', tr', j'))) :
    HoonMap.get m' x = HoonMap.get m x := by
  unfold blockStep at h
  cases h1 : evalPass j.args b.par m with
  | none => rw [h1] at h; cases h
  | some m1 =>
    rw [h1] at h
    simp only [Option.bind_some] at h
    cases h2 : List.foldlM fillReq m1 rqs with
    | none => rw [h2] at h; cases h
    | some m2 =>
      rw [h2] at h
      simp only [] at h
      cases h3 : runOps O scry st m2 tr b.body with
      | none => rw [h3] at h; cases h
      | some y =>
        obtain ⟨ton, rg, tr1, s1⟩ := y
        rw [h3] at h
        simp only [Option.bind_some] at h
        cases ton with
        | zero p =>
          simp only [] at h
          have e3 := finStep_store h
          subst e3
          have a3 : HoonMap.get m' x = HoonMap.get m2 x := (runOps_wrote _ _ _ _ _ _ _ _ h3).1 x hk.2
          rw [a3, fills_get rqs m1 m2 h2 x hrq, evalPass_get _ _ _ _ h1 x hk.1]
        | _ => cases h

/-! ## 3. One store, two renamings -/

theorem read_get {m : Regs} {a b : Nat} (h : HoonMap.get m a = HoonMap.get m b) : read a m = read b m := by
  unfold read; rw [h]

theorem mapM_read_ren2 (u u' : Nat → Nat) (m : Regs) : ∀ v : List Nat,
    (∀ x ∈ v, HoonMap.get m (u x) = HoonMap.get m (u' x)) →
    (v.map u).mapM (read · m) = (v.map u').mapM (read · m)
  | [], _ => rfl
  | a :: v, h => by
    simp only [List.map_cons, List.mapM_cons]
    rw [read_get (h a (by simp)), mapM_read_ren2 u u' m v (fun x hx => h x (by simp [hx]))]

theorem aliasDst_renPole (u : Nat → Nat) (p : Pole) : Opt.aliasDst (renPole u p) = (Opt.aliasDst p).map u := by
  cases p <;> rfl

/-- On the store `m` the op `p` cannot tell the renaming `u` from `u'`: the two agree on its destination, and the
registers they give for each register it names hold the same. -/
def Same2 (u u' : Nat → Nat) (m : Regs) (p : Pole) : Prop :=
  (∀ d, Opt.aliasDst p = some d → u d = u' d) ∧ ∀ x ∈ Opt.poleRegs p, HoonMap.get m (u x) = HoonMap.get m (u' x)

theorem localPole_ren2 {u u' : Nat → Nat} {m : Regs} {p : Pole} (h : Same2 u u' m p) (scry : Noun) (tr : Trace) :
    localPole libT scry (renPole u p) m tr = localPole libT scry (renPole u' p) m tr := by
  obtain ⟨hd, hs⟩ := h
  have hr : ∀ s ∈ Opt.poleRegs p, read (u s) m = read (u' s) m := fun s hs' => read_get (hs s hs')
  cases p with
  | imm n d => simp only [renPole, localPole, hd d rfl]
  | mov s d => simp only [renPole, localPole, move, hs s (by simp [Opt.poleRegs]), hd d rfl]
  | inc s d => simp only [renPole, localPole, hr s (by simp [Opt.poleRegs]), hd d rfl]
  | con a t d =>
    simp only [renPole, localPole, hr a (by simp [Opt.poleRegs]), hr t (by simp [Opt.poleRegs]), hd d rfl]
  | hed s d => simp only [renPole, localPole, hr s (by simp [Opt.poleRegs]), hd d rfl]
  | tal s d => simp only [renPole, localPole, hr s (by simp [Opt.poleRegs]), hd d rfl]
  | cel s => simp only [renPole, localPole, hr s (by simp [Opt.poleRegs])]
  | lob s => simp only [renPole, localPole, hr s (by simp [Opt.poleRegs])]
  | equ l r => simp only [renPole, localPole, hr l (by simp [Opt.poleRegs]), hr r (by simp [Opt.poleRegs])]
  | hsp _ _ => rfl
  | hse _ _ => rfl
  | hdp n s _ => simp only [renPole, localPole, hr s (by simp [Opt.poleRegs])]
  | hde n _ _ => rfl
  | hmp a v _ =>
    simp only [renPole, localPole, mapM_read_ren2 u u' m v (fun x hx => hs x (by simpa [Opt.poleRegs] using hx))]
  | hme _ _ _ => rfl
  | hcp _ _ => rfl
  | hce _ _ => rfl
  | spy e s d =>
    simp only [renPole, localPole, hr e (by simp [Opt.poleRegs]), hr s (by simp [Opt.poleRegs]), hd d rfl]
  | nok _ _ _ => rfl
  | cal _ _ _ => rfl
  | caf _ _ _ _ => rfl
  | cam _ _ _ _ => rfl
  | csl _ _ _ => rfl
  | csf _ _ _ _ => rfl
  | csm _ _ _ _ => rfl

/-- **An op under two renamings that it cannot tell apart.** -/
theorem execPole_ren2 {u u' : Nat → Nat} {m : Regs} {p : Pole} (h : Same2 u u' m p) (O : Oracle σ) (scry : Noun)
    (st : σ) (tr : Trace) :
    execPole libT O scry st (renPole u p) m tr = execPole libT O scry st (renPole u' p) m tr := by
  have hloc : ∀ q : Pole, q = p →
      (localPole libT scry (renPole u q) m tr).map (fun (y : Tone × Regs × Trace) => (y.1, y.2.1, y.2.2, st)) =
        (localPole libT scry (renPole u' q) m tr).map (fun (y : Tone × Regs × Trace) => (y.1, y.2.1, y.2.2, st)) := by
    intro q hq; subst hq; rw [localPole_ren2 h]
  obtain ⟨hd, hs⟩ := h
  have hr : ∀ s ∈ Opt.poleRegs p, read (u s) m = read (u' s) m := fun s hs' => read_get (hs s hs')
  cases p with
  | nok a f d =>
    simp only [renPole, execPole, hr a (by simp [Opt.poleRegs]), hr f (by simp [Opt.poleRegs]), hd d rfl]
  | cal a v d =>
    simp only [renPole, execPole, mapM_read_ren2 u u' m v (fun x hx => hs x (by simp [Opt.poleRegs, hx])),
      hd d rfl]
  | caf a v d _ =>
    simp only [renPole, execPole, mapM_read_ren2 u u' m v (fun x hx => hs x (by simp [Opt.poleRegs, hx])),
      hd d rfl]
  | cam a v d _ =>
    simp only [renPole, execPole, mapM_read_ren2 u u' m v (fun x hx => hs x (by simp [Opt.poleRegs, hx])),
      hd d rfl]
  | csl a s d => simp only [renPole, execPole, hr s (by simp [Opt.poleRegs]), hd d rfl]
  | csf a s d _ => simp only [renPole, execPole, hr s (by simp [Opt.poleRegs]), hd d rfl]
  | csm a s d _ => simp only [renPole, execPole, hr s (by simp [Opt.poleRegs]), hd d rfl]
  | imm _ _ => exact hloc _ rfl
  | mov _ _ => exact hloc _ rfl
  | inc _ _ => exact hloc _ rfl
  | con _ _ _ => exact hloc _ rfl
  | hed _ _ => exact hloc _ rfl
  | tal _ _ => exact hloc _ rfl
  | cel _ => exact hloc _ rfl
  | lob _ => exact hloc _ rfl
  | equ _ _ => exact hloc _ rfl
  | hsp _ _ => exact hloc _ rfl
  | hse _ _ => exact hloc _ rfl
  | hdp _ _ _ => exact hloc _ rfl
  | hde _ _ _ => exact hloc _ rfl
  | hmp _ _ _ => exact hloc _ rfl
  | hme _ _ _ => exact hloc _ rfl
  | hcp _ _ => exact hloc _ rfl
  | hce _ _ => exact hloc _ rfl
  | spy _ _ _ => exact hloc _ rfl

/-- **A body under two renamings** that agree on every destination, on a store on which no register that the body
names can tell them apart, when no op of the body writes a register on which they differ. -/
theorem runOps_ren2 (u u' : Nat → Nat) (O : Oracle σ) (scry : Noun) :
    ∀ (ops : List Pole) (st : σ) (m : Regs) (tr : Trace),
      (∀ p ∈ ops, ∀ d, Opt.aliasDst p = some d → u d = u' d) →
      (∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, u x = u' x ∨
        (HoonMap.get m (u x) = HoonMap.get m (u' x) ∧
          ∀ q ∈ ops, ∀ d, Opt.aliasDst q = some d → u d ≠ u x ∧ u d ≠ u' x)) →
      runOps O scry st m tr (ops.map (renPole u)) = runOps O scry st m tr (ops.map (renPole u'))
  | [], _, _, _, _, _ => rfl
  | p :: rest, st, m, tr, hD, hS => by
    have hp : Same2 u u' m p := ⟨hD p (by simp), fun x hx => by
      rcases hS p (by simp) x hx with e | ⟨e, _⟩
      · rw [e]
      · exact e⟩
    simp only [List.map_cons, runOps]
    rw [execPole_ren2 hp]
    cases e : execPole libT O scry st (renPole u' p) m tr with
    | none => rfl
    | some y =>
      obtain ⟨t1, a1, tr1, st1⟩ := y
      simp only [Option.bind_some]
      cases t1 with
      | zero v =>
        refine runOps_ren2 u u' O scry rest st1 a1 tr1 (fun q hq => hD q (by simp [hq])) (fun q hq x hx => ?_)
        rcases hS q (by simp [hq]) x hx with e' | ⟨e', hw⟩
        · exact Or.inl e'
        · refine Or.inr ⟨?_, fun q' hq' => hw q' (by simp [hq'])⟩
          have W := execPole_wrote e
          have hne : ∀ y, (y = u x ∨ y = u' x) → Opt.aliasDst (renPole u' p) ≠ some y := by
            intro y hy hc
            rw [aliasDst_renPole] at hc
            cases ed : Opt.aliasDst p with
            | none => rw [ed] at hc; cases hc
            | some d =>
              rw [ed] at hc
              have hc' : u' d = y := Option.some.inj hc
              have h1 := hw p (by simp) d ed
              rw [hD p (by simp) d ed] at h1
              rcases hy with rfl | rfl
              · exact h1.1 hc'
              · exact h1.2 hc'
          rw [W.get (u x) (hne _ (Or.inl rfl)), W.get (u' x) (hne _ (Or.inr rfl))]
          exact e'
      | one b => rfl
      | two b => rfl

/-- **A terminator under two renamings** that agree on the arguments of its jumps, on a store on which no register
that it reads can tell them apart. -/
theorem finStep_ren2 {u u' : Nat → Nat} {m : Regs} {fin : Termin}
    (hj : ∀ j ∈ Opt.getJmps fin, ∀ x ∈ Opt.jmpRegs j, u x = u' x)
    (hs : ∀ x ∈ Opt.finRegs fin, HoonMap.get m (u x) = HoonMap.get m (u' x)) (O : Oracle σ) (scry : Noun)
    (st : σ) (tr : Trace) :
    finStep O scry (renFin u fin) st m tr = finStep O scry (renFin u' fin) st m tr := by
  have hr : ∀ s ∈ Opt.finRegs fin, read (u s) m = read (u' s) m := fun s hs' => read_get (hs s hs')
  have hJ : ∀ j ∈ Opt.getJmps fin, renJmp u j = renJmp u' j := fun j hjm => renJmp_congr u u' j (hj j hjm)
  cases fin with
  | lti n r z o =>
    simp only [renFin, finStep, hr r (by simp [Opt.finRegs]), hJ z (by simp [Opt.getJmps]),
      hJ o (by simp [Opt.getJmps])]
  | clq r z o =>
    simp only [renFin, finStep, hr r (by simp [Opt.finRegs]), hJ z (by simp [Opt.getJmps]),
      hJ o (by simp [Opt.getJmps])]
  | eqq l r z o =>
    simp only [renFin, finStep, hr l (by simp [Opt.finRegs]), hr r (by simp [Opt.finRegs]),
      hJ z (by simp [Opt.getJmps]), hJ o (by simp [Opt.getJmps])]
  | brn r z o =>
    simp only [renFin, finStep, hr r (by simp [Opt.finRegs]), hJ z (by simp [Opt.getJmps]),
      hJ o (by simp [Opt.getJmps])]
  | brz r z o =>
    simp only [renFin, finStep, hr r (by simp [Opt.finRegs]), hJ z (by simp [Opt.getJmps]),
      hJ o (by simp [Opt.getJmps])]
  | hop t => simp only [renFin, finStep, hJ t (by simp [Opt.getJmps])]
  | jmp a v => simp only [renFin, finStep, mapM_read_ren2 u u' m v (fun x hx => hs x (by simpa [Opt.finRegs] using hx))]
  | jmf a v n =>
    simp only [renFin, finStep, mapM_read_ren2 u u' m v (fun x hx => hs x (by simpa [Opt.finRegs] using hx))]
  | jsp a r => simp only [renFin, finStep, hr r (by simp [Opt.finRegs])]
  | jsf a r n => simp only [renFin, finStep, hr r (by simp [Opt.finRegs])]
  | don r => simp only [renFin, finStep, hr r (by simp [Opt.finRegs])]
  | bom x => rfl

/-- The registers on which two renamings of a raw block may differ: a register `x` that the body or the terminator
names, such that the two registers given for it hold the same on `m`, and neither is a parameter, a register of a
request at the block, or the destination of an op. -/
def Diff2 (u u' : Nat → Nat) (raw : Blob) (rqs : List Req) (m : Regs) (x : Nat) : Prop :=
  HoonMap.get m (u x) = HoonMap.get m (u' x) ∧ ∀ y, (y = u x ∨ y = u' x) →
    y ∉ raw.par.map u ∧ (∀ q ∈ rqs, y ∉ flattenNeed q.sur.ned) ∧
      ∀ p ∈ raw.body, ∀ d, Opt.aliasDst p = some d → u d ≠ y

/-- **A block under two renamings** of one raw block that agree on its parameters, on the destinations of its ops
and on the arguments of its jumps, and differ only at registers that hold the same and that the block does not
write (`Diff2`): the same outcome. -/
theorem blockStep_ren2 {u u' : Nat → Nat} {raw : Blob} {rqs : List Req} {m : Regs}
    (hpar : ∀ x ∈ raw.par, u x = u' x)
    (hD : ∀ p ∈ raw.body, ∀ d, Opt.aliasDst p = some d → u d = u' d)
    (hj : ∀ j ∈ Opt.getJmps raw.fin, ∀ x ∈ Opt.jmpRegs j, u x = u' x)
    (hS : ∀ x, (x ∈ raw.body.flatMap Opt.poleRegs ∨ x ∈ Opt.finRegs raw.fin) → u x = u' x ∨ Diff2 u u' raw rqs m x)
    (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (j : Jmp) :
    blockStep O scry (renBlob u raw) rqs st m tr j = blockStep O scry (renBlob u' raw) rqs st m tr j := by
  have epar : raw.par.map u = raw.par.map u' := List.map_congr_left hpar
  rw [blockStep_rest, blockStep_rest]
  show (evalPass j.args (raw.par.map u) m).bind _ = (evalPass j.args (raw.par.map u') m).bind _
  rw [← epar]
  cases h1 : evalPass j.args (raw.par.map u) m with
  | none => rfl
  | some m1 =>
    simp only [Option.bind_some, blockRest]
    cases h2 : List.foldlM fillReq m1 rqs with
    | none => rfl
    | some m2 =>
      simp only []
      -- the store after the parameters and the requests is `m` at the registers of `Diff2`
      have hm2 : ∀ x, Diff2 u u' raw rqs m x → HoonMap.get m2 (u x) = HoonMap.get m2 (u' x) := by
        intro x hx
        have g : ∀ y, (y = u x ∨ y = u' x) → HoonMap.get m2 y = HoonMap.get m y := fun y hy => by
          obtain ⟨a, b, _⟩ := hx.2 y hy
          rw [fills_get rqs m1 m2 h2 y b, evalPass_get _ _ _ _ h1 y a]
        rw [g _ (Or.inl rfl), g _ (Or.inr rfl)]; exact hx.1
      show (runOps O scry st m2 tr (raw.body.map (renPole u))).bind _ =
        (runOps O scry st m2 tr (raw.body.map (renPole u'))).bind _
      rw [runOps_ren2 u u' O scry raw.body st m2 tr hD (fun p hp x hx => by
        rcases hS x (Or.inl (List.mem_flatMap.2 ⟨p, hp, hx⟩)) with e | e
        · exact Or.inl e
        · exact Or.inr ⟨hm2 x e, fun q hq d hd =>
            ⟨(e.2 _ (Or.inl rfl)).2.2 q hq d hd, (e.2 _ (Or.inr rfl)).2.2 q hq d hd⟩⟩)]
      cases h3 : runOps O scry st m2 tr (raw.body.map (renPole u')) with
      | none => rfl
      | some y =>
        obtain ⟨t1, a1, tr1, st1⟩ := y
        simp only [Option.bind_some]
        cases t1 with
        | zero v =>
          simp only []
          show finStep O scry (renFin u raw.fin) st1 a1 tr1 = finStep O scry (renFin u' raw.fin) st1 a1 tr1
          refine finStep_ren2 hj (fun x hx => ?_) O scry st1 tr1
          rcases hS x (Or.inr hx) with e | e
          · rw [e]
          · have W := (runOps_wrote _ _ _ _ _ _ _ _ h3).1
            have nd : ∀ y, (y = u x ∨ y = u' x) → y ∉ (raw.body.map (renPole u')).filterMap Opt.aliasDst := by
              intro y hy hc
              obtain ⟨p', hp', hc'⟩ := List.mem_filterMap.1 hc
              obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hp'
              rw [aliasDst_renPole] at hc'
              cases ed : Opt.aliasDst p with
              | none => rw [ed] at hc'; cases hc'
              | some d =>
                rw [ed] at hc'
                have h4 : u' d = y := Option.some.inj hc'
                rw [← hD p hp d ed] at h4
                exact (e.2 y hy).2.2 p hp d ed h4
            rw [W _ (nd _ (Or.inl rfl)), W _ (nd _ (Or.inr rfl))]
            exact hm2 x e
        | one b => rfl
        | two b => rfl

end Formalization.SkaModel.RunSpec
