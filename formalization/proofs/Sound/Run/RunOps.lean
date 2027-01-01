import proofs.Sound.Run.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # What an op writes, and an op under two renamings

Facts about one op, a body and a terminator of the interpreter of the model that do not depend on where the
registers lie.

1. An op writes its destination only, and an op that goes on has written it (`Wrote`, `execPole_wrote`,
   `runOps_wrote`).
2. The passing of arguments writes the parameters only, a terminator leaves the store, and a block step leaves
   a register that the block does not define and that no request at it names (`Keeps`).
3. `aliasDst_renPole`: a renaming of the registers that an op reads does not change the register it writes.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. An op writes its destination only -/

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
  | hdp _ _ _ => simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hde _ _ _ => simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | htp n s _ =>
    simp only [localPole] at h
    cases e : read s m with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hmp aa v _ =>
    simp only [localPole] at h
    cases e : v.mapM (read · m) with
    | none => rw [e] at h; cases h
    | some w =>
      rw [e] at h
      simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
      exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hcp _ _ => simp only [localPole, Option.some.injEq, Prod.mk.injEq] at h; exact Or.inl ⟨h.2.1.symm, fun z hz => by first | rfl | (rw [← h.1] at hz; cases hz)⟩
  | hte =>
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
  | rtl _ _ => cases h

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
  | htp _ _ _ => exact hloc _ rfl h
  | hcp _ _ => exact hloc _ rfl h
  | hte => exact hloc _ rfl h
  | spy _ _ _ => exact hloc _ rfl h
  | rtl _ _ => exact hloc _ rfl h

/-- An op leaves every register but its destination. -/
theorem Wrote.get {p : Pole} {m : Regs} {t : Tone} {a : Regs} (h : Wrote p m t a) (x : Nat)
    (hx : Opt.aliasDst p ≠ some x) : HoonMap.get a x = HoonMap.get m x := by
  rcases h with ⟨rfl, _⟩ | ⟨d, u, hd, rfl⟩
  · rfl
  · rw [HoonMap.get_put, ite_eq_right (fun e => hx (by rw [hd, e]))]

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
    rw [HoonMap.get_put, ite_eq_left rfl]; rfl

theorem partsOf_aliasDst {p : Pole} {y : Bell × Nat} (h : p.partsOf = some y) : Opt.aliasDst p = some y.2 := by
  cases p <;> first | (cases h; rfl) | cases h

theorem runOps_wrote_le {O : Oracle σ} {scry : Noun} : ∀ (n : Nat) (ops : List Pole), ops.length ≤ n →
    ∀ (st : σ) (m : Regs) (tr : Trace) (t : Tone) (a : Regs) (tr' : Trace) (st' : σ),
      runOps O scry st m tr ops = some (t, a, tr', st') →
      (∀ x, x ∉ ops.filterMap Opt.aliasDst → HoonMap.get a x = HoonMap.get m x) ∧
      (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
      (∀ z, t = Tone.zero z → ∀ d ∈ ops.filterMap Opt.aliasDst, (HoonMap.get a d).isSome = true)
  | _, [], _, st, m, tr, t, a, tr', st', h => by
    simp only [runOps_nil, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2.1]
    exact ⟨fun _ _ => rfl, fun _ hx => hx, fun _ _ d hd => by cases hd⟩
  | 0, p :: rest, hn, _, _, _, _, _, _, _, _ => absurd hn (by simp)
  | n + 1, p :: rest, hn, st, m, tr, t, a, tr', st', h => by
    rw [runOps_cons] at h
    cases e : execPole libT O scry st p m tr with
    | none => rw [e] at h; cases h
    | some y =>
      obtain ⟨t1, a1, tr1, st1⟩ := y
      rw [e] at h
      have W := execPole_wrote e
      have hsub : ∀ x, x ∉ (p :: rest).filterMap Opt.aliasDst →
          Opt.aliasDst p ≠ some x ∧ x ∉ rest.filterMap Opt.aliasDst := fun x hx =>
        ⟨fun e' => hx (by simp [List.filterMap_cons, e']), fun e' => hx (by
          rw [List.filterMap_cons]; split
          · exact e'
          · exact List.mem_cons_of_mem _ e')⟩
      cases t1 with
      | zero v =>
        simp only [Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨⟨a2, rest2⟩, htp, h⟩ := h
        obtain ⟨tk, etk, htk⟩ := takeParts_wrote htp
        have hlen : rest2.length ≤ n := Nat.le_trans (takeParts_length htp) (Nat.le_of_succ_le_succ hn)
        obtain ⟨g1, g2, g3⟩ := runOps_wrote_le n rest2 hlen st1 a2 tr1 t a tr' st' h
        have f1 : ∀ x, Opt.aliasDst p ≠ some x → x ∉ rest.filterMap Opt.aliasDst →
            HoonMap.get a2 x = HoonMap.get a1 x := fun x hx1 hx2 =>
          takeParts_ind (Q := fun m' => HoonMap.get m' x = HoonMap.get a1 x) (W := fun k => k ≠ x)
            (fun m' k v hk hm => by
              show HoonMap.get (HoonMap.put m' k (some v)) x = _
              rw [HoonMap.get_put, ite_eq_right (fun e' => hk e'.symm)]; exact hm) (O.rets st1) rfl
            (fun y hy e' => hx1 (by rw [partsOf_aliasDst hy, e']))
            (fun i d hd e' => hx2 (List.mem_filterMap.2 ⟨_, hd, by subst e'; rfl⟩)) htp
        have f2 : ∀ x, (HoonMap.get a1 x).isSome = true → (HoonMap.get a2 x).isSome = true := fun x hx =>
          takeParts_ind (Q := fun m' => (HoonMap.get m' x).isSome = true) (W := fun _ => True)
            (fun m' k v _ hm => store_isSome k v m' x hm) (O.rets st1) hx (fun _ _ => trivial)
            (fun _ _ _ => trivial) htp
        have hK : ∀ x, x ∈ rest2.filterMap Opt.aliasDst → x ∈ rest.filterMap Opt.aliasDst := fun x hx => by
          rw [etk, List.filterMap_append]; exact List.mem_append_right _ hx
        refine ⟨fun x hx => ((g1 x (fun e' => (hsub x hx).2 (hK x e'))).trans
            (f1 x (hsub x hx).1 (hsub x hx).2)).trans (W.get x (hsub x hx).1),
          fun x hx => g2 x (f2 x (W.mono x hx)), fun z hz d hd => ?_⟩
        have hd' : Opt.aliasDst p = some d ∨ d ∈ rest.filterMap Opt.aliasDst := by
          rw [List.filterMap_cons] at hd
          cases ea : Opt.aliasDst p with
          | none => rw [ea] at hd; exact Or.inr hd
          | some d' =>
            rw [ea] at hd
            rcases List.mem_cons.1 hd with rfl | hd
            · exact Or.inl rfl
            · exact Or.inr hd
        rcases hd' with ea | hd
        · exact g2 d (f2 d (W.dst d ea))
        · rw [etk, List.filterMap_append] at hd
          rcases List.mem_append.1 hd with hd | hd
          · obtain ⟨q, hq, hqd⟩ := List.mem_filterMap.1 hd
            obtain ⟨i, d', rfl, hs⟩ := htk q hq
            cases hqd
            exact g2 d hs
          · exact g3 z hz d hd
      | one b =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, _⟩ := h
        exact ⟨fun x hx => W.get x (hsub x hx).1, fun x hx => W.mono x hx, fun z hz => by cases hz⟩
      | two b =>
        simp only [Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, _, _⟩ := h
        exact ⟨fun x hx => W.get x (hsub x hx).1, fun x hx => W.mono x hx, fun z hz => by cases hz⟩

/-- **A body leaves every register that is the destination of none of its ops**, a register with something in it
has something in it after, **and a body that goes on has written the destination of each of its ops.**  The
register of a `%rtl` is its destination: the call in front of it writes it when the product is taken apart. -/
theorem runOps_wrote {O : Oracle σ} {scry : Noun} (ops : List Pole) (st : σ) (m : Regs) (tr : Trace) (t : Tone)
    (a : Regs) (tr' : Trace) (st' : σ) (h : runOps O scry st m tr ops = some (t, a, tr', st')) :
    (∀ x, x ∉ ops.filterMap Opt.aliasDst → HoonMap.get a x = HoonMap.get m x) ∧
    (∀ x, (HoonMap.get m x).isSome = true → (HoonMap.get a x).isSome = true) ∧
    (∀ z, t = Tone.zero z → ∀ d ∈ ops.filterMap Opt.aliasDst, (HoonMap.get a d).isSome = true) :=
  runOps_wrote_le ops.length ops (Nat.le_refl _) st m tr t a tr' st' h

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
      rw [HoonMap.get_put, ite_eq_right hxp]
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
          rw [HoonMap.get_put, ite_eq_right hxp]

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
  | dox v n =>
    simp only [finStep] at h
    cases hv : List.mapM (fun x => read x m) v with
    | none => rw [hv] at h; cases h
    | some vs =>
      rw [hv] at h; simp only [Option.bind_some] at h
      cases hb : n.box vs <;> rw [hb] at h <;> cases h
  | bom o => cases h

/-- A block without ops and without requests, after its parameters, is its terminator. -/
theorem blockRest_nil (O : Oracle σ) (scry : Noun) (par : List Nat) (fin : Termin) (st : σ) (tr : Trace)
    (a : Regs) : blockRest O scry ⟨par, [], fin⟩ [] st tr a = finStep O scry fin st a tr := by
  show (runOps O scry st a tr []).bind _ = _
  rw [runOps_nil]; rfl

/-- The block defines no register `x`: `x` is no parameter of it and the destination of none of its ops. -/
def Keeps (x : Nat) (b : Blob) : Prop := x ∉ b.par ∧ x ∉ b.body.filterMap Opt.aliasDst

/-- A block whose ops name registers below `x` only, and that has no parameter `x`, defines no `x`. -/
theorem Keeps.of_lt {x : Nat} {b : Blob} (hp : x ∉ b.par) (hb : ∀ p ∈ b.body, ∀ r ∈ Opt.poleRegs p, r < x) :
    Keeps x b :=
  ⟨hp, fun h => by
    obtain ⟨p, hpm, hd⟩ := List.mem_filterMap.1 h
    exact Nat.lt_irrefl x (hb p hpm x (aliasDst_mem hd))⟩

/-! ## 3. One store, two renamings -/

theorem aliasDst_renPole (u : Nat → Nat) (p : Pole) : Opt.aliasDst (renPole u p) = (Opt.aliasDst p).map u := by
  cases p <;> rfl

end Formalization.SkaModel.RunSpec
