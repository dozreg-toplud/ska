import lemmas.RunS.RunSoftFlag

/-! # `+soft-emit` for one call (Fable 5.2, 2026-12-17, track RN1)

Item B of the plan, debt D23, twenty-second Fable run.  The closed code of one soft call against the open code
with the call open (`RunS`).

1. `runSoft_lead2`: the simulation principle with several blocks on BOTH sides and results related by a
   relation `E` (the closed code and the open code leave the head of a soft call by different blocks, and after
   a failed try they call the callee on two subjects that the oracle does not tell apart, so the results are
   the same up to the content of mean frames only). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Several blocks on both sides -/

/-- Two outcomes of blocks: two results related by `E`, or the same state, trace and jump with stores related
by `R` and the jump in `J`. -/
def BRelE (E : Tone × σ → Tone × σ → Prop) (R : Regs → Regs → Prop) (J : Jmp → Prop) : BOut σ → BOut σ → Prop
  | .inl r, .inl r' => E r r'
  | .inr (st, m, tr, j), .inr (st', m', tr', j') => st = st' ∧ tr = tr' ∧ j = j' ∧ R m m' ∧ J j
  | _, _ => False

/-- Two runs: both stuck, or two results related by `E`. -/
def ResE (E : Tone × σ → Tone × σ → Prop) : Option (Tone × σ) → Option (Tone × σ) → Prop
  | none, none => True
  | some r, some r' => E r r'
  | _, _ => False

/-- `BRel` is `BRelE` of equality. -/
theorem BRel.toE {E : Tone × σ → Tone × σ → Prop} (hE : ∀ r, E r r) {R : Regs → Regs → Prop} {J : Jmp → Prop}
    {x y : BOut σ} (h : BRel R J x y) : BRelE E R J x y := by
  cases x with
  | inl r =>
    cases y with
    | inl r' => have e : r = r' := h; rw [e]; exact hE r'
    | inr _ => exact h.elim
  | inr p =>
    cases y with
    | inl _ => exact h.elim
    | inr q => exact h

/-- **The simulation principle with several blocks on both sides.**  `C` is a set of jumps and `R` a relation on
stores.  At every jump of `C`, on stores related by `R`: either both runs are stuck, or each code reaches,
through its block at the jump and more blocks, an outcome, and the two outcomes are related (`BRelE`: two
results related by `E`, or a jump of `C` on stores related by `R`).  Then the two runs from a jump of `C` on
stores related by `R` are both stuck or give results related by `E`. -/
theorem runSoft_lead2 {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (E : Tone × σ → Tone × σ → Prop) (C : Jmp → Prop) (R : Regs → Regs → Prop)
    (hstep : ∀ j, C j → ∀ (st : σ) (m m' : Regs) (tr : Trace), R m m' →
      (runSoft O bl X rq scry st m tr j = none ∧ runSoft O bl' X' rq' scry st m' tr j = none) ∨
      ∃ b x x2 b' x1 y,
        HoonMap.get bl j.there = some b ∧ stepX O scry X b (rq.filter (·.o == j.there)) st m tr j = some x ∧
        Flow O scry bl X rq x x2 ∧
        HoonMap.get bl' j.there = some b' ∧
        stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
        Flow O scry bl' X' rq' x1 y ∧ BRelE E R C x2 y)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hC : C j) (hR : R m m') :
    ResE E (runSoft O bl X rq scry st m tr j) (runSoft O bl' X' rq' scry st m' tr j) := by
  have d1 : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r → ∀ m', C j → R m m' →
        ∃ r', runSoft O bl' X' rq' scry st m' tr j = some r' ∧ E r r' := by
    apply runSoft_induct_flow
    intro st m tr j r hrun H m' hC hR
    rcases hstep j hC st m m' tr hR with ⟨e, _⟩ | ⟨b, x, x2, b', x1, y, hb, hx, hf, hb', hx1, hf', hrel⟩
    · rw [hrun] at e; cases e
    · have h := H b x x2 hb hx hf
      have hr' : runSoft O bl' X' rq' scry st m' tr j = runCont (runSoft O bl' X' rq' scry) y := by
        rw [runSoft_eq, hb']
        simp only [Option.bind_some]
        rw [hx1]
        show runCont (runSoft O bl' X' rq' scry) x1 = _
        exact hf'.run
      rw [hr']
      cases x2 with
      | inl r2 =>
        cases y with
        | inl r' =>
          have e : r2 = r := h
          exact ⟨r', rfl, by rw [← e]; exact hrel⟩
        | inr q => exact hrel.elim
      | inr p =>
        cases y with
        | inl r' => exact hrel.elim
        | inr q =>
          obtain ⟨st1, m1, tr1, j1⟩ := p
          obtain ⟨st1', m1', tr1', j1'⟩ := q
          obtain ⟨rfl, rfl, rfl, hR1, hC1⟩ := hrel
          exact h m1' hC1 hR1
  have d2 : ∀ (st : σ) (m' : Regs) (tr : Trace) (j : Jmp) (r' : Tone × σ),
      runSoft O bl' X' rq' scry st m' tr j = some r' → ∀ m, C j → R m m' →
        ∃ r, runSoft O bl X rq scry st m tr j = some r ∧ E r r' := by
    apply runSoft_induct_flow
    intro st m' tr j r' hrun H m hC hR
    rcases hstep j hC st m m' tr hR with ⟨_, e⟩ | ⟨b, x, x2, b', x1, y, hb, hx, hf, hb', hx1, hf', hrel⟩
    · rw [hrun] at e; cases e
    · have h := H b' x1 y hb' hx1 hf'
      have hl : runSoft O bl X rq scry st m tr j = runCont (runSoft O bl X rq scry) x2 := by
        rw [runSoft_eq, hb]
        simp only [Option.bind_some]
        rw [hx]
        show runCont (runSoft O bl X rq scry) x = _
        exact hf.run
      rw [hl]
      cases x2 with
      | inl r2 =>
        cases y with
        | inl r2' =>
          have e : r2' = r' := h
          exact ⟨r2, rfl, by rw [← e]; exact hrel⟩
        | inr q => exact hrel.elim
      | inr p =>
        cases y with
        | inl _ => exact hrel.elim
        | inr q =>
          obtain ⟨st1, m1, tr1, j1⟩ := p
          obtain ⟨st1', m1', tr1', j1'⟩ := q
          obtain ⟨rfl, rfl, rfl, hR1, hC1⟩ := hrel
          exact h m1 hC1 hR1
  cases e1 : runSoft O bl X rq scry st m tr j with
  | some r =>
    obtain ⟨r', e2, hE⟩ := d1 st m tr j r e1 m' hC hR
    rw [e2]; exact hE
  | none =>
    cases e2 : runSoft O bl' X' rq' scry st m' tr j with
    | none => trivial
    | some r' =>
      obtain ⟨r, e3, _⟩ := d2 st m' tr j r' e2 m hC hR
      rw [e3] at e1; cases e1

end Formalization.SkaModel.RunSpec
