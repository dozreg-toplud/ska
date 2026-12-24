import lemmas.RunS.RunSoftEmitSeg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The closed code of a soft call with tries: the frame of the simulation (Fable 5.2, 2026-12-17, track RN1)

Item B of the plan, debt D23, twenty-third run.  The steps of `runSoft_sim_le` for a call that `+soft-emit`
closes with tries, whatever its kind:

1. `PAgree`: two points of the two runs with the same state, trace and jump, stores that agree below `N`.
2. `same_step`: a block that both codes hold.
3. `head_step`: the head of the call.  The open code goes from the head through the block of the bond (its
   hooks) and on; the closed code runs the ops `K` behind the body of the head and jumps to `first`.  What the
   two do from there is the hypothesis `hSeg`, one statement about the block of the bond: it is where the kinds
   differ (a tail call ends the run, a call goes on from `out`, a deferred `%mean` pushes its trap). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-- Two points of the two runs: the same state, trace and jump, stores that agree below `N`, a jump of `C`. -/
def PAgree (N : Nat) (C : Jmp → Prop) : Pt σ → Pt σ → Prop :=
  fun p q => p.1 = q.1 ∧ p.2.2.1 = q.2.2.1 ∧ p.2.2.2 = q.2.2.2 ∧ Agree N p.2.1 q.2.1 ∧ C p.2.2.2

/-- `blockRest_tail` where the block without the ops hops elsewhere: the ops behind the body do not see the
jump. -/
theorem blockRest_tail2 (O : Oracle σ) (scry : Noun) (par : List Nat) (A K : List Pole) (t t0 : Jmp)
    (rqs : List Req) (st : σ) (tr : Trace) (a : Regs) :
    blockRest O scry ⟨par, A ++ K, Termin.hop t⟩ rqs st tr a =
      (blockRest O scry ⟨par, A, Termin.hop t0⟩ rqs st tr a).bind (tailK O scry K t) := by
  unfold blockRest
  cases List.foldlM fillReq a rqs with
  | none => rfl
  | some a2 =>
    simp only [runOps_append]
    cases runOps O scry st a2 tr A with
    | none => rfl
    | some x =>
      obtain ⟨ton, a3, tr3, st3⟩ := x
      cases ton with
      | zero v =>
        simp only [Option.bind_some, tailK, finStep]
        cases runOps O scry st3 a3 tr3 K with
        | none => rfl
        | some y =>
          obtain ⟨ton', a4, tr4, st4⟩ := y
          cases ton' <;> rfl
      | one v => rfl
      | two v => rfl

/-- **A block that both codes hold**, as a step of `runSoft_sim_le`: on stores that agree below `N` the two
outcomes are the same result, or two points of `PAgree`. -/
theorem same_step {N : Nat} {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq : List Req}
    (E : Tone × σ → Tone × σ → Prop) (hE : ∀ r, E r r) (C : Jmp → Prop) (Cx : Nat → Prop)
    {j : Jmp} {b : Blob} (hb : HoonMap.get bl j.there = some b) (hb' : HoonMap.get bl' j.there = some b)
    (hrb : RegsBelow N b) (hX : HookOK N (fun _ => True) Cx (fun _ => []) X X' j.there)
    (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (hC : ∀ j' : Jmp, (j' ∈ Opt.getJmps b.fin ∨ (Cx j'.there ∧ j'.args = [])) → C j')
    (st : σ) (m m' : Regs) (tr : Trace) (hA : Agree N m m') (r : Tone × σ)
    (hrun : runSoft O bl X rq scry st m tr j = some r) :
    ∃ b0 x x2 y, HoonMap.get bl j.there = some b0 ∧
      stepX O scry X b0 (rq.filter (·.o == j.there)) st m tr j = some x ∧
      Flow O scry bl X rq x x2 ∧
      runSoft O bl' X' rq scry st m' tr j = runCont (runSoft O bl' X' rq scry) y ∧
      BRelP E (PAgree N C) x2 y := by
  have hrun' : (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j).bind
      (runCont (runSoft O bl X rq scry)) = some r := by
    rw [runSoft_eq, hb] at hrun; exact hrun
  have hrel := step_same Cx O scry (rq.filter (·.o == j.there)) b j hrb hX hja st m m' tr hA
  cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
  | none => rw [hx] at hrun'; cases hrun'
  | some x =>
    cases hx1 : stepX O scry X' b (rq.filter (·.o == j.there)) st m' tr j with
    | none => rw [hx, hx1] at hrel; exact hrel.elim
    | some x1 =>
      rw [hx, hx1] at hrel
      have hr' : runSoft O bl' X' rq scry st m' tr j = runCont (runSoft O bl' X' rq scry) x1 := by
        rw [runSoft_eq, hb']
        simp only [Option.bind_some]
        rw [hx1]
        rfl
      refine ⟨b, x, x, x1, hb, hx, Flow.done _, hr', ?_⟩
      cases x with
      | inl r1 =>
        cases x1 with
        | inl r2 =>
          have e : r1 = r2 := hrel
          subst e
          exact hE _
        | inr _ => exact hrel.elim
      | inr p =>
        cases x1 with
        | inl _ => exact hrel.elim
        | inr q =>
          obtain ⟨st1, m1, tr1, j1⟩ := p
          obtain ⟨st1', m1', tr1', j1'⟩ := q
          obtain ⟨e1, e2, e3, hR, hJ'⟩ := hrel
          exact ⟨e1, e2, e3, hR.1, hC _ hJ'⟩

set_option maxHeartbeats 1600000 in
/-- **The head of a call that is closed with tries**, as a step of `runSoft_sim_le`.  The open code `bl` has the
head `[~ bodyH %hop ~ o]` and the block of the bond `[~ bodyO %hop ~ last]`; the closed code `bl'` has the head
`[~ (bodyH ++ K) %hop ~ first]`.  `hSeg`: from an outcome of the block of the bond in the open code (its hooks
included), the open code flows to an outcome `x2`, and the closed code, from the ops `K` on, runs as from an
outcome `y` related to `x2`. -/
theorem head_step {N : Nat} {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq : List Req}
    (E : Tone × σ → Tone × σ → Prop) (hE : ∀ r, E r r) (P : Pt σ → Pt σ → Prop)
    (hd o last first : Nat) (bodyH bodyO K : List Pole)
    (hbH : HoonMap.get bl hd = some ⟨[], bodyH, Termin.hop (jmp0 o)⟩)
    (hbH' : HoonMap.get bl' hd = some ⟨[], bodyH ++ K, Termin.hop (jmp0 first)⟩)
    (hbO : HoonMap.get bl o = some ⟨[], bodyO, Termin.hop (jmp0 last)⟩)
    (hrH : RegsBelow N ⟨[], bodyH, Termin.hop (jmp0 o)⟩)
    (hXh : X.Inert hd) (hXh' : X'.Inert hd) (hrqo : rq.filter (·.o == o) = [])
    (hSeg : ∀ (st1 : σ) (tr1 : Trace) (a3 a3' : Regs) (x : BOut σ), Agree N a3 a3' →
      restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 = some x →
      ∃ x2 y, Flow O scry bl X rq x x2 ∧
        (tailK O scry K (jmp0 first) (.inr (st1, a3', tr1, jmp0 o))).bind (runCont (runSoft O bl' X' rq scry)) =
          runCont (runSoft O bl' X' rq scry) y ∧ BRelP E P x2 y)
    {j : Jmp} (hjh : j.there = hd) (hja : ∀ r ∈ j.args.filterMap id, r < N)
    (st : σ) (m m' : Regs) (tr : Trace) (hA : Agree N m m') (r : Tone × σ)
    (hrun : runSoft O bl X rq scry st m tr j = some r) :
    ∃ b0 x x2 y, HoonMap.get bl j.there = some b0 ∧
      stepX O scry X b0 (rq.filter (·.o == j.there)) st m tr j = some x ∧
      Flow O scry bl X rq x x2 ∧
      runSoft O bl' X' rq scry st m' tr j = runCont (runSoft O bl' X' rq scry) y ∧
      BRelP E P x2 y := by
  have hb : HoonMap.get bl j.there = some ⟨[], bodyH, Termin.hop (jmp0 o)⟩ := by rw [hjh]; exact hbH
  have hb1' : HoonMap.get bl' j.there = some ⟨[], bodyH ++ K, Termin.hop (jmp0 first)⟩ := by rw [hjh]; exact hbH'
  have hrun' : (stepX O scry X ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m tr j).bind
      (runCont (runSoft O bl X rq scry)) = some r := by
    rw [runSoft_eq, hb] at hrun; exact hrun
  have hrel := step_same (fun _ => False) O scry (rq.filter (·.o == j.there))
    ⟨[], bodyH, Termin.hop (jmp0 o)⟩ j hrH (Or.inl ⟨by rw [hjh]; exact hXh, by rw [hjh]; exact hXh'⟩) hja st m m'
    tr hA
  have htail : stepX O scry X' ⟨[], bodyH ++ K, Termin.hop (jmp0 first)⟩ (rq.filter (·.o == j.there)) st m' tr j =
      (stepX O scry X' ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m' tr j).bind
        (tailK O scry K (jmp0 first)) := by
    rw [stepX_inert (by rw [hjh]; exact hXh'), stepX_inert (by rw [hjh]; exact hXh'), blockStep_rest,
      blockStep_rest]
    cases evalPass j.args [] m' with
    | none => rfl
    | some a => exact blockRest_tail2 O scry [] bodyH K (jmp0 first) (jmp0 o) _ st tr a
  have hr' : runSoft O bl' X' rq scry st m' tr j =
      ((stepX O scry X' ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m' tr j).bind
        (tailK O scry K (jmp0 first))).bind (runCont (runSoft O bl' X' rq scry)) := by
    rw [runSoft_eq, hb1']
    simp only [Option.bind_some]
    rw [htail]
  cases hx : stepX O scry X ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m tr j with
  | none => rw [hx] at hrun'; cases hrun'
  | some x =>
    cases hx0 : stepX O scry X' ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m' tr j with
    | none => rw [hx, hx0] at hrel; exact hrel.elim
    | some x0 =>
      rw [hx, hx0] at hrel
      rw [hx0] at hr'
      rw [hx] at hrun'
      cases x with
      | inl r1 =>
        cases x0 with
        | inl r2 =>
          have e : r1 = r2 := hrel
          subst e
          exact ⟨_, .inl r1, .inl r1, .inl r1, hb, hx, Flow.done _, hr', hE _⟩
        | inr _ => exact hrel.elim
      | inr p =>
        cases x0 with
        | inl _ => exact hrel.elim
        | inr q =>
          obtain ⟨st1, a3, tr1, j1⟩ := p
          obtain ⟨st1', a3', tr1', j1'⟩ := q
          obtain ⟨e1, e2, e3, hR, hJ'⟩ := hrel
          subst e1; subst e2; subst e3
          have hj1 : j1 = jmp0 o := by
            rcases hJ' with h | ⟨h, _⟩
            · simpa [Opt.getJmps] using h
            · exact h.elim
          subst hj1
          have hrunO : runSoft O bl X rq scry st1 a3 tr1 (jmp0 o) = some r := hrun'
          rw [runSoft_eq] at hrunO
          change (HoonMap.get bl o).bind _ = _ at hrunO
          rw [hbO] at hrunO
          simp only [Option.bind_some] at hrunO
          have hO : stepX O scry X ⟨[], bodyO, Termin.hop (jmp0 last)⟩ (rq.filter (·.o == (jmp0 o).there)) st1 a3
              tr1 (jmp0 o) = restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 :=
            (congrArg (fun l => stepX O scry X ⟨[], bodyO, Termin.hop (jmp0 last)⟩ l st1 a3 tr1 (jmp0 o)) hrqo).trans
              (stepX_nopar O scry X _ rfl st1 a3 tr1 o)
          rw [hO] at hrunO
          cases hxo : restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 with
          | none => rw [hxo] at hrunO; cases hrunO
          | some xo =>
            obtain ⟨x2, y, hfl, hcl, hrel2⟩ := hSeg st1 tr1 a3 a3' xo hR.1 hxo
            exact ⟨_, _, x2, y, hb, hx, Flow.step hbO (hO.trans hxo) hfl, hr'.trans hcl, hrel2⟩

end Formalization.SkaModel.RunSpec
