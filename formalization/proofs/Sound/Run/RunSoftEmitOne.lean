import proofs.Sound.Run.RunSoftFlag

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # `+soft-emit` for one call

The closed code of one soft call against the open code with the call open (`RunS`).

1. `runSoft_lead2_le`: the simulation principle with several blocks on BOTH sides and results related by a
   relation `E` (the closed code and the open code leave the head of a soft call by different blocks, and after
   a failed try they call the callee on two subjects that the oracle does not tell apart, so the results are
   the same up to the content of mean frames only). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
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

/-- **A run of one code gives a run of the other, with the result of the first run known**: at every jump of `C` on
stores related by `R` from which the code `bl` gives a result, each code reaches an outcome through its block at
the jump and more blocks, and the two outcomes are related.  Then a result of `bl` is a result of `bl'`, up to
`E`.  (Where `bl` is stuck nothing is said.) -/
theorem runSoft_lead2_le {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    (E : Tone × σ → Tone × σ → Prop) (C : Jmp → Prop) (R : Regs → Regs → Prop)
    (hstep : ∀ j, C j → ∀ (st : σ) (m m' : Regs) (tr : Trace) (r : Tone × σ), R m m' →
      runSoft O bl X rq scry st m tr j = some r →
      ∃ b x x2 b' x1 y,
        HoonMap.get bl j.there = some b ∧ stepX O scry X b (rq.filter (·.o == j.there)) st m tr j = some x ∧
        Flow O scry bl X rq x x2 ∧
        HoonMap.get bl' j.there = some b' ∧
        stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
        Flow O scry bl' X' rq' x1 y ∧ BRelE E R C x2 y) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r → ∀ m', C j → R m m' →
        ∃ r', runSoft O bl' X' rq' scry st m' tr j = some r' ∧ E r r' := by
  apply runSoft_induct_flow
  intro st m tr j r hrun H m' hC hR
  obtain ⟨b, x, x2, b', x1, y, hb, hx, hf, hb', hx1, hf', hrel⟩ := hstep j hC st m m' tr r hR hrun
  have h := H b x x2 hb hx hf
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

/-! ## 2. One block on both sides -/

/-- One block that both codes hold, on stores that agree below `N`. -/
theorem step_same {N : Nat} (C : Nat → Prop) (O : Oracle σ) (scry : Noun) {X X' : Hook σ} (rqs : List Req)
    (b : Blob) (j : Jmp) (hrb : RegsBelow N b) (hX : HookOK N (fun _ => True) C (fun _ => []) X X' j.there)
    (hja : ∀ r ∈ j.args.filterMap id, r < N) (st : σ) (m m' : Regs) (tr : Trace) (hA : Agree N m m') :
    ORel (fun x x' => Agree N x x' ∧ True) (fun j' => j' ∈ Opt.getJmps b.fin ∨ (C j'.there ∧ j'.args = []))
      (stepX O scry X b rqs st m tr j) (stepX O scry X' b rqs st m' tr j) := by
  rw [stepX_rest, stepX_rest]
  rcases (evalPass_agree j.args b.par m m' hA hja hrb.par).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA', _, _⟩
  · rw [e1, e2]; trivial
  · rw [e1, e2]
    exact blockRestX_pre (Stable.true N) C O scry (fun _ => []) j.there rfl hX b hrb.body hrb.fin rqs rqs st tr a a'
      (entryRel_same O scry st tr rfl hA')

/-- What ops `K` behind the body of a block that hops to `t` do to its outcome. -/
def tailK (O : Oracle σ) (scry : Noun) (K : List Pole) (t : Jmp) : BOut σ → Option (BOut σ)
  | .inl r => some (.inl r)
  | .inr (st, a, tr, _) => (runOps O scry st a tr K).bind fun y =>
      match y.1 with
      | Tone.zero _ => some (.inr (y.2.2.2, y.2.1, y.2.2.1, t))
      | _ => some (.inl (y.1, y.2.2.2))

/-- A block that hops, with ops `K` behind its body that do not begin with a `%rtl`: the block without them, then
`K`. -/
theorem blockRest_tail (O : Oracle σ) (scry : Noun) (par : List Nat) (A K : List Pole) (hKr : rtlHead K = false)
    (t : Jmp) (rqs : List Req) (st : σ) (tr : Trace) (a : Regs) :
    blockRest O scry ⟨par, A ++ K, Termin.hop t⟩ rqs st tr a =
      (blockRest O scry ⟨par, A, Termin.hop t⟩ rqs st tr a).bind (tailK O scry K t) := by
  unfold blockRest
  cases List.foldlM fillReq a rqs with
  | none => rfl
  | some a2 =>
    simp only [runOps_append O scry A hKr]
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

/-- A block without parameters entered by a jump without arguments, with no request at it. -/
theorem stepX_nopar (O : Oracle σ) (scry : Noun) (X : Hook σ) (b : Blob) (hpar : b.par = []) (st : σ) (m : Regs)
    (tr : Trace) (t : Nat) : stepX O scry X b [] st m tr ⟨[], t⟩ = restX O scry X t b st m tr := by
  unfold stepX
  simp [hpar, evalPass, evalPassLoop]

/-! ### The ops that `+soft-emit` puts behind the body of the head are plain -/

/-- `+soft-cut` emits checks, heads, tails and moves. -/
theorem softCutM_plain (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat) (got : SoftGot)
    (chk : SoftChk) (g g' : Gen TM) (ops : List Pole) (y : List (Nat × Nat × Need) × SoftGot × SoftChk),
    softCutM (Map := TM) sur k org src ned x node pre got chk g = some ((ops, y), g') → PlainOps ops := by
  have go : ∀ (h t : Need) (pfx : List Pole), PlainOps pfx →
      (∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
        (y : List (Nat × Nat × Need) × SoftGot × SoftChk),
        softCutM (Map := TM) sur k org src h x node pre got chk g = some ((ops, y), g') → PlainOps ops) →
      (∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
        (y : List (Nat × Nat × Need) × SoftGot × SoftChk),
        softCutM (Map := TM) sur k org src t x node pre got chk g = some ((ops, y), g') → PlainOps ops) →
      ∀ (src x node pre : Nat) (got : SoftGot) (chk : SoftChk) (g g' : Gen TM) (ops : List Pole)
        (y : List (Nat × Nat × Need) × SoftGot × SoftChk),
        cutGoH sur k org pfx h t src x node pre got chk g = some ((ops, y), g') → PlainOps ops := by
    intro h t pfx hpfx ihh iht src x node pre got chk g g' ops y e
    unfold cutGoH at e
    cases hs : softHalves node pre with
    | none => rw [hs] at e; simp [crashM] at e
    | some p =>
      obtain ⟨ph, pt⟩ := p
      rw [hs] at e
      unfold cutGo at e
      obtain ⟨rh, g1, _, e⟩ := bindC_some e
      obtain ⟨rt, g2, _, e⟩ := bindC_some e
      obtain ⟨⟨oa, ya⟩, g3, ha, e⟩ := bindC_some e
      obtain ⟨⟨ob, yb⟩, g4, hb, e⟩ := bindC_some e
      have pa := ihh _ _ _ _ _ _ _ _ _ _ ha
      have pb := iht _ _ _ _ _ _ _ _ _ _ hb
      cases e
      refine (((((hpfx.append ?_).append ?_).append pa).append ?_).append pb)
      · split
        · exact PlainOps.nil
        · exact PlainOps.cons rfl PlainOps.nil
      · split
        · exact PlainOps.nil
        · exact PlainOps.cons rfl PlainOps.nil
      · split
        · exact PlainOps.nil
        · exact PlainOps.cons rfl PlainOps.nil
  intro ned
  induction ned with
  | none => intro src x node pre got chk g g' ops y e; rw [softCutM] at e; cases e; exact PlainOps.nil
  | lax _ _ _ _ => intro src x node pre got chk g g' ops y e; rw [softCutM] at e; simp [crashM] at e
  | this r =>
    intro src x node pre got chk g g' ops y e
    rw [softCutM] at e
    split at e
    · cases e; exact PlainOps.nil
    · cases e
      split
      · exact PlainOps.nil
      · exact PlainOps.cons rfl PlainOps.nil
  | pair h t ihh iht =>
    intro src x node pre got chk g g' ops y e
    rw [softCutM_pair] at e
    split at e
    · split at e
      · simp [crashM] at e
      · cases e; exact PlainOps.nil
      · exact go h t [] PlainOps.nil ihh iht _ _ _ _ _ _ _ _ _ _ e
    · exact go h t [] PlainOps.nil ihh iht _ _ _ _ _ _ _ _ _ _ e
  | both r h t ihh iht =>
    intro src x node pre got chk g g' ops y e
    have hp : PlainOps (if src = r then [] else [Pole.mov src r]) := by
      split
      · exact PlainOps.nil
      · exact PlainOps.cons rfl PlainOps.nil
    rw [softCutM_both] at e
    split at e
    · split at e
      · simp [crashM] at e
      · cases e; exact PlainOps.nil
      · exact go h t _ hp ihh iht _ _ _ _ _ _ _ _ _ _ e
    · exact go h t _ hp ihh iht _ _ _ _ _ _ _ _ _ _ e

/-- The loop of `+soft-emit` over the requests emits plain ops. -/
theorem softCutsM_plain {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk) (acc : List Pole × List (Nat × Nat × Need))
      (g g' : Gen TM) (r : List Pole × List (Nat × Nat × Need)),
      softCutsM axs sur k reqs got chk acc g = some (r, g') → PlainOps acc.1 → PlainOps r.1
  | [], _, _, acc, g, g', r, h, ha => by rw [softCutsM] at h; cases h; exact ha
  | (src, ned, node, pre) :: rest, got, chk, acc, g, g', r, h, ha => by
    obtain ⟨o, t, got1, chk1, g1, h1, h2⟩ := softCutsM_cons h
    exact softCutsM_plain rest got1 chk1 _ g1 g' r h2 (ha.append (softCutM_plain sur k _ ned _ _ _ _ _ _ _ _ _ _ h1))

/-- The moves of the parts the callee takes whole are plain. -/
theorem softMoves_plain (tops : List (Nat × Nat × Need)) : PlainOps (softMoves tops) := by
  intro p hp
  unfold softMoves at hp
  obtain ⟨⟨q, r, ned⟩, -, hx⟩ := List.mem_filterMap.1 hp
  cases ned <;> (try dsimp only at hx) <;>
    first | (cases hx; done) | (split at hx <;> first | (cases hx; done) | (cases hx; rfl))

/-- The ops of the cuts and of the moves, renamed, are plain. -/
theorem softOps_plain {axs : List (Nat × Nat)} {sur : NeedOrd} {k : Sock} {reqs : List (Nat × Need × Nat × Nat)}
    {g g' : Gen TM} {opsC : List Pole} {topsC : List (Nat × Nat × Need)}
    (h : softCutsM axs sur k reqs [] [] ([], []) g = some ((opsC, topsC), g')) (u : Nat → Nat) :
    PlainOps ((opsC ++ softMoves topsC).map (renPole u)) :=
  PlainOps.ren ((softCutsM_plain reqs [] [] _ g g' _ h PlainOps.nil).append (softMoves_plain topsC)) u

/-! ## 3. A call that is closed by ops behind the body of its head (no try)

The frame of the law of `+soft-emit` for a call with no try: the closed code is the open code with ops `K` behind the body
of the head; the open code has the hooks of the call at the block of its bond.  `hK` and `hJ` are what the ops
and the hooks must do; section 4 gives them for the ops of `+soft-emit`. -/

set_option maxHeartbeats 1600000 in
/-- **The closed code of a call with no try gives the result of the open code, where the open code gives
one.**  The open code `bl` has the head `[~ bodyH %hop ~ o]` and the block of the bond `[~ bodyO %hop ~ last]`,
with the hooks `X` at `o`; the closed code `bl'` has the ops `K` behind the body of the head and hooks `X'` that
do nothing at `o`; every other block is the same and has hooks that respect the stores.  `hK`: where the entry
hook of `o` crashes, `K` crashes; where it gives a store, `K` gives one that agrees with it below `N`.  `hJ`: the
jump hook of `o` is stuck or does nothing.  `hpred`: only the head jumps to `o`. -/
theorem emit_head_le {N : Nat} {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq : List Req}
    (hd o last : Nat) (bodyH bodyO K : List Pole) (hKr : rtlHead K = false) (hho : hd ≠ o) (hlo : last ≠ o)
    (hbH : HoonMap.get bl hd = some ⟨[], bodyH, Termin.hop (jmp0 o)⟩)
    (hbH' : HoonMap.get bl' hd = some ⟨[], bodyH ++ K, Termin.hop (jmp0 o)⟩)
    (hbO : HoonMap.get bl o = some ⟨[], bodyO, Termin.hop (jmp0 last)⟩)
    (hsame : ∀ x, x ≠ hd → HoonMap.get bl' x = HoonMap.get bl x)
    (hreg : ∀ x b, HoonMap.get bl x = some b → RegsBelow N b)
    (hpred : ∀ x b, HoonMap.get bl x = some b → x ≠ hd → ∀ j ∈ Opt.getJmps b.fin, j.there ≠ o)
    (hX : ∀ x, x ≠ o → HookOK N (fun _ => True) (fun y => y ≠ o) (fun _ => []) X X' x)
    (hXh : X.Inert hd) (hXh' : X'.Inert hd) (hXo' : X'.Inert o)
    (hrqo : rq.filter (·.o == o) = [])
    (hK : ∀ (st : σ) (tr : Trace) (m3 m3' : Regs), Agree N m3 m3' →
      match X.fill o m3 with
      | none => True
      | some none => ∃ mc, runOps O scry st m3' tr K = some (Tone.two tr, mc, tr, st)
      | some (some mf) => ∃ m'', runOps O scry st m3' tr K = some (Tone.zero (A 0), m'', tr, st) ∧ Agree N mf m'')
    (hJ : ∀ (st : σ) (m : Regs) (tr : Trace), X.jump o st m tr = none ∨ X.jump o st m tr = some none) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ), runSoft O bl X rq scry st m tr j = some r →
      ∀ m', (j.there ≠ o ∧ ∀ r ∈ j.args.filterMap id, r < N) → Agree N m m' →
        ∃ r', runSoft O bl' X' rq scry st m' tr j = some r' ∧ r = r' := by
  apply runSoft_lead2_le (fun r r' => r = r') (fun j => j.there ≠ o ∧ ∀ r ∈ j.args.filterMap id, r < N) (Agree N)
  intro j hC st m m' tr r hA hrun
  obtain ⟨b, hb⟩ : ∃ b, HoonMap.get bl j.there = some b := by
    cases hb : HoonMap.get bl j.there with
    | none => rw [runSoft_eq, hb] at hrun; cases hrun
    | some b => exact ⟨b, rfl⟩
  · have hrun' : (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j).bind
        (runCont (runSoft O bl X rq scry)) = some r := by
      rw [runSoft_eq, hb] at hrun; exact hrun
    by_cases hjh : j.there = hd
    · -- the head
      have hbe : b = ⟨[], bodyH, Termin.hop (jmp0 o)⟩ := by
        rw [hjh, hbH] at hb; exact (Option.some.inj hb).symm
      subst hbe
      have hb1' : HoonMap.get bl' j.there = some ⟨[], bodyH ++ K, Termin.hop (jmp0 o)⟩ := by rw [hjh]; exact hbH'
      have hrel := step_same (fun _ => False) O scry (rq.filter (·.o == j.there))
        ⟨[], bodyH, Termin.hop (jmp0 o)⟩ j (hreg _ _ hb)
        (Or.inl ⟨by rw [hjh]; exact hXh, by rw [hjh]; exact hXh'⟩) hC.2 st m m' tr hA
      have htail : stepX O scry X' ⟨[], bodyH ++ K, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m' tr j =
          (stepX O scry X' ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m' tr j).bind
            (tailK O scry K (jmp0 o)) := by
        rw [stepX_inert (by rw [hjh]; exact hXh'), stepX_inert (by rw [hjh]; exact hXh'), blockStep_rest,
          blockStep_rest]
        cases evalPass j.args [] m' with
        | none => rfl
        | some a => exact blockRest_tail O scry [] bodyH K hKr (jmp0 o) _ st tr a
      cases hx : stepX O scry X ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m tr j with
      | none => rw [hx] at hrun'; cases hrun'
      | some x =>
        cases hx0 : stepX O scry X' ⟨[], bodyH, Termin.hop (jmp0 o)⟩ (rq.filter (·.o == j.there)) st m' tr j with
        | none => rw [hx, hx0] at hrel; exact hrel.elim
        | some x0 =>
          rw [hx, hx0] at hrel
          rw [hx0] at htail
          rw [hx] at hrun'
          cases x with
          | inl r1 =>
            cases x0 with
            | inl r2 =>
              have e : r1 = r2 := hrel
              exact ⟨_, _, .inl r1, _, .inl r2, .inl r2, hb, hx, Flow.done _, hb1', htail, Flow.done _, e⟩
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
              have hK' := hK st1 tr1 a3 a3' hR.1
              cases hfill : X.fill o a3 with
              | none => simp [restX, hfill] at hrunO
              | some en =>
                cases en with
                | none =>
                  rw [hfill] at hK'
                  obtain ⟨mc, hKc⟩ := hK'
                  have hxO : restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 =
                      some (.inl (Tone.two tr1, st1)) := by simp [restX, hfill]
                  have hx1 : tailK O scry K (jmp0 o) (.inr (st1, a3', tr1, jmp0 o)) =
                      some (.inl (Tone.two tr1, st1)) := by simp [tailK, hKc]
                  exact ⟨_, _, .inl (Tone.two tr1, st1), _, .inl (Tone.two tr1, st1), .inl (Tone.two tr1, st1), hb, hx,
                    Flow.step hbO (hO.trans hxO) (Flow.done _), hb1', htail.trans hx1, Flow.done _, rfl⟩
                | some mf =>
                  rw [hfill] at hK'
                  obtain ⟨m'', hKz, hAf⟩ := hK'
                  have hx1 : tailK O scry K (jmp0 o) (.inr (st1, a3', tr1, jmp0 o)) =
                      some (.inr (st1, m'', tr1, jmp0 o)) := by simp [tailK, hKz]
                  have hbO' : HoonMap.get bl' o = some ⟨[], bodyO, Termin.hop (jmp0 last)⟩ := by
                    rw [hsame o (Ne.symm hho)]; exact hbO
                  have hO' : stepX O scry X' ⟨[], bodyO, Termin.hop (jmp0 last)⟩ (rq.filter (·.o == (jmp0 o).there))
                      st1 m'' tr1 (jmp0 o) = blockRest O scry ⟨[], bodyO, Termin.hop (jmp0 last)⟩ [] st1 tr1 m'' := by
                    rw [stepX_inert (show X'.Inert (jmp0 o).there from hXo')]
                    exact (congrArg (fun l => blockStep O scry ⟨[], bodyO, Termin.hop (jmp0 last)⟩ l st1 m'' tr1
                      (jmp0 o)) hrqo).trans (blockStep_nopar O scry _ rfl [] st1 m'' tr1 o)
                  rcases (runOps_agree O scry bodyO (hreg _ _ hbO).body st1 mf m'' tr1 hAf).cases with
                    ⟨e1, e2⟩ | ⟨t, a4, a4', tr2, st2, e1, e2, hA4, _, _⟩
                  · simp [restX, hfill, e1] at hrunO
                  · cases t with
                    | zero v =>
                      rcases hJ st2 a4 tr2 with hj | hj
                      · simp [restX, hfill, e1, hj] at hrunO
                      · have hxO : restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 =
                            some (.inr (st2, a4, tr2, jmp0 last)) := by simp [restX, hfill, e1, hj, finStep]
                        have hxC : blockRest O scry ⟨[], bodyO, Termin.hop (jmp0 last)⟩ [] st1 tr1 m'' =
                            some (.inr (st2, a4', tr2, jmp0 last)) := by simp [blockRest, e2, finStep]
                        exact ⟨_, _, .inr (st2, a4, tr2, jmp0 last), _, .inr (st1, m'', tr1, jmp0 o),
                          .inr (st2, a4', tr2, jmp0 last), hb, hx,
                          Flow.step hbO (hO.trans hxO) (Flow.done _), hb1', htail.trans hx1,
                          Flow.step hbO' (hO'.trans hxC) (Flow.done _), rfl, rfl, rfl, hA4, hlo,
                          fun r hr => by simp [jmp0] at hr⟩
                    | one v =>
                      have hxO : restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 =
                          some (.inl (Tone.one v, st2)) := by simp [restX, hfill, e1]
                      have hxC : blockRest O scry ⟨[], bodyO, Termin.hop (jmp0 last)⟩ [] st1 tr1 m'' =
                          some (.inl (Tone.one v, st2)) := by simp [blockRest, e2]
                      exact ⟨_, _, .inl (Tone.one v, st2), _, .inr (st1, m'', tr1, jmp0 o), .inl (Tone.one v, st2), hb, hx,
                        Flow.step hbO (hO.trans hxO) (Flow.done _), hb1', htail.trans hx1,
                        Flow.step hbO' (hO'.trans hxC) (Flow.done _), rfl⟩
                    | two v =>
                      have hxO : restX O scry X o ⟨[], bodyO, Termin.hop (jmp0 last)⟩ st1 a3 tr1 =
                          some (.inl (Tone.two v, st2)) := by simp [restX, hfill, e1]
                      have hxC : blockRest O scry ⟨[], bodyO, Termin.hop (jmp0 last)⟩ [] st1 tr1 m'' =
                          some (.inl (Tone.two v, st2)) := by simp [blockRest, e2]
                      exact ⟨_, _, .inl (Tone.two v, st2), _, .inr (st1, m'', tr1, jmp0 o), .inl (Tone.two v, st2), hb, hx,
                        Flow.step hbO (hO.trans hxO) (Flow.done _), hb1', htail.trans hx1,
                        Flow.step hbO' (hO'.trans hxC) (Flow.done _), rfl⟩
    · -- a block that both codes hold
      have hb' : HoonMap.get bl' j.there = some b := by rw [hsame _ hjh]; exact hb
      have hrel := step_same (fun y => y ≠ o) O scry (rq.filter (·.o == j.there)) b j (hreg _ b hb) (hX _ hC.1)
        hC.2 st m m' tr hA
      cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
      | none => rw [hx] at hrun'; cases hrun'
      | some x =>
        cases hx1 : stepX O scry X' b (rq.filter (·.o == j.there)) st m' tr j with
        | none => rw [hx, hx1] at hrel; exact hrel.elim
        | some x1 =>
          rw [hx, hx1] at hrel
          refine ⟨b, x, x, b, x1, x1, hb, hx, Flow.done _, hb', hx1, Flow.done _, ?_⟩
          cases x with
          | inl r1 =>
            cases x1 with
            | inl r2 => exact hrel
            | inr _ => exact hrel.elim
          | inr p =>
            cases x1 with
            | inl _ => exact hrel.elim
            | inr q =>
              obtain ⟨st1, m1, tr1, j1⟩ := p
              obtain ⟨st1', m1', tr1', j1'⟩ := q
              obtain ⟨e1, e2, e3, hR, hJ'⟩ := hrel
              refine ⟨e1, e2, e3, hR.1, ?_⟩
              rcases hJ' with hj' | ⟨hj', ha⟩
              · exact ⟨hpred _ b hb hjh j1 hj', fun r hr => (hreg _ b hb).fin r (jmpRegs_finRegs hj' r hr)⟩
              · exact ⟨hj', fun r hr => by rw [ha] at hr; cases hr⟩

end Formalization.SkaModel.RunSpec
