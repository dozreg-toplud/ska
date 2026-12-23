import lemmas.RunS.RunSoftEmitFree0
import lemmas.RunS.RunSoftBlur

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Steps of the closed code of a deferred `%mean` (Fable 5.2, 2026-12-17, track RN1, twenty-fifth run)

Item B of the plan, debt D23.  The tools of the law for a call of kind 2 (`RunSoftEmitMean.lean`): behind a try
that failed the two codes run in traces that differ in the content of one mean frame, on stores that agree on a
set `D` only, and the closed code must find its flag `f` when it comes to the epilogue.

1. `Hook.Keep`, `stepX_keep`: a block and its hooks leave a register that they do not write.
2. `PAft`, `aft_step`: a block of both codes as a step of `runSoft_sim_le`, on stores that agree on `D` and in
   traces that are the same up to the content of mean frames, the closed store holding `f`.
3. `runSoft_parHop`: a block `[par ~ %hop t]`.
4. `popOp`, `stepX_body`, `epil_run`: the epilogue of the closed code, `[~ pre %brz f epa epb]` with `epa` and
   `epb` a pop each and the same terminator, does what one block `[~ (weld pre [pop]) fin]` does (the round of
   2026-12-22: the ops `pre` stay in front of the test of the flag).

Nothing here is executed. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. A register that a block and its hooks do not write -/

/-- **The hook does not write the register `f`** at the block `o`. -/
structure Hook.Keep (f : Nat) (X : Hook σ) (o : Nat) : Prop where
  fill : ∀ a a', X.fill o a = some (some a') → HoonMap.get a' f = HoonMap.get a f
  jump : ∀ (st : σ) (a : Regs) (tr : Trace) (st2 : σ) (a2 : Regs) (tr2 : Trace) (j2 : Jmp),
    X.jump o st a tr = some (some (.inr (st2, a2, tr2, j2))) → HoonMap.get a2 f = HoonMap.get a f

theorem Hook.Keep.inert {f : Nat} {X : Hook σ} {o : Nat} (h : X.Inert o) : X.Keep f o :=
  ⟨fun a a' e => by rw [h.1 a] at e; cases e; rfl,
   fun st a tr st2 a2 tr2 j2 e => by rw [h.2 st a tr] at e; cases e⟩

/-- **A block of `runSoft` leaves a register** that the block does not define, that no request at it names and
that its hook does not write. -/
theorem stepX_keep {O : Oracle σ} {scry : Noun} {X : Hook σ} {b : Blob} {rqs : List Req} {st : σ} {m : Regs}
    {tr : Trace} {j : Jmp} {x : Nat} (hk : Keeps x b) (hrq : ∀ q ∈ rqs, x ∉ flattenNeed q.sur.ned)
    (hX : X.Keep x j.there) {st' : σ} {m' : Regs} {tr' : Trace} {j' : Jmp}
    (h : stepX O scry X b rqs st m tr j = some (.inr (st', m', tr', j'))) :
    HoonMap.get m' x = HoonMap.get m x := by
  unfold stepX at h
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
      unfold restX at h
      cases h3 : X.fill j.there m2 with
      | none => rw [h3] at h; cases h
      | some en =>
        rw [h3] at h
        simp only [Option.bind_some] at h
        cases en with
        | none => cases h
        | some m3 =>
          simp only [] at h
          cases h4 : runOps O scry st m3 tr b.body with
          | none => rw [h4] at h; cases h
          | some y =>
            obtain ⟨ton, rg, tr1, s1⟩ := y
            rw [h4] at h
            simp only [Option.bind_some] at h
            have a4 : HoonMap.get rg x = HoonMap.get m3 x := (runOps_wrote _ _ _ _ _ _ _ _ h4).1 x hk.2
            have a3 := hX.fill m2 m3 h3
            have a2 := fills_get rqs m1 m2 h2 x hrq
            have a1 := evalPass_get _ _ _ _ h1 x hk.1
            cases ton with
            | zero p =>
              cases h5 : X.jump j.there s1 rg tr1 with
              | none =>
                have h' : (none : Option (BOut σ)) = some (.inr (st', m', tr', j')) := by
                  simpa [h5] using h
                cases h'
              | some w =>
                cases w with
                | none =>
                  have h' : finStep O scry b.fin s1 rg tr1 = some (.inr (st', m', tr', j')) := by
                    simpa [h5] using h
                  have e3 := finStep_store h'
                  subst e3
                  rw [a4, a3, a2, a1]
                | some y =>
                  have h' : y = .inr (st', m', tr', j') := by
                    simpa [h5] using h
                  subst h'
                  rw [hX.jump _ _ _ _ _ _ _ h5, a4, a3, a2, a1]
            | one p =>
              have h' : (Sum.inl (Tone.one p, s1) : BOut σ) = .inr (st', m', tr', j') := by
                simpa using h
              cases h'
            | two p =>
              have h' : (Sum.inl (Tone.two p, s1) : BOut σ) = .inr (st', m', tr', j') := by
                simpa using h
              cases h'

/-! ## 2. A block of both codes behind the bond -/

/-- Two points of the two runs behind the bond: the same state and jump, traces that are the same up to the
content of mean frames, stores that agree on `D`, the closed store holding the register `f`, a jump of `C`. -/
def PAft (D : Nat → Prop) (f : Nat) (C : Jmp → Prop) : Pt σ → Pt σ → Prop :=
  fun p q => p.1 = q.1 ∧ p.2.2.2 = q.2.2.2 ∧ p.2.2.1.map blurT = q.2.2.1.map blurT ∧
    AgreeD D p.2.1 q.2.1 ∧ (∃ v, read f q.2.1 = some v) ∧ C p.2.2.2

/-- **A block behind the bond as a step of `runSoft_sim_le`.**  The open code has the block `b0` at the label,
which does what the block `b` does (`hst`), and the closed code does from the label what `b` does (`hcl`); `b`
names registers of `D` and does not define `f`; the hooks respect `D`, the closed one does not read the content
of mean frames and does not write `f`; no request names `f`. -/
theorem aft_step {D : Nat → Prop} {f : Nat} {O : Oracle σ}
    (hB : OracleTrace O) {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq : List Req}
    (P : Pt σ → Pt σ → Prop) (C J : Jmp → Prop) {j : Jmp} {b0 b : Blob}
    (hb : HoonMap.get bl j.there = some b0)
    (hst : ∀ (st : σ) (m : Regs) (tr : Trace), stepX O scry X b0 (rq.filter (·.o == j.there)) st m tr j =
      stepX O scry X b (rq.filter (·.o == j.there)) st m tr j)
    (hcl : ∀ (st : σ) (m' : Regs) (tr' : Trace), (∃ v, read f m' = some v) →
      runSoft O bl' X' rq scry st m' tr' j =
        (stepX O scry X' b (rq.filter (·.o == j.there)) st m' tr' j).bind (runCont (runSoft O bl' X' rq scry)))
    (hbody : ∀ p ∈ b.body, ∀ x ∈ Opt.poleRegs p, D x) (hfin : ∀ x ∈ Opt.finRegs b.fin, D x)
    (hX : Hook.RespD D J X X' j.there) (hXB : X'.Blur j.there) (hXK : X'.Keep f j.there)
    (hk : Keeps f b) (hrqf : ∀ q ∈ rq, f ∉ flattenNeed q.sur.ned)
    (hja : ∀ r ∈ j.args.filterMap id, D r)
    (hC : ∀ j' : Jmp, (j' ∈ Opt.getJmps b.fin ∨ J j') → C j')
    (hP : ∀ p q, PAft D f C p q → P p q)
    (st : σ) (m m' : Regs) (tr tr' : Trace) (hA : AgreeD D m m') (htr : tr.map blurT = tr'.map blurT)
    (hf : ∃ v, read f m' = some v) (r : Tone × σ)
    (hrun : runSoft O bl X rq scry st m tr j = some r) :
    ∃ b1 x x2 y, HoonMap.get bl j.there = some b1 ∧
      stepX O scry X b1 (rq.filter (·.o == j.there)) st m tr j = some x ∧
      Flow O scry bl X rq x x2 ∧
      runSoft O bl' X' rq scry st m' tr' j = runCont (runSoft O bl' X' rq scry) y ∧
      BRelP (fun r r' => blur (some r.1) = blur (some r'.1) ∧ r.2 = r'.2) P x2 y := by
  have hrun' : (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j).bind
      (runCont (runSoft O bl X rq scry)) = some r := by
    rw [runSoft_eq, hb] at hrun
    rw [← hst]
    exact hrun
  have hrel := stepX_agreeD O scry (rq.filter (·.o == j.there)) b j hbody hfin hX hja st m m' tr hA
  have hbl := stepX_blur hB scry b (rq.filter (·.o == j.there)) j hXB st m' htr
  cases hx : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
  | none => rw [hx] at hrun'; cases hrun'
  | some x =>
    cases hx1 : stepX O scry X' b (rq.filter (·.o == j.there)) st m' tr j with
    | none => rw [hx, hx1] at hrel; exact hrel.elim
    | some x1 =>
      cases hx2 : stepX O scry X' b (rq.filter (·.o == j.there)) st m' tr' j with
      | none => rw [hx1, hx2] at hbl; exact hbl.elim
      | some x2 =>
        rw [hx, hx1] at hrel
        rw [hx1, hx2] at hbl
        have hr' : runSoft O bl' X' rq scry st m' tr' j = runCont (runSoft O bl' X' rq scry) x2 := by
          rw [hcl st m' tr' hf, hx2]
          rfl
        refine ⟨b0, x, x, x2, hb, by rw [hst]; exact hx, Flow.done _, hr', ?_⟩
        cases x with
        | inl r1 =>
          cases x1 with
          | inl r2 =>
            have e : r1 = r2 := hrel
            subst e
            cases x2 with
            | inl r3 => exact hbl
            | inr _ => exact hbl.elim
          | inr _ => exact hrel.elim
        | inr p =>
          cases x1 with
          | inl _ => exact hrel.elim
          | inr q =>
            cases x2 with
            | inl _ => exact hbl.elim
            | inr q2 =>
              obtain ⟨st1, m1, tr1, j1⟩ := p
              obtain ⟨st1', m1', tr1', j1'⟩ := q
              obtain ⟨st2, m2, tr2, j2⟩ := q2
              obtain ⟨e1, e2, e3, hR, hJ'⟩ := hrel
              obtain ⟨g1, g2, g3, g4⟩ := hbl
              simp only at e1 e2 e3 g1 g2 g3 g4
              subst e1; subst e2; subst e3; subst g1; subst g2; subst g4
              have hkf := stepX_keep hk (fun q hq => hrqf q (List.mem_filter.1 hq).1) hXK hx2
              obtain ⟨v, hv⟩ := hf
              exact hP _ _ ⟨rfl, rfl, g3, hR, ⟨v, by rw [read_congr hkf]; exact hv⟩, hC _ hJ'⟩

/-! ## 3. A block that passes arguments on -/

/-- A block `[par ~ %hop t]` with no request at it and hooks that do nothing there: the arguments of the jump
into its parameters. -/
theorem runSoft_parHop {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x : Nat}
    {par : List Nat} {t : Jmp} {args : List (Option Nat)}
    (hb : HoonMap.get bl x = some ⟨par, [], Termin.hop t⟩) (hX : X.Inert x) (hrq : rq.filter (·.o == x) = [])
    (st : σ) {m m1 : Regs} (tr : Trace) (he : evalPass args par m = some m1) :
    runSoft O bl X rq scry st m tr ⟨args, x⟩ = runSoft O bl X rq scry st m1 tr t := by
  have e : stepX O scry X ⟨par, [], Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨args, x⟩ =
      some (.inr (st, m1, tr, t)) := by
    rw [stepX_inert hX]
    refine (congrArg (fun l => blockStep O scry ⟨par, [], Termin.hop t⟩ l st m tr ⟨args, x⟩) hrq).trans ?_
    rw [blockStep_rest]
    simp [he, blockRest, runOps, finStep]
  rw [runSoft_eq]
  change (HoonMap.get bl x).bind _ = _
  rw [hb]
  simp only [Option.bind_some]
  show (stepX O scry X ⟨par, [], Termin.hop t⟩ (rq.filter (·.o == x)) st m tr ⟨args, x⟩).bind _ = _
  rw [e]
  rfl

/-! ## 4. The epilogue of the closed code -/

/-- An op that pops a frame and does nothing else, and names no register. -/
def popOp : Pole := Pole.hce (A 0) (A 0)

/-- The registers that the epilogue block of a deferred `%mean` names outside its pop: those of the ops in front
of its last op (the goal's ops, which `+soft-emit` keeps in the epilogue block, in front of the test of the
flag, since the round of 2026-12-22), and those of its terminator. -/
def epiNames (b : Blob) : List Nat := b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin

theorem epiNames_fin {b : Blob} {y : Nat} (h : y ∈ Opt.finRegs b.fin) : y ∈ epiNames b :=
  List.mem_append_right _ h

theorem epiNames_pre {u : Nat → Nat} {epi : Blob} {p : Pole} {y : Nat} (hp : p ∈ epi.body.dropLast)
    (hy : y ∈ Opt.poleRegs (renPole u p)) : y ∈ epiNames (renBlob u epi) := by
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨renPole u p, ?_, hy⟩)
  show renPole u p ∈ (epi.body.map (renPole u)).dropLast
  rw [← List.map_dropLast]
  exact List.mem_map_of_mem hp

theorem runOps_hme (O : Oracle σ) (scry : Noun) (a : Bell) (v : List Nat) (ff : Noun) (st : σ) (m : Regs)
    (tr : Trace) : runOps O scry st m tr [Pole.hme a v ff] = runOps O scry st m tr [popOp] := rfl

theorem runOps_hce (O : Oracle σ) (scry : Noun) (n ff : Noun) (st : σ) (m : Regs)
    (tr : Trace) : runOps O scry st m tr [Pole.hce n ff] = runOps O scry st m tr [popOp] := rfl

theorem runOps_hdeMean (O : Oracle σ) (scry : Noun) (r : Nat) (ff : Noun) (st : σ) (m : Regs)
    (tr : Trace) : runOps O scry st m tr [Pole.hde Tag.mean r ff] = runOps O scry st m tr [popOp] := by
  have h : stopTag Tag.mean = true := by decide
  simp [runOps, execPole, localPole, popOp, h]

/-- The last ops of a body may be replaced by ops that do the same. -/
theorem runOps_last_congr (O : Oracle σ) (scry : Noun) (pre : List Pole) {b1 b2 : List Pole}
    (h : ∀ (st : σ) (m : Regs) (tr : Trace), runOps O scry st m tr b1 = runOps O scry st m tr b2)
    (st : σ) (m : Regs) (tr : Trace) :
    runOps O scry st m tr (pre ++ b1) = runOps O scry st m tr (pre ++ b2) := by
  rw [runOps_append, runOps_append]
  refine congrArg _ (funext fun x => ?_)
  obtain ⟨ton, x2⟩ := x
  cases ton with
  | zero v => exact h _ _ _
  | one b => rfl
  | two b => rfl

/-- A block of `runSoft` depends on its body through `runOps` only. -/
theorem stepX_body {O : Oracle σ} {scry : Noun} {X : Hook σ} {par : List Nat} {b1 b2 : List Pole} {fin : Termin}
    (h : ∀ (st : σ) (m : Regs) (tr : Trace), runOps O scry st m tr b1 = runOps O scry st m tr b2)
    (rqs : List Req) (st : σ) (m : Regs) (tr : Trace) (j : Jmp) :
    stepX O scry X ⟨par, b1, fin⟩ rqs st m tr j = stepX O scry X ⟨par, b2, fin⟩ rqs st m tr j := by
  unfold stepX restX
  simp only [h]

/-- **The epilogue of the closed code**, entered on a store that holds the flag `f`: the block
`[~ pre %brz f epa epb]`, with `epa` a block `[~ [p]~ fin]` whose op only pops a frame and `epb` the block
`[~ [%hde %mean rum body]~ fin]` (the round of 2026-12-22: the ops `pre` in front of the pop stay in the
epilogue block, in front of the test of the flag, and the two copies hold the pop alone), does what the one
block `[~ (weld pre [pop]) fin]` does at the label of the epilogue, when no op of `pre` writes the flag. -/
theorem epil_run {O : Oracle σ} {scry : Noun} {bl' : TM Blob} {X' : Hook σ} {rq : List Req}
    {epil epa epb f rum : Nat} {pre : List Pole} {p : Pole} {body : Noun} {fin : Termin}
    (kE : HoonMap.get bl' epil = some ⟨[], pre, Termin.brz f (jmp0 epa) (jmp0 epb)⟩)
    (kA : HoonMap.get bl' epa = some ⟨[], [p], fin⟩)
    (kB : HoonMap.get bl' epb = some ⟨[], [Pole.hde Tag.mean rum body], fin⟩)
    (hp : ∀ (st : σ) (m : Regs) (tr : Trace), runOps O scry st m tr [p] = runOps O scry st m tr [popOp])
    (hXE : X'.Inert epil) (hXA : X'.Inert epa) (hXB : X'.Inert epb)
    (hrA : rq.filter (·.o == epa) = []) (hrB : rq.filter (·.o == epb) = [])
    (hrqf : ∀ q ∈ rq, f ∉ flattenNeed q.sur.ned)
    (hpf : f ∉ pre.filterMap Opt.aliasDst)
    (st : σ) (m : Regs) (tr : Trace) (hf : ∃ v, read f m = some v) :
    runSoft O bl' X' rq scry st m tr ⟨[], epil⟩ =
      (stepX O scry X' ⟨[], pre ++ [popOp], fin⟩ (rq.filter (·.o == epil)) st m tr ⟨[], epil⟩).bind
        (runCont (runSoft O bl' X' rq scry)) := by
  have hXE' : X'.Inert (⟨[], epil⟩ : Jmp).there := hXE
  rw [runSoft_eq]
  change (HoonMap.get bl' epil).bind _ = _
  rw [kE]
  simp only [Option.bind_some]
  show (stepX O scry X' ⟨[], pre, Termin.brz f (jmp0 epa) (jmp0 epb)⟩ (rq.filter (·.o == epil)) st m tr
    ⟨[], epil⟩).bind _ = _
  rw [stepX_inert hXE', stepX_inert hXE', blockStep_nopar O scry _ rfl, blockStep_nopar O scry _ rfl]
  unfold blockRest
  cases h2 : List.foldlM fillReq m (rq.filter (·.o == epil)) with
  | none => rfl
  | some m2 =>
    obtain ⟨v, hv⟩ := hf
    have hv2 : read f m2 = some v := by
      rw [read_congr (fills_get _ m m2 h2 f (fun q hq => hrqf q (List.mem_filter.1 hq).1))]
      exact hv
    show ((runOps O scry st m2 tr pre).bind fun x =>
        match x.1 with
        | Tone.zero _ => finStep O scry (Termin.brz f (jmp0 epa) (jmp0 epb)) x.2.2.2 x.2.1 x.2.2.1
        | _ => some (.inl (x.1, x.2.2.2))).bind (runCont (runSoft O bl' X' rq scry)) =
      ((runOps O scry st m2 tr (pre ++ [popOp])).bind fun x =>
        match x.1 with
        | Tone.zero _ => finStep O scry fin x.2.2.2 x.2.1 x.2.2.1
        | _ => some (.inl (x.1, x.2.2.2))).bind (runCont (runSoft O bl' X' rq scry))
    rw [runOps_append]
    cases h3 : runOps O scry st m2 tr pre with
    | none => rfl
    | some y =>
      obtain ⟨ton, rg, tr1, s1⟩ := y
      cases ton with
      | one b => rfl
      | two b => rfl
      | zero z =>
        have hv3 : read f rg = some v := by
          rw [read_congr ((runOps_wrote _ _ _ _ _ _ _ _ h3).1 f hpf)]
          exact hv2
        have hA : runSoft O bl' X' rq scry s1 rg tr1 (jmp0 epa) =
            ((runOps O scry s1 rg tr1 [popOp]).bind fun x =>
              match x.1 with
              | Tone.zero _ => finStep O scry fin x.2.2.2 x.2.1 x.2.2.1
              | _ => some (.inl (x.1, x.2.2.2))).bind (runCont (runSoft O bl' X' rq scry)) := by
          rw [← hp]
          exact runSoft_plain kA rfl hXA hrA s1 rg tr1
        have hB : runSoft O bl' X' rq scry s1 rg tr1 (jmp0 epb) =
            ((runOps O scry s1 rg tr1 [popOp]).bind fun x =>
              match x.1 with
              | Tone.zero _ => finStep O scry fin x.2.2.2 x.2.1 x.2.2.1
              | _ => some (.inl (x.1, x.2.2.2))).bind (runCont (runSoft O bl' X' rq scry)) := by
          rw [← runOps_hdeMean O scry rum body]
          exact runSoft_plain kB rfl hXB hrB s1 rg tr1
        simp only [Option.bind_some, finStep, hv3, runCont]
        by_cases h0 : v = A 0
        · rw [if_pos h0]; exact hA
        · rw [if_neg h0]; exact hB

end Formalization.SkaModel.RunSpec
