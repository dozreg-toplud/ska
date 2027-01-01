import proofs.Sound.Compile.FinRen

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # `+chase`: jumps past the bypassable blocks

`+to-straight` replaces every jump of every terminator by its `+chase` (the jump at the end of a chain of
bypassable blocks: no parameter, no op, a `%hop`), and leaves out the bypassable blocks other than the entry.

1. `Chases`: the relation that `chase` computes IF IT RETURNS (`chase_chases`, by the fixpoint induction of the
   `partial_fixpoint`; nothing is asked of the block graph).
2. `chases_run`: a run from a jump is the run from its chase (each step is one empty block).
3. `chase_eq`, `chase_entry`: a code `R` whose blocks are the blocks of `bl` renamed by `F`, against a code `Rc`
   that holds the kept blocks with their terminators chased (`Chased`): the same runs.  Two fixpoint inductions,
   one from each side; the chased code skips the blocks that `R` hops through. -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. `Chases` -/

theorem bypassable_shape {br : Bool} {b : Blob} (h : bypassable br b = true) : ∃ t, b = ⟨[], [], Termin.hop t⟩ := by
  obtain ⟨par, body, fin⟩ := b
  cases par with
  | cons _ _ => simp [bypassable] at h
  | nil =>
    cases body with
    | cons _ _ => simp [bypassable] at h
    | nil => cases fin <;> first | exact ⟨_, rfl⟩ | simp [bypassable] at h

/-- A block that a branch edge does not bypass is not bypassed by... a block that is not bypassable for `br` is not
bypassable for a branch edge (the test of a kept block). -/
theorem bypassable_false {br : Bool} {b : Blob} (h : bypassable br b = false) : bypassable true b = false := by
  cases ht : bypassable true b with
  | false => rfl
  | true =>
    obtain ⟨t, rfl⟩ := bypassable_shape ht
    cases br <;> simp_all [bypassable]

/-- What `+chase` computes when it returns: the chain of bypassable blocks from `j` ends at `j'`. -/
inductive Chases (bl : TM Blob) (br : Bool) : Jmp → Jmp → Prop
  | stop {j : Jmp} {b : Blob} : HoonMap.get bl j.there = some b → bypassable br b = false → Chases bl br j j
  | step {j t j' : Jmp} : HoonMap.get bl j.there = some ⟨[], [], Termin.hop t⟩ →
      bypassable br ⟨[], [], Termin.hop t⟩ = true → j.args = [] → Chases bl br t j' → Chases bl br j j'

theorem chase_chases (bl : TM Blob) (br : Bool) : ∀ (j j' : Jmp), chase bl br j = some j' → Chases bl br j j' := by
  apply chase.partial_correctness bl br
  intro f ih j j' h
  cases hb : HoonMap.get bl j.there with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    simp only [Option.bind_eq_bind, Option.bind_some] at h
    by_cases hbp : bypassable br b = true
    · obtain ⟨t, rfl⟩ := bypassable_shape hbp
      simp only [hbp, ite_true] at h
      by_cases ha : j.args = []
      · rw [ite_eq_left ha] at h; exact Chases.step hb hbp ha (ih t j' h)
      · rw [ite_eq_right ha] at h; cases h
    · have hbf : bypassable br b = false := by simpa using hbp
      have e : some j = some j' := by
        split at h
        · rw [ite_eq_right hbp] at h; exact h
        · exact h
      cases e
      exact Chases.stop hb hbf

theorem chases_stop {bl : TM Blob} {br : Bool} {z z' : Jmp} (h : Chases bl br z z') :
    ∃ b, HoonMap.get bl z'.there = some b ∧ bypassable true b = false := by
  induction h with
  | stop hb hbyp => exact ⟨_, hb, bypassable_false hbyp⟩
  | step _ _ _ _ ih => exact ih

/-! ## 2. A block in two parts: up to the terminator, the terminator -/

/-- A block up to its terminator: a result, or the state, the store and the trace that the terminator gets. -/
def blockPre (O : Oracle σ) (scry : Noun) (par : List Nat) (body : List Pole) (rqs : List Req) (st : σ)
    (regs : Regs) (trace : Trace) (j : Jmp) : Option ((Tone × σ) ⊕ (σ × Regs × Trace)) :=
  (evalPass j.args par regs).bind fun regs1 =>
  match rqs.foldlM fillReq regs1 with
  | Option.none => some (.inl (Tone.two trace, st))
  | some regs2 =>
    (runOps O scry st regs2 trace body).bind fun x =>
      match x.1 with
      | Tone.zero _ => some (.inr (x.2.2.2, x.2.1, x.2.2.1))
      | _ => some (.inl (x.1, x.2.2.2))

def finCont (O : Oracle σ) (scry : Noun) (fin : Termin) : (Tone × σ) ⊕ (σ × Regs × Trace) → Option (BOut σ)
  | .inl r => some (.inl r)
  | .inr (st, m, tr) => finStep O scry fin st m tr

theorem blockStep_fin (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (regs : Regs)
    (tr : Trace) (j : Jmp) :
    blockStep O scry b rqs st regs tr j = (blockPre O scry b.par b.body rqs st regs tr j).bind (finCont O scry b.fin) := by
  unfold blockStep blockPre
  cases evalPass j.args b.par regs with
  | none => rfl
  | some regs1 =>
    simp only [Option.bind_some]
    cases rqs.foldlM fillReq regs1 with
    | none => rfl
    | some regs2 =>
      simp only []
      cases runOps O scry st regs2 tr b.body with
      | none => rfl
      | some x => obtain ⟨t, a, tr1, st1⟩ := x; cases t <;> rfl

/-! ## 3. A terminator and its chase -/

/-- Two outcomes of a block, one before and one after the chase: the same store, and next jumps of which the
second is the chase of the first (both read through the renaming `F`). -/
abbrev ChQ (bl : TM Blob) (F : Nat → Nat) : Regs → Jmp → Regs → Jmp → Prop :=
  fun m j m' j' => m = m' ∧ ∃ br z z', j = renJmp F z ∧ j' = renJmp F z' ∧ Chases bl br z z'

theorem finStep_chase (O : Oracle σ) (scry : Noun) (bl : TM Blob) (F : Nat → Nat) {fin f : Termin}
    (h : chaseFin bl F fin = some f) (st : σ) (m : Regs) (tr : Trace) :
    ORel2 (ChQ bl F) (finStep O scry (renFin F fin) st m tr) (finStep O scry f st m tr) := by
  cases fin with
  | lti n r z o => cases h
  | clq s z o =>
    simp only [chaseFin] at h
    cases hz : chase bl true z with
    | none => rw [hz] at h; cases h
    | some z' =>
      cases ho : chase bl true o with
      | none => rw [hz, ho] at h; cases h
      | some o' =>
        rw [hz, ho] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [finStep, renFin]
        cases read (F s) m with
        | none => trivial
        | some v =>
          cases v with
          | atom a => exact ⟨rfl, rfl, rfl, true, o, o', rfl, rfl, chase_chases bl true o o' ho⟩
          | cell a b => exact ⟨rfl, rfl, rfl, true, z, z', rfl, rfl, chase_chases bl true z z' hz⟩
  | eqq l r z o =>
    simp only [chaseFin] at h
    cases hz : chase bl true z with
    | none => rw [hz] at h; cases h
    | some z' =>
      cases ho : chase bl true o with
      | none => rw [hz, ho] at h; cases h
      | some o' =>
        rw [hz, ho] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [finStep, renFin]
        cases read (F l) m with
        | none => trivial
        | some x =>
          cases read (F r) m with
          | none => trivial
          | some y =>
            simp only [Option.bind_some]
            by_cases hxy : x = y
            · rw [ite_eq_left hxy, ite_eq_left hxy]; exact ⟨rfl, rfl, rfl, true, z, z', rfl, rfl, chase_chases bl true z z' hz⟩
            · rw [ite_eq_right hxy, ite_eq_right hxy]; exact ⟨rfl, rfl, rfl, true, o, o', rfl, rfl, chase_chases bl true o o' ho⟩
  | brn s z o =>
    simp only [chaseFin] at h
    cases hz : chase bl true z with
    | none => rw [hz] at h; cases h
    | some z' =>
      cases ho : chase bl true o with
      | none => rw [hz, ho] at h; cases h
      | some o' =>
        rw [hz, ho] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [finStep, renFin]
        cases read (F s) m with
        | none => trivial
        | some v =>
          simp only [Option.bind_some]
          by_cases h0 : v = A 0
          · rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨rfl, rfl, rfl, true, z, z', rfl, rfl, chase_chases bl true z z' hz⟩
          · rw [ite_eq_right h0, ite_eq_right h0]
            by_cases h1 : v = A 1
            · rw [ite_eq_left h1, ite_eq_left h1]; exact ⟨rfl, rfl, rfl, true, o, o', rfl, rfl, chase_chases bl true o o' ho⟩
            · rw [ite_eq_right h1, ite_eq_right h1]; exact rfl
  | brz s z o =>
    simp only [chaseFin] at h
    cases hz : chase bl true z with
    | none => rw [hz] at h; cases h
    | some z' =>
      cases ho : chase bl true o with
      | none => rw [hz, ho] at h; cases h
      | some o' =>
        rw [hz, ho] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        simp only [finStep, renFin]
        cases read (F s) m with
        | none => trivial
        | some v =>
          simp only [Option.bind_some]
          by_cases h0 : v = A 0
          · rw [ite_eq_left h0, ite_eq_left h0]; exact ⟨rfl, rfl, rfl, true, z, z', rfl, rfl, chase_chases bl true z z' hz⟩
          · rw [ite_eq_right h0, ite_eq_right h0]; exact ⟨rfl, rfl, rfl, true, o, o', rfl, rfl, chase_chases bl true o o' ho⟩
  | hop t =>
    simp only [chaseFin] at h
    cases ht : chase bl false t with
    | none => rw [ht] at h; cases h
    | some t' =>
      rw [ht] at h
      simp only [Option.bind_some, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, false, t, t', rfl, rfl, chase_chases bl false t t' ht⟩
  | jmp a v =>
    cases h
    simp only [finStep, renFin]
    cases (v.map F).mapM (read · m) with
    | none => trivial
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a false vs tr scry with
      | none => trivial
      | some r => exact rfl
  | jmf a v n =>
    cases h
    simp only [finStep, renFin]
    cases (v.map F).mapM (read · m) with
    | none => trivial
    | some vs =>
      simp only [Option.bind_some]
      cases O.call st a false vs tr scry with
      | none => trivial
      | some r => exact rfl
  | jsp a s =>
    cases h
    simp only [finStep, renFin]
    cases read (F s) m with
    | none => trivial
    | some v =>
      simp only [Option.bind_some]
      cases O.call st a true [v] tr scry with
      | none => trivial
      | some r => exact rfl
  | jsf a s n =>
    cases h
    simp only [finStep, renFin]
    cases read (F s) m with
    | none => trivial
    | some v =>
      simp only [Option.bind_some]
      cases O.call st a true [v] tr scry with
      | none => trivial
      | some r => exact rfl
  | don s =>
    cases h
    simp only [finStep, renFin]
    cases read (F s) m with
    | none => trivial
    | some v => exact rfl
  | dox v n =>
    cases v with
    | nil => cases h
    | cons r v =>
      cases h
      show ORel2 (ChQ bl F) (finStep O scry (renFin F (Termin.dox (r :: v) n)) st m tr)
        (finStep O scry (Termin.dox ((r :: v).map F) n) st m tr)
      simp only [finStep, renFin]
      cases ((r :: v).map F).mapM (read · m) with
      | none => trivial
      | some vs =>
        simp only [Option.bind_some]
        cases n.box vs with
        | none => trivial
        | some w => exact rfl
  | bom x =>
    cases x with
    | none => cases h; exact rfl
    | some x =>
      simp only [chaseFin] at h
      cases hc : chase bl true ⟨[], x⟩ with
      | none => rw [hc] at h; cases h
      | some j =>
        rw [hc] at h
        simp only [Option.bind_some, Option.some.injEq] at h
        subst h
        exact rfl

/-- A block renamed by `F`, and the same block with its terminator chased. -/
theorem blockStep_chase (O : Oracle σ) (scry : Noun) (bl : TM Blob) (F : Nat → Nat) (b : Blob) (f : Termin)
    (h : chaseFin bl F b.fin = some f) (st : σ) (m : Regs) (tr : Trace) (j : Jmp) :
    ORel2 (ChQ bl F) (blockStep O scry (renBlob F b) [] st m tr j)
      (blockStep O scry ⟨b.par.map F, b.body.map (renPole F), f⟩ [] st m tr j) := by
  rw [blockStep_fin, blockStep_fin]
  show ORel2 _ ((blockPre O scry (b.par.map F) (b.body.map (renPole F)) [] st m tr j).bind _)
    ((blockPre O scry (b.par.map F) (b.body.map (renPole F)) [] st m tr j).bind _)
  cases blockPre O scry (b.par.map F) (b.body.map (renPole F)) [] st m tr j with
  | none => trivial
  | some y =>
    cases y with
    | inl r => exact rfl
    | inr y => obtain ⟨st1, m1, tr1⟩ := y; exact finStep_chase O scry bl F h st1 m1 tr1

/-! ## 4. The run from a jump is the run from its chase -/

theorem renJmp_nil (F : Nat → Nat) {j : Jmp} (h : j.args = []) : renJmp F j = ⟨[], j.there⟩ := by
  obtain ⟨args, there⟩ := j
  cases h
  rfl

theorem chases_run (O : Oracle σ) (scry : Noun) {bl R : TM Blob} {F : Nat → Nat}
    (hR : ∀ k, HoonMap.get R k = (HoonMap.get bl k).map (renBlob F)) {br : Bool} {z z' : Jmp}
    (h : Chases bl br z z') : ∀ (st : σ) (m : Regs) (tr : Trace),
      runFrom O R [] scry st m tr (renJmp F z) = runFrom O R [] scry st m tr (renJmp F z') := by
  induction h with
  | stop _ _ => intros; rfl
  | @step j t j' hb hbyp ha _ ih =>
    intro st m tr
    rw [← ih st m tr, runFrom_eq]
    have hg : HoonMap.get R (renJmp F j).there = some ⟨[], [], Termin.hop (renJmp F t)⟩ := by
      show HoonMap.get R j.there = _
      rw [hR, hb]; rfl
    rw [hg]
    simp only [Option.bind_some, List.filter_nil]
    rw [renJmp_nil F ha, blockStep_nopar _ _ _ rfl, blockRest_nil]
    rfl

/-! ## 5. The code and the chased code -/

/-- The code `Rc` holds the kept blocks of `bl` (the entry 0, and every block that a branch edge does not bypass),
renamed by `F`, with their terminators chased. -/
def Chased (bl Rc : TM Blob) (F : Nat → Nat) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → (k = 0 ∨ bypassable true b = false) →
    ∃ f, chaseFin bl F b.fin = some f ∧ HoonMap.get Rc k = some ⟨b.par.map F, b.body.map (renPole F), f⟩

section stage
variable (O : Oracle σ) (scry : Noun) {bl R Rc : TM Blob} {F : Nat → Nat}
  (hR : ∀ k, HoonMap.get R k = (HoonMap.get bl k).map (renBlob F)) (hC : Chased bl Rc F)
include hR hC

theorem chase_le1 : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
    runFrom O R [] scry st m tr j = some r → ∀ br z z', j = renJmp F z → Chases bl br z z' →
      runFrom O Rc [] scry st m tr (renJmp F z') = some r := by
  apply runFrom_induct
  intro st m tr j b' x r hb hx hrec br z z' hj hch
  subst hj
  rw [List.filter_nil] at hx
  have hb0 : HoonMap.get R z.there = some b' := hb
  cases hch with
  | @stop _ b hbz hbyp =>
    rw [hR, hbz] at hb0
    simp only [Option.map_some, Option.some.injEq] at hb0
    subst hb0
    obtain ⟨f, hf, hc⟩ := hC z.there b hbz (Or.inr (bypassable_false hbyp))
    rw [runFrom_eq]
    have hc' : HoonMap.get Rc (renJmp F z).there = some ⟨b.par.map F, b.body.map (renPole F), f⟩ := hc
    rw [hc']
    simp only [Option.bind_some, List.filter_nil]
    have hrel := blockStep_chase O scry bl F b f hf st m tr (renJmp F z)
    rw [hx] at hrel
    cases hy : blockStep O scry ⟨b.par.map F, b.body.map (renPole F), f⟩ [] st m tr (renJmp F z) with
    | none => rw [hy] at hrel; exact hrel.elim
    | some y =>
      rw [hy] at hrel
      simp only [Option.bind_some]
      cases x with
      | inl r1 =>
        cases y with
        | inl r2 => have e : r1 = r2 := hrel; subst e; exact congrArg some hrec
        | inr _ => exact hrel.elim
      | inr x1 =>
        cases y with
        | inl _ => exact hrel.elim
        | inr y1 =>
          obtain ⟨st1, m1, tr1, j1⟩ := x1
          obtain ⟨st2, m2, tr2, j2⟩ := y1
          obtain ⟨rfl, rfl, rfl, br2, z2, z2', rfl, rfl, hch2⟩ := hrel
          exact hrec.2 br2 z2 z2' rfl hch2
  | @step _ t _ hbz hbyp ha hch' =>
    rw [hR, hbz] at hb0
    simp only [Option.map_some, Option.some.injEq] at hb0
    subst hb0
    rw [renJmp_nil F ha, blockStep_nopar _ _ _ rfl] at hx
    have hx' : some (Sum.inr (st, m, tr, renJmp F t)) = some x :=
      (blockRest_nil O scry [] (Termin.hop (renJmp F t)) st tr m).symm.trans hx
    cases hx'
    exact hrec.2 br t z' rfl hch'

theorem chase_le2 : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
    runFrom O Rc [] scry st m tr j = some r → ∀ br z z', j = renJmp F z' → Chases bl br z z' →
      runFrom O R [] scry st m tr (renJmp F z) = some r := by
  apply runFrom_induct
  intro st m tr j c x r hb hx hrec br z z' hj hch
  subst hj
  rw [List.filter_nil] at hx
  rw [chases_run O scry hR hch st m tr]
  obtain ⟨b, hbz, hk⟩ := chases_stop hch
  obtain ⟨f, hf, hc⟩ := hC z'.there b hbz (Or.inr hk)
  have hb0 : HoonMap.get Rc z'.there = some c := hb
  rw [hc] at hb0
  simp only [Option.some.injEq] at hb0
  subst hb0
  rw [runFrom_eq]
  have hr : HoonMap.get R (renJmp F z').there = some (renBlob F b) := by
    show HoonMap.get R z'.there = _
    rw [hR, hbz]; rfl
  rw [hr]
  simp only [Option.bind_some, List.filter_nil]
  have hrel := blockStep_chase O scry bl F b f hf st m tr (renJmp F z')
  rw [hx] at hrel
  cases hy : blockStep O scry (renBlob F b) [] st m tr (renJmp F z') with
  | none => rw [hy] at hrel; exact hrel.elim
  | some y =>
    rw [hy] at hrel
    simp only [Option.bind_some]
    cases y with
    | inl r1 =>
      cases x with
      | inl r2 => have e : r1 = r2 := hrel; subst e; exact congrArg some hrec
      | inr _ => exact hrel.elim
    | inr y1 =>
      cases x with
      | inl _ => exact hrel.elim
      | inr x1 =>
        obtain ⟨st1, m1, tr1, j1⟩ := y1
        obtain ⟨st2, m2, tr2, j2⟩ := x1
        obtain ⟨rfl, rfl, rfl, br2, z2, z2', rfl, rfl, hch2⟩ := hrel
        exact hrec.2 br2 z2 z2' rfl hch2

/-- **The run from a jump of the code is the run of the chased code from its chase.** -/
theorem chase_eq {br : Bool} {z z' : Jmp} (h : Chases bl br z z') (st : σ) (m : Regs) (tr : Trace) :
    runFrom O R [] scry st m tr (renJmp F z) = runFrom O Rc [] scry st m tr (renJmp F z') := by
  cases e1 : runFrom O R [] scry st m tr (renJmp F z) with
  | some r => exact (chase_le1 O scry hR hC st m tr _ r e1 br z z' rfl h).symm
  | none =>
    cases e2 : runFrom O Rc [] scry st m tr (renJmp F z') with
    | none => rfl
    | some r =>
      have key := chase_le2 O scry hR hC st m tr _ r e2 br z z' rfl h
      rw [e1] at key
      cases key

/-- **The two codes from a kept block**: entered by the same jump on the same store, the same run. -/
theorem chase_entry {k : Nat} {b : Blob} (hb : HoonMap.get bl k = some b)
    (hk : k = 0 ∨ bypassable true b = false) (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (hj : j.there = k) :
    runFrom O R [] scry st m tr j = runFrom O Rc [] scry st m tr j := by
  obtain ⟨f, hf, hc⟩ := hC k b hb hk
  subst hj
  rw [runFrom_eq, runFrom_eq (bl := Rc), hR, hb, hc]
  simp only [Option.map_some, Option.bind_some, List.filter_nil]
  have hrel := blockStep_chase O scry bl F b f hf st m tr j
  cases hx : blockStep O scry (renBlob F b) [] st m tr j with
  | none =>
    cases hy : blockStep O scry ⟨b.par.map F, b.body.map (renPole F), f⟩ [] st m tr j with
    | none => rfl
    | some y => rw [hx, hy] at hrel; exact hrel.elim
  | some x =>
    cases hy : blockStep O scry ⟨b.par.map F, b.body.map (renPole F), f⟩ [] st m tr j with
    | none => rw [hx, hy] at hrel; exact hrel.elim
    | some y =>
      rw [hx, hy] at hrel
      simp only [Option.bind_some]
      cases x with
      | inl r1 =>
        cases y with
        | inl r2 => have e : r1 = r2 := hrel; subst e; rfl
        | inr _ => exact hrel.elim
      | inr x1 =>
        cases y with
        | inl _ => exact hrel.elim
        | inr y1 =>
          obtain ⟨st1, m1, tr1, j1⟩ := x1
          obtain ⟨st2, m2, tr2, j2⟩ := y1
          obtain ⟨rfl, rfl, rfl, br2, z2, z2', rfl, rfl, hch2⟩ := hrel
          exact chase_eq O scry hR hC hch2 st1 m1 tr1

end stage

end Formalization.SkaModel.RunSpec
