import lemmas.RunS.RunPrep

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # Runs through blocks put in front of a block (track RN1, 2026-12-15)

`+meet-lax` does not put ops in front of a lazy block: it puts BLOCKS in front of it (`+insert-hop`: the body and
the terminator of the block move to a new block, and a test of the flag of a `%lax` need, two blocks and a join
lead to it).  The new code then makes several steps where the old code makes one, so the laws of `RunPrep`
(ops in front of a block, one step against one step) do not apply.  This file has the layer for it.

* `Flow`: from the outcome of a block through more blocks of the code to another outcome.  `Flow.run`: the run
  from the first is the run from the second.
* `after`: the content of a block (its body and its terminator) run on a store after the requests of the entry,
  then the run goes on in the code.  `Lands`: such a content reaches an outcome through blocks of the code.
* `Path b' m b m3`: the content `b'` on the store `m` leads to the content `b` on the store `m3` without a call
  and without an outcome: what `b` does from `m3`, `b'` does from `m`.  `Crash`: the content crashes with the
  trace that it started with.  `Path.refl`, `Path.trans`, `Path.ops` (ops in front), `Path.jump` (a jump to a
  block without requests), `Path.crash`.
* `runSoft_induct_flow`: induction on a run that returns, with the property known of every later point of the
  run and not only of the next block.
* `runSoft_lead`: **the simulation principle with several steps on the one side**.  `lead_step`: its premise at
  a block whose new content leads to its old content (`LeadRel`), where the hooks of both codes do nothing.
  `lead_same`: at a block that both codes hold.  `lead_hook`: at the block of a bond, whose hooks agree
  (`HookOK`) and which no step changed.

The whole layer is over `runSoft` with a hook `X` (the soft calls open): a block that a `Path` jumps to has no
request and an inert hook, which holds of every new block.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Several blocks -/

/-- From an outcome of a block through more blocks of the code to another outcome. -/
inductive Flow (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) : BOut σ → BOut σ → Prop
  | done (x : BOut σ) : Flow O scry bl X rq x x
  | step {st : σ} {m : Regs} {tr : Trace} {j : Jmp} {b : Blob} {x y : BOut σ} :
      HoonMap.get bl j.there = some b → stepX O scry X b (rq.filter (·.o == j.there)) st m tr j = some x →
      Flow O scry bl X rq x y → Flow O scry bl X rq (.inr (st, m, tr, j)) y

theorem Flow.trans {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x y z : BOut σ}
    (h1 : Flow O scry bl X rq x y) (h2 : Flow O scry bl X rq y z) : Flow O scry bl X rq x z := by
  induction h1 with
  | done x => exact h2
  | step hb hx _ ih => exact Flow.step hb hx (ih h2)

/-- An outcome that is a result leads nowhere else. -/
theorem Flow.inl {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {r : Tone × σ} {y : BOut σ}
    (h : Flow O scry bl X rq (.inl r) y) : y = .inl r := by
  cases h with
  | done => rfl

/-- **The run from the first outcome is the run from the second.** -/
theorem Flow.run {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {x y : BOut σ}
    (h : Flow O scry bl X rq x y) : runCont (runSoft O bl X rq scry) x = runCont (runSoft O bl X rq scry) y := by
  induction h with
  | done x => rfl
  | step hb hx _ ih =>
    rw [← ih]
    show runSoft O bl X rq scry _ _ _ _ = _
    rw [runSoft_eq, hb]
    simp only [Option.bind_some]
    rw [hx]
    rfl

/-- A block after its parameters: where the requests cannot be honoured it crashes, and otherwise it is its
content on the store that they give. -/
theorem blockRest_fills (O : Oracle σ) (scry : Noun) (b : Blob) (rqs : List Req) (st : σ) (tr : Trace) (a : Regs) :
    blockRest O scry b rqs st tr a =
      match fills a rqs with
      | none => some (.inl (Tone.two tr, st))
      | some a2 => blockRest O scry b [] st tr a2 := by
  unfold blockRest fills
  cases List.foldlM fillReq a rqs with
  | none => rfl
  | some a2 => rfl

/-- The content `b` of a block run on the store `m` after the requests of the entry, then the run goes on in the
code `bl`. -/
def after (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) (b : Blob) (st : σ) (tr : Trace) (m : Regs) :
    Option (Tone × σ) :=
  (blockRest O scry b [] st tr m).bind (runCont (runSoft O bl X rq scry))

/-- The content `b` on the store `m` reaches the outcome `y` through blocks of the code. -/
def Lands (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) (b : Blob) (st : σ) (tr : Trace) (m : Regs)
    (y : BOut σ) : Prop :=
  ∃ x, blockRest O scry b [] st tr m = some x ∧ Flow O scry bl X rq x y

theorem Lands.after {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {b : Blob} {st : σ} {tr : Trace}
    {m : Regs} {y : BOut σ} (h : Lands O scry bl X rq b st tr m y) :
    after O scry bl X rq b st tr m = runCont (runSoft O bl X rq scry) y := by
  obtain ⟨x, hx, hf⟩ := h
  unfold RunSpec.after
  rw [hx]
  exact hf.run

/-- **The content `b'` on the store `m` leads to the content `b` on the store `m3`**: the run of the one is the
run of the other, and every outcome that `b` reaches from `m3`, `b'` reaches from `m`. -/
def Path (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) (st : σ) (tr : Trace) (b' : Blob) (m : Regs)
    (b : Blob) (m3 : Regs) : Prop :=
  after O scry bl X rq b' st tr m = after O scry bl X rq b st tr m3 ∧
  ∀ y, Lands O scry bl X rq b st tr m3 y → Lands O scry bl X rq b' st tr m y

/-- The content crashes with the trace and the state that it started with. -/
def Crash (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) (b' : Blob) (st : σ) (tr : Trace) (m : Regs) :
    Prop :=
  Lands O scry bl X rq b' st tr m (.inl (Tone.two tr, st))

theorem Path.refl (O : Oracle σ) (scry : Noun) (bl : TM Blob) (X : Hook σ) (rq : List Req) (st : σ) (tr : Trace) (b : Blob)
    (m : Regs) : Path O scry bl X rq st tr b m b m :=
  ⟨rfl, fun _ h => h⟩

theorem Path.trans {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {st : σ} {tr : Trace}
    {b2 b1 b : Blob} {m m1 m3 : Regs} (h1 : Path O scry bl X rq st tr b2 m b1 m1)
    (h2 : Path O scry bl X rq st tr b1 m1 b m3) : Path O scry bl X rq st tr b2 m b m3 :=
  ⟨h1.1.trans h2.1, fun y h => h1.2 y (h2.2 y h)⟩

theorem Path.crash {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {st : σ} {tr : Trace}
    {b' b : Blob} {m m3 : Regs} (h1 : Path O scry bl X rq st tr b' m b m3) (h2 : Crash O scry bl X rq b st tr m3) :
    Crash O scry bl X rq b' st tr m :=
  h1.2 _ h2

/-- Two contents with the same body and terminator. -/
theorem blockRest_par (O : Oracle σ) (scry : Noun) (par par' : List Nat) (body : List Pole) (fin : Termin)
    (rqs : List Req) (st : σ) (tr : Trace) (m : Regs) :
    blockRest O scry ⟨par, body, fin⟩ rqs st tr m = blockRest O scry ⟨par', body, fin⟩ rqs st tr m := rfl

/-- **Ops in front**: the ops `K` return `[%0 ~]` with the store `m1`, the trace and the state as they were. -/
theorem Path.ops {O : Oracle σ} {scry : Noun} (bl : TM Blob) (X : Hook σ) (rq : List Req) {st : σ} {tr : Trace} {K : List Pole}
    {m m1 : Regs} {u : Noun} (par : List Nat) (body : List Pole) (fin : Termin)
    (h : runOps O scry st m tr K = some (Tone.zero u, m1, tr, st)) :
    Path O scry bl X rq st tr ⟨par, K ++ body, fin⟩ m ⟨par, body, fin⟩ m1 := by
  have e : blockRest O scry ⟨par, K ++ body, fin⟩ [] st tr m = blockRest O scry ⟨par, body, fin⟩ [] st tr m1 := by
    unfold blockRest
    show (runOps O scry st m tr (K ++ body)).bind _ = (runOps O scry st m1 tr body).bind _
    rw [runOps_append, h]
    rfl
  exact ⟨by unfold RunSpec.after; rw [e], fun y hy => by
    obtain ⟨x, hx, hf⟩ := hy
    exact ⟨x, e.trans hx, hf⟩⟩

/-- Ops in front that crash with the trace. -/
theorem Crash.ops {O : Oracle σ} {scry : Noun} (bl : TM Blob) (X : Hook σ) (rq : List Req) {st : σ} {tr : Trace} {K : List Pole}
    {m m3 : Regs} (par : List Nat) (body : List Pole) (fin : Termin)
    (h : runOps O scry st m tr K = some (Tone.two tr, m3, tr, st)) :
    Crash O scry bl X rq ⟨par, K ++ body, fin⟩ st tr m := by
  refine ⟨_, ?_, Flow.done _⟩
  unfold blockRest
  show (runOps O scry st m tr (K ++ body)).bind _ = _
  rw [runOps_append, h]
  rfl

/-- **A jump to a block without requests**: the content gives the jump `j` with the store, the trace and the
state as they were, and the parameters of the block of `j` receive its arguments. -/
theorem Path.jump {O : Oracle σ} {scry : Noun} {bl : TM Blob} {X : Hook σ} {rq : List Req} {st : σ} {tr : Trace} {b' c : Blob}
    {m m1 : Regs} {j : Jmp} (h : blockRest O scry b' [] st tr m = some (.inr (st, m, tr, j)))
    (hc : HoonMap.get bl j.there = some c) (hrq : rq.filter (·.o == j.there) = []) (hX : X.Inert j.there)
    (hp : evalPass j.args c.par m = some m1) : Path O scry bl X rq st tr b' m c m1 := by
  have e : stepX O scry X c (rq.filter (·.o == j.there)) st m tr j = blockRest O scry c [] st tr m1 := by
    rw [stepX_inert hX, blockStep_rest, hp, hrq]; rfl
  refine ⟨?_, fun y hy => ?_⟩
  · unfold RunSpec.after
    rw [h]
    show runSoft O bl X rq scry st m tr j = _
    rw [runSoft_eq, hc]
    simp only [Option.bind_some]
    rw [e]
  · obtain ⟨x, hx, hf⟩ := hy
    exact ⟨_, h, Flow.step hc (e.trans hx) hf⟩

/-- A content that is a hop. -/
theorem blockRest_hop (O : Oracle σ) (scry : Noun) (par : List Nat) (j : Jmp) (st : σ) (tr : Trace) (m : Regs) :
    blockRest O scry ⟨par, [], Termin.hop j⟩ [] st tr m = some (.inr (st, m, tr, j)) := rfl

/-- A content that is a test of a register for 0. -/
theorem blockRest_brz (O : Oracle σ) (scry : Noun) (par : List Nat) (p : Nat) (z o : Jmp) (st : σ) (tr : Trace)
    (m : Regs) (v : Noun) (h : read p m = some v) :
    blockRest O scry ⟨par, [], Termin.brz p z o⟩ [] st tr m = some (.inr (st, m, tr, if v = A 0 then z else o)) := by
  unfold blockRest
  show (runOps O scry st m tr []).bind _ = _
  simp only [runOps, Option.bind_some, finStep, h]

/-! ## 2. Induction on a run, with every later point -/

/-- **Induction on a run that returns**, with the property known of every point that the run reaches after its
first block. -/
theorem runSoft_induct_flow {O : Oracle σ} {bl : TM Blob} {X : Hook σ} {rq : List Req} {scry : Noun}
    {motive : σ → Regs → Trace → Jmp → Tone × σ → Prop}
    (step : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r →
      (∀ b x y, HoonMap.get bl j.there = some b →
        stepX O scry X b (rq.filter (·.o == j.there)) st m tr j = some x → Flow O scry bl X rq x y →
        match y with
        | .inl r' => r' = r
        | .inr (st', m', tr', j') => motive st' m' tr' j' r) →
      motive st m tr j r) :
    ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r → motive st m tr j r := by
  have key : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r →
      ∀ y, Flow O scry bl X rq (.inr (st, m, tr, j)) y →
        match y with
        | .inl r' => r' = r
        | .inr (st', m', tr', j') => motive st' m' tr' j' r := by
    apply runSoft_induct
    intro st m tr j b x r hb hx hrec
    have hrun : runSoft O bl X rq scry st m tr j = some r := by
      rw [runSoft_eq, hb]
      simp only [Option.bind_some]
      rw [hx]
      cases x with
      | inl r' => have e : r' = r := hrec; rw [e]; rfl
      | inr p => obtain ⟨st', m', tr', j'⟩ := p; exact hrec.1
    have claim : ∀ y, Flow O scry bl X rq x y →
        match y with
        | .inl r' => r' = r
        | .inr (st', m', tr', j') => motive st' m' tr' j' r := by
      intro y hf
      cases x with
      | inl r' =>
        rw [hf.inl]
        exact hrec
      | inr p =>
        obtain ⟨st', m', tr', j'⟩ := p
        exact hrec.2 y hf
    intro y hf
    cases hf with
    | done =>
      refine step st m tr j r hrun ?_
      intro b0 x0 y0 hb0 hx0 hf0
      rw [hb] at hb0
      cases hb0
      rw [hx] at hx0
      cases hx0
      exact claim y0 hf0
    | step hb0 hx0 hf0 =>
      rw [hb] at hb0
      cases hb0
      rw [hx] at hx0
      cases hx0
      exact claim y hf0
  intro st m tr j r h
  exact key st m tr j r h _ (Flow.done _)

/-! ## 3. The simulation principle with several steps on the one side -/

/-- **The simulation principle with several steps on the one side.**  `C` is a set of jumps and `R` a relation
on stores.  At every jump of `C`, on stores related by `R`: either the block of the code `bl` is stuck and the run
of `bl'` gives nothing, or the block of `bl` gives an outcome and the code `bl'` reaches, through its block at
the jump and more blocks, an outcome with `BRel R C` to it.  Then the two runs from a jump of `C` on stores
related by `R` are the same. -/
theorem runSoft_lead {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req} (C : Jmp → Prop)
    (R : Regs → Regs → Prop)
    (hstep : ∀ j, C j → ∀ (st : σ) (m m' : Regs) (tr : Trace), R m m' →
      (((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = none ∧
        runSoft O bl' X' rq' scry st m' tr j = none) ∨
      ∃ x b' x1 y,
        ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = some x ∧
        HoonMap.get bl' j.there = some b' ∧
        stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
        Flow O scry bl' X' rq' x1 y ∧ BRel R C x y)
    (st : σ) (m m' : Regs) (tr : Trace) (j : Jmp) (hC : C j) (hR : R m m') :
    runSoft O bl X rq scry st m tr j = runSoft O bl' X' rq' scry st m' tr j := by
  have d1 : ∀ (st : σ) (m : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl X rq scry st m tr j = some r → ∀ m', C j → R m m' →
        runSoft O bl' X' rq' scry st m' tr j = some r := by
    apply runSoft_induct
    intro st m tr j b x r hb hx hrec m' hC hR
    rcases hstep j hC st m m' tr hR with ⟨e, _⟩ | ⟨x0, b', x1, y, e, hb', hx1, hf, hrel⟩
    · rw [hb] at e
      simp only [Option.bind_some] at e
      rw [hx] at e
      cases e
    · rw [hb] at e
      simp only [Option.bind_some] at e
      rw [hx] at e
      cases e
      rw [runSoft_eq, hb']
      simp only [Option.bind_some]
      rw [hx1]
      show runCont (runSoft O bl' X' rq' scry) x1 = some r
      rw [hf.run]
      cases x with
      | inl r1 =>
        cases y with
        | inl r2 =>
          have e1 : r1 = r2 := hrel
          have e2 : r1 = r := hrec
          rw [← e1, e2]; rfl
        | inr q => exact hrel.elim
      | inr p =>
        cases y with
        | inl r2 => exact hrel.elim
        | inr q =>
          obtain ⟨st1, m1, tr1, j1⟩ := p
          obtain ⟨st1', m1', tr1', j1'⟩ := q
          obtain ⟨rfl, rfl, rfl, hR1, hC1⟩ := hrel
          exact hrec.2 m1' hC1 hR1
  have d2 : ∀ (st : σ) (m' : Regs) (tr : Trace) (j : Jmp) (r : Tone × σ),
      runSoft O bl' X' rq' scry st m' tr j = some r → ∀ m, C j → R m m' →
        runSoft O bl X rq scry st m tr j = some r := by
    apply runSoft_induct_flow
    intro st m' tr j r hrun H m hC hR
    rcases hstep j hC st m m' tr hR with ⟨_, e⟩ | ⟨x, b', x1, y, e, hb', hx1, hf, hrel⟩
    · rw [hrun] at e; cases e
    · rw [runSoft_eq]
      rw [show ((HoonMap.get bl j.there).bind fun b =>
          (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j).bind (runCont (runSoft O bl X rq scry))) =
        (((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j)).bind
          (runCont (runSoft O bl X rq scry)) from by cases HoonMap.get bl j.there <;> rfl]
      rw [e]
      have h := H b' x1 y hb' hx1 hf
      cases x with
      | inl r1 =>
        cases y with
        | inl r2 =>
          have e1 : r1 = r2 := hrel
          have e2 : r2 = r := h
          rw [e1, e2]; rfl
        | inr q => exact hrel.elim
      | inr p =>
        cases y with
        | inl r2 => exact hrel.elim
        | inr q =>
          obtain ⟨st1, m1, tr1, j1⟩ := p
          obtain ⟨st1', m1', tr1', j1'⟩ := q
          obtain ⟨rfl, rfl, rfl, hR1, hC1⟩ := hrel
          exact h m1 hC1 hR1
  cases e1 : runSoft O bl X rq scry st m tr j with
  | some r => exact (d1 st m tr j r e1 m' hC hR).symm
  | none =>
    cases e2 : runSoft O bl' X' rq' scry st m' tr j with
    | none => rfl
    | some r => rw [d2 st m' tr j r e2 m hC hR] at e1; cases e1

/-- **The entry of a block whose new content leads to its old content.**  `x` is what the requests of the
reference side give.  On the code side the requests `rqs'` are honoured on `a'`.  If the reference side crashes,
so does the code side, at its requests or in the new content.  If it gives a store, the new content leads to the
old content on a store that agrees with it below `N` and meets `P`. -/
def LeadRel (O : Oracle σ) (scry : Noun) (bl' : TM Blob) (X' : Hook σ) (rq' : List Req) (N : Nat) (P : Regs → Prop)
    (b' b : Blob) (st : σ) (tr : Trace) (x : Option Regs) (a' : Regs) (rqs' : List Req) : Prop :=
  match x with
  | none => fills a' rqs' = none ∨ ∃ a2', fills a' rqs' = some a2' ∧ Crash O scry bl' X' rq' b' st tr a2'
  | some a2 => ∃ a2' a3', fills a' rqs' = some a2' ∧ Path O scry bl' X' rq' st tr b' a2' b a3' ∧ Agree N a2 a3' ∧ P a3'

/-- **The premise of `runSoft_lead` at one block where the hooks do nothing.**  The block `b` of the code `bl` names registers below `N`
only, and so do the arguments of the jump.  The block of `bl'` at the jump has the parameters of `b` and a content
that leads to the content of `b` (`LeadRel`). -/
theorem lead_step {N : Nat} {P : Regs → Prop} (hP : Stable N P) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {rq rq' : List Req} (C : Jmp → Prop) (j : Jmp) (b b' : Blob) (hb : HoonMap.get bl j.there = some b)
    (hb' : HoonMap.get bl' j.there = some b') (hpar : b'.par = b.par) (hreg : RegsBelow N b)
    (hj : ∀ r ∈ j.args.filterMap id, r < N) (hcl : ∀ j' ∈ Opt.getJmps b.fin, C j')
    (hX : X.Inert j.there) (hX' : X'.Inert j.there)
    (st : σ) (m m' : Regs) (tr : Trace) (hA : Agree N m m') (hPm : P m')
    (hE : ∀ a a', Agree N a a' → P a' →
      LeadRel O scry bl' X' rq' N P b' b st tr (fills a (rq.filter (·.o == j.there))) a' (rq'.filter (·.o == j.there))) :
    (((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = none ∧
      runSoft O bl' X' rq' scry st m' tr j = none) ∨
    ∃ x b' x1 y,
      ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = some x ∧
      HoonMap.get bl' j.there = some b' ∧
      stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
      Flow O scry bl' X' rq' x1 y ∧ BRel (fun a a' => Agree N a a' ∧ P a') C x y := by
  have hsx : ∀ b0, stepX O scry X b0 (rq.filter (·.o == j.there)) st m tr j =
      blockStep O scry b0 (rq.filter (·.o == j.there)) st m tr j := fun b0 => stepX_inert hX
  have hsx' : ∀ b0, stepX O scry X' b0 (rq'.filter (·.o == j.there)) st m' tr j =
      blockStep O scry b0 (rq'.filter (·.o == j.there)) st m' tr j := fun b0 => stepX_inert hX'
  simp only [hsx, hsx']
  have hnew : runSoft O bl' X' rq' scry st m' tr j =
      (blockStep O scry b' (rq'.filter (·.o == j.there)) st m' tr j).bind (runCont (runSoft O bl' X' rq' scry)) := by
    rw [runSoft_eq, hb', ← hsx']; rfl
  have hold : ((HoonMap.get bl j.there).bind fun b => blockStep O scry b (rq.filter (·.o == j.there)) st m tr j) =
      (evalPass j.args b.par m).bind (blockRest O scry b (rq.filter (·.o == j.there)) st tr) := by
    rw [hb]; rfl
  have hbs : blockStep O scry b' (rq'.filter (·.o == j.there)) st m' tr j =
      (evalPass j.args b.par m').bind (blockRest O scry b' (rq'.filter (·.o == j.there)) st tr) := by
    rw [blockStep_rest, hpar]
  rw [hold, hnew, hbs]
  rcases (evalPass_agree j.args b.par m m' hA hj hreg.par).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA1, hV, hV'⟩
  · rw [e1, e2]; exact Or.inl ⟨rfl, rfl⟩
  · rw [e1, e2]
    simp only [Option.bind_some]
    have hPa : P a' := hP _ _ hPm hV'
    have hL := hE a a' hA1 hPa
    have hbs1 : fills a' (rq'.filter (·.o == j.there)) = none →
        blockStep O scry b' (rq'.filter (·.o == j.there)) st m' tr j = some (.inl (Tone.two tr, st)) := by
      intro h; rw [hbs, e2]; simp only [Option.bind_some]; rw [blockRest_fills, h]
    have hbs2 : ∀ a2', fills a' (rq'.filter (·.o == j.there)) = some a2' →
        blockStep O scry b' (rq'.filter (·.o == j.there)) st m' tr j = blockRest O scry b' [] st tr a2' := by
      intro a2' h; rw [hbs, e2]; simp only [Option.bind_some]; rw [blockRest_fills, h]
    rw [blockRest_fills O scry b, blockRest_fills O scry b']
    unfold LeadRel at hL
    cases ef : fills a (rq.filter (·.o == j.there)) with
    | none =>
      rw [ef] at hL
      rcases hL with h1 | ⟨a2', h1, hc⟩
      · rw [h1]
        exact Or.inr ⟨.inl (Tone.two tr, st), b', .inl (Tone.two tr, st), .inl (Tone.two tr, st), rfl, hb', hbs1 h1,
          Flow.done _, (rfl : (Tone.two tr, st) = (Tone.two tr, st))⟩
      · rw [h1]
        obtain ⟨x1, hx1, hf⟩ := hc
        exact Or.inr ⟨.inl (Tone.two tr, st), b', x1, .inl (Tone.two tr, st), rfl, hb', (hbs2 a2' h1).trans hx1, hf,
          (rfl : (Tone.two tr, st) = (Tone.two tr, st))⟩
    | some a2 =>
      rw [ef] at hL
      obtain ⟨a2', a3', h1, hpath, hA3, hP3⟩ := hL
      rw [h1]
      simp only
      have hrel : ORel (fun x x' => Agree N x x' ∧ P x') (fun j => j ∈ Opt.getJmps b.fin)
          (blockRest O scry b [] st tr a2) (blockRest O scry b [] st tr a3') :=
        blockRest_pre hP O scry b [] hreg.body hreg.fin [] [] st tr a2 a3' ⟨a3', a3', rfl, rfl, hA3, hP3⟩
      cases eo : blockRest O scry b [] st tr a2 with
      | none =>
        cases en : blockRest O scry b [] st tr a3' with
        | some y => rw [eo, en] at hrel; exact hrel.elim
        | none =>
          refine Or.inl ⟨rfl, ?_⟩
          have := hpath.1
          unfold RunSpec.after at this
          rw [this, en]; rfl
      | some x =>
        cases en : blockRest O scry b [] st tr a3' with
        | none => rw [eo, en] at hrel; exact hrel.elim
        | some y =>
          rw [eo, en] at hrel
          obtain ⟨x1, hx1, hf⟩ := hpath.2 y ⟨y, en, Flow.done _⟩
          refine Or.inr ⟨x, b', x1, y, rfl, hb', (hbs2 a2' h1).trans hx1, hf, ?_⟩
          cases x with
          | inl r =>
            cases y with
            | inl r' => exact hrel
            | inr q => exact hrel.elim
          | inr p =>
            cases y with
            | inl r' => exact hrel.elim
            | inr q =>
              obtain ⟨st1, m1, tr1, j1⟩ := p
              obtain ⟨st1', m1', tr1', j1'⟩ := q
              exact ⟨hrel.1, hrel.2.1, hrel.2.2.1, hrel.2.2.2.1, hcl _ hrel.2.2.2.2⟩

/-- **The premise of `runSoft_lead` at a block that both codes hold with the same content**, from the relation of
the two blocks (`ORel`): one step against one step. -/
theorem lead_same {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob} {X X' : Hook σ} {rq rq' : List Req}
    {R : Regs → Regs → Prop} (C : Jmp → Prop) (j : Jmp) (b b' : Blob) (hb : HoonMap.get bl j.there = some b)
    (hb' : HoonMap.get bl' j.there = some b') (st : σ) (m m' : Regs) (tr : Trace)
    (h : ORel R C (stepX O scry X b (rq.filter (·.o == j.there)) st m tr j)
      (stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j)) :
    (((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = none ∧
      runSoft O bl' X' rq' scry st m' tr j = none) ∨
    ∃ x b' x1 y,
      ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = some x ∧
      HoonMap.get bl' j.there = some b' ∧
      stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
      Flow O scry bl' X' rq' x1 y ∧ BRel R C x y := by
  rw [hb]
  simp only [Option.bind_some]
  cases e1 : stepX O scry X b (rq.filter (·.o == j.there)) st m tr j with
  | none =>
    cases e2 : stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j with
    | some y => rw [e1, e2] at h; exact h.elim
    | none =>
      refine Or.inl ⟨rfl, ?_⟩
      rw [runSoft_eq, hb']
      simp only [Option.bind_some]
      rw [e2]; rfl
  | some x =>
    cases e2 : stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j with
    | none => rw [e1, e2] at h; exact h.elim
    | some y =>
      rw [e1, e2] at h
      exact Or.inr ⟨x, b', y, y, rfl, hb', e2, Flow.done _, h⟩

/-- **The premise of `runSoft_lead` at a block that both codes hold with the same content and no op in front**,
where the two hooks do nothing or respect the stores (`HookOK`): the block of a bond among them. -/
theorem lead_hook {N : Nat} {P : Regs → Prop} (hP : Stable N P) {O : Oracle σ} {scry : Noun} {bl bl' : TM Blob}
    {X X' : Hook σ} {rq rq' : List Req} (Cn : Nat → Prop) (C : Jmp → Prop) (j : Jmp) (b : Blob)
    (hb : HoonMap.get bl j.there = some b) (hb' : HoonMap.get bl' j.there = some b) (hreg : RegsBelow N b)
    (hj : ∀ r ∈ j.args.filterMap id, r < N) (hcl : ∀ j' ∈ Opt.getJmps b.fin, C j')
    (hcl2 : ∀ j' : Jmp, Cn j'.there → j'.args = [] → C j')
    (hX : HookOK N P Cn (fun _ => []) X X' j.there)
    (st : σ) (m m' : Regs) (tr : Trace) (hA : Agree N m m') (hPm : P m')
    (hE : ∀ a a', Agree N a a' → P a' →
      EntryRel O scry N P [] st tr (fills a (rq.filter (·.o == j.there))) a' (rq'.filter (·.o == j.there))) :
    (((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = none ∧
      runSoft O bl' X' rq' scry st m' tr j = none) ∨
    ∃ x b' x1 y,
      ((HoonMap.get bl j.there).bind fun b => stepX O scry X b (rq.filter (·.o == j.there)) st m tr j) = some x ∧
      HoonMap.get bl' j.there = some b' ∧
      stepX O scry X' b' (rq'.filter (·.o == j.there)) st m' tr j = some x1 ∧
      Flow O scry bl' X' rq' x1 y ∧ BRel (fun a a' => Agree N a a' ∧ P a') C x y := by
  refine lead_same C j b b hb hb' st m m' tr ?_
  rw [stepX_rest, stepX_rest]
  rcases (evalPass_agree j.args b.par m m' hA hj hreg.par).cases with ⟨e1, e2⟩ | ⟨a, a', e1, e2, hA', hV, hV'⟩
  · rw [e1, e2]; trivial
  · rw [e1, e2]
    have h := blockRestX_pre hP Cn O scry (fun _ => []) j.there hX b hreg.body hreg.fin _ _ st tr a a'
      (hE a a' hA' (hP _ _ hPm hV'))
    refine ORel.mono (fun _ _ h => h) (fun j' hj' => ?_) h
    rcases hj' with hj' | ⟨hj', ha⟩
    · exact hcl j' hj'
    · exact hcl2 j' hj' ha

end Formalization.SkaModel.RunSpec
