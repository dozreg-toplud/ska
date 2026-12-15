import lemmas.Run.RunOne
import lemmas.Run.RunPrep
import lemmas.Run.RunLook
import lemmas.Run.RunNext

/-! # (RUN) for `[%1 k]` toward a goal with a need: the law of `+mede` (track RN1, 2026-12-10)

The case `[%1 *]` of `$` of `+run` toward `[%next laz then]` (Hoon line 3926) is `+mede` (line 5887): a new block
`[~ ~ %hop then]`, then `+walk-lazy` over the need with a gate that puts, in front of the block of each entry,
the ops that give the registers of the entry the parts of the constant (`[%imm part r]`), or a crash where the
constant is an atom and the entry wants parts of it (`+crash-need`).

The law is (RUN) itself: the run of the new code from the new block, with no request for the goal's need, is the
run of the old code from `then` with the requests of the need about the constant.

1. `Twin`: a step of the compiler that reads `soft.gen` is the step that does not, when no soft call is open
   after it.  `twin_medeL`: `medeLS` and `medeL`.
2. `OpsDo`: ops that do to a store what a function says.  `medeLoop_sem`: **the loop of `+mede` puts in front of
   the block ops that fill the need from the constant**, in a need that names no register twice.
3. `Wk`: what a walk over requests leaves: ops in front of blocks (`Prep`) that in the open code do what the
   requests at each block do (`OpsSem`), and new proxies.  `GateLaw`: the law of a gate; `walk_wk`: `+walk-lazy`
   with any gate that has a law (shared with `+kern`).  `mede_gate`: the gate of `+mede`.
4. `mede_next`: the case.  `one_next_S` (`mono` `|`), `one_next_H` (`mono` `&`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Steps that read `soft.gen` and `sofp.gen` -/

/-- A step closes no soft call: with none open after it none was open before it. -/
def SMono {α : Type} (f : CMS TM α) : Prop :=
  ∀ (s : GenSf TM) (a : α) (s' : GenSf TM), f s = some (a, s') → softFree s' = true → softFree s = true

/-- The step `f` of `CMS` is the step `f0` of `CM` in a state with no soft label: it leaves `soft.gen` and
`sofp.gen` as they were.  And `f` closes no soft call, with a label or without. -/
def Twin {α : Type} (f : CMS TM α) (f0 : CM TM α) : Prop :=
  SMono f ∧ ∀ (s : GenSf TM) (a : α) (s' : GenSf TM), f s = some (a, s') → NoLabel s →
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ f0 s.g = some (a, s'.g)

theorem SMono.of_soft {α : Type} {f : CMS TM α}
    (h : ∀ (s : GenSf TM) (a : α) (s' : GenSf TM), f s = some (a, s') → s'.soft = s.soft) : SMono f := by
  intro s a s' hf hsf
  rw [← softFree_congr (h s a s' hf)]; exact hsf

theorem SMono.lift {α : Type} (m : CM TM α) : SMono (liftS m) :=
  SMono.of_soft (fun _ _ _ h => (liftS_soft h).1)

theorem SMono.pure {α : Type} (a : α) : SMono (Pure.pure a : CMS TM α) :=
  SMono.of_soft (fun s b s' h => by
    have h' : some (a, s) = some (b, s') := h
    cases h'; rfl)

theorem SMono.crash {α : Type} : SMono (crashS : CMS TM α) := fun _ _ _ h => by cases h

theorem SMono.bind {α β : Type} {f : CMS TM α} {k : α → CMS TM β} (hf : SMono f) (hk : ∀ a, SMono (k a)) :
    SMono (f >>= k) := by
  intro s b s' h hsf
  obtain ⟨a, s1, h1, h2⟩ := bind_some h
  exact hf s a s1 h1 (hk a s1 b s' h2 hsf)

theorem SMono.get {α : Type} {k : GenSf TM → CMS TM α} (hk : ∀ s, SMono (k s)) : SMono (MonadState.get >>= k) :=
  fun s a s' h hsf => hk s s a s' h hsf

theorem SMono.sofpGet (o : Nat) : SMono (sofpGet o : CMS TM (Option SoftPart)) :=
  SMono.of_soft (fun s a s' h => by
    have h' : some (HoonMap.get s.sofp o, s) = some (a, s') := h
    cases h'; rfl)

theorem SMono.softEnd (o : Nat) : SMono (softEnd o : CMS TM Unit) :=
  SMono.of_soft (fun s a s' h => by
    have h' : some ((), ({ s with sofp := HoonMap.del s.sofp o } : GenSf TM)) = some (a, s') := h
    cases h'; rfl)

theorem SMono.softHead (o : Nat) : SMono (softHead o : CMS TM Nat) :=
  SMono.of_soft (fun s a s' h => by
    unfold Comp.softHead at h
    cases hg : HoonMap.get s.soft o with
    | none => rw [hg] at h; cases h
    | some c =>
      rw [hg] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2])

theorem SMono.softLookA (sof : Option SoftPart) (lok : LS) : SMono (softLookA sof lok : CMS TM Unit) := by
  unfold Comp.softLookA
  cases sof with
  | none => exact SMono.pure ()
  | some p =>
    simp only
    split
    · exact SMono.pure ()
    · exact SMono.crash

/-- `+soft-ask` leaves a soft call open. -/
theorem SMono.softAsk (o src : Nat) (ned : Need) (x : Nat) : SMono (softAsk o src ned x : CMS TM Unit) := by
  intro s u s' h hsf
  unfold Comp.softAsk at h
  by_cases hd : s.g.drop = true
  · rw [if_pos hd] at h
    have h' : some ((), s) = some (u, s') := h
    cases h'
    exact hsf
  · rw [if_neg hd] at h
    exfalso
    cases hp : HoonMap.get s.sofp o with
    | none => rw [hp] at h; cases h
    | some p =>
      rw [hp] at h
      simp only [Option.bind_some] at h
      cases hr : softRel p.node p.pre x with
      | none => rw [hr] at h; cases h
      | some np =>
        rw [hr] at h
        simp only [Option.bind_some] at h
        cases hg : HoonMap.get s.soft p.o with
        | none => rw [hg] at h; cases h
        | some c =>
          rw [hg] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          have hg' := get_soft_of_softFree hsf p.o
          simp [HoonMap.get_put] at hg'

theorem Twin.lift {α : Type} (m : CM TM α) : Twin (liftS m) m :=
  ⟨SMono.lift m, fun _ _ _ h _ => ⟨(liftS_soft h).1, liftS_sofp h, (liftS_soft h).2⟩⟩

theorem Twin.bind {α β : Type} {f : CMS TM α} {f0 : CM TM α} {k : α → CMS TM β} {k0 : α → CM TM β}
    (hf : Twin f f0) (hk : ∀ a, Twin (k a) (k0 a)) : Twin (f >>= k) (f0 >>= k0) := by
  refine ⟨SMono.bind hf.1 (fun a => (hk a).1), ?_⟩
  intro s b s' h hl
  obtain ⟨a, s1, h1, h2⟩ := bind_some h
  obtain ⟨hs0, hp0, hf0⟩ := hf.2 s a s1 h1 hl
  have hl1 : NoLabel s1 := fun o => by rw [hp0]; exact hl o
  obtain ⟨hs1, hp1, hk0⟩ := (hk a).2 s1 b s' h2 hl1
  refine ⟨hs1.trans hs0, hp1.trans hp0, ?_⟩
  show (f0 s.g).bind (fun p => k0 p.1 p.2) = some (b, s'.g)
  rw [hf0]; exact hk0

theorem Twin.pure {α : Type} (a : α) : Twin (Pure.pure a) (Pure.pure a) := by
  refine ⟨SMono.pure a, ?_⟩
  intro s b s' h _
  have h' : some (a, s) = some (b, s') := h
  cases h'
  exact ⟨rfl, rfl, rfl⟩

theorem Twin.get {α : Type} {k : GenSf TM → CMS TM α} {k0 : Gen TM → CM TM α} (hk : ∀ s, Twin (k s) (k0 s.g)) :
    Twin (MonadState.get >>= k) (MonadState.get >>= k0) :=
  ⟨SMono.get (fun s => (hk s).1), fun s a s' h hl => (hk s).2 s a s' h hl⟩

/-- A step of unit type followed by `pure ()`. -/
theorem Twin.unit {f : CMS TM Unit} {f0 : CM TM Unit} (hf : Twin f f0) :
    Twin (f >>= fun _ => (Pure.pure () : CMS TM Unit)) f0 := by
  refine ⟨SMono.bind hf.1 (fun _ => SMono.pure ()), ?_⟩
  intro s b s' h hl
  obtain ⟨a, s1, h1, h2⟩ := bind_some h
  have h' : some ((), s1) = some (b, s') := h2
  cases h'
  exact hf.2 s a _ h1 hl

/-- A step that reads the soft label of a block: in a state with no label it goes on as for no label. -/
theorem Twin.sofp {α : Type} (o : Nat) {k : Option SoftPart → CMS TM α} {k0 : CM TM α}
    (h0 : Twin (k Option.none) k0) (h1 : ∀ sp, SMono (k (some sp))) : Twin (sofpGet o >>= k) k0 := by
  refine ⟨?_, ?_⟩
  · intro s a s' h hsf
    have h' : k (HoonMap.get s.sofp o) s = some (a, s') := h
    cases hg : HoonMap.get s.sofp o with
    | none => rw [hg] at h'; exact h0.1 s a s' h' hsf
    | some sp => rw [hg] at h'; exact h1 sp s a s' h' hsf
  · intro s a s' h hl
    have h' : k (HoonMap.get s.sofp o) s = some (a, s') := h
    rw [hl o] at h'
    exact h0.2 s a s' h' hl

/-- What a consumer reads off a twin, in a well formed state: with no soft call open after the step none was
open before it, the step is the step of `CM`, and it left `soft.gen` and `sofp.gen` as they were. -/
theorem Twin.use {α : Type} {f : CMS TM α} {f0 : CM TM α} (hT : Twin f f0) {s s' : GenSf TM} {a : α}
    (h : f s = some (a, s')) (hsf : softFree s' = true) (hok : StOK s) :
    softFree s = true ∧ s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ f0 s.g = some (a, s'.g) := by
  have hsf0 := hT.1 s a s' h hsf
  obtain ⟨h1, h2, h3⟩ := hT.2 s a s' h (hok.noLabel hsf0)
  exact ⟨hsf0, h1, h2, h3⟩

theorem twin_crashNeed (o : Nat) (atom : Sum Nat Nat) (ned : Need) (x : Nat) :
    Twin (crashNeedS o atom ned x) (crashNeed o atom ned) := by
  unfold crashNeedS
  refine Twin.sofp o ?_ ?_
  · cases atom with
    | inr p => exact Twin.lift _
    | inl n =>
      unfold crashNeed
      exact Twin.bind (Twin.lift re) (fun r => Twin.lift _)
  · intro sp
    cases atom with
    | inr p => exact SMono.softAsk _ _ _ _
    | inl n =>
      exact SMono.bind (SMono.lift _) (fun r => SMono.bind (SMono.softHead _)
        (fun h => SMono.bind (SMono.lift _) (fun _ => SMono.softAsk _ _ _ _)))

theorem smono_medeLoop (o blk : Nat) (soft : Bool) : ∀ (som : Noun) (ned : Need) (x : Nat),
    SMono (medeLoopS o blk soft som ned x : CMS TM Unit)
  | som, Need.none, x => by simp only [medeLoopS]; exact SMono.pure ()
  | som, Need.this r, x => by simp only [medeLoopS]; exact SMono.lift _
  | som, Need.lax g r h t, x => by simp only [medeLoopS]; exact SMono.lift _
  | Noun.atom n, Need.pair p q, x => by simp only [medeLoopS]; exact (twin_crashNeed _ _ _ _).1
  | Noun.cell a b, Need.pair p q, x => by
    simp only [medeLoopS]
    exact SMono.bind (smono_medeLoop o blk soft a p _) (fun _ => smono_medeLoop o blk soft b q _)
  | Noun.atom n, Need.both r h t, x => by simp only [medeLoopS]; exact (twin_crashNeed _ _ _ _).1
  | Noun.cell a b, Need.both r h t, x => by
    simp only [medeLoopS]
    exact SMono.bind (SMono.lift _) (fun _ => SMono.bind (smono_medeLoop o blk soft a h _)
      (fun _ => smono_medeLoop o blk soft b t _))

theorem twin_medeLoop (o : Nat) : ∀ (som : Noun) (ned : Need) (x : Nat),
    Twin (medeLoopS o o false som ned x) (medeLoop o som ned)
  | som, Need.none, x => by simp only [medeLoopS, medeLoop]; exact Twin.pure ()
  | som, Need.this r, x => by simp only [medeLoopS, medeLoop]; exact Twin.lift _
  | som, Need.lax g r h t, x => by simp only [medeLoopS, medeLoop]; exact Twin.lift _
  | Noun.atom n, Need.pair p q, x => by simp only [medeLoopS, medeLoop]; exact twin_crashNeed _ _ _ _
  | Noun.cell a b, Need.pair p q, x => by
    simp only [medeLoopS, medeLoop]
    exact Twin.bind (twin_medeLoop o a p _) (fun _ => twin_medeLoop o b q _)
  | Noun.atom n, Need.both r h t, x => by simp only [medeLoopS, medeLoop]; exact twin_crashNeed _ _ _ _
  | Noun.cell a b, Need.both r h t, x => by
    simp only [medeLoopS, medeLoop]
    exact Twin.bind (Twin.lift _) (fun _ => Twin.bind (twin_medeLoop o a h _) (fun _ => twin_medeLoop o b t _))

theorem twin_walkEnts {f : Nat → Sure LS → CMS TM Unit} {f0 : Nat → Sure LS → CM TM Unit}
    (hf : ∀ o s, Twin (f o s) (f0 o s)) : ∀ (es : List (LazyEnt LS)), Twin (walkEntsS f es) (walkEnts f0 es)
  | [] => by simp only [walkEntsS, walkEnts]; exact Twin.pure ()
  | e :: rest => by
    simp only [walkEntsS, walkEnts]
    exact Twin.bind (hf e.o e.sure) (fun _ => twin_walkEnts hf rest)

theorem twin_walkLazy {f : Nat → Sure LS → CMS TM Unit} {f0 : Nat → Sure LS → CM TM Unit}
    (hf : ∀ o s, Twin (f o s) (f0 o s)) (o : Nat) (l : Lazy LS) : Twin (walkLazyS f o l) (walkLazy f0 o l) := by
  unfold walkLazyS walkLazy
  exact Twin.bind (hf o l.sure) (fun _ => twin_walkEnts hf l.ents)

/-- The gate of `+mede` reading `sofp.gen` is the gate of `+mede` at a block that is no soft label. -/
theorem twin_medeGate (som : Noun) (o : Nat) (sur : Sure LS) : Twin (medeGateS som o sur) (medeGate som o sur) := by
  unfold medeGateS medeGate
  refine Twin.sofp o ?_ ?_
  · simp only [softLookA, Option.isSome_none, Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
    refine Twin.bind (Twin.lift _) (fun p => ?_)
    obtain ⟨ned, lop⟩ := p
    exact Twin.bind (Twin.lift _) (fun _ => Twin.unit (twin_medeLoop o som ned 1))
  · intro sp
    refine SMono.bind (SMono.softLookA _ _) (fun _ => SMono.bind (SMono.lift _) (fun p => ?_))
    obtain ⟨ned, lop⟩ := p
    simp only
    split
    · exact SMono.crash
    · exact SMono.bind (SMono.lift _) (fun _ => SMono.bind (smono_medeLoop _ _ _ _ _ _) (fun _ => SMono.softEnd _))

/-- **`+mede` reading `sofp.gen` is `+mede`** in a state with no soft label. -/
theorem twin_medeL (th : Jmp) (som : Noun) (laz : Lazy LS) : Twin (medeLS th som laz) (medeL th som laz) := by
  unfold medeLS medeL
  refine Twin.bind (Twin.lift _) (fun o => Twin.get (fun s => ?_))
  by_cases hd : s.g.drop = true
  · simp only [hd, ↓reduceIte]; exact Twin.pure o
  · simp only [hd, ↓reduceIte]
    exact Twin.bind (twin_walkLazy (twin_medeGate som) o laz) (fun _ => Twin.pure o)

/-! ## 2. The loop of `+mede` -/

theorem fillNeed_none (f : Form) (v : Noun) (m : Regs) : fillNeed f Need.none v m = some m := by cases v <;> rfl

theorem fillNeed_this (f : Form) (r : Nat) (v : Noun) (m : Regs) :
    fillNeed f (Need.this r) v m = some (HoonMap.put m r (some v)) := by cases v <;> rfl

/-- The ops `K` do to a store what `F` says: they end with `[%0 ~]` and the store `F` gives, or crash with the
trace where `F` gives none. -/
def OpsDo (K : List Pole) (F : Regs → Option Regs) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs),
    (∀ m2, F m = some m2 → runOps O scry st m tr K = some (Tone.zero (A 0), m2, tr, st)) ∧
    (F m = none → ∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st))

theorem OpsDo.nil : OpsDo [] some := by
  intro σ O scry st tr m
  exact ⟨fun m2 h => (by cases h; rfl), fun h => (by cases h)⟩

theorem OpsDo.congr {K : List Pole} {F F' : Regs → Option Regs} (h : OpsDo K F) (e : ∀ m, F m = F' m) :
    OpsDo K F' := by
  have : F = F' := funext e
  subst this; exact h

/-- The ops put later run first. -/
theorem OpsDo.append {K1 K2 : List Pole} {F1 F2 : Regs → Option Regs} (h2 : OpsDo K2 F2) (h1 : OpsDo K1 F1) :
    OpsDo (K2 ++ K1) (fun m => (F2 m).bind F1) := by
  intro σ O scry st tr m
  obtain ⟨a2, c2⟩ := h2 σ O scry st tr m
  rw [runOps_append]
  cases e2 : F2 m with
  | none =>
    refine ⟨fun m2 h => by simp [e2] at h, fun _ => ?_⟩
    obtain ⟨m3, hk⟩ := c2 e2
    exact ⟨m3, by rw [hk]; rfl⟩
  | some m1 =>
    rw [a2 m1 e2]
    obtain ⟨a1, c1⟩ := h1 σ O scry st tr m1
    exact ⟨fun m2 h => a1 m2 (by simpa [e2] using h), fun h => c1 (by simpa [e2] using h)⟩

theorem OpsDo.imm (v : Noun) (r : Nat) : OpsDo [Pole.imm v r] (fun m => some (HoonMap.put m r (some v))) := by
  intro σ O scry st tr m
  refine ⟨fun m2 h => ?_, fun h => (by cases h)⟩
  have h' : some (HoonMap.put m r (some v)) = some m2 := h
  cases h'
  simp [runOps, execPole, localPole, store]

/-- `[%imm n r]`, `[%cel r]` and more: a crash with the trace. -/
theorem OpsDo.crash (n r : Nat) (rest : List Pole) :
    OpsDo (Pole.imm (A n) r :: Pole.cel r :: rest) (fun _ => none) := by
  intro σ O scry st tr m
  refine ⟨fun m2 h => (by cases h), fun _ => ⟨HoonMap.put m r (some (A n)), ?_⟩⟩
  simp [runOps, execPole, localPole, store, read, HoonMap.get_put]

/-- The ops `K` at the block `o`, none elsewhere. -/
def at1 (o : Nat) (K : List Pole) : Nat → List Pole := fun x => if x = o then K else []

theorem at1_append (o : Nat) (K2 K1 : List Pole) (x : Nat) : at1 o K2 x ++ at1 o K1 x = at1 o (K2 ++ K1) x := by
  unfold at1; split <;> simp

theorem Prep.of_eq {K K' : Nat → List Pole} {g g' : Gen TM} (h : Prep K g g') (e : ∀ o, K o = K' o) :
    Prep K' g g' := by
  have : K = K' := funext e
  subst this; exact h

/-- `+crash-need` with an immediate, at a block that is no soft call's: ops that crash, in front of the block. -/
theorem crashNeed_sem (o n : Nat) (ned : Need) (g g' : Gen TM)
    (h : crashNeed o (Sum.inl n) ned g = some ((), g')) (hd : g.drop = false) :
    ∃ K, Prep (at1 o K) g g' ∧
      (∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re)) ∧
      OpsDo K (fun _ => none) := by
  unfold crashNeed at h
  obtain ⟨r, g1, h1, h2⟩ := bindC_some h
  have h1' : some (g.re, { g with re := g.re + 1 }) = some (r, g1) := h1
  cases h1'
  have hP2 := prep_addOps _ g' o _ (by exact hd) h2
  have hre : g.re + 1 ≤ g'.re := hP2.re_le
  refine ⟨Pole.imm (A n) g.re :: Pole.cel g.re :: (flattenNeed ned).map (fun x => Pole.imm (A 0) x),
    ((Prep.re g (g.re + 1) (Nat.le_succ _)).trans hP2).of_eq (fun x => by simp [at1]), ?_,
    OpsDo.crash n g.re _⟩
  intro p hp x hx
  simp only [List.mem_cons, List.mem_map] at hp
  rcases hp with rfl | rfl | ⟨y, hy, rfl⟩
  · simp only [Opt.poleRegs, List.mem_singleton] at hx
    subst hx; exact Or.inr ⟨Nat.le_refl _, hre⟩
  · simp only [Opt.poleRegs, List.mem_singleton] at hx
    subst hx; exact Or.inr ⟨Nat.le_refl _, hre⟩
  · simp only [Opt.poleRegs, List.mem_singleton] at hx
    subst hx; exact Or.inl hy

/-- A register, a head and a tail filled in the order the ops run: tail, head, register. -/
theorem both_comm (f : Form) (r : Nat) (c : Option Noun) (hh t : Need) (a b : Noun) (m : Regs)
    (hrh : r ∉ flattenNeed hh) (hrt : r ∉ flattenNeed t)
    (hht : ∀ x ∈ flattenNeed hh, x ∉ flattenNeed t) :
    (fillNeed f t b m).bind (fun m1 => (fillNeed f hh a m1).bind fun m2 => some (HoonMap.put m2 r c)) =
      (fillNeed f hh a (HoonMap.put m r c)).bind (fillNeed f t b) := by
  have c1 := fillNeed_comm f (fillNeed f t b) hh a m (fun x hx y m' => fillNeed_put f x y t b m' (hht x hx))
  have e : (fillNeed f t b m).bind (fun m1 => (fillNeed f hh a m1).bind fun m2 => some (HoonMap.put m2 r c)) =
      ((fillNeed f t b m).bind (fillNeed f hh a)).bind fun m2 => some (HoonMap.put m2 r c) := by
    cases fillNeed f t b m <;> rfl
  rw [e, ← c1, fillNeed_put f r c hh a m hrh]
  cases fillNeed f hh a m with
  | none => rfl
  | some m1 =>
    simp only [Option.bind_some, Option.map_some]
    rw [fillNeed_put f r c t b m1 hrt]
    cases fillNeed f t b m1 <;> rfl

/-- Moves and immediates that give a store do what that says. -/
theorem OpsDo.of_lopS {K : List Pole} {G : Regs → Regs} (h : ∀ m, lopS K m = some (G m)) :
    OpsDo K (fun m => some (G m)) := by
  intro σ O scry st tr m
  refine ⟨fun m2 hm => ?_, fun hn => (by cases hn)⟩
  have hm' : some (G m) = some m2 := hm
  cases hm'
  exact runOps_lopS O scry st tr K m _ (h m)

/-- **The loop of `+mede`** (Hoon line 5896), at a block that is no soft call's, on a need that names no register
twice: ops in front of the block `o` that fill the need from the constant, or crash where the constant lacks a
part the need names.  The ops name registers of the need and new ones. -/
theorem medeLoop_sem (o : Nat) : ∀ (som : Noun) (ned : Need) (g g' : Gen TM),
    medeLoop o som ned g = some ((), g') → g.drop = false → (flattenNeed ned).Nodup →
    ∃ K, Prep (at1 o K) g g' ∧
      (∀ p ∈ K, ∀ r ∈ Opt.poleRegs p, r ∈ flattenNeed ned ∨ (g.re ≤ r ∧ r < g'.re)) ∧
      OpsDo K (fillNeed whole ned som)
  | som, Need.none, g, g', h, _, _ => by
    simp only [medeLoop] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨[], (Prep.refl g).of_eq (fun x => by simp [at1]), fun p hp => (by cases hp),
      OpsDo.congr OpsDo.nil (fun m => (fillNeed_none whole som m).symm)⟩
  | som, Need.this r, g, g', h, hd, _ => by
    simp only [medeLoop] at h
    refine ⟨[Pole.imm som r], prep_addOps g g' o _ hd h, fun p hp x hx => ?_,
      OpsDo.congr (OpsDo.imm som r) (fun m => (fillNeed_this whole r som m).symm)⟩
    simp only [List.mem_singleton] at hp
    subst hp
    simp only [Opt.poleRegs, List.mem_singleton] at hx
    subst hx
    exact Or.inl (by simp [flattenNeed])
  | som, Need.lax g0 r hh t, g, g', h, hd, hnd => by
    simp only [medeLoop] at h
    have hgr : g0 ≠ r := by
      intro e; subst e
      simp [flattenNeed] at hnd
    refine ⟨Pole.imm som r :: (laxWholeOps r g0 r hh t).tail, prep_addOps g g' o _ hd h, fun p hp x hx => ?_, ?_⟩
    · have hp' : p = Pole.imm som r ∨ p ∈ laxWholeOps r g0 r hh t := by
        rcases List.mem_cons.1 hp with hp | hp
        · exact Or.inl hp
        · exact Or.inr (List.mem_of_mem_tail hp)
      rcases hp' with rfl | hp'
      · simp only [Opt.poleRegs, List.mem_singleton] at hx
        subst hx; exact Or.inl (by simp [flattenNeed])
      · rcases regs_laxWhole _ _ _ _ _ p hp' x hx with rfl | hx
        · exact Or.inl (by simp [flattenNeed])
        · exact Or.inl hx
    · refine OpsDo.congr (OpsDo.of_lopS (G := fillWhole (fun _ => A 0) g0 r hh t som) (fun m => ?_)) (fun m => ?_)
      · simp only [laxWholeOps, List.tail_cons, lopS]
        rw [lopS_imms, put_comm m r g0 _ _ (Ne.symm hgr)]
        rfl
      · exact (fillNeed_lax_whole whole g0 r hh t som m rfl).symm
  | Noun.atom n, Need.pair p q, g, g', h, hd, _ => by
    simp only [medeLoop] at h
    obtain ⟨K, hP, hr, hs⟩ := crashNeed_sem o n _ g g' h hd
    exact ⟨K, hP, hr, OpsDo.congr hs (fun m => rfl)⟩
  | Noun.cell a b, Need.pair p q, g, g', h, hd, hnd => by
    simp only [medeLoop] at h
    obtain ⟨u, g1, h1, h2⟩ := bindC_some h
    have hnd' : (flattenNeed p ++ flattenNeed q).Nodup := hnd
    rw [List.nodup_append] at hnd'
    obtain ⟨hnp, hnq, hpq⟩ := hnd'
    obtain ⟨Kp, hPp, hrp, hsp⟩ := medeLoop_sem o a p g g1 h1 hd hnp
    have hd1 : g1.drop = false := by rw [hPp.rest]; exact hd
    obtain ⟨Kq, hPq, hrq, hsq⟩ := medeLoop_sem o b q g1 g' h2 hd1 hnq
    refine ⟨Kq ++ Kp, (hPp.trans hPq).of_eq (fun x => at1_append o Kq Kp x), ?_, ?_⟩
    · intro x hx r hr
      rcases List.mem_append.1 hx with hx | hx
      · rcases hrq x hx r hr with h' | h'
        · exact Or.inl (by simp [flattenNeed, h'])
        · exact Or.inr ⟨Nat.le_trans hPp.re_le h'.1, h'.2⟩
      · rcases hrp x hx r hr with h' | h'
        · exact Or.inl (by simp [flattenNeed, h'])
        · exact Or.inr ⟨h'.1, Nat.lt_of_lt_of_le h'.2 hPq.re_le⟩
    · refine OpsDo.congr (OpsDo.append hsq hsp) (fun m => ?_)
      simp only [fillNeed]
      exact (fillNeed_comm whole (fillNeed whole q b) p a m
        (fun r hr x m' => fillNeed_put whole r x q b m' (fun hq => hpq r hr r hq rfl))).symm
  | Noun.atom n, Need.both r hh t, g, g', h, hd, _ => by
    simp only [medeLoop] at h
    obtain ⟨K, hP, hr, hs⟩ := crashNeed_sem o n _ g g' h hd
    exact ⟨K, hP, hr, OpsDo.congr hs (fun m => rfl)⟩
  | Noun.cell a b, Need.both r hh t, g, g', h, hd, hnd => by
    simp only [medeLoop] at h
    obtain ⟨u0, g0, h0, h⟩ := bindC_some h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    have hnd' : (r :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd
    rw [List.nodup_cons, List.nodup_append] at hnd'
    obtain ⟨hr, hnh, hnt, hht⟩ := hnd'
    have hP0 := prep_addOps g g0 o _ hd h0
    have hd0 : g0.drop = false := by rw [hP0.rest]; exact hd
    obtain ⟨Kh, hPh, hrh, hsh⟩ := medeLoop_sem o a hh g0 g1 h1 hd0 hnh
    have hd1 : g1.drop = false := by rw [hPh.rest]; exact hd0
    obtain ⟨Kt, hPt, hrt, hst⟩ := medeLoop_sem o b t g1 g' h2 hd1 hnt
    have hrh' : r ∉ flattenNeed hh := fun e => hr (by simp [e])
    have hrt' : r ∉ flattenNeed t := fun e => hr (by simp [e])
    have le0 : g.re ≤ g0.re := hP0.re_le
    have le1 : g0.re ≤ g1.re := hPh.re_le
    have le2 : g1.re ≤ g'.re := hPt.re_le
    refine ⟨Kt ++ (Kh ++ [Pole.imm (C a b) r]), ((hP0.trans hPh).trans hPt).of_eq (fun x => ?_), ?_, ?_⟩
    · simp only [at1]; split <;> simp
    · intro x hx y hy
      rcases List.mem_append.1 hx with hx | hx
      · rcases hrt x hx y hy with h' | h'
        · exact Or.inl (by simp [flattenNeed, h'])
        · exact Or.inr ⟨by omega, h'.2⟩
      · rcases List.mem_append.1 hx with hx | hx
        · rcases hrh x hx y hy with h' | h'
          · exact Or.inl (by simp [flattenNeed, h'])
          · exact Or.inr ⟨by omega, by omega⟩
        · simp only [List.mem_singleton] at hx
          subst hx
          simp only [Opt.poleRegs, List.mem_singleton] at hy
          subst hy
          exact Or.inl (by simp [flattenNeed])
    · refine OpsDo.congr (OpsDo.append hst (OpsDo.append hsh (OpsDo.imm (C a b) r))) (fun m => ?_)
      simp only [fillNeed]
      exact both_comm whole r _ hh t a b m hrh' hrt' (fun x hx hx' => hht x hx x hx' rfl)

/-! ## 3. The walk -/

theorem fills_one (m : Regs) (q : Req) : fills m [q] = fillReq m q := by
  rw [fills_cons]; cases fillReq m q <;> rfl

theorem filter_cons_ne {q : Req} {l : List Req} {x : Nat} (h : q.o ≠ x) :
    (q :: l).filter (·.o == x) = l.filter (·.o == x) := by
  rw [List.filter_cons]; simp [h]

theorem filter_cons_eq (q : Req) (l : List Req) :
    (q :: l).filter (·.o == q.o) = q :: l.filter (·.o == q.o) := by
  rw [List.filter_cons]; simp

/-- **What a walk over the requests `L` leaves**: the ops `K x` in front of each block `x`, which in the open
code do what the requests of `L` at `x` do, on stores that agree below `N` (the store of the code meets `P`), and
none where `L` has no request; new proxies, each with the tag of the block of a request of `L` that meets `Q`. -/
structure Wk (N : Nat) (P : Regs → Prop) (Q : Nat → Prop) (g g' : Gen TM) (L : List Req) (K : Nat → List Pole) :
    Prop where
  prep : Prep K g { g' with cond := g.cond }
  cond_old : ∀ k, k < g.re → HoonMap.get g'.cond k = HoonMap.get g.cond k
  cond_new : ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨
    (g.re ≤ k ∧ k < g'.re ∧ e.1 < g'.re ∧ ∃ q ∈ L, Q q.o ∧ HoonMap.get g.tags q.o = some e.2)
  regs : ∀ x, ∀ p ∈ K x, ∀ r ∈ Opt.poleRegs p, r < g'.re
  nil : ∀ x, L.filter (·.o == x) = [] → K x = []
  sem : ∀ x, OpsSem N P ((K x).map (renPole (unproxy g'.cond))) (L.filter (·.o == x))

namespace Wk

variable {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g' : Gen TM} {L : List Req} {K : Nat → List Pole}

theorem re_le (w : Wk N P Q g g' L K) : g.re ≤ g'.re := w.prep.re_le
theorem drop (w : Wk N P Q g g' L K) : g'.drop = g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this
theorem tags (w : Wk N P Q g g' L K) : g'.tags = g.tags := by
  have := congrArg Gen.tags w.prep.rest; exact this
theorem bo (w : Wk N P Q g g' L K) : g'.bo = g.bo := by
  have := congrArg Gen.bo w.prep.rest; exact this

end Wk

theorem Wk.none (N : Nat) (P : Regs → Prop) (Q : Nat → Prop) (g : Gen TM) : Wk N P Q g g [] (fun _ => []) :=
  ⟨Prep.refl g, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ p hp => (by cases hp), fun _ _ => rfl,
    fun _ => OpsSem.nil N P⟩

/-- Two walks one after the other, over requests apart in their registers. -/
theorem Wk.append {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g1 g2 : Gen TM} {L1 L2 : List Req}
    {K1 K2 : Nat → List Pole} (h1 : Wk N P Q g g1 L1 K1) (h2 : Wk N P Q g1 g2 L2 K2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) :
    Wk N P Q g g2 (L1 ++ L2) (fun x => K2 x ++ K1 x) := by
  refine ⟨h1.prep.trans (h2.prep.recond g.cond), ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [h2.cond_old k (Nat.lt_of_lt_of_le hk h1.re_le), h1.cond_old k hk]
  · intro k e hk
    rcases h2.cond_new k e hk with h | ⟨a, b, c, q, hq, hQ, ht⟩
    · rcases h1.cond_new k e h with h' | ⟨a, b, c, q, hq, hQ, ht⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, Nat.lt_of_lt_of_le b h2.re_le, Nat.lt_of_lt_of_le c h2.re_le, q,
          List.mem_append.2 (Or.inl hq), hQ, ht⟩
    · exact Or.inr ⟨Nat.le_trans h1.re_le a, b, c, q, List.mem_append.2 (Or.inr hq), hQ, by rw [← h1.tags]; exact ht⟩
  · intro x p hp r hr
    rcases List.mem_append.1 hp with hp | hp
    · exact h2.regs x p hp r hr
    · exact Nat.lt_of_lt_of_le (h1.regs x p hp r hr) h2.re_le
  · intro x hx
    rw [List.filter_append, List.append_eq_nil_iff] at hx
    show K2 x ++ K1 x = []
    rw [h1.nil x hx.1, h2.nil x hx.2]; rfl
  · intro x
    rw [List.filter_append, List.map_append]
    have e : (K1 x).map (renPole (unproxy g2.cond)) = (K1 x).map (renPole (unproxy g1.cond)) :=
      List.map_congr_left fun p hp => renPole_congr _ _ p fun r hr =>
        unproxy_congr (h2.cond_old r (h1.regs x p hp r hr))
    rw [e]
    exact @OpsSem.append N P _ _ _ _ (h1.sem x) (h2.sem x)
      (fun q hq e he => hap q (List.mem_filter.1 hq).1 e (List.mem_filter.1 he).1)

/-- `StOK` of the state that a walk leaves. -/
theorem Wk.ok {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hok : StOK s) : StOK ⟨g', s.soft, s.sofp⟩ := by
  have h := StOK_prep hok w.prep w.regs
  refine ⟨h.nodrop, h.lab, h.acyc, h.defs, ?_, h.uses, h.sofp⟩
  intro k e hk
  rcases w.cond_new k e hk with h' | ⟨_, b, c, _⟩
  · exact ⟨Nat.lt_of_lt_of_le (hok.cond k e h').1 w.re_le, Nat.lt_of_lt_of_le (hok.cond k e h').2 w.re_le⟩
  · exact ⟨b, c⟩

/-- **The open code of the state that a walk leaves**: the ops of the walk, read through the proxies, in front of
the blocks of the open code of the state before. -/
theorem Wk.unpM {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hok : StOK s) (o : Nat) :
    HoonMap.get (unpM g') o = (HoonMap.get (unpM s.g) o).map fun b =>
      ⟨b.par, (K o).map (renPole (unproxy g'.cond)) ++ b.body, b.fin⟩ := by
  have hu : ∀ x, x < s.g.re → unproxy g'.cond x = unproxy s.g.cond x := fun x hx => unproxy_congr (w.cond_old x hx)
  rw [get_unpM, get_unpM]
  have hb := w.prep.blocks o
  have hb' : HoonMap.get g'.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ := hb
  rw [hb']
  cases hg : HoonMap.get s.g.blocks o with
  | none => rfl
  | some b =>
    have e := renBlob_congr _ _ b (fun x hx => hu x (hok.defs o b hg x (by simp [hx])))
      (fun p hp x hx => hu x (hok.uses o b hg x (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl ⟨p, hp, hx⟩)))
      (fun x hx => hu x (hok.uses o b hg x (by simp [hx])))
    simp only [renBlob, Blob.mk.injEq] at e
    simp only [Option.map_some, renBlob, List.map_append, Option.some.injEq, Blob.mk.injEq]
    exact ⟨e.1, by rw [e.2.1], e.2.2⟩

/-- What a walk over the requests `L` may assume of the state: it emits code, `re-gen` is at or above `N`, the
registers of `L` are below `N`, none twice, none a proxy, and the proxies are below `re-gen`. -/
structure WalkPre (N : Nat) (g : Gen TM) (L : List Req) : Prop where
  drop : g.drop = false
  re : N ≤ g.re
  nodup : (regsOf L).Nodup
  lt : ∀ r ∈ regsOf L, r < N
  ck : ∀ k e, HoonMap.get g.cond k = some e → k < g.re
  nc : ∀ r ∈ regsOf L, HoonMap.get g.cond r = none

theorem WalkPre.left {N : Nat} {g : Gen TM} {L1 L2 : List Req} (h : WalkPre N g (L1 ++ L2)) : WalkPre N g L1 :=
  ⟨h.drop, h.re, (nodup_regsOf_append h.nodup).1, fun r hr => h.lt r (mem_regsOf_left hr), h.ck,
    fun r hr => h.nc r (mem_regsOf_left hr)⟩

theorem WalkPre.apart {N : Nat} {g : Gen TM} {L1 L2 : List Req} (h : WalkPre N g (L1 ++ L2)) :
    ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned :=
  (nodup_regsOf_append h.nodup).2.2

/-- After a walk over the first requests, the state is good for a walk over the rest. -/
theorem WalkPre.next {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g1 : Gen TM} {L1 L2 : List Req}
    {K : Nat → List Pole} (h : WalkPre N g (L1 ++ L2)) (w : Wk N P Q g g1 L1 K) : WalkPre N g1 L2 := by
  refine ⟨by rw [w.drop]; exact h.drop, Nat.le_trans h.re w.re_le, (nodup_regsOf_append h.nodup).2.1,
    fun r hr => h.lt r (mem_regsOf_right hr), ?_, ?_⟩
  · intro k e hk
    rcases w.cond_new k e hk with h' | h'
    · exact Nat.lt_of_lt_of_le (h.ck k e h') w.re_le
    · exact h'.2.1
  · intro r hr
    rw [w.cond_old r (Nat.lt_of_lt_of_le (h.lt r (mem_regsOf_right hr)) h.re)]
    exact h.nc r (mem_regsOf_right hr)

/-- The requests `L'` are the requests `L` in other forms, each of which meets `Φ`. -/
def Reform (Φ : Form → Prop) : List Req → List Req → Prop
  | [], [] => True
  | q :: L, q' :: L' => (q'.o = q.o ∧ q'.sur = q.sur ∧ q'.v = q.v ∧ Φ q'.f) ∧ Reform Φ L L'
  | _, _ => False

theorem Reform.cons {Φ : Form → Prop} {q q' : Req} {L L' : List Req}
    (h1 : q'.o = q.o ∧ q'.sur = q.sur ∧ q'.v = q.v ∧ Φ q'.f) (h2 : Reform Φ L L') : Reform Φ (q :: L) (q' :: L') :=
  ⟨h1, h2⟩

theorem Reform.regsOf {Φ : Form → Prop} : ∀ {L L' : List Req}, Reform Φ L L' → regsOf L' = regsOf L
  | [], [], _ => rfl
  | q :: L, q' :: L', h => by
    have ih := Reform.regsOf h.2
    simp only [RunSpec.regsOf, List.flatMap_cons] at ih ⊢
    rw [h.1.2.1, ih]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem Reform.append {Φ : Form → Prop} : ∀ {L1 L1' L2 L2' : List Req}, Reform Φ L1 L1' → Reform Φ L2 L2' →
    Reform Φ (L1 ++ L2) (L1' ++ L2')
  | [], [], _, _, _, h2 => h2
  | q :: L, q' :: L', _, _, h1, h2 => ⟨h1.1, Reform.append h1.2 h2⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

/-- Requests in the form `whole`, reformed to `whole`, are themselves. -/
theorem Reform.whole : ∀ {L L' : List Req}, Reform (fun f => f = whole) L L' → (∀ q ∈ L, q.f = RunSpec.whole) → L' = L
  | [], [], _, _ => rfl
  | q :: L, q' :: L', h, hw => by
    have ih := Reform.whole h.2 (fun x hx => hw x (by simp [hx]))
    obtain ⟨h1, h2, h3, h4⟩ := h.1
    have hq := hw q (by simp)
    cases q; cases q'
    simp only at h1 h2 h3 h4 hq
    subst h1; subst h2; subst h3; subst h4; subst hq
    rw [ih]
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem WalkPre.congr {N : Nat} {g : Gen TM} {L L' : List Req} (h : WalkPre N g L) (e : regsOf L' = regsOf L) :
    WalkPre N g L' :=
  ⟨h.drop, h.re, by rw [e]; exact h.nodup, by rw [e]; exact h.lt, h.ck, by rw [e]; exact h.nc⟩

/-- **The law of a gate** that `+walk-lazy` is called with, for the requests about the noun `v`: at one entry,
what a walk leaves for the request of the entry, in a form that meets `Φ`.  `J` is what the gate assumes of the
state and keeps. -/
def GateLaw (N : Nat) (P : Regs → Prop) (Q : Nat → Prop) (J : Gen TM → Prop) (Φ : Form → Prop) (v : Noun)
    (f : Nat → Sure LS → CM TM Unit) : Prop :=
  ∀ (o : Nat) (sur : Sure LS) (g g' : Gen TM), f o sur g = some ((), g') → J g →
    WalkPre N g [⟨o, sur, v, whole⟩] →
    (∃ fe K, Φ fe ∧ Wk N P Q g g' [⟨o, sur, v, fe⟩] K) ∧ J g'

/-- The `roll` of `+walk-lazy` over the entries, with a gate that has a law. -/
theorem walkEnts_wk {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {J : Gen TM → Prop} {Φ : Form → Prop} {v : Noun}
    {f : Nat → Sure LS → CM TM Unit} (hf : GateLaw N P Q J Φ v f) : ∀ (es : List (LazyEnt LS)) (g g' : Gen TM),
    walkEnts f es g = some ((), g') → J g → WalkPre N g (es.map fun e => ⟨e.o, e.sure, v, whole⟩) →
    (∃ L' K, Reform Φ (es.map fun e => ⟨e.o, e.sure, v, whole⟩) L' ∧ Wk N P Q g g' L' K) ∧ J g'
  | [], g, g', h, hJ, _ => by
    simp only [walkEnts] at h
    have h' : some ((), g) = some ((), g') := h
    cases h'
    exact ⟨⟨[], _, trivial, Wk.none N P Q g⟩, hJ⟩
  | e :: rest, g, g', h, hJ, hw => by
    simp only [walkEnts] at h
    obtain ⟨u1, g1, h1, h2⟩ := bindC_some h
    have hw' : WalkPre N g ([(⟨e.o, e.sure, v, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
    obtain ⟨⟨fe, K1, hΦ, w1⟩, hJ1⟩ := hf e.o e.sure g g1 h1 hJ hw'.left
    have hw1 : WalkPre N g ([(⟨e.o, e.sure, v, fe⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) :=
      hw'.congr rfl
    obtain ⟨⟨L2, K2, hR2, w2⟩, hJ2⟩ := walkEnts_wk hf rest g1 g' h2 hJ1 (hw1.next w1)
    have hw2 : WalkPre N g ([(⟨e.o, e.sure, v, fe⟩ : Req)] ++ L2) := hw1.congr (by
      rw [regsOf_append, regsOf_append, hR2.regsOf])
    exact ⟨⟨_, _, Reform.cons (q := ⟨e.o, e.sure, v, whole⟩) (q' := ⟨e.o, e.sure, v, fe⟩) ⟨rfl, rfl, rfl, hΦ⟩ hR2,
      w1.append w2 hw2.apart⟩, hJ2⟩

/-- **`+walk-lazy` with a gate that has a law**: at the block of the sure part and at the block of every entry
of the need, what the gate leaves for the request there. -/
theorem walk_wk {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {J : Gen TM → Prop} {Φ : Form → Prop} {v : Noun}
    {f : Nat → Sure LS → CM TM Unit} (hf : GateLaw N P Q J Φ v f) (o : Nat) (l : Lazy LS) (g g' : Gen TM)
    (h : walkLazy f o l g = some ((), g')) (hJ : J g) (hw : WalkPre N g (about v o l whole)) :
    (∃ L' K, Reform Φ (about v o l whole) L' ∧ Wk N P Q g g' L' K) ∧ J g' := by
  unfold walkLazy at h
  obtain ⟨u, g1, h1, h2⟩ := bindC_some h
  have hw' : WalkPre N g ([(⟨o, l.sure, v, whole⟩ : Req)] ++ l.ents.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
  obtain ⟨⟨fe, K1, hΦ, w1⟩, hJ1⟩ := hf o l.sure g g1 h1 hJ hw'.left
  have hw1 : WalkPre N g ([(⟨o, l.sure, v, fe⟩ : Req)] ++ l.ents.map fun e => ⟨e.o, e.sure, v, whole⟩) :=
    hw'.congr rfl
  obtain ⟨⟨L2, K2, hR2, w2⟩, hJ2⟩ := walkEnts_wk hf l.ents g1 g' h2 hJ1 (hw1.next w1)
  have hw2 : WalkPre N g ([(⟨o, l.sure, v, fe⟩ : Req)] ++ L2) := hw1.congr (by
    rw [regsOf_append, regsOf_append, hR2.regsOf])
  exact ⟨⟨_, _, Reform.cons (q := ⟨o, l.sure, v, whole⟩) (q' := ⟨o, l.sure, v, fe⟩) ⟨rfl, rfl, rfl, hΦ⟩ hR2,
    w1.append w2 hw2.apart⟩, hJ2⟩

/-- Ops that fill a need as a request does (up to new registers), and then the ops of the looks into `%lax`
parts, do what the request does. -/
theorem opsSem_of_do {N : Nat} {K lop : List Pole} {f : Form} {ned' : Need} {q : Req}
    (hKs : OpsDo K (fillNeed f ned' q.v))
    (hfit : ∀ m m', (fillNeed f ned' q.v m').isSome = (fillReq m q).isSome)
    (hsem : ∀ m m', Agree N m m' → FRel N (fillReq m q) ((fillNeed f ned' q.v m').bind (lopS lop))) :
    OpsSem N (fun _ => True) (K ++ lop) [q] := by
  intro σ O scry st tr m m' hA _
  have hf := hsem m m' hA
  have hi := hfit m m'
  obtain ⟨hz, hc⟩ := hKs σ O scry st tr m'
  rw [fills_one, runOps_append]
  cases e1 : fillReq m q with
  | none =>
    rw [e1] at hi
    have e2 : fillNeed f ned' q.v m' = none := by
      cases e : fillNeed f ned' q.v m' with
      | none => rfl
      | some _ => rw [e] at hi; cases hi
    obtain ⟨m3, h3⟩ := hc e2
    exact ⟨m3, by rw [h3]; rfl⟩
  | some m2 =>
    rw [e1] at hf
    cases e2 : fillNeed f ned' q.v m' with
    | none => rw [e2] at hf; exact hf.elim
    | some m2' =>
      rw [e2] at hf
      obtain ⟨m3, e3, hA3⟩ := hf.some_left
      rw [hz m2' e2]
      exact ⟨m3, runOps_lopS O scry st tr lop m2' m3 e3, hA3, trivial⟩

/-- A request at another block, and no ops: nothing to do. -/
theorem opsSem_other {N : Nat} {P : Regs → Prop} {q : Req} {x : Nat} (h : x ≠ q.o) :
    OpsSem N P [] (([q] : List Req).filter (·.o == x)) := by
  rw [filter_o_nil (fun q' hq => by simp only [List.mem_singleton] at hq; subst hq; exact Ne.symm h)]
  exact OpsSem.nil N P

/-- **The gate of `+mede` at one entry**: ops in front of the block of the entry that do what the request of the
entry about the constant does, every `%lax` part whole, and no proxy. -/
theorem mede_gate (N : Nat) (k : Noun) :
    GateLaw N (fun _ => True) (fun _ => False) (fun _ => True) (fun f => f = whole) k (medeGate k) := by
  intro o sur g g' h _ hw
  refine ⟨?_, trivial⟩
  unfold medeGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  obtain ⟨u, g2, h2, h3⟩ := bindC_some h
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ r ∈ flattenNeed sur.ned, r ∈ regsOf [(⟨o, sur, k, whole⟩ : Req)] := fun r hr => by simp [regsOf, hr]
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, hfit, X, _, hsem⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd
    (fun r hr => Nat.lt_of_lt_of_le (hw.lt r (hin r hr)) hw.re)
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hP1 := prep_addOps g1 g2 o lop hd1 h2
  have hd2 : g2.drop = false := by rw [hP1.rest]; exact hd1
  obtain ⟨K, hP, hKr, hKs⟩ := medeLoop_sem o k ned' g2 g' h3 hd2 hnd'
  have hPre : Prep (fun _ => []) g g1 := by
    rw [hg1]; exact Prep.re g _ hre1
  have hre2 : g1.re ≤ g2.re := hP1.re_le
  have hre3 : g2.re ≤ g'.re := hP.re_le
  have hP2 : Prep (at1 o (K ++ lop)) g g' := ((hPre.trans hP1).trans hP).of_eq (fun x => by
    simp only [at1]; split <;> simp)
  have hc : g'.cond = g.cond := by rw [hP2.rest]
  have hg' : ({ g' with cond := g.cond } : Gen TM) = g' := by rw [← hc]
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some v => have := hw.ck x v e; omega
  have hreg : ∀ p ∈ K ++ lop, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g'.re) := by
    intro p hp x hx
    rcases List.mem_append.1 hp with hp | hp
    · rcases hKr p hp x hx with h' | h'
      · rcases hreg' x h' with h'' | h''
        · exact Or.inl h''
        · exact Or.inr ⟨h''.1, by omega⟩
      · exact Or.inr ⟨by omega, h'.2⟩
    · rcases hlreg p hp x hx with h' | h'
      · exact Or.inl h'
      · exact Or.inr ⟨h'.1, by omega⟩
  have hfix : (K ++ lop).map (renPole (unproxy g'.cond)) = K ++ lop := by
    rw [hc]
    refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
    refine renPole_id _ p fun x hx => ?_
    have hn : HoonMap.get g.cond x = none := by
      rcases hreg p hp x hx with h' | h'
      · exact hw.nc x (hin x h')
      · exact hnone x h'.1
    simp [unproxy, hn]
  refine ⟨whole, at1 o (K ++ lop), rfl, by rw [hg']; exact hP2, fun _ _ => by rw [hc],
    fun _ _ h => Or.inl (by rw [hc] at h; exact h), ?_, ?_, ?_⟩
  · intro x p hp r hr
    have hp' : p ∈ K ++ lop := by
      unfold at1 at hp
      split at hp
      · exact hp
      · cases hp
    rcases hreg p hp' r hr with h' | h'
    · exact Nat.lt_of_lt_of_le (hw.lt r (hin r h')) (Nat.le_trans hw.re hP2.re_le)
    · exact h'.2
  · intro x hx
    by_cases hxo : x = o
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, k, whole⟩ : Req) []] at hx
      cases hx
    · simp [at1, hxo]
  · intro x
    by_cases hxo : x = o
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, k, whole⟩ : Req) []]
      have e : at1 x (K ++ lop) x = K ++ lop := by simp [at1]
      rw [e, hfix]
      exact opsSem_of_do (q := ⟨x, sur, k, whole⟩) hKs (fun m m' => hfit x whole whole k m m')
        (fun m m' hA => by
          have := hsem N hw.re x whole k m m' hA
          rwa [turnF_whole] at this)
    · have e' : at1 o (K ++ lop) x = [] := by simp [at1, hxo]
      rw [e']
      exact opsSem_other (q := ⟨o, sur, k, whole⟩) hxo

/-! ## 4. The case -/

/-- The state after `+emit` of `[~ ~ %hop th]`. -/
def hopS (s : GenSf TM) (th : Jmp) : GenSf TM := emitS s ⟨[], [], Termin.hop th⟩

/-- The requests at the goal's target on the side of (RUN) that has them all (the need's sure part, its entries
there, the riders, the other frames) against the two blocks of the other side: the new block (`*sure`, the sure
parts of the riders, then the ops for the sure part of the need) and the target (the entries of the riders, the
other frames, then the ops for the entries of the need). -/
theorem fills_mede_key (m : Regs) (B S S' : Req) (RS RS' Rt REt Ft Et : List Req)
    (hB : ∀ m, fillReq m B = some m) (hS : ∀ m, fillReq m S = fillReq m S')
    (hRS : ∀ m, fills m RS = fills m RS') (hR : ∀ m, fills m (RS' ++ REt) = fills m Rt)
    (hap1 : ∀ q ∈ RS, ∀ e ∈ [S'], ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hap2 : ∀ q ∈ RS ++ (REt ++ Ft), ∀ e ∈ Et, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned) :
    fills m (S :: (Et ++ (Rt ++ Ft))) =
      (fills m ((B :: RS) ++ [S'])).bind (fun a1 => fills a1 ((REt ++ Ft) ++ Et)) := by
  have e1 : fills m ((B :: RS) ++ [S']) = (fillReq m S').bind (fills · RS) := by
    rw [List.cons_append, fills_cons, hB]
    simp only [Option.bind_some]
    rw [fills_swap RS [S'] m hap1]
    show fills m (S' :: RS) = _
    rw [fills_cons]
  rw [e1, fills_cons, hS, Option.bind_assoc]
  congr 1; funext m1
  rw [← fills_append, ← List.append_assoc RS (REt ++ Ft) Et, fills_swap (RS ++ (REt ++ Ft)) Et m1 hap2,
    fills_append m1 Et (Rt ++ Ft), fills_append m1 Et (RS ++ (REt ++ Ft))]
  congr 1; funext m2
  rw [← List.append_assoc RS REt Ft, fills_append m2 Rt Ft, fills_append m2 (RS ++ REt) Ft]
  congr 1
  rw [fills_append m2 RS REt, hRS, ← fills_append, hR]

/-- **(RUN) for `[%1 k]` toward `[%next laz th]`: the law of `+mede`**, in a state with no soft call open. -/
theorem mede_next (env : CallEnv) (code : Bell → Option Nomm) (k : Noun) (laz : Lazy LS) (th : Jmp)
    (sa : GenSf TM) (gb : Gen TM) (o : Nat) (hm : medeL th k laz sa.g = some (o, gb))
    (hsf : softFree sa = true) (hok : StOK sa) (hG : GoalN sa laz th) (region : List Nat) :
    PostN sa ⟨gb, sa.soft, sa.sofp⟩ laz th region ⟨ofSure Sure.bunt, jmp0 o⟩ ∧
      RunEqN env code (Nomm.n1 k) laz th sa ⟨gb, sa.soft, sa.sofp⟩ ⟨ofSure Sure.bunt, jmp0 o⟩ := by
  cases th with
  | mk targs tt =>
  have hta : targs = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  obtain ⟨rank, hrank⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have htlt : tt < sa.g.bo := htl.1
  have hok1 : StOK (hopS sa ⟨[], tt⟩) := StOK_emit hok _
    (by intro t ht; simp [finTargets] at ht; subst ht; exact htlt)
    (by simp [Opt.blockDefs]) (by simp [Opt.finRegs, Opt.jmpRegs])
  -- `+mede`: the new block, then the walk
  have hm' : walkLazy (medeGate k) sa.g.bo laz (hopS sa ⟨[], tt⟩).g = some ((), gb) ∧ o = sa.g.bo := by
    unfold medeL at hm
    obtain ⟨o', g1, he, hm⟩ := bindC_some hm
    have he' : emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ sa.g = some (sa.g.bo, (hopS sa ⟨[], tt⟩).g) := by
      simp [emit, oo, emir, emitS, hopS, hok.nodrop, bind, StateT.bind, pure, StateT.pure]
    rw [he'] at he
    cases he
    have hm2 : (if (hopS sa ⟨[], tt⟩).g.drop = true then (pure sa.g.bo : CM TM Nat) else
        (walkLazy (medeGate k) sa.g.bo laz >>= fun _ => pure sa.g.bo)) (hopS sa ⟨[], tt⟩).g = some (o, gb) := hm
    rw [if_neg (by rw [hok1.nodrop]; simp)] at hm2
    obtain ⟨u, g2, hw, hp⟩ := bindC_some hm2
    have hp' : some (sa.g.bo, g2) = some (o, gb) := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hm'
  have hregs : regsOf (about k sa.g.bo laz whole) = lazyRegs laz := regsOf_about k _ laz whole
  obtain ⟨⟨L', K0, hRf, hwk⟩, _⟩ := walk_wk (mede_gate sa.g.re k) sa.g.bo laz (hopS sa ⟨[], tt⟩).g gb hw trivial
    ⟨hok1.nodrop, Nat.le_refl _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hL' : L' = about k sa.g.bo laz whole := hRf.whole (fun q hq => by
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · rfl
    · obtain ⟨e, _, rfl⟩ := List.mem_map.1 hq; rfl)
  subst hL'
  have hre : sa.g.re ≤ gb.re := hwk.re_le
  have hgb_bo : gb.bo = sa.g.bo + 1 := hwk.bo
  -- the open code of the new state
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy gb.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM (hopS sa ⟨[], tt⟩).g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact hwk.unpM hok1 x
  have hsemK : ∀ x, OpsSem sa.g.re (fun _ => True) (K x) ((about k sa.g.bo laz whole).filter (·.o == x)) := by
    intro x; rw [hKdef]; exact hwk.sem x
  have hunp1 : ∀ x, HoonMap.get (unpM (hopS sa ⟨[], tt⟩).g) x =
      if x = sa.g.bo then some ⟨[], [], Termin.hop ⟨[], tt⟩⟩ else HoonMap.get (unpM sa.g) x := by
    intro x
    show HoonMap.get (unpM (emitS sa ⟨[], [], Termin.hop ⟨[], tt⟩⟩).g) x = _
    rw [get_unpM_emitS]
    rfl
  have hget_new : HoonMap.get (unpM gb) sa.g.bo = some ⟨[], K sa.g.bo, Termin.hop ⟨[], tt⟩⟩ := by
    rw [hunp, hunp1, if_pos rfl]; simp
  have hget_old : ∀ x, x ≠ sa.g.bo → HoonMap.get (unpM gb) x =
      (HoonMap.get (unpM sa.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x hx; rw [hunp, hunp1, if_neg hx]
  -- the blocks of the entries of the need are old
  have hlt_o : ∀ q ∈ entries (A 0) laz whole, q.o < sa.g.bo := by
    intro q hq
    have := hG.ent q hq
    rw [isSome_unpM] at this
    cases e : HoonMap.get sa.g.blocks q.o with
    | none => rw [e] at this; cases this
    | some b => exact (hok.lab q.o b e).1
  have hlt_k : ∀ q ∈ entries k laz whole, q.o < sa.g.bo := by
    intro q hq
    obtain ⟨q', hq', ho, _⟩ := entries_o hq
    rw [← ho]; exact hlt_o q' hq'
  have fA : ∀ x, x ≠ sa.g.bo →
      (about k sa.g.bo laz whole).filter (·.o == x) = (entries k laz whole).filter (·.o == x) := by
    intro x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  have fAo : (about k sa.g.bo laz whole).filter (·.o == sa.g.bo) = [⟨sa.g.bo, laz.sure, k, whole⟩] := by
    rw [about_eq, filter_cons_eq (⟨sa.g.bo, laz.sure, k, whole⟩ : Req),
      filter_o_nil (fun q hq => Nat.ne_of_lt (hlt_k q hq))]
  have hnoK : ∀ x, x < sa.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → K x = [] := by
    intro x hx hq
    rw [hKdef, hwk.nil x (by
      rw [fA x (Nat.ne_of_lt hx)]
      exact filter_o_nil (fun q hq' => by
        obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
        rw [← ho]; exact hq q' hq''))]
    rfl
  have hpost : PostN sa ⟨gb, sa.soft, sa.sofp⟩ laz ⟨[], tt⟩ region ⟨ofSure Sure.bunt, jmp0 sa.g.bo⟩ := by
    refine ⟨?ok, ?bo, hre, ?frame, ?keep, rfl, Or.inl (Nat.le_refl _), ⟨_, hget_new, rfl⟩, ?ent, ?regs, ?nodup,
      ?ncond, ?cond, ?tags, ?enttag, rfl, ⟨trivial, fun q hq => by cases hq⟩, keysOK_ofSure _⟩
    case tags =>
      intro o t _ h
      show HoonMap.get gb.tags o = some t
      rw [hwk.tags]; exact h
    case enttag => intro q hq; cases hq
    case cond =>
      intro x e h
      rcases hwk.cond_new x e h with h' | ⟨_, _, _, _, _, hQ, _⟩
      · exact Or.inl h'
      · exact hQ.elim
    case ok => exact hwk.ok hok1
    case bo => show sa.g.bo ≤ gb.bo; omega
    case frame =>
      intro x hx hq
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hnoK x hx hq]
      cases HoonMap.get (unpM sa.g) x <;> rfl
    case keep =>
      intro x b hb
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨⟨b.par, K x ++ b.body, b.fin⟩, ?_, rfl⟩
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case ent => intro q hq; cases hq
    case regs => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
    case nodup => show (lazyRegs (ofSure (Sure.bunt : Sure LS))).Nodup; rw [lazyRegs_bunt]; exact List.nodup_nil
    case ncond => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
  refine ⟨hpost, ?_⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA _ _ _ hS
  refine ⟨whole, ?_⟩
  cases fuel with
  | zero => simp [nommF] at hS
  | succ n =>
    show RunSpec.blur (Run w ⟨gb, sa.soft, sa.sofp⟩ ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (match nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n1 k) with
        | some (Tone.zero v) => RunSpec.K w sa (CGoalL.next laz ⟨[], tt⟩) v whole rs
        | x => x)
    have href : nommF libT (A 0) code (n + 1) w.trace subj (Nomm.n1 k) = some (Tone.zero k) := rfl
    rw [href]
    show RunSpec.blur (Run w ⟨gb, sa.soft, sa.sofp⟩ ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (Run w sa ⟨[], tt⟩ (about k tt laz whole ++ riders tt rs))
    have hsfb : softFree (⟨gb, sa.soft, sa.sofp⟩ : GenSf TM) = true := hsf
    rw [Run_softFree _ _ _ _ hsfb (hok.noLabel hsf), Run_softFree _ _ _ _ hsf (hok.noLabel hsf)]
    have hW' : WOld w sa (rs.map (·.1)) := ⟨hW.store, fun q hq => ⟨(hW.frames q hq).1, fun r hr =>
      ⟨((hW.frames q hq).2 r hr).1, fun l hl => ((hW.frames q hq).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩⟩
    have hRE := hN.ridersE_lt hok
    obtain ⟨hRl, hRA'⟩ := List.pairwise_cons.1 hRA
    -- the registers of the need, and those of the riders and the other frames
    have inLaz : ∀ q ∈ entries k laz whole, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs laz := by
      intro q hq x hx
      obtain ⟨q', hq', _, hs⟩ := entries_o hq
      exact mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩)
    have outS : ∀ t, ∀ e ∈ ridersS t rs, ∀ x ∈ flattenNeed e.sur.ned, x ∉ lazyRegs laz := by
      intro t e he x hx hl
      simp only [ridersS, List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact hRl r hr x hl (mem_lazyRegs.2 (Or.inl hx))
    have outE : ∀ e ∈ ridersE rs, ∀ x ∈ flattenNeed e.sur.ned, x ∉ lazyRegs laz := by
      intro e he x hx hl
      simp only [ridersE, List.mem_flatMap] at he
      obtain ⟨r, hr, he⟩ := he
      obtain ⟨q', hq', _, hs⟩ := entries_o he
      exact hRl r hr x hl (mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hs]; exact hx⟩))
    have outF : ∀ e ∈ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x ∉ lazyRegs laz := fun e he x hx =>
      ((hW.frames e he).2 x hx).2 laz (by simp)
    -- the requests at each block
    have fq'o : ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter
        (·.o == sa.g.bo) = ⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs := new_block_reqs hok w subj f rs hW' hN
    have fq'x : ∀ x, x ≠ sa.g.bo →
        ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == x) =
          (ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
      intro x hx
      rw [about_eq, entries_ofSure, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx),
        List.nil_append, List.filter_append, riders_at_other _ _ rs hx]
    have fqx : ∀ x, x ≠ tt → ((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == x) =
        (entries k laz whole).filter (·.o == x) ++ ((ridersE rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
      intro x hx
      rw [about_eq, List.cons_append, List.cons_append, filter_cons_ne (Ne.symm hx), List.filter_append,
        List.filter_append, riders_at_other _ _ rs hx, List.append_assoc]
    have fqt : ((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt) =
        ⟨tt, laz.sure, k, whole⟩ :: ((entries k laz whole).filter (·.o == tt) ++
          ((riders tt rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt))) := by
      rw [about_eq, List.cons_append, List.cons_append, filter_cons_eq (⟨tt, laz.sure, k, whole⟩ : Req),
        List.filter_append, List.filter_append, List.append_assoc]
    have hs_o : OpsSem sa.g.re (fun _ => True) (K sa.g.bo) [⟨sa.g.bo, laz.sure, k, whole⟩] := by
      rw [← fAo]; exact hsemK sa.g.bo
    have hs_x : ∀ x, x ≠ sa.g.bo →
        OpsSem sa.g.re (fun _ => True) (K x) ((entries k laz whole).filter (·.o == x)) := by
      intro x hx
      rw [← fA x hx]; exact hsemK x
    have httbo : tt ≠ sa.g.bo := Nat.ne_of_lt htlt
    -- the key equation at the target
    have hkey : fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt)) =
        (fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++ [⟨sa.g.bo, laz.sure, k, whole⟩])).bind
          (fun a1 => fills a1 (((ridersE rs).filter (·.o == tt) ++ w.frames.filter (·.o == tt)) ++
            (entries k laz whole).filter (·.o == tt))) := by
      rw [fqt]
      refine fills_mede_key w.store _ _ _ _ (ridersS tt rs) _ _ _ _ (fun m => fillReq_bunt m _ _ _) (fun _ => rfl)
        (fills_ridersS sa.g.bo tt rs) (fun m => fills_riders_at tt rs m hRA') ?_ ?_
      · intro q hq e he r hr hr'
        simp only [List.mem_singleton] at he
        subst he
        exact outS _ q hq r hr (mem_lazyRegs.2 (Or.inl hr'))
      · intro q hq e he r hr hr'
        have hin := inLaz e (List.mem_filter.1 he).1 r hr'
        rcases List.mem_append.1 hq with hq | hq
        · exact outS _ q hq r hr hin
        · rcases List.mem_append.1 hq with hq | hq
          · exact outE q (List.mem_filter.1 hq).1 r hr hin
          · exact outF q (List.mem_filter.1 hq).1 r hr hin
    refine congrArg (fun (z : Option (Tone × σ)) => RunSpec.blur (z.map (·.1))) ?_
    have hsucc : ∀ j ∈ Opt.getJmps bt.fin, j.there < sa.g.bo ∧ rank j.there < rank tt := by
      intro j hj
      exact htl.2 j.there (by rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
    have hreg : ∀ x b, (x < sa.g.bo ∧ rank x < rank tt) → HoonMap.get (unpM sa.g) x = some b →
        RegsBelow sa.g.re b ∧ ∀ j ∈ Opt.getJmps b.fin, j.there < sa.g.bo ∧ rank j.there < rank tt := by
      intro x b hx hb
      refine ⟨unpM_regs hok hb, fun j hj => ?_⟩
      have := (unpM_targets hok rank hrank hb).2 j.there (by
        rw [finTargets_getJmps]; exact List.mem_map_of_mem hj)
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩
    have hE : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → ∀ (st : σ) (tr : Trace) (a a' : Regs),
        Agree sa.g.re a a' →
        EntryRel w.O (A 0) sa.g.re (fun _ => True) (K x) st tr
          (fills a (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == x))) a'
          (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == x)) := by
      intro x hx st tr a a' hA
      have hxo : x ≠ sa.g.bo := Nat.ne_of_lt hx.1
      have hxt : x ≠ tt := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
      rw [fqx x hxt, fq'x x hxo]
      refine entryRel_of_sem (hs_x x hxo) w.O (A 0) st tr _ _ _ a a' (FRel.fills _ hA) (fun _ _ => trivial)
        (fills_swap _ _ a ?_)
      intro q hq e he r hr hr'
      have hin := inLaz q (List.mem_filter.1 hq).1 r hr
      rcases List.mem_append.1 he with he | he
      · exact outE e (List.mem_filter.1 he).1 r hr' hin
      · exact outF e (List.mem_filter.1 he).1 r hr' hin
    have hT1 : EntryRel w.O (A 0) sa.g.re (fun _ => True) (K sa.g.bo) w.st w.trace
        (fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++ [⟨sa.g.bo, laz.sure, k, whole⟩])) w.store
        (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == sa.g.bo)) := by
      rw [fq'o]
      exact entryRel_of_sem hs_o w.O (A 0) w.st w.trace _ _ _ w.store w.store (FRel.fills _ (Agree.refl _ _))
        (fun _ _ => trivial) rfl
    have app := runFrom_hop_prep (N := sa.g.re) (O := w.O) (scry := A 0) (bl := unpM sa.g) (bl' := unpM gb)
      (rq := (about k tt laz whole ++ riders tt rs) ++ w.frames)
      (rq' := (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames)
      (fun x => x < sa.g.bo ∧ rank x < rank tt) K sa.g.bo tt (K sa.g.bo) bt
      hget_new hbt hpar (by rw [hget_old tt httbo, hbt]; rfl) (unpM_regs hok hbt) hsucc
      (fun x hx => hget_old x (Nat.ne_of_lt hx.1)) hreg hE w.st w.store w.trace
    cases hX : fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++
        [⟨sa.g.bo, laz.sure, k, whole⟩]) with
    | none =>
      rw [hX] at hT1
      refine app none hT1 ?_
      show fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt)) = none
      rw [hkey, hX]; rfl
    | some a1 =>
      rw [hX] at hT1
      refine app (some a1) hT1 ?_
      show ∀ a1', Agree sa.g.re a1 a1' →
        EntryRel w.O (A 0) sa.g.re (fun _ => True) (K tt) w.st w.trace
          (fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt))) a1'
          (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == tt))
      intro a1' hA
      rw [fq'x tt httbo, hkey, hX]
      exact entryRel_of_sem (hs_x tt httbo) w.O (A 0) w.st w.trace _ _ _ a1 a1' (FRel.fills _ hA)
        (fun _ _ => trivial) rfl

/-- (RUN) for a run that is `+mede` in `CMS`, then the need `*sure` at the new block. -/
theorem mede_law (env : CallEnv) (code : Bell → Option Nomm) (k : Noun) (laz : Lazy LS) (th : Jmp)
    (f : CMS TM Nat) (hT : Twin f (medeL th k laz)) (sa sb : GenSf TM) (nex : NextL LS)
    (h : (f >>= fun o => (pure ⟨ofSure Sure.bunt, jmp0 o⟩ : CMS TM (NextL LS))) sa = some (nex, sb))
    (region : List Nat) :
    (softFree sb = true → softFree sa = true) ∧
    (softFree sb = true → StOK sa → GoalN sa laz th → StatPre sa (CGoalL.next laz th) region →
      PostN sa sb laz th region nex ∧ RunEqN env code (Nomm.n1 k) laz th sa sb nex) := by
  obtain ⟨o, s2, h1, h2⟩ := bind_some h
  have h2' : some ((⟨ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s2) = some (nex, sb) := h2
  cases h2'
  refine ⟨fun hsfb => hT.1 sa o sb h1 hsfb, fun hsfb hok hG _ => ?_⟩
  obtain ⟨hsfa, hs, hp, hm⟩ := hT.use h1 hsfb hok
  cases sb with
  | mk gb sfb spb =>
  have hs' : sfb = sa.soft := hs
  have hp' : spb = sa.sofp := hp
  subst hs'; subst hp'
  exact mede_next env code k laz th sa gb o hm hsfa hok hG region

/-- **(RUN) for `[%1 k]` toward a goal with a need, `mono` `|`.** -/
theorem one_next_S (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) : RunLawN env snd code sup (Nomm.n1 k) := by
  intro laz th region sa sb nex h
  simp only [runLCS2] at h
  exact mede_law env code k laz th _ (twin_medeL th k laz) sa sb nex h region

/-- (RUN) for `[%1 k]` toward a goal with a need, for `runLCX` over any call law and hint setting. -/
theorem one_next (env : CallEnv) (code : Bell → Option Nomm)
    (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
      Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (k : Noun) :
    RunLawNG (fun goal region => liftS (runLCX env call hint sup (Nomm.n1 k) goal region)) env code
      (Nomm.n1 k) := by
  intro laz th region sa sb nex h
  simp only [runLCX] at h
  rw [liftS_bind] at h
  exact mede_law env code k laz th _ (Twin.lift _) sa sb nex h region

/-- **(RUN) for `[%1 k]` toward a goal with a need, `mono` `&`.** -/
theorem one_next_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) : RunLawNH env snd code sup (Nomm.n1 k) :=
  one_next env code _ _ sup k

end Formalization.SkaModel.RunSpec
