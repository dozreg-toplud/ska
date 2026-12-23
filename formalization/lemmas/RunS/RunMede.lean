import lemmas.RunS.RunOne
import lemmas.RunS.RunBlkCelOps
import lemmas.RunS.RunOnceOps
import lemmas.RunS.RunPrep
import lemmas.RunS.RunLook
import lemmas.RunS.RunNext

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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

variable {Ev : Prop}

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-! ## 1. Steps that read `sofp.gen` -/

/-- The step `f` of `CMS` is the step `f0` of `CM` in a state where no block of `D` is a soft label: it leaves
`soft.gen` and `sofp.gen` as they were. -/
def Twin {α : Type} (D : Nat → Prop) (f : CMS TM α) (f0 : CM TM α) : Prop :=
  ∀ (s : GenSf TM) (a : α) (s' : GenSf TM), f s = some (a, s') → (∀ o, D o → HoonMap.get s.sofp o = none) →
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ f0 s.g = some (a, s'.g)

theorem Twin.mono {α : Type} {D D' : Nat → Prop} {f : CMS TM α} {f0 : CM TM α} (h : ∀ o, D' o → D o)
    (hT : Twin D' f f0) : Twin D f f0 :=
  fun s a s' hf hd => hT s a s' hf (fun o ho => hd o (h o ho))

theorem Twin.lift {α : Type} {D : Nat → Prop} (m : CM TM α) : Twin D (liftS m) m :=
  fun _ _ _ h _ => ⟨(liftS_soft h).1, liftS_sofp h, (liftS_soft h).2⟩

theorem Twin.bind {α β : Type} {D : Nat → Prop} {f : CMS TM α} {f0 : CM TM α} {k : α → CMS TM β}
    {k0 : α → CM TM β} (hf : Twin D f f0) (hk : ∀ a, Twin D (k a) (k0 a)) : Twin D (f >>= k) (f0 >>= k0) := by
  intro s b s' h hl
  obtain ⟨a, s1, h1, h2⟩ := bind_some h
  obtain ⟨hs0, hp0, hf0⟩ := hf s a s1 h1 hl
  obtain ⟨hs1, hp1, hk0⟩ := hk a s1 b s' h2 (fun o ho => by rw [hp0]; exact hl o ho)
  refine ⟨hs1.trans hs0, hp1.trans hp0, ?_⟩
  show (f0 s.g).bind (fun p => k0 p.1 p.2) = some (b, s'.g)
  rw [hf0]; exact hk0

theorem Twin.pure {α : Type} {D : Nat → Prop} (a : α) : Twin D (Pure.pure a) (Pure.pure a) := by
  intro s b s' h _
  have h' : some (a, s) = some (b, s') := h
  cases h'
  exact ⟨rfl, rfl, rfl⟩

theorem Twin.crash {α : Type} {D : Nat → Prop} : Twin D (crashS : CMS TM α) (fun _ => Option.none) :=
  fun _ _ _ h _ => by cases h

theorem Twin.get {α : Type} {D : Nat → Prop} {k : GenSf TM → CMS TM α} {k0 : Gen TM → CM TM α}
    (hk : ∀ s, Twin D (k s) (k0 s.g)) : Twin D (MonadState.get >>= k) (MonadState.get >>= k0) :=
  fun s a s' h hl => hk s s a s' h hl

/-- A step of unit type followed by `pure ()`. -/
theorem Twin.unit {D : Nat → Prop} {f : CMS TM Unit} {f0 : CM TM Unit} (hf : Twin D f f0) :
    Twin D (f >>= fun _ => (Pure.pure () : CMS TM Unit)) f0 := by
  intro s b s' h hl
  obtain ⟨a, s1, h1, h2⟩ := bind_some h
  have h' : some ((), s1) = some (b, s') := h2
  cases h'
  exact hf s a _ h1 hl

/-- A step that reads the soft label of a block of `D` goes on as for no label. -/
theorem Twin.sofp {α : Type} {D : Nat → Prop} (o : Nat) (hD : D o) {k : Option SoftPart → CMS TM α}
    {k0 : CM TM α} (h0 : Twin D (k Option.none) k0) : Twin D (sofpGet o >>= k) k0 := by
  intro s a s' h hl
  have h' : k (HoonMap.get s.sofp o) s = some (a, s') := h
  rw [hl o hD] at h'
  exact h0 s a s' h' hl

/-- The state after `+emit` of `[~ ~ %hop th]`. -/
def hopS (s : GenSf TM) (th : Jmp) : GenSf TM := emitS s ⟨[], [], Termin.hop th⟩

/-- `+emit`, then a step that is a twin where the new block and the blocks of `DL` are no soft labels: in a well
formed state the new block is no soft label. -/
theorem Twin.emit {α : Type} {DL : Nat → Prop} {b : Blob} {k : Nat → CMS TM α} {k0 : Nat → CM TM α}
    (hk : ∀ o, Twin (fun x => x = o ∨ DL x) (k o) (k0 o)) {s s' : GenSf TM} {a : α} (hok : StOK s)
    (h : (liftS (Comp.emit b) >>= k) s = some (a, s')) (hl : ∀ x, DL x → HoonMap.get s.sofp x = none) :
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ (Comp.emit b >>= k0) s.g = some (a, s'.g) := by
  obtain ⟨o1, s1, h1, h2⟩ := bind_some h
  obtain ⟨hs1, he⟩ := liftS_soft h1
  have hp1 := liftS_sofp h1
  rw [emit_eq s b hok.nodrop] at h1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
  obtain ⟨e1, e2, e3⟩ := hk _ _ a s' h2 (fun x hx => by
    rw [hp1]
    rcases hx with rfl | hx
    · exact hok.sofp_none (Nat.le_refl _)
    · exact hl x hx)
  refine ⟨e1.trans hs1, e2.trans hp1, ?_⟩
  show (Comp.emit b s.g).bind (fun p => k0 p.1 p.2) = some (a, s'.g)
  rw [he]; exact e3

theorem twin_crashNeed {D : Nat → Prop} (o : Nat) (hD : D o) (atom : Sum Nat Nat) (ned : Need) (x : Nat) :
    Twin D (crashNeedS o atom ned x) (crashNeed o atom ned) := by
  unfold crashNeedS
  refine Twin.sofp o hD ?_
  cases atom with
  | inr p => exact Twin.lift _
  | inl n =>
    unfold crashNeed
    exact Twin.bind (Twin.lift re) (fun r => Twin.lift _)

theorem twin_medeLoop {D : Nat → Prop} (o : Nat) (hD : D o) : ∀ (som : Noun) (ned : Need) (x : Nat),
    Twin D (medeLoopS o o false som ned x) (medeLoop o som ned)
  | som, Need.none, x => by simp only [medeLoopS, medeLoop]; exact Twin.pure ()
  | som, Need.this r, x => by simp only [medeLoopS, medeLoop]; exact Twin.lift _
  | som, Need.lax g r h t, x => by simp only [medeLoopS, medeLoop]; exact Twin.lift _
  | Noun.atom n, Need.pair p q, x => by simp only [medeLoopS, medeLoop]; exact twin_crashNeed _ hD _ _ _
  | Noun.cell a b, Need.pair p q, x => by
    simp only [medeLoopS, medeLoop]
    exact Twin.bind (twin_medeLoop o hD a p _) (fun _ => twin_medeLoop o hD b q _)
  | Noun.atom n, Need.both r h t, x => by simp only [medeLoopS, medeLoop]; exact twin_crashNeed _ hD _ _ _
  | Noun.cell a b, Need.both r h t, x => by
    simp only [medeLoopS, medeLoop]
    exact Twin.bind (Twin.lift _) (fun _ => Twin.bind (twin_medeLoop o hD a h _) (fun _ => twin_medeLoop o hD b t _))

theorem twin_walkEnts {D : Nat → Prop} {f : Nat → Sure LS → CMS TM Unit} {f0 : Nat → Sure LS → CM TM Unit}
    (hf : ∀ o s, D o → Twin D (f o s) (f0 o s)) :
    ∀ (es : List (LazyEnt LS)), (∀ e ∈ es, D e.o) → Twin D (walkEntsS f es) (walkEnts f0 es)
  | [], _ => by simp only [walkEntsS, walkEnts]; exact Twin.pure ()
  | e :: rest, h => by
    simp only [walkEntsS, walkEnts]
    exact Twin.bind (hf e.o e.sure (h e List.mem_cons_self))
      (fun _ => twin_walkEnts hf rest (fun e' he' => h e' (List.mem_cons_of_mem _ he')))

theorem twin_walkLazy {D : Nat → Prop} {f : Nat → Sure LS → CMS TM Unit} {f0 : Nat → Sure LS → CM TM Unit}
    (hf : ∀ o s, D o → Twin D (f o s) (f0 o s)) (o : Nat) (l : Lazy LS) (ho : D o) (hl : ∀ e ∈ l.ents, D e.o) :
    Twin D (walkLazyS f o l) (walkLazy f0 o l) := by
  unfold walkLazyS walkLazy
  exact Twin.bind (hf o l.sure ho) (fun _ => twin_walkEnts hf l.ents hl)

/-- The gate of `+mede` reading `sofp.gen` is the gate of `+mede` at a block that is no soft label. -/
theorem twin_medeGate {D : Nat → Prop} (som : Noun) (o : Nat) (sur : Sure LS) (hD : D o) :
    Twin D (medeGateS som o sur) (medeGate som o sur) := by
  unfold medeGateS medeGate
  refine Twin.sofp o hD ?_
  simp only [softLookA, Option.isSome_none, Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
  refine Twin.bind (Twin.lift _) (fun p => ?_)
  obtain ⟨ned, lop⟩ := p
  exact Twin.bind (Twin.lift _) (fun _ => Twin.unit (twin_medeLoop o hD som ned 1))

/-- **`+mede` reading `sofp.gen` is `+mede`** toward a need with no entry at a soft label: it leaves `soft.gen`
and `sofp.gen` as they were. -/
theorem twin_medeL (th : Jmp) (som : Noun) (laz : Lazy LS) {s s' : GenSf TM} {o : Nat} (hok : StOK s)
    (h : medeLS th som laz s = some (o, s')) (hl : NoSoftEnt s laz) :
    s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ medeL th som laz s.g = some (o, s'.g) := by
  unfold medeLS at h
  unfold medeL
  refine Twin.emit (DL := fun x => ∃ e ∈ laz.ents, e.o = x) (fun o1 => Twin.get (fun s2 => ?_)) hok h
    (fun x ⟨e, he, hx⟩ => hx ▸ hl e he)
  by_cases hd : s2.g.drop = true
  · simp only [hd, ↓reduceIte]; exact Twin.pure o1
  · simp only [hd, ↓reduceIte]
    exact Twin.bind (twin_walkLazy (fun o' sur ho => twin_medeGate som o' sur ho) o1 laz (Or.inl rfl)
      (fun e he => Or.inr ⟨e, he, rfl⟩)) (fun _ => Twin.pure o1)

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
  /-- (DEFS), since 2026-12-17 (finding F-M): an op of the walk defines a register that is no proxy, and is new
  or a register of a request of `L` -/
  dfs : ∀ x, ∀ p ∈ K x, ∀ d, Opt.aliasDst p = some d → HoonMap.get g'.cond d = none ∧ (g.re ≤ d ∨ d ∈ regsOf L)
  /-- (CEL), since 2026-12-23 (track W, for `BlkCel` of `RunBlkCel.lean`): the ops of the walk at a block are
  guarded among themselves (`OpsCel`), and the base of a new proxy is no proxy.  The first clause is asked only
  where the state has a block (`isSome`): `Prep` says nothing of `K` at a label with no block, so a gate could
  not prove it there from its `Prep` -/
  cel : (∀ x, (HoonMap.get g.blocks x).isSome = true → OpsCel (K x)) ∧
    ∀ k e, HoonMap.get g'.cond k = some e → HoonMap.get g.cond k = some e ∨ HoonMap.get g'.cond e.1 = none
  /-- (ONCE), since 2026-12-23 (track W, run two, for `RawOnceB` of `RunOnceB.lean`): the destinations of the
  ops of the walk are distinct inside a block, and across the blocks of the state (`OnceK` of
  `RunOnceOps.lean`).  That they are new or registers of the requests is (DEFS) -/
  once : (∀ x, (HoonMap.get g.blocks x).isSome = true → (opDsts (K x)).Nodup) ∧
    ∀ x y r, (HoonMap.get g.blocks x).isSome = true → (HoonMap.get g.blocks y).isSome = true →
      r ∈ opDsts (K x) → r ∈ opDsts (K y) → x = y

namespace Wk

variable {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g' : Gen TM} {L : List Req} {K : Nat → List Pole}

theorem re_le (w : Wk N P Q g g' L K) : g.re ≤ g'.re := w.prep.re_le
theorem drop (w : Wk N P Q g g' L K) : g'.drop = g.drop := by
  have := congrArg Gen.drop w.prep.rest; exact this
theorem tags (w : Wk N P Q g g' L K) : g'.tags = g.tags := by
  have := congrArg Gen.tags w.prep.rest; exact this
theorem bo (w : Wk N P Q g g' L K) : g'.bo = g.bo := by
  have := congrArg Gen.bo w.prep.rest; exact this

/-- (DEFS) of the ops of a walk as the open code has them. -/
theorem defsK (w : Wk N P Q g g' L K) : ∀ o, ∀ p ∈ (K o).map (renPole (unproxy g'.cond)), ∀ d,
    Opt.aliasDst p = some d → g.re ≤ d ∨ d ∈ regsOf L := by
  intro o p hp d hd
  obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
  have e : Opt.aliasDst (renPole (unproxy g'.cond) p0) = (Opt.aliasDst p0).map (unproxy g'.cond) := by
    cases p0 <;> rfl
  rw [e] at hd
  cases hd0 : Opt.aliasDst p0 with
  | none => rw [hd0] at hd; cases hd
  | some d0 =>
    rw [hd0] at hd
    simp only [Option.map_some, Option.some.injEq] at hd
    obtain ⟨a, b⟩ := w.dfs o p0 hp0 d0 hd0
    have : unproxy g'.cond d0 = d0 := by unfold unproxy; rw [a]
    rw [← hd, this]; exact b

end Wk

theorem Wk.none (N : Nat) (P : Regs → Prop) (Q : Nat → Prop) (g : Gen TM) : Wk N P Q g g [] (fun _ => []) :=
  ⟨Prep.refl g, fun _ _ => rfl, fun _ _ h => Or.inl h, fun _ p hp => (by cases hp), fun _ _ => rfl,
    fun _ => OpsSem.nil N P, fun _ p hp => (by cases hp), ⟨fun _ _ => opsCel_nil, fun _ _ h => Or.inl h⟩,
    OnceK.nil g⟩

/-- Two walks one after the other, over requests apart in their registers.  The registers of the requests of
the second walk are below `re-gen` of the first state (since 2026-12-23, for (ONCE): a new register of the first
walk is no register of a request of the second). -/
theorem Wk.append {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {g g1 g2 : Gen TM} {L1 L2 : List Req}
    {K1 K2 : Nat → List Pole} (h1 : Wk N P Q g g1 L1 K1) (h2 : Wk N P Q g1 g2 L2 K2)
    (hap : ∀ q ∈ L1, ∀ e ∈ L2, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed e.sur.ned)
    (hlt : ∀ r ∈ regsOf L2, r < g.re) :
    Wk N P Q g g2 (L1 ++ L2) (fun x => K2 x ++ K1 x) := by
  refine ⟨h1.prep.trans (h2.prep.recond g.cond), ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨fun x hx => (h2.cel.1 x (by
      have := h1.prep.blocks x
      cases hb : HoonMap.get g.blocks x with
      | none => rw [hb] at hx; cases hx
      | some b0 => rw [hb] at this; exact (congrArg Option.isSome this).trans rfl)).append (h1.cel.1 x hx),
      fun k e hk => ?_⟩,
    OnceK.append h1.once h2.once (fun x hx => h1.prep.isSome hx) (fun x y r hx hy => ?_)⟩
  rotate_left 5
  · intro x p hp d hd
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨a, b⟩ := h2.dfs x p hp d hd
      exact ⟨a, b.elim (fun h => Or.inl (Nat.le_trans h1.re_le h)) (fun h => Or.inr (mem_regsOf_right h))⟩
    · obtain ⟨a, b⟩ := h1.dfs x p hp d hd
      exact ⟨by rw [h2.cond_old d (h1.regs x p hp d (aliasDst_mem hd))]; exact a, b.imp id mem_regsOf_left⟩
  · rcases h2.cel.2 k e hk with h | h
    · rcases h1.cel.2 k e h with h' | h'
      · exact Or.inl h'
      · rcases h1.cond_new k e h with h'' | ⟨_, _, c, _⟩
        · exact Or.inl h''
        · exact Or.inr (by rw [h2.cond_old _ c]; exact h')
    · exact Or.inr h
  · obtain ⟨p2, hp2, hd2⟩ := List.mem_filterMap.1 hx
    obtain ⟨p1, hp1, hd1⟩ := List.mem_filterMap.1 hy
    have a := h1.regs y p1 hp1 r (aliasDst_mem hd1)
    rcases (h2.dfs x p2 hp2 r hd2).2 with b | b
    · omega
    · rcases (h1.dfs y p1 hp1 r hd1).2 with c | c
      · have := hlt r b; omega
      · simp only [regsOf, List.mem_flatMap] at b c
        obtain ⟨q, hq, hrq⟩ := c
        obtain ⟨e, he, hre⟩ := b
        exact hap q hq e he r hrq hre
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
    exact @OpsSem.append _ _ N P _ _ _ _ (h1.sem x) (h2.sem x)
      (fun q hq e he => hap q (List.mem_filter.1 hq).1 e (List.mem_filter.1 he).1)

/-- **No op of a walk goes in front of the block of a bond**, when no request is at one (the second half of
`NoPl`, for the clause `bpure` of `CallShape`; thirty-fifth Fable run). -/
theorem noPl2_of_nil {s : GenSf TM} {L : List Req} {K : Nat → List Pole}
    (hnil : ∀ x, L.filter (·.o == x) = [] → K x = [])
    (h : ∀ q ∈ L, HoonMap.get s.soft q.o = none) :
    ∀ o c, HoonMap.get s.soft o = some c → ∀ p ∈ K o, pureOp p = true := fun o c hc p hp => by
  rw [hnil o (filter_o_nil (fun q hq e => by have := h q hq; rw [e, hc] at this; cases this))] at hp
  cases hp

/-- No request about a need is at the block of a bond, when its block and its entries are at none. -/
theorem about_nb {s : GenSf TM} {laz : Lazy LS} {o : Nat} (ho : HoonMap.get s.soft o = none)
    (hE : ∀ q ∈ entries (A 0) laz whole, HoonMap.get s.soft q.o = none) (v : Noun) (f : Form) :
    ∀ q ∈ about v o laz f, HoonMap.get s.soft q.o = none := by
  intro q hq
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ho
  · obtain ⟨q', hq'', e, _⟩ := entries_o hq
    rw [← e]; exact hE q' hq''

/-- `StOK` of the state that a walk leaves. -/
theorem Wk.ok {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hok : StOK s) (hK0 : NoPl s K) :
    StOK ⟨g', s.soft, s.sofp⟩ := by
  have h := StOK_prep hok w.prep w.regs hK0
  refine ⟨h.nodrop, h.lab, h.acyc, h.defs, ?_, h.uses, h.sofp, h.tagl, h.dom.same (Nat.le_refl _) rfl rfl rfl rfl hok.soft.regs (fun r hr hn => by
      show HoonMap.get g'.cond r = Option.none
      cases hk : HoonMap.get g'.cond r with
      | none => rfl
      | some e =>
        rcases w.cond_new r e hk with h' | ⟨h', _⟩
        · have hn' : HoonMap.get s.g.cond r = Option.none := hn
          rw [hn'] at h'; cases h'
        · omega),
    h.soft.mono rfl rfl (Nat.le_refl _) (Nat.le_refl _) (fun _ ho => ho) (fun _ _ hn => hn)⟩
  intro k e hk
  rcases w.cond_new k e hk with h' | ⟨_, b, c, _⟩
  · exact ⟨Nat.lt_of_lt_of_le (hok.cond k e h').1 w.re_le, Nat.lt_of_lt_of_le (hok.cond k e h').2 w.re_le⟩
  · exact ⟨b, c⟩

/-- (BLK-CEL) after a law of the walk (track W, 2026-12-23): the ops are guarded (`cel`) and define no proxy
(`dfs`), a new proxy is a new register (`cond_old`) whose base is no proxy (`cel`). -/
theorem Wk.blkCel {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hok : StOK s) (h : BlkCel s)
    (eb : s'.g.blocks = g'.blocks) (ec : s'.g.cond = g'.cond) : BlkCel s' :=
  h.wk (fun o => by rw [eb]; exact w.prep.blocks o) w.cel.1
    (fun o p hp d hd => by rw [ec]; exact (w.dfs o p hp d hd).1) hok.defs hok.cond
    (fun k hk => by rw [ec]; exact w.cond_old k hk) (fun k e hk => by rw [ec] at hk ⊢; exact w.cel.2 k e hk)

/-- A label that holds a request of `L`, when the requests of `L` at it are not none. -/
theorem req_at {L : List Req} {o : Nat} (hf : L.filter (·.o == o) ≠ []) : ∃ q ∈ L, q.o = o := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ hf
  obtain ⟨hqL, hqo⟩ := List.mem_filter.1 hq
  exact ⟨q, hqL, by simpa using hqo⟩

/-- **(K) across a law of the walk.** -/
theorem Wk.celKeep {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (eb : s'.g.blocks = g'.blocks) : CelKeep s s' :=
  CelKeep.prep (K := K) (fun o => by rw [eb]; exact w.prep.blocks o) w.cel.1

/-- **(PAR-KEEP) across a law of the walk.** -/
theorem Wk.parKeep {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (eb : s'.g.blocks = g'.blocks) : ParKeep s s' :=
  ParKeep.prep (K := K) (fun o => by rw [eb]; exact w.prep.blocks o)

/-- **(M) across a law of the walk**, when the block of every request is guarded. -/
theorem Wk.monoC {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (w : Wk N P Q s.g g' L K) (hok : StOK s) (h : MonoC s)
    (eb : s'.g.blocks = g'.blocks) (ec : s'.g.cond = g'.cond) (hL : ∀ q ∈ L, CelLab s q.o) : MonoC s' := by
  refine h.prep (K := K) (fun o b r hb hr hn => ?_) (fun o => by rw [eb]; exact w.prep.blocks o) fun o b hb => ?_
  · rw [ec, w.cond_old r (hok.uses o b hb r (List.mem_append_left _ hr))]
    exact hn
  · by_cases hf : L.filter (·.o == o) = []
    · exact Or.inl (w.nil o hf)
    · obtain ⟨q, hqL, hqo⟩ := req_at hf
      have hc := hL q hqL
      rw [hqo] at hc
      exact Or.inr ⟨w.cel.1 o (by rw [hb]; rfl), hc b hb⟩

/-- (G) pays the requests of a walk about a noun: at the block `o` and at the entries of the need. -/
theorem celLab_about {s : GenSf TM} {laz : Lazy LS} (hE : ∀ q ∈ entries (A 0) laz whole, CelLab s q.o)
    (k : Noun) {o : Nat} (ho : CelLab s o) (f : Form) : ∀ q ∈ about k o laz f, CelLab s q.o := by
  intro q hq
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ho
  · obtain ⟨q', hq', e, _⟩ := entries_o hq
    rw [← e]; exact hE q' hq'

/-- (ONCE) of the goal: no block of the state defines a register of the goal's need (run 47, what the sites
of the field `once` of `BlkShape` read). -/
theorem GoalN.defFresh {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (G : GoalN s laz th) : DefFresh s (lazyRegs laz) :=
  DefFresh.of_noDef fun r hr => ⟨G.once r hr, G.ncond r hr⟩

/-- The requests of a walk about a noun, behind a block without ops and parameters (the hop block). -/
theorem defFresh_about_emit {s : GenSf TM} {laz : Lazy LS} (h : DefFresh s (lazyRegs laz)) (k : Noun) (o : Nat)
    (f : Form) (fin : Termin) : DefFresh (emitS s ⟨[], [], fin⟩) (regsOf (about k o laz f)) := by
  rw [regsOf_about]
  exact h.emitS (fun r _ hm => by simp [Opt.blockDefs] at hm)

/-- The requests of a walk about a noun. -/
theorem defFresh_about {s : GenSf TM} {laz : Lazy LS} (h : DefFresh s (lazyRegs laz)) (k : Noun) (o : Nat)
    (f : Form) : DefFresh s (regsOf (about k o laz f)) := by
  rw [regsOf_about]; exact h

/-- (BLK-SHAPE) after a law of the walk.  Since 2026-12-23 (run 46, the field `monoC`): the block of every
request is guarded (`hL`: (G) of the goal), and the state behind has no soft call open only if the state before
has none (`es`; by default the two have the same `soft.gen`).  Since run 47 (the field `once`): no block of the
state defines a register of the requests (`hfr`: (ONCE) of the goal). -/
theorem BlkShape.wk {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {g' : Gen TM} {L : List Req}
    {K : Nat → List Pole} (h : BlkShape s) (hok : StOK s) (w : Wk N P Q s.g g' L K)
    (eb : s'.g.blocks = g'.blocks) (ec : s'.g.cond = g'.cond) (hL : ∀ q ∈ L, CelLab s q.o)
    (hfr : DefFresh s (regsOf L))
    (es : (∀ t, HoonMap.get s'.soft t = none) → ∀ t, HoonMap.get s.soft t = none := by exact fun h => h) :
    BlkShape s' :=
  h.prepB w.prep eb (w.blkCel hok h.cel eb ec) (fun hs => w.monoC hok (h.monoC (es hs)) eb ec hL)
    (h.once.ofWalk hok w.prep eb (fun x p hp d hd => (w.dfs x p hp d hd).2) w.once hfr)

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

/-- The registers of the later requests are below `re-gen`: what `Wk.append` asks since (ONCE). -/
theorem WalkPre.below_right {N : Nat} {g : Gen TM} {L1 L2 : List Req} (h : WalkPre N g (L1 ++ L2)) :
    ∀ r ∈ regsOf L2, r < g.re :=
  fun r hr => Nat.lt_of_lt_of_le (h.lt r (mem_regsOf_right hr)) h.re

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
      w1.append w2 hw2.apart hw2.below_right⟩, hJ2⟩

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
    w1.append w2 hw2.apart hw2.below_right⟩, hJ2⟩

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
  have hF : FrontCel g g' := ((FrontCel.ofBlocks (by rw [hg1])).trans
    (frontCel_addOps h2 (OpsCel.of_noSplit (sureRequireLook_noSplit h1)))).trans (medeLoop_front o k ned' g2 g' h3)
  -- (ONCE), track W: the ops of the looks, then the immediates of the loop
  have hO := frontO_look h1 hnd (fun r hr => Nat.lt_of_lt_of_le (hw.lt r (hin r hr)) hw.re) h2 rfl
    (Nat.le_refl _) hre3 (medeLoop_once o k ned' g2 g' h3 hnd' (fun x hx => by
      rcases hreg' x hx with h' | h'
      · have := hw.lt x (hin x h'); have := hw.re; omega
      · omega)).1
  refine ⟨whole, at1 o (K ++ lop), rfl, by rw [hg']; exact hP2, fun _ _ => by rw [hc],
    fun _ _ h => Or.inl (by rw [hc] at h; exact h), ?_, ?_, ?_, ?_,
    ⟨hF.opsCel hP2 rfl, fun _ _ h => Or.inl (by rw [hc] at h; exact h)⟩, (hO.once hP2 rfl).1⟩
  rotate_left 3
  · intro x p hp d hd
    have hp' : p ∈ K ++ lop := by
      unfold at1 at hp
      split at hp
      · exact hp
      · cases hp
    rcases hreg p hp' d (aliasDst_mem hd) with h' | h'
    · exact ⟨by rw [hc]; exact hw.nc d (hin d h'), Or.inr (hin d h')⟩
    · exact ⟨by rw [hc]; exact hnone d h'.1, Or.inl h'.1⟩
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

/-- **The leaf of the gate of `+mede` at a block** (the pass of (HOME), thirty-eighth run): the ops of the looks
and of the constant go in front of the block of the entry, which is a home block of no open call; they name
registers of the entry's need, which are in no family and no proxies, and new registers. -/
theorem medeGate_leaf (k : Noun) : GateLeaf (medeGate k) (fun _ => False) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  intro o sur s g' h hok hH ⟨hob, hnh, hreg, hnd⟩ _
  unfold medeGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  obtain ⟨u, g2, h2, h3⟩ := bindC_some h
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, _⟩ := sureRequireLook_sem sur s.g g1 ned' lop h1 hnd
    (fun r hr => (hreg r hr).1)
  have hd1 : g1.drop = false := by rw [hg1]; exact hok.nodrop
  have hP1 := prep_addOps g1 g2 o lop hd1 h2
  have hd2 : g2.drop = false := by rw [hP1.rest]; exact hd1
  obtain ⟨K, hP, hKr, _⟩ := medeLoop_sem o k ned' g2 g' h3 hd2 hnd'
  have hPre : Prep (fun _ => []) s.g g1 := by rw [hg1]; exact Prep.re s.g _ hre1
  have hre2 : g1.re ≤ g2.re := hP1.re_le
  have hre3 : g2.re ≤ g'.re := hP.re_le
  have hP2 : Prep (at1 o (K ++ lop)) s.g g' := ((hPre.trans hP1).trans hP).of_eq (fun x => by
    simp only [at1]; split <;> simp)
  have hrg : ∀ p ∈ K ++ lop, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g'.re) := by
    intro p hp x hx
    rcases List.mem_append.1 hp with hp | hp
    · rcases hKr p hp x hx with h | ⟨h, h'⟩
      · rcases hreg' x h with h | ⟨a, b⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, by omega⟩
      · exact Or.inr ⟨by omega, h'⟩
    · rcases hlreg p hp x hx with h | ⟨a, b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, by omega⟩
  have hat : ∀ y, ∀ p ∈ at1 o (K ++ lop) y, ∀ x ∈ Opt.poleRegs p,
      x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g'.re) := by
    intro y p hp x hx
    simp only [at1] at hp
    split at hp
    · exact hrg p hp x hx
    · cases hp
  have hc : g'.cond = s.g.cond := by rw [hP2.rest]
  have hbo : g'.bo = s.g.bo := by rw [hP2.rest]
  have hsoft : HoonMap.get s.soft o = none := by
    cases e : HoonMap.get s.soft o with
    | none => rfl
    | some c => exact absurd (Or.inl rfl) (hnh o c e)
  have hbond : ∀ o' c, HoonMap.get s.soft o' = some c → at1 o (K ++ lop) o' = [] := fun o' c hc' => by
    simp only [at1]
    rw [if_neg (fun e => by rw [e, hsoft] at hc'; cases hc')]
  have hok' : StOK ⟨g', s.soft, s.sofp⟩ := StOK_prep hok hP2
    (fun y p hp x hx => (hat y p hp x hx).elim (fun h => Nat.lt_of_lt_of_le (hreg x h).1 hP2.re_le) (fun h => h.2))
    (NoPl.at1 hsoft (fun o' c hc' => ⟨fun e => hnh o' c hc' (Or.inr (Or.inl e.symm)),
      fun e => hnh o' c hc' (Or.inr (Or.inr (Or.inr e.symm)))⟩))
  have hunp := unpM_prep hP2 (fun y p hp x hx =>
    (hat y p hp x hx).elim (fun h => (hreg x h).2.1) (fun h => cond_none_of_ge hok h.1))
  obtain ⟨a, b⟩ := hH.prep hok (sb := ⟨g', s.soft, s.sofp⟩) rfl hc hunp
    (fun y p hp x hx => (hat y p hp x hx).elim (fun h => (hreg x h).2.2) (fun h => NoFam.of_ge hok h.1)) hbond
  refine ⟨hok', a, b, FamKeep.same rfl (fun o' c hc' => ?_), hP2.re_le, Nat.le_of_eq hbo.symm,
    fun k _ => by rw [hc]⟩
  rw [hunp o', hbond o' c hc']
  cases HoonMap.get (unpM s.g) o' <;> rfl

/-- **The leaf of the gate of `+mede` at a block for (QUIET)**: the ops go in front of the block of the entry and
name registers of the entry's need and new registers (the text of `medeGate_leaf` without the families). -/
theorem medeGate_quiet (k : Noun) : GateQLeaf (medeGate k) (fun _ => False) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  intro o sur s g' h hok ⟨hob, hnh, hreg, hnd⟩ _
  unfold medeGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  obtain ⟨u, g2, h2, h3⟩ := bindC_some h
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, _⟩ := sureRequireLook_sem sur s.g g1 ned' lop h1 hnd
    (fun r hr => (hreg r hr).1)
  have hd1 : g1.drop = false := by rw [hg1]; exact hok.nodrop
  have hP1 := prep_addOps g1 g2 o lop hd1 h2
  have hd2 : g2.drop = false := by rw [hP1.rest]; exact hd1
  obtain ⟨K, hP, hKr, _⟩ := medeLoop_sem o k ned' g2 g' h3 hd2 hnd'
  have hPre : Prep (fun _ => []) s.g g1 := by rw [hg1]; exact Prep.re s.g _ hre1
  have hre2 : g1.re ≤ g2.re := hP1.re_le
  have hre3 : g2.re ≤ g'.re := hP.re_le
  have hP2 : Prep (at1 o (K ++ lop)) s.g g' := ((hPre.trans hP1).trans hP).of_eq (fun x => by
    simp only [at1]; split <;> simp)
  have hrg : ∀ p ∈ K ++ lop, ∀ x ∈ Opt.poleRegs p, x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g'.re) := by
    intro p hp x hx
    rcases List.mem_append.1 hp with hp | hp
    · rcases hKr p hp x hx with h | ⟨h, h'⟩
      · rcases hreg' x h with h | ⟨a, b⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, by omega⟩
      · exact Or.inr ⟨by omega, h'⟩
    · rcases hlreg p hp x hx with h | ⟨a, b⟩
      · exact Or.inl h
      · exact Or.inr ⟨a, by omega⟩
  have hat : ∀ y, ∀ p ∈ at1 o (K ++ lop) y, ∀ x ∈ Opt.poleRegs p,
      x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < g'.re) := by
    intro y p hp x hx
    simp only [at1] at hp
    split at hp
    · exact hrg p hp x hx
    · cases hp
  have hc : g'.cond = s.g.cond := by rw [hP2.rest]
  have hbo : g'.bo = s.g.bo := by rw [hP2.rest]
  have hsoft : HoonMap.get s.soft o = none := by
    cases e : HoonMap.get s.soft o with
    | none => rfl
    | some c => exact absurd (Or.inl rfl) (hnh o c e)
  have hok' : StOK ⟨g', s.soft, s.sofp⟩ := StOK_prep hok hP2
    (fun y p hp x hx => (hat y p hp x hx).elim (fun h => Nat.lt_of_lt_of_le (hreg x h).1 hP2.re_le) (fun h => h.2))
    (NoPl.at1 hsoft (fun o' c hc' => ⟨fun e => hnh o' c hc' (Or.inr (Or.inl e.symm)),
      fun e => hnh o' c hc' (Or.inr (Or.inr (Or.inr e.symm)))⟩))
  have hunp := unpM_prep hP2 (fun y p hp x hx =>
    (hat y p hp x hx).elim (fun h => (hreg x h).2) (fun h => cond_none_of_ge hok h.1))
  exact ⟨hok', hP2.re_le, Nat.le_of_eq hbo.symm, fun k _ => by rw [hc],
    fun ep x hx hP _ _ hq => hq.prep hok (sb := ⟨g', s.soft, s.sofp⟩) rfl hc hunp
      (fun y p hp hm => (hat y p hp x hm).elim (fun h => hP (Or.inl h)) (fun h => by omega))⟩

/-! ## 4. The case -/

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

/-- **(RUN) for `[%1 k]` toward `[%next laz th]`: the law of `+mede`**, whatever soft calls are open, toward a
need with no entry at a soft label. -/
theorem mede_next (env : CallEnv) (code : Bell → Option Nomm) (k : Noun) (laz : Lazy LS) (th : Jmp)
    (sa : GenSf TM) (gb : Gen TM) (o : Nat) (hm : medeL th k laz sa.g = some (o, gb))
    (hok : StOK sa) (hG : GoalN sa laz th) (hns : NoSoftEnt sa laz) (region : List Nat) :
    PostN sa ⟨gb, sa.soft, sa.sofp⟩ laz th region ⟨ofSure Sure.bunt, jmp0 o⟩ ∧
      RunEqNA ans gul env code sup (Nomm.n1 k) laz th sa ⟨gb, sa.soft, sa.sofp⟩ ⟨ofSure Sure.bunt, jmp0 o⟩ := by
  cases th with
  | mk targs tt =>
  have hta : targs = [] := hG.th_args
  subst hta
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have htl := unpM_targets hok rank hrank hbt
  have htlt : tt < sa.g.bo := htl.1
  have hok1 : StOK (hopS sa ⟨[], tt⟩) := StOK_emit hok _
    (by intro t ht; simp [finTargets] at ht; subst ht; exact htlt)
    (by simp [Opt.blockDefs]) (by simp [Opt.finRegs, Opt.jmpRegs])
    (by intro t ht; simp [finTargets] at ht; subst ht; exact hG.th_soft)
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
  have hlt_o : ∀ q ∈ entries (A 0) laz whole, q.o < sa.g.bo := fun q hq => EntAt.lt hok (hG.ent q hq)
  -- no entry of the need is at the block of a bond
  have hnb : ∀ q ∈ entries (A 0) laz whole, HoonMap.get sa.soft q.o = none := by
    intro q hq
    rcases hG.ent q hq with ⟨_, h⟩ | h
    · exact h
    · rw [hns.entries hq] at h; cases h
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
    refine ⟨⟨⟨?ok, ?bo, hre, ?frame, fun _ _ h => h, fun _ _ _ => rfl, fun _ _ _ => rfl,
      fun x hx => hwk.cond_old x hx, ?keep, ?front, rfl, Or.inl (Nat.le_refl _), ⟨_, hget_new, rfl⟩, ?ent, EntReg.ofSure _ _ _,
      hok.soft_none (Nat.le_refl _), ?regs, ?nodup,
      ?ncond, ?cond, ?tags, ?enttag, (fun _ _ hb => by obtain ⟨q, hq, _⟩ := hb; cases hq), rfl, ⟨trivial, fun q hq => by cases hq⟩, ⟨trivial, fun e he => by cases he⟩, keysOK_ofSure _,
      fun q hq => (by cases hq), ReqOld.of_eq (fun _ _ => rfl), fun _ _ => rfl,
      (Defs.emit hok (R := fun x => x ∈ lazyRegs laz) ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (by simp [Opt.blockDefs])).trans
        (Defs.prepU (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl K hunp (fun x p hp d hd => by
          rw [hKdef] at hp
          have := hwk.defsK x p hp d hd
          rw [hregs] at this; exact this)) (Nat.le_refl _) (fun _ _ h => h),
      Once.bunt _, OwnP.ofAll hok (OwnAll.sameF rfl ?bfr) (fun _ => rfl) (fun q hq => by cases hq), fun _ hT _ _ => hT.n _ _ _ _ _⟩,
      (Jmps.emit sa (T := fun t => t = tt) ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (fun t ht => by
        simp [finTargets] at ht; exact Or.inr ht)).trans (T' := NoT)
        (Jmps.prepU (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl K hunp) (Nat.le_succ _)
        (fun _ _ h => h.elim),
      fun h => (h.emit ⟨[], [], Termin.hop ⟨[], tt⟩⟩ (fun hm => by
        have e : sa.g.bo = tt := List.mem_singleton.1 hm; omega)).prepU
        (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl K hunp,
      fun _ => EJ.hopPrep (s' := ⟨gb, sa.soft, sa.sofp⟩) hok ⟨[], tt⟩ htlt rfl K hunp,
      fun hs => BornP.same hs (by rfl) _, fun h => ChainN.ofSame h rfl, fun h => (h.emitHop hok.toLab [] rfl htlt (par_nil_of_unp ⟨bt, hbt, hpar⟩) hG.cel.thC).wk hok1 hwk rfl rfl (celLab_about (fun q hq => (hG.cel.entC q hq).emitS_old (hlt_o q hq) _) k (CelLab.emitS_new sa opsCel_nil) whole) (defFresh_about_emit hG.defFresh k _ whole _), (CelKeep.emitS sa _).trans (hwk.celKeep rfl) (Nat.le_succ _), (ParKeep.emitS sa _).trans (hwk.parKeep rfl) (Nat.le_succ _), CelG.ofSure _ (hwk.celKeep (s := hopS sa ⟨[], tt⟩) (s' := ⟨gb, sa.soft, sa.sofp⟩) rfl sa.g.bo (Nat.lt_succ_self _) (CelLab.emitS_new sa opsCel_nil))⟩, ?fam, ?names⟩
    case names =>
      -- the pass of (NAMES): the hop block names no register; the walk of the gate at blocks
      intro x ep hx hr hep he hq
      have q0 : Quiet (hopS sa ⟨[], tt⟩) ep x := hq.emit hok hep _ (by
        simp [renBlob, renFin, renJmp, Opt.finRegs, Opt.jmpRegs])
      have W := WalkQ.lazy (medeGate_quiet k) hok1 hw (fun _ hf => hf.elim)
        ⟨Nat.lt_succ_self _, Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _)),
          fun y hy => ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩,
          lazyRegs_nodup_sure hG.nodup⟩
        (fun e he' => by
          have h0 := hG.entPre0 hok he' (hns e he')
          exact ⟨Nat.lt_succ_of_lt h0.1, h0.2.1, h0.2.2.1, h0.2.2.2⟩)
      exact W.quiet ep x hx (fun h => h.elim hr (fun hf => hf)) (Nat.lt_succ_of_lt hep)
        (fun h => h.elim (fun e => by omega) (fun ⟨e, he', e2⟩ =>
          he ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he', rfl⟩, e2⟩)) q0
    case fam =>
      -- the pass of (HOME): the hop block names no register; the walk of the gate at blocks
      rintro ⟨hH, hGF, hPF⟩
      have G0 : GateFam sa (hopS sa ⟨[], tt⟩).g := GateFam.emit hH hok _ hok1 (fun x hx => by
        simp [Opt.finRegs, Opt.jmpRegs] at hx)
      have G1 : GateFam (hopS sa ⟨[], tt⟩) gb :=
        GateFam.lazy (medeGate_leaf k) hok1 G0.home hw (fun _ hf => hf.elim)
          ⟨Nat.lt_succ_self _, Own.noHome ((Own.of_ge hok (Nat.le_refl _)).same rfl) (hok.soft_none (Nat.le_refl _)),
            fun y hy => (hG.sureReg hGF y hy).next G0, lazyRegs_nodup_sure hG.nodup⟩
          (fun e he => (hG.entPre hok hGF he (hns e he)).next G0)
      exact ⟨FamG.ofSureFree G1.home (fun x hx => by cases hx), G0.fr.trans G1.fr G0.re_le⟩
    case tags =>
      intro o _
      show HoonMap.get gb.tags o = _
      rw [hwk.tags]; rfl
    case enttag => intro q hq; cases hq
    case cond =>
      intro x e h
      rcases hwk.cond_new x e h with h' | ⟨_, _, _, _, _, hQ, _⟩
      · exact Or.inl h'
      · exact hQ.elim
    case ok => exact hwk.ok hok1 ⟨fun o c hc => ⟨hwk.nil _ (by
      have hlt : c.plain < sa.g.bo := hok.plain_lt (o := o) hc
      rw [fA _ (Nat.ne_of_lt hlt)]
      exact filter_o_nil (fun q hq' => by
        obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
        rw [← ho]; exact (hG.own.ent q' hq'' o c hc).2.1)), hwk.nil _ (by
      have hlt : c.last < sa.g.bo := hok.last_lt (o := o) hc
      rw [fA _ (Nat.ne_of_lt hlt)]
      exact filter_o_nil (fun q hq' => by
        obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
        rw [← ho]; exact (hG.own.ent q' hq'' o c hc).1))⟩, fun o c hc p hp => (by
      have hc' : HoonMap.get sa.soft o = some c := hc
      have hlt : o < sa.g.bo := Nat.lt_of_not_le (fun h => by rw [hok.soft_none h] at hc'; cases hc')
      have e : K0 o = [] := hwk.nil _ (by
        rw [fA _ (Nat.ne_of_lt hlt)]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; intro e
          have := EntAt.soft_none hok (hG.ent q' hq'')
          rw [e, hc'] at this; cases this))
      rw [e] at hp; cases hp)⟩
    case bo => show sa.g.bo ≤ gb.bo; omega
    case frame =>
      intro x hx _ hq _
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hnoK x hx hq]
      cases HoonMap.get (unpM sa.g) x <;> rfl
    case bfr =>
      intro x c hc
      have hx := hok.key_lt hc
      have hq : ∀ q ∈ entries (A 0) laz whole, q.o ≠ x := fun q hq e => by
        have := (hG.ent q hq).soft_none hok
        rw [e, hc] at this; cases this
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hnoK x hx hq]
      cases HoonMap.get (unpM sa.g) x <;> rfl
    case keep =>
      intro x b hb
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨⟨b.par, K x ++ b.body, b.fin⟩, ?_, rfl⟩
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case front =>
      intro x b _ hb _
      have hx := (unpM_targets hok rank hrank hb).1
      refine ⟨K x, ?_⟩
      show HoonMap.get (unpM gb) x = _
      rw [hget_old x (Nat.ne_of_lt hx), hb]; rfl
    case ent => intro q hq; cases hq
    case regs => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
    case nodup => show (lazyRegs (ofSure (Sure.bunt : Sure LS))).Nodup; rw [lazyRegs_bunt]; exact List.nodup_nil
    case ncond => intro r hr; rw [lazyRegs_bunt] at hr; cases hr
  refine ⟨hpost, ?_⟩
  -- (RUN)
  intro σ w subj rs fuel f hW hN hRA _ _ _ _ hS
  refine ⟨whole, ?_⟩
  cases fuel with
  | zero => simp [nommF, nommA] at hS
  | succ n =>
    show RunSpec.blur (RunS (gul := gul) w ⟨gb, sa.soft, sa.sofp⟩ ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (match nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) with
        | some (Tone.zero v) => RunSpec.KS (gul := gul) w sa (CGoalL.next laz ⟨[], tt⟩) v whole rs
        | x => x)
    have href : nommA libT gul ans (n + 1) w.trace subj (Nomm.n1 k) = some (Tone.zero k) := rfl
    rw [href]
    show RunSpec.blur (RunS (gul := gul) w ⟨gb, sa.soft, sa.sofp⟩ ⟨[], sa.g.bo⟩
        (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs)) =
      RunSpec.blur (RunS (gul := gul) w sa ⟨[], tt⟩ (about k tt laz whole ++ riders tt rs))
    rw [RunS_eq, RunS_eq]
    have hW' : WOld w sa (rs.map (·.1)) := ⟨hW.store, fun q hq => ⟨(hW.frames q hq).1, fun r hr =>
      ⟨((hW.frames q hq).2 r hr).1, fun l hl => ((hW.frames q hq).2 r hr).2 l (List.mem_cons_of_mem _ hl)⟩⟩, by wold_good⟩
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
        EntryRel w.O gul sa.g.re (fun _ => True) (K x) st tr
          (fills a (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == x))) a'
          (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == x)) := by
      intro x hx st tr a a' hA
      have hxo : x ≠ sa.g.bo := Nat.ne_of_lt hx.1
      have hxt : x ≠ tt := fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2
      rw [fqx x hxt, fq'x x hxo]
      refine entryRel_of_sem (hs_x x hxo) w.O gul st tr _ _ _ a a' (FRel.fills _ hA) (fun _ _ => trivial)
        (fills_swap _ _ a ?_)
      intro q hq e he r hr hr'
      have hin := inLaz q (List.mem_filter.1 hq).1 r hr
      rcases List.mem_append.1 he with he | he
      · exact outE e (List.mem_filter.1 he).1 r hr' hin
      · exact outF e (List.mem_filter.1 he).1 r hr' hin
    have hT1 : EntryRel w.O gul sa.g.re (fun _ => True) (K sa.g.bo) w.st w.trace
        (fills w.store ((⟨sa.g.bo, Sure.bunt, subj, f⟩ :: ridersS sa.g.bo rs) ++ [⟨sa.g.bo, laz.sure, k, whole⟩])) w.store
        (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == sa.g.bo)) := by
      rw [fq'o]
      exact entryRel_of_sem hs_o w.O gul w.st w.trace _ _ _ w.store w.store (FRel.fills _ (Agree.refl _ _))
        (fun _ _ => trivial) rfl
    -- the requests at soft labels are those of the riders and of the other frames, on both sides
    have htno : HoonMap.get sa.sofp tt = none := hok.not_label (by rw [hbt]; rfl)
    have hlab' : labs sa ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames) =
        labs sa (ridersE rs) ++ labs sa w.frames := by
      rw [labs_append, labs_append, labs_riders (hok.sofp_none (Nat.le_refl _)) rs,
        labs_nil_of (fun q hq => by
          rw [about_eq, entries_ofSure, List.mem_singleton] at hq
          rw [hq]; exact hok.sofp_none (Nat.le_refl _)), List.nil_append]
    have hlab : labs sa ((about k tt laz whole ++ riders tt rs) ++ w.frames) =
        labs sa (ridersE rs) ++ labs sa w.frames := by
      rw [labs_append, labs_append, labs_riders htno rs,
        labs_nil_of (fun q hq => by
          rw [about_eq] at hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact htno
          · exact hns.entries hq), List.nil_append]
    have hregL : ∀ q ∈ labs sa ((about k tt laz whole ++ riders tt rs) ++ w.frames),
        ∀ r ∈ flattenNeed q.sur.ned, r < sa.g.re := by
      intro q hq r hr
      rw [hlab] at hq
      rcases List.mem_append.1 hq with hq | hq
      · have hq' := (List.mem_filter.1 hq).1
        simp only [ridersE, List.mem_flatMap] at hq'
        obtain ⟨rd, hrd, he⟩ := hq'
        obtain ⟨q', hq'', _, hs⟩ := entries_o he
        exact (hN rd.1 (List.mem_map.2 ⟨rd, hrd, rfl⟩)).1 r (mem_lazyRegs.2 (Or.inr ⟨q', hq'', by rw [hs]; exact hr⟩))
      · exact ((hW.frames q (List.mem_filter.1 hq).1).2 r hr).1
    have hXC : ∀ x, (x < sa.g.bo ∧ rank x < rank tt) → HookOK sa.g.re (fun _ => True)
        (fun x => x < sa.g.bo ∧ rank x < rank tt) K
        (softX w.O gul sa ((about k tt laz whole ++ riders tt rs) ++ w.frames))
        (softX w.O gul ⟨gb, sa.soft, sa.sofp⟩
          ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames)) x := fun x hx =>
      hookOK_of (s' := ⟨gb, sa.soft, sa.sofp⟩) hok (Nat.le_refl _) (Stable.true _) _ K w.O gul (fun _ _ => rfl)
        (fun y hy => hwk.cond_old y hy)
        (fun y e hy he => hnoK y hy.1 (fun q hq hqy => by rw [← hqy, hnb q hq] at he; cases he))
        (fun y e _ _ => (pend_sofp (s' := ⟨gb, sa.soft, sa.sofp⟩) (s := sa) rfl _ _).trans
          (pend_of_labs (hlab'.trans hlab.symm) _)) hregL
        (fun y e hy he hk => ⟨hok.soft.out y e he hk, Nat.lt_trans (hrankS y e he hk) hy.2⟩) x hx
    have app := runSoft_hop_prep (N := sa.g.re) (O := w.O) (scry := gul) (bl := unpM sa.g) (bl' := unpM gb)
      (X := softX w.O gul sa ((about k tt laz whole ++ riders tt rs) ++ w.frames))
      (X' := softX w.O gul ⟨gb, sa.soft, sa.sofp⟩
        ((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames))
      (rq := (about k tt laz whole ++ riders tt rs) ++ w.frames)
      (rq' := (about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames)
      (fun x => x < sa.g.bo ∧ rank x < rank tt) K sa.g.bo tt (K sa.g.bo) bt
      hget_new (softX_inert (hok.soft_none (Nat.le_refl _))) hbt hpar (by rw [hget_old tt httbo, hbt]; rfl)
      (unpM_regs hok hbt) ⟨softX_inert hG.th_soft, softX_inert hG.th_soft⟩ hsucc
      (fun x hx => hget_old x (Nat.ne_of_lt hx.1)) hreg hE hXC w.st w.store w.trace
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
        EntryRel w.O gul sa.g.re (fun _ => True) (K tt) w.st w.trace
          (fills w.store (((about k tt laz whole ++ riders tt rs) ++ w.frames).filter (·.o == tt))) a1'
          (((about subj sa.g.bo (ofSure Sure.bunt) f ++ riders sa.g.bo rs) ++ w.frames).filter (·.o == tt))
      intro a1' hA
      rw [fq'x tt httbo, hkey, hX]
      exact entryRel_of_sem (hs_x tt httbo) w.O gul w.st w.trace _ _ _ a1 a1' (FRel.fills _ hA)
        (fun _ _ => trivial) rfl

/-- (RUN) for a run that is `+mede` in `CMS`, then the need `*sure` at the new block. -/
theorem mede_law (env : CallEnv) (code : Bell → Option Nomm) (k : Noun) (laz : Lazy LS) (th : Jmp)
    (f : CMS TM Nat) {pre : GenSf TM → Prop} (hpre : PreOK pre)
    (hT : ∀ (s s' : GenSf TM) (o : Nat), f s = some (o, s') → StOK s → NoSoftEnt s laz →
      s'.soft = s.soft ∧ s'.sofp = s.sofp ∧ medeL th k laz s.g = some (o, s'.g))
    (sa sb : GenSf TM) (nex : NextL LS)
    (h : (f >>= fun o => (pure ⟨ofSure Sure.bunt, jmp0 o⟩ : CMS TM (NextL LS))) sa = some (nex, sb))
    (region : List Nat) (hp : pre sa) (hok : StOK sa) (hG : GoalN sa laz th) (hns : NoSoftEnt sa laz) :
    pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup (Nomm.n1 k) laz th sa sb nex ∧
      NoSoftEnt sb nex.laz := by
  obtain ⟨o, s2, h1, h2⟩ := bind_some h
  have h2' : some ((⟨ofSure Sure.bunt, jmp0 o⟩ : NextL LS), s2) = some (nex, sb) := h2
  cases h2'
  obtain ⟨hs, hp', hm⟩ := hT sa sb o h1 hok hns
  cases sb with
  | mk gb sfb spb =>
  have hs' : sfb = sa.soft := hs
  have hp'' : spb = sa.sofp := hp'
  subst hs'; subst hp''
  obtain ⟨hA, hB⟩ := mede_next (gul := gul) env code k laz th sa gb o hm hok hG hns region
  exact ⟨hpre.same (s := sa) rfl hp, hA, hB, NoSoftEnt.ofSure _ _⟩

/-- **(RUN) for `[%1 k]` toward a goal with a need that has no entry at a soft label, `mono` `|`.** -/
theorem one_next_S (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) : RunLawN0A ans gul Ev env snd code sup (Nomm.n1 k) := by
  intro laz th region sa sb nex h hp hok hG hns _
  simp only [runLCS2] at h
  exact mede_law (gul := gul) env code k laz th _ PreOK.envIf (fun s s' o h hok hl => twin_medeL th k laz hok h hl)
    sa sb nex h region hp hok hG hns

/-- (RUN) for `[%1 k]` toward a goal with a need, for `runLCX` over any call law and hint setting. -/
theorem one_next (env : CallEnv) (code : Bell → Option Nomm)
    (call : (CGoalL LS → List Nat → CM TM (NextL LS)) → (CGoalL LS → List Nat → CM TM (NextL LS)) → Nomm → Nomm →
      Option (Bell × Option Noun) → Option Nomm → CGoalL LS → List Nat → CM TM (NextL LS))
    (hint : Option ((Nomm → NeedOrd → Bool) × Bool)) (sup : Option Nomm) (k : Noun) {pre : GenSf TM → Prop}
    (hpre : PreOK pre) :
    RunLawNGA ans gul NoSoftEnt pre (fun goal region => liftS (runLCX env call hint sup (Nomm.n1 k) goal region)) env code sup
      (Nomm.n1 k) := by
  intro laz th region sa sb nex h hp hok hG hns _
  simp only [runLCX] at h
  rw [liftS_bind] at h
  exact mede_law (gul := gul) env code k laz th _ hpre
    (fun s s' o h _ _ => ⟨(liftS_soft h).1, liftS_sofp h, (liftS_soft h).2⟩) sa sb nex h region hp hok hG hns

/-- **(RUN) for `[%1 k]` toward a goal with a need, `mono` `&`.** -/
theorem one_next_H (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm)
    (sup : Option Nomm) (k : Noun) {E : GenSf TM → Req → Prop} (hE : EntClass E) :
    RunLawNGA ans gul (Ents E) SoftNone (runH env snd sup (Nomm.n1 k)) env code sup (Nomm.n1 k) :=
  RunLawNGA.of_noneE (gul := gul) hE (one_next env code _ _ sup k PreOK.none)

end Formalization.SkaModel.RunSpec
