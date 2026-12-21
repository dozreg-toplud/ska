import lemmas.Total.ColPes
import lemmas.Total.UnaryRet
import lemmas.Compiler.TreapList

/-! # (TERM) through `+soft-done`, from its return (track TOT, run twelve, 2026-12-21)

`+soft-emit` is the one place of the compile of a body where a block that is already there gets another
terminator with other targets: the blocks `head`, `last`, `plain` of a soft call (and `epil` of a deferred
`%mean`) are sent into blocks that the arm has just made.  Every other block that it writes is new.

* `Grow P g0 g`: `g` is `g0` plus new blocks (at `bo-gen` of `g0` and above); a new block has no `%bom` label,
  is not a `%lti`, and each of its jumps goes to a smaller label that is a block, new or one of the old labels
  `P`, with a parameter where the jump has an argument.  The arms that only emit keep it: `monoTryLoop_grow`,
  `softTry_grow`, `softFlagLoop_grow`, `softWalkM_grow`, `softWalksM_grow`, `triesFold_grow`.
* `NoB m`: the step writes no block (`+re`, `+need-ord-alloc-regs`, `+soft-cons`, `+soft-cut`): the text of
  `SoftRe.lean` with the kept fact changed.

The second half (`Inv`, `softEmit_inv`, `softDone_term`) is below. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-! ## Steps that write no block -/

/-- The step writes no block, makes no label and keeps `drop`. -/
def NoB {α : Type} (m : CM TM α) : Prop :=
  ∀ g a g', m g = some (a, g') → g'.blocks = g.blocks ∧ g'.bo = g.bo ∧ g'.drop = g.drop

theorem NoB.pure {α : Type} (a : α) : NoB (Pure.pure a : CM TM α) := fun g a' g' h => by
  have h' : some (a, g) = some (a', g') := h
  cases h'; exact ⟨rfl, rfl, rfl⟩

theorem NoB.bind {α β : Type} {m : CM TM α} {f : α → CM TM β} (hm : NoB m) (hf : ∀ a, NoB (f a)) :
    NoB (m >>= f) := fun g b g' h => by
  have h' : (m g).bind (fun p => f p.1 p.2) = some (b, g') := h
  cases hmg : m g with
  | none => rw [hmg] at h'; cases h'
  | some p =>
    rw [hmg] at h'
    obtain ⟨a1, a2, a3⟩ := hm g p.1 p.2 hmg
    obtain ⟨b1, b2, b3⟩ := hf p.1 p.2 b g' h'
    exact ⟨b1.trans a1, b2.trans a2, b3.trans a3⟩

theorem NoB.crash {α : Type} : NoB (crashM : CM TM α) := fun g a g' h => by cases h

theorem NoB.re : NoB (re : CM TM Nat) := fun g a g' h => by
  have h' : some (g.re, ({ g with re := g.re + 1 } : Gen TM)) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl, rfl⟩

theorem NoB.get : NoB (get : CM TM (Gen TM)) := fun g a g' h => by
  have h' : some (g, g) = some (a, g') := h
  cases h'; exact ⟨rfl, rfl, rfl⟩

/-- One step of the walk over the text. -/
macro "nob_step" : tactic => `(tactic| first
  | exact NoB.pure _ | exact NoB.crash | exact NoB.re | exact NoB.get
  | assumption | refine NoB.bind ?_ (fun _ => ?_) | split)

theorem NoB.needOrdAllocRegs : ∀ n : NeedOrd, NoB (needOrdAllocRegs n : CM TM Need) := by
  intro n
  induction n with
  | none => unfold Comp.needOrdAllocRegs; exact NoB.pure _
  | this => unfold Comp.needOrdAllocRegs; repeat nob_step
  | pair p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat nob_step
  | both p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat nob_step
  | lax p q ihp ihq => unfold Comp.needOrdAllocRegs; repeat nob_step

theorem NoB.softConsM (tom : List (Nat × Nat)) : ∀ (ned : Need) (axe : Nat) (k : Sock),
    NoB (softConsM tom ned axe k : CM TM (List SoftWalk × List Pole × Nat)) := by
  intro ned
  induction ned with
  | none => intro axe k; unfold Comp.softConsM; repeat nob_step
  | lax _ _ _ _ => intro axe k; unfold Comp.softConsM; repeat nob_step
  | this r => intro axe k; unfold Comp.softConsM; repeat nob_step
  | both r h t _ _ => intro axe k; unfold Comp.softConsM; repeat nob_step
  | pair h t ihh iht =>
    intro axe k; unfold Comp.softConsM
    repeat (first | exact ihh _ _ | exact iht _ _ | nob_step)

theorem NoB.softCutM (sur : NeedOrd) (k : Sock) (org : Nat) : ∀ (ned : Need) (src x node pre : Nat)
    (got : SoftGot) (chk : SoftChk),
    NoB (softCutM sur k org src ned x node pre got chk :
      CM TM (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)) := by
  intro ned
  induction ned with
  | none => intro src x node pre got chk; unfold Comp.softCutM; exact NoB.pure _
  | lax _ _ _ _ => intro src x node pre got chk; unfold Comp.softCutM; exact NoB.crash
  | this r => intro src x node pre got chk; unfold Comp.softCutM; repeat nob_step
  | pair h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | nob_step)
  | both r h t ihh iht =>
    intro src x node pre got chk; unfold Comp.softCutM
    repeat (first | exact ihh _ _ _ _ _ _ | exact iht _ _ _ _ _ _ | nob_step)

theorem NoB.softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    ∀ (reqs : List (Nat × Need × Nat × Nat)) (got : SoftGot) (chk : SoftChk)
      (acc : List Pole × List (Nat × Nat × Need)),
    NoB (softCutsM axs sur k reqs got chk acc : CM TM (List Pole × List (Nat × Nat × Need))) := by
  intro reqs
  induction reqs with
  | nil => intro got chk acc; unfold Comp.softCutsM; exact NoB.pure _
  | cons q rest ih =>
    intro got chk acc
    obtain ⟨src, ned, node, pre⟩ := q
    unfold Comp.softCutsM
    repeat (first | exact ih _ _ _ | exact NoB.softCutM _ _ _ _ _ _ _ _ _ _ | nob_step)

theorem NoB.reN : ∀ n : Nat, NoB (reN n : CM TM (List Nat)) := by
  intro n
  induction n with
  | zero => unfold Comp.reN; exact NoB.pure _
  | succ n ih => unfold Comp.reN; repeat nob_step

/-! ## New blocks on top of a state -/

/-- A block made on top of the labels below `bo0`: no `%bom` label, not a `%lti`, and each jump goes to a smaller
label, new or one of `P`, that is a block, with a parameter where the jump has an argument. -/
structure NewOK (P : Nat → Prop) (bo0 : Nat) (bl : TM Blob) (k : Nat) (b : Blob) : Prop where
  bom : bomLabel b.fin = none
  nolti : ∀ n r z o, b.fin ≠ Termin.lti n r z o
  jmp : ∀ j ∈ jmpsOf b.fin, j.there < k ∧ (P j.there ∨ bo0 ≤ j.there) ∧
      ∃ b', HoonMap.get bl j.there = some b' ∧ (j.args ≠ [] → b'.par ≠ [])

/-- `g` is `g0` and new blocks on top of it, whose jumps into `g0` go to the labels `P`. -/
structure Grow (P : Nat → Prop) (g0 g : Gen TM) : Prop where
  drop : g.drop = false
  bo : g0.bo ≤ g.bo
  old : ∀ k, k < g0.bo → HoonMap.get g.blocks k = HoonMap.get g0.blocks k
  new : ∀ k b, g0.bo ≤ k → HoonMap.get g.blocks k = some b → k < g.bo ∧ NewOK P g0.bo g.blocks k b

theorem Grow.refl (P : Nat → Prop) {g : Gen TM} (hd : g.drop = false)
    (hl : ∀ k b, HoonMap.get g.blocks k = some b → k < g.bo) : Grow P g g :=
  ⟨hd, Nat.le_refl _, fun _ _ => rfl, fun k b hk hb => absurd (hl k b hb) (Nat.not_lt.mpr hk)⟩

/-- The labels below `bo-gen` of `g` are as they were. -/
structure Stay (g g' : Gen TM) : Prop where
  bo : g.bo ≤ g'.bo
  old : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k

theorem Stay.refl (g : Gen TM) : Stay g g := ⟨Nat.le_refl _, fun _ _ => rfl⟩

theorem Stay.trans {g g' g'' : Gen TM} (h : Stay g g') (h' : Stay g' g'') : Stay g g'' :=
  ⟨Nat.le_trans h.bo h'.bo, fun k hk => by rw [h'.old k (Nat.lt_of_lt_of_le hk h.bo), h.old k hk]⟩

theorem Stay.get {g g' : Gen TM} (S : Stay g g') {x : Nat} {b : Blob} (hx : x < g.bo)
    (h : HoonMap.get g.blocks x = some b) : HoonMap.get g'.blocks x = some b := by
  rw [S.old x hx]; exact h

/-- A label that a new block may jump to: a block below `bo-gen`, new or one of `P`. -/
structure Lp (P : Nat → Prop) (g0 g : Gen TM) (x : Nat) : Prop where
  lt : x < g.bo
  blk : (HoonMap.get g.blocks x).isSome = true
  tgt : P x ∨ g0.bo ≤ x

theorem Lp.stay {P : Nat → Prop} {g0 g g' : Gen TM} {x : Nat} (h : Lp P g0 g x) (S : Stay g g') : Lp P g0 g' x :=
  ⟨Nat.lt_of_lt_of_le h.lt S.bo, (by rw [S.old x h.lt]; exact h.blk), h.tgt⟩

theorem NoB.grow {α : Type} {m : CM TM α} (hm : NoB m) {P : Nat → Prop} {g0 g g' : Gen TM} {a : α}
    (h : m g = some (a, g')) (G : Grow P g0 g) : Grow P g0 g' ∧ Stay g g' := by
  obtain ⟨hb, hbo, hd⟩ := hm g a g' h
  refine ⟨⟨hd.trans G.drop, (by rw [hbo]; exact G.bo), fun k hk => (by rw [hb]; exact G.old k hk),
    fun k b hk hkb => ?_⟩, ⟨Nat.le_of_eq hbo.symm, fun k _ => (by rw [hb])⟩⟩
  rw [hb] at hkb ⊢; rw [hbo]; exact G.new k b hk hkb

theorem emit_eqF {g : Gen TM} (b : Blob) (hd : g.drop = false) :
    emit b g = some (g.bo, { g with bo := g.bo + 1, blocks := HoonMap.put g.blocks g.bo b }) := by
  simp [emit, oo, emir, hd, bind, StateT.bind, Pure.pure, StateT.pure]

/-- **`+emit` of a block whose jumps go to labels that a new block may jump to.** -/
theorem emit_grow {P : Nat → Prop} {g0 g g' : Gen TM} {a : Nat} {b : Blob} (h : emit b g = some (a, g'))
    (G : Grow P g0 g) (hb : bomLabel b.fin = none) (hl : ∀ n r z o, b.fin ≠ Termin.lti n r z o)
    (hj : ∀ j ∈ jmpsOf b.fin, Lp P g0 g j.there ∧
      (j.args ≠ [] → ∃ b', HoonMap.get g.blocks j.there = some b' ∧ b'.par ≠ [])) :
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a ∧ HoonMap.get g'.blocks a = some b ∧ g0.bo ≤ a := by
  rw [emit_eqF b G.drop] at h
  cases h
  have hne : ∀ k, k < g.bo → HoonMap.get (HoonMap.put g.blocks g.bo b) k = HoonMap.get g.blocks k := fun k hk => by
    rw [HoonMap.get_put, if_neg (Nat.ne_of_lt hk)]
  have hself : HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo = some b := by rw [HoonMap.get_put, if_pos rfl]
  refine ⟨⟨G.drop, Nat.le_succ_of_le G.bo, fun k hk => ?_, fun k x hk hx => ?_⟩, ⟨Nat.le_succ _, hne⟩,
    ⟨Nat.lt_succ_self _, ?_, Or.inr G.bo⟩, hself, G.bo⟩
  · show HoonMap.get (HoonMap.put g.blocks g.bo b) k = _
    rw [hne k (Nat.lt_of_lt_of_le hk G.bo)]; exact G.old k hk
  · have hx' : HoonMap.get (HoonMap.put g.blocks g.bo b) k = some x := hx
    show k < g.bo + 1 ∧ NewOK P g0.bo (HoonMap.put g.blocks g.bo b) k x
    rw [HoonMap.get_put] at hx'
    by_cases ek : k = g.bo
    · rw [if_pos ek] at hx'; cases hx'
      refine ⟨(by omega), hb, hl, fun j hjm => ?_⟩
      obtain ⟨L, ha⟩ := hj j hjm
      obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp L.blk
      refine ⟨(by rw [ek]; exact L.lt), L.tgt, b', (by rw [hne _ L.lt]; exact hb'), fun hn => ?_⟩
      obtain ⟨b'', hb'', hp⟩ := ha hn
      rw [hb'] at hb''; cases hb''; exact hp
    · rw [if_neg ek] at hx'
      obtain ⟨hlt, N⟩ := G.new k x hk hx'
      refine ⟨Nat.lt_succ_of_lt hlt, N.bom, N.nolti, fun j hjm => ?_⟩
      obtain ⟨h1, h2, b', hb', hp⟩ := N.jmp j hjm
      exact ⟨h1, h2, b', (by rw [hne _ (Nat.lt_trans h1 hlt)]; exact hb'), hp⟩
  · show (HoonMap.get (HoonMap.put g.blocks g.bo b) g.bo).isSome = true
    rw [hself]; rfl

/-- A hop with no argument. -/
theorem emit_hop0 {P : Nat → Prop} {g0 g g' : Gen TM} {a : Nat} {par : List Nat} {body : List Pole} {x : Nat}
    (h : emit ⟨par, body, Termin.hop (jmp0 x)⟩ g = some (a, g')) (G : Grow P g0 g) (hx : Lp P g0 g x) :
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a ∧
      HoonMap.get g'.blocks a = some ⟨par, body, Termin.hop (jmp0 x)⟩ ∧ g0.bo ≤ a :=
  emit_grow h G rfl (fun _ _ _ _ e => by cases e) (fun j hj => by
    have hj' : j ∈ [jmp0 x] := hj
    simp only [List.mem_singleton] at hj'
    subst hj'
    exact ⟨hx, fun hn => absurd rfl hn⟩)

/-- A hop with arguments to a block that has a parameter. -/
theorem emit_hopA {P : Nat → Prop} {g0 g g' : Gen TM} {a : Nat} {par : List Nat} {body : List Pole} {t : Jmp}
    {b' : Blob} (h : emit ⟨par, body, Termin.hop t⟩ g = some (a, g')) (G : Grow P g0 g) (hx : Lp P g0 g t.there)
    (hb : HoonMap.get g.blocks t.there = some b') (hp : b'.par ≠ []) :
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a ∧
      HoonMap.get g'.blocks a = some ⟨par, body, Termin.hop t⟩ ∧ g0.bo ≤ a :=
  emit_grow h G rfl (fun _ _ _ _ e => by cases e) (fun j hj => by
    have hj' : j ∈ [t] := hj
    simp only [List.mem_singleton] at hj'
    subst hj'
    exact ⟨hx, fun _ => ⟨b', hb, hp⟩⟩)

/-- A `%clq` of two jumps with no argument. -/
theorem emit_clq {P : Nat → Prop} {g0 g g' : Gen TM} {a : Nat} {par : List Nat} {body : List Pole} {r x y : Nat}
    (h : emit ⟨par, body, Termin.clq r (jmp0 x) (jmp0 y)⟩ g = some (a, g')) (G : Grow P g0 g)
    (hx : Lp P g0 g x) (hy : Lp P g0 g y) :
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a :=
  have H := emit_grow h G rfl (fun _ _ _ _ e => by cases e) (fun j hj => by
    have hj' : j ∈ [jmp0 x, jmp0 y] := hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with e | e
    · subst e; exact ⟨hx, fun hn => absurd rfl hn⟩
    · subst e; exact ⟨hy, fun hn => absurd rfl hn⟩)
  ⟨H.1, H.2.1, H.2.2.1⟩

/-- A block with no jump and no label. -/
theorem emit_leaf {P : Nat → Prop} {g0 g g' : Gen TM} {a : Nat} {b : Blob}
    (h : emit b g = some (a, g')) (G : Grow P g0 g) (hj : jmpsOf b.fin = []) (hb : bomLabel b.fin = none) :
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a ∧ HoonMap.get g'.blocks a = some b ∧ g0.bo ≤ a :=
  emit_grow h G hb (fun n r z o e => by rw [e] at hj; cases hj) (fun j hjm => by rw [hj] at hjm; cases hjm)

/-! ## The arms that only emit -/

theorem monoTryLoop_grow {P : Nat → Prop} {g0 : Gen TM} (fail : Nat) :
    ∀ (ned : Need) (r o : Nat) (g g' : Gen TM) (a : Nat),
    monoTryLoop fail ned r o g = some (a, g') → Grow P g0 g → Lp P g0 g fail → Lp P g0 g o →
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a := by
  intro ned
  induction ned with
  | none =>
    intro r o g g' a h G hf ho
    unfold Comp.monoTryLoop at h
    have h' : some (o, g) = some (a, g') := h
    cases h'; exact ⟨G, Stay.refl _, ho⟩
  | lax _ _ _ _ => intro r o g g' a h; unfold Comp.monoTryLoop at h; cases h
  | this rn =>
    intro r o g g' a h G hf ho
    unfold Comp.monoTryLoop at h
    split at h
    · cases h
    · obtain ⟨G1, S1, L1, -, -⟩ := emit_hop0 h G ho
      exact ⟨G1, S1, L1⟩
  | pair h t ihh iht =>
    intro r o g g' a hm G hf ho
    unfold Comp.monoTryLoop at hm
    obtain ⟨rt, g1, e1, hm⟩ := bindC_some hm
    obtain ⟨G1, S1⟩ := NoB.re.grow e1 G
    obtain ⟨rh, g2, e2, hm⟩ := bindC_some hm
    obtain ⟨G2, S2⟩ := NoB.re.grow e2 G1
    have S02 := S1.trans S2
    obtain ⟨ot, g3, e3, hm⟩ := bindC_some hm
    obtain ⟨G3, S3, L3⟩ := iht _ _ _ _ _ e3 G2 (hf.stay S02) (ho.stay S02)
    obtain ⟨oh, g4, e4, hm⟩ := bindC_some hm
    obtain ⟨G4, S4, L4⟩ := ihh _ _ _ _ _ e4 G3 ((hf.stay S02).stay S3) L3
    obtain ⟨os, g5, e5, hm⟩ := bindC_some hm
    obtain ⟨G5, S5, L5, -, -⟩ := emit_hop0 e5 G4 L4
    obtain ⟨G6, S6, L6⟩ := emit_clq hm G5 L5 ((((hf.stay S02).stay S3).stay S4).stay S5)
    exact ⟨G6, ((((S02.trans S3).trans S4).trans S5).trans S6), L6⟩
  | both rn h t ihh iht =>
    intro r o g g' a hm G hf ho
    unfold Comp.monoTryLoop at hm
    obtain ⟨rt, g1, e1, hm⟩ := bindC_some hm
    obtain ⟨G1, S1⟩ := NoB.re.grow e1 G
    obtain ⟨rh, g2, e2, hm⟩ := bindC_some hm
    obtain ⟨G2, S2⟩ := NoB.re.grow e2 G1
    have S02 := S1.trans S2
    obtain ⟨ot, g3, e3, hm⟩ := bindC_some hm
    obtain ⟨G3, S3, L3⟩ := iht _ _ _ _ _ e3 G2 (hf.stay S02) (ho.stay S02)
    obtain ⟨oh, g4, e4, hm⟩ := bindC_some hm
    obtain ⟨G4, S4, L4⟩ := ihh _ _ _ _ _ e4 G3 ((hf.stay S02).stay S3) L3
    split at hm
    · cases hm
    · obtain ⟨os, g5, e5, hm⟩ := bindC_some hm
      obtain ⟨G5, S5, L5, -, -⟩ := emit_hop0 e5 G4 L4
      obtain ⟨G6, S6, L6⟩ := emit_clq hm G5 L5 ((((hf.stay S02).stay S3).stay S4).stay S5)
      exact ⟨G6, ((((S02.trans S3).trans S4).trans S5).trans S6), L6⟩

theorem softTry_grow {P : Nat → Prop} {g0 : Gen TM} {src : Nat} {ned : Need} {pre f nxt : Nat} {g g' : Gen TM}
    {a : Nat} (h : softTry src ned pre f nxt g = some (a, g')) (G : Grow P g0 g) (hn : Lp P g0 g nxt) :
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a := by
  unfold Comp.softTry at h
  obtain ⟨merge, g1, e1, h⟩ := bindC_some h
  obtain ⟨G1, S1, L1, B1, -⟩ := emit_hop0 e1 G hn
  obtain ⟨tem, g2, e2, h⟩ := bindC_some h
  obtain ⟨G2, S2⟩ := (NoB.needOrdAllocRegs _).grow e2 G1
  obtain ⟨good, g3, e3, h⟩ := bindC_some h
  obtain ⟨G3, S3, L3, -, -⟩ := emit_hopA e3 G2 (L1.stay S2) (S2.get L1.lt B1) (by simp)
  obtain ⟨zer, g4, e4, h⟩ := bindC_some h
  obtain ⟨G4, S4⟩ := NoB.re.grow e4 G3
  obtain ⟨one, g5, e5, h⟩ := bindC_some h
  obtain ⟨G5, S5⟩ := NoB.re.grow e5 G4
  have S25 := ((S2.trans S3).trans S4).trans S5
  obtain ⟨bad, g6, e6, h⟩ := bindC_some h
  obtain ⟨G6, S6, L6, -, -⟩ := emit_hopA e6 G5 (L1.stay S25) (S25.get L1.lt B1) (by simp)
  obtain ⟨G7, S7, L7⟩ := monoTryLoop_grow (P := P) _ _ _ _ _ _ _ h G6 L6 (((L3.stay S4).stay S5).stay S6)
  exact ⟨G7, ((S1.trans S25).trans S6).trans S7, L7⟩

theorem softFlagLoop_grow {P : Nat → Prop} {g0 : Gen TM} (f0 : Nat) :
    ∀ (tops : List (Nat × Nat × Need)) (fla : List Nat) (nxt : Nat) (g g' : Gen TM) (a : Nat × Nat),
    softFlagLoop f0 tops fla nxt g = some (a, g') → Grow P g0 g → Lp P g0 g nxt →
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a.1 := by
  intro tops
  induction tops with
  | nil =>
    intro fla nxt g g' a h G hn
    unfold Comp.softFlagLoop at h
    have h' : some ((nxt, f0), g) = some (a, g') := h
    cases h'; exact ⟨G, Stay.refl _, hn⟩
  | cons q tops ih =>
    intro fla nxt g g' a h G hn
    obtain ⟨q1, r, ned⟩ := q
    cases fla with
    | nil => unfold Comp.softFlagLoop at h; cases h
    | cons fl fla =>
      unfold Comp.softFlagLoop at h
      obtain ⟨n, g1, e1, h⟩ := bindC_some h
      obtain ⟨G1, S1, L1⟩ := softTry_grow e1 G hn
      obtain ⟨x, g2, e2, h⟩ := bindC_some h
      obtain ⟨G2, S2, L2⟩ := ih _ _ _ _ _ e2 G1 L1
      obtain ⟨fir, f'⟩ := x
      have h' : some ((fir, fl), g2) = some (a, g') := h
      cases h'
      exact ⟨G2, S1.trans S2, L2⟩

theorem softWalkM_grow {P : Nat → Prop} {g0 : Gen TM} :
    ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt : Nat) (g g' : Gen TM) (a : Nat),
    Comp.softWalkM src ned k res nxt g = some (a, g') → Grow P g0 g → Lp P g0 g nxt →
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a := by
  intro ned
  induction ned with
  | none =>
    intro src k res nxt g g' a h G hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨G, Stay.refl _, hn⟩
    · cases k with
      | void => cases h
      | mk c d =>
        obtain ⟨G1, S1, L1, -, -⟩ := emit_hop0 h G hn
        exact ⟨G1, S1, L1⟩
  | lax _ _ _ _ =>
    intro src k res nxt g g' a h G hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨G, Stay.refl _, hn⟩
    · cases h
  | this r =>
    intro src k res nxt g g' a h G hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨G, Stay.refl _, hn⟩
    · cases h
  | both r h t _ _ =>
    intro src k res nxt g g' a h G hn
    unfold Comp.softWalkM at h
    split at h
    · have h' : some (nxt, g) = some (a, g') := h
      cases h'; exact ⟨G, Stay.refl _, hn⟩
    · cases h
  | pair h t ihh iht =>
    intro src k res nxt g g' a hm G hn
    unfold Comp.softWalkM at hm
    split at hm
    · have h' : some (nxt, g) = some (a, g') := hm
      cases h'; exact ⟨G, Stay.refl _, hn⟩
    · obtain ⟨mer, g1, e1, hm⟩ := bindC_some hm
      obtain ⟨G1, S1, L1, B1, -⟩ := emit_hop0 e1 G hn
      obtain ⟨atm, g2, e2, hm⟩ := bindC_some hm
      obtain ⟨G2, S2, L2, -, -⟩ := emit_hopA e2 G1 L1 B1 (by simp)
      obtain ⟨rh, g3, e3, hm⟩ := bindC_some hm
      obtain ⟨G3, S3⟩ := NoB.re.grow e3 G2
      obtain ⟨rt, g4, e4, hm⟩ := bindC_some hm
      obtain ⟨G4, S4⟩ := NoB.re.grow e4 G3
      obtain ⟨ph, g5, e5, hm⟩ := bindC_some hm
      obtain ⟨G5, S5⟩ := NoB.grow (m := (if needHasNone h then re else Pure.pure rh : CM TM Nat))
        (by split <;> first | exact NoB.re | exact NoB.pure _) e5 G4
      obtain ⟨pt, g6, e6, hm⟩ := bindC_some hm
      obtain ⟨G6, S6⟩ := NoB.grow (m := (if needHasNone t then re else Pure.pure rt : CM TM Nat))
        (by split <;> first | exact NoB.re | exact NoB.pure _) e6 G5
      obtain ⟨c, g7, e7, hm⟩ := bindC_some hm
      obtain ⟨G7, S7⟩ := NoB.re.grow e7 G6
      have S27 := ((((S2.trans S3).trans S4).trans S5).trans S6).trans S7
      obtain ⟨con, g8, e8, hm⟩ := bindC_some hm
      obtain ⟨G8, S8, L8, -, -⟩ := emit_hopA e8 G7 (L1.stay S27) (S27.get L1.lt B1) (by simp)
      obtain ⟨wt, g9, e9, hm⟩ := bindC_some hm
      obtain ⟨G9, S9, L9⟩ := iht _ _ _ _ _ _ _ e9 G8 L8
      obtain ⟨wh, g10, e10, hm⟩ := bindC_some hm
      obtain ⟨G10, S10, L10⟩ := ihh _ _ _ _ _ _ _ e10 G9 L9
      obtain ⟨cel, g11, e11, hm⟩ := bindC_some hm
      obtain ⟨G11, S11, L11, -, -⟩ := emit_hop0 e11 G10 L10
      have S311 := (((((((S3.trans S4).trans S5).trans S6).trans S7).trans S8).trans S9).trans S10).trans S11
      obtain ⟨G12, S12, L12⟩ := emit_clq hm G11 L11 (L2.stay S311)
      exact ⟨G12, ((S1.trans S2).trans S311).trans S12, L12⟩

theorem softWalksM_grow {P : Nat → Prop} {g0 : Gen TM} :
    ∀ (wal : List SoftWalk) (nxt : Nat) (g g' : Gen TM) (a : Nat),
    softWalksM wal nxt g = some (a, g') → Grow P g0 g → Lp P g0 g nxt →
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a := by
  intro wal
  induction wal with
  | nil =>
    intro nxt g g' a h G hn
    have h' : some (nxt, g) = some (a, g') := h
    cases h'; exact ⟨G, Stay.refl _, hn⟩
  | cons j wal ih =>
    intro nxt g g' a h G hn
    have h1 : (List.foldrM (fun (j : SoftWalk) n => Comp.softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt (j :: wal) :
        CM TM Nat) g = some (a, g') := h
    rw [List.foldrM_cons] at h1
    obtain ⟨n, g1, e1, h1⟩ := bindC_some h1
    obtain ⟨G1, S1, L1⟩ := ih _ _ _ _ e1 G hn
    obtain ⟨G2, S2, L2⟩ := softWalkM_grow _ _ _ _ _ _ _ _ h1 G1 L1
    exact ⟨G2, S1.trans S2, L2⟩

/-- The tries of the path with no flag (`+soft-emit`, the fold of `+mono-try-call`). -/
theorem triesFold_grow {P : Nat → Prop} {g0 : Gen TM} (fail : Nat) (f : Nat → (Nat × Nat × Need) → CM TM Nat)
    (hf : ∀ nxt x, f nxt x = monoTryCall x.2.2 nxt x.2.1 fail) :
    ∀ (tries : List (Nat × Nat × Need)) (nxt : Nat) (g g' : Gen TM) (a : Nat),
    (tries.foldlM f nxt : CM TM Nat) g = some (a, g') → Grow P g0 g → Lp P g0 g fail → Lp P g0 g nxt →
    Grow P g0 g' ∧ Stay g g' ∧ Lp P g0 g' a := by
  intro tries
  induction tries with
  | nil =>
    intro nxt g g' a h G hfl hn
    have h' : some (nxt, g) = some (a, g') := h
    cases h'; exact ⟨G, Stay.refl _, hn⟩
  | cons x tries ih =>
    intro nxt g g' a h G hfl hn
    rw [List.foldlM_cons] at h
    obtain ⟨n, g1, e1, h⟩ := bindC_some h
    rw [hf] at e1
    obtain ⟨G1, S1, L1⟩ := monoTryLoop_grow (P := P) _ _ _ _ _ _ _ e1 G hfl hn
    obtain ⟨G2, S2, L2⟩ := ih _ _ _ _ h G1 (hfl.stay S1) L1
    exact ⟨G2, S1.trans S2, L2⟩

/-! ## The frame of `+soft-emit`

`Inv rk gi r g B r'`: the state `g`, reached from `gi`, has (TERM) on single blocks (`TermL`), every block of
`gi` is there with the same parameters, and, where the flag `rk` holds, the rank `r'` falls along the jumps of
`g` and is `B` times the rank `r` of `gi` on the labels of `gi`: an order of two old labels is kept.  With `rk`
`False` the clause on ranks is empty and the rest stands alone (`softDone_termL`). -/

/-- A rank falls along the jumps. -/
def RankOK (bl : TM Blob) (r : Nat → Nat) : Prop :=
  ∀ o b, HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, r t < r o

/-- Run thirteen, toward the clause `entry`: `t` is a target in the block map: a terminator jumps to it or a
`%bom` names it. -/
def Tgt (bl : TM Blob) (t : Nat) : Prop :=
  ∃ k b, HoonMap.get bl k = some b ∧ (t ∈ finTargets b.fin ∨ bomLabel b.fin = some t)

/-- Every target of the block map is one of `Q`. -/
def TgQ (Q : Nat → Prop) (bl : TM Blob) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → (∀ t ∈ finTargets b.fin, Q t) ∧ (∀ t, bomLabel b.fin = some t → Q t)

theorem tq_of {Q : Nat → Prop} {fin : Termin} (hb : bomLabel fin = none) (h : ∀ t ∈ finTargets fin, Q t) :
    (∀ t ∈ finTargets fin, Q t) ∧ (∀ t, bomLabel fin = some t → Q t) :=
  ⟨h, fun t ht => by rw [hb] at ht; cases ht⟩

theorem TgQ.put {Q : Nat → Prop} {bl : TM Blob} {o : Nat} {b : Blob} (h : TgQ Q bl)
    (hq : (∀ t ∈ finTargets b.fin, Q t) ∧ (∀ t, bomLabel b.fin = some t → Q t)) :
    TgQ Q (HoonMap.put bl o b) := by
  intro k x hx
  rw [HoonMap.get_put] at hx
  by_cases e : k = o
  · rw [if_pos e] at hx; cases hx; exact hq
  · rw [if_neg e] at hx; exact h k x hx

/-- New blocks on top of a state whose targets are in `Q` jump into `Q`, when the old labels `P` they may jump
to and every new label are in `Q`. -/
theorem Grow.tgQ {P Q : Nat → Prop} {g g' : Gen TM} (G : Grow P g g') (hq : TgQ Q g.blocks)
    (hP : ∀ t, P t → Q t) (hn : ∀ t, g.bo ≤ t → Q t) : TgQ Q g'.blocks := by
  intro k b hb
  by_cases hk : k < g.bo
  · rw [G.old k hk] at hb; exact hq k b hb
  · have N := (G.new k b (Nat.le_of_not_lt hk) hb).2
    refine ⟨fun t ht => ?_, fun t ht => by rw [N.bom] at ht; cases ht⟩
    rw [finTargets_jmps] at ht
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
    exact (N.jmp j hj).2.1.elim (hP _) (hn _)

/-- The invariant of `+soft-emit`.  Run thirteen: the parameter `Q` and the last field `tq` (every target of the
state is one of `Q`). -/
structure Inv (Q : Nat → Prop) (rk : Prop) (gi : Gen TM) (r : Nat → Nat) (g : Gen TM) (B : Nat) (r' : Nat → Nat) :
    Prop where
  drop : g.drop = false
  loc : TermL g.blocks g.bo
  bo : gi.bo ≤ g.bo
  par : ∀ k b, HoonMap.get gi.blocks k = some b → ∃ b', HoonMap.get g.blocks k = some b' ∧ b'.par = b.par
  pos : 0 < B
  rank : rk → RankOK g.blocks r'
  sc : ∀ x, x < gi.bo → r' x = B * r x
  tq : TgQ Q g.blocks

theorem mul_lt_l {B a b : Nat} (hB : 0 < B) (h : a < b) : B * a < B * b :=
  calc B * a < B * a + B := Nat.lt_add_of_pos_right hB
    _ = B * (a + 1) := (Nat.mul_succ B a).symm
    _ ≤ B * b := Nat.mul_le_mul_left B h

theorem bnd {B y m z : Nat} (h : y < B * (m + 1)) (hz : m < z) : y < B * z :=
  Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left B hz)

theorem isSome_put {bl : TM Blob} {x o : Nat} {b : Blob} (h : (HoonMap.get bl x).isSome = true) :
    (HoonMap.get (HoonMap.put bl o b) x).isSome = true := by
  rw [HoonMap.get_put]; split
  · rfl
  · exact h

theorem TermL.ltS {bl : TM Blob} {bo x : Nat} (h : TermL bl bo) (hx : (HoonMap.get bl x).isSome = true) :
    x < bo := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hx
  exact (h.lab x b hb).2

theorem mem_hop {t : Jmp} {x : Nat} (h : x ∈ finTargets (Termin.hop t)) : x = t.there := by
  simpa [finTargets] using h

theorem hop_mem (t : Jmp) : t.there ∈ finTargets (Termin.hop t) := by simp [finTargets]

theorem Inv.refl {rk : Prop} {Q : Nat → Prop} {g : Gen TM} {r : Nat → Nat} (hd : g.drop = false) (hl : TermL g.blocks g.bo)
    (hr : rk → RankOK g.blocks r) (hq : TgQ Q g.blocks) : Inv Q rk g r g 1 r :=
  ⟨hd, hl, Nat.le_refl _, fun k b h => ⟨b, h, rfl⟩, Nat.one_pos, hr, fun x _ => (Nat.one_mul _).symm, hq⟩

theorem Inv.trans {rk : Prop} {Q : Nat → Prop} {gi g g' : Gen TM} {r r1 r2 : Nat → Nat} {B B' : Nat}
    (h : Inv Q rk gi r g B r1) (h' : Inv Q rk g r1 g' B' r2) : Inv Q rk gi r g' (B' * B) r2 :=
  ⟨h'.drop, h'.loc, Nat.le_trans h.bo h'.bo, fun k b hb => (by
      obtain ⟨b1, hb1, hp1⟩ := h.par k b hb
      obtain ⟨b2, hb2, hp2⟩ := h'.par k b1 hb1
      exact ⟨b2, hb2, hp2.trans hp1⟩), Nat.mul_pos h'.pos h.pos, h'.rank, fun x hx => (by
      rw [h'.sc x (Nat.lt_of_lt_of_le hx h.bo), h.sc x hx, Nat.mul_assoc]), h'.tq⟩

theorem Inv.nob {rk : Prop} {Q : Nat → Prop} {gi g g' : Gen TM} {r r1 : Nat → Nat} {B : Nat} (I : Inv Q rk gi r g B r1)
    (hb : g'.blocks = g.blocks) (hbo : g'.bo = g.bo) (hd : g'.drop = g.drop) : Inv Q rk gi r g' B r1 :=
  ⟨hd.trans I.drop, (by rw [hb, hbo]; exact I.loc), (by rw [hbo]; exact I.bo), (by rw [hb]; exact I.par), I.pos,
    (by rw [hb]; exact I.rank), I.sc, (by rw [hb]; exact I.tq)⟩

theorem Inv.ext {rk : Prop} {Q : Nat → Prop} {gi g : Gen TM} {r r1 : Nat → Nat} {B : Nat} (I : Inv Q rk gi r g B r1) :
    Ext gi.blocks g.blocks := fun k b h => by
  obtain ⟨b', hb', hp⟩ := I.par k b h
  exact ⟨b', hb', fun hn => by rw [hp]; exact hn⟩

theorem Inv.lt {rk : Prop} {Q : Nat → Prop} {gi g : Gen TM} {r r1 : Nat → Nat} {B : Nat} (I : Inv Q rk gi r g B r1) {x y : Nat}
    (hx : x < gi.bo) (hy : y < gi.bo) (h : r x < r y) : r1 x < r1 y := by
  rw [I.sc x hx, I.sc y hy]; exact mul_lt_l I.pos h

/-- **A stage of new blocks**: (TERM) on single blocks is kept, and a rank of `g` goes on to `g'`, where every
new block is below `B' * (m + 1)` when the old labels `P` that the new blocks jump to are at most `m`. -/
theorem Grow.inv {rk : Prop} {Q : Nat → Prop} {P : Nat → Prop} {g g' : Gen TM} {r1 : Nat → Nat} (G : Grow P g g')
    (hl : TermL g.blocks g.bo) (hr : rk → RankOK g.blocks r1) (m : Nat)
    (hm : rk → ∀ t, P t → t < g.bo → r1 t ≤ m)
    (hq : TgQ Q g.blocks) (hP : ∀ t, P t → Q t) (hn : ∀ t, g.bo ≤ t → Q t) :
    ∃ B' r2, Inv Q rk g r1 g' B' r2 ∧ (rk → ∀ x, Lp P g g' x → r2 x < B' * (m + 1)) := by
  obtain ⟨B', hB'⟩ : ∃ B', B' = g'.bo - g.bo + 1 := ⟨_, rfl⟩
  have E : Ext g.blocks g'.blocks := fun k b h => ⟨b, (by rw [G.old k (hl.lab k b h).2]; exact h), id⟩
  have hbo := G.bo
  refine ⟨B', fun x => if x < g.bo then B' * r1 x else B' * m + (x - g.bo) + 1,
    ⟨G.drop, ⟨Nat.lt_of_lt_of_le hl.pos G.bo, fun k b hb => ?_, fun k b hb => ?_⟩, G.bo,
      fun k b h => ⟨b, (by rw [G.old k (hl.lab k b h).2]; exact h), rfl⟩, (by omega), fun hk o b hb t ht => ?_,
      fun x hx => (by show (if x < g.bo then _ else _) = _; rw [if_pos hx]), G.tgQ hq hP hn⟩, fun hk x L => ?_⟩
  · by_cases hk : k < g.bo
    · rw [G.old k hk] at hb
      exact ⟨(hl.lab k b hb).1, Nat.lt_of_lt_of_le (hl.lab k b hb).2 G.bo⟩
    · have hp := hl.pos
      exact ⟨(by omega), (G.new k b (Nat.le_of_not_lt hk) hb).1⟩
  · by_cases hk : k < g.bo
    · rw [G.old k hk] at hb
      exact (hl.fin k b hb).ext E
    · have N := (G.new k b (Nat.le_of_not_lt hk) hb).2
      refine ⟨fun t ht => ?_, fun x hx => (by rw [N.bom] at hx; cases hx), N.nolti, fun j hj hn => ?_⟩
      · rw [finTargets_jmps] at ht
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
        obtain ⟨-, -, b', hb', -⟩ := N.jmp j hj
        rw [hb']; rfl
      · obtain ⟨-, -, b', hb', hp⟩ := N.jmp j hj
        exact ⟨b', hb', hp hn⟩
  · show (if t < g.bo then B' * r1 t else B' * m + (t - g.bo) + 1) <
      (if o < g.bo then B' * r1 o else B' * m + (o - g.bo) + 1)
    by_cases ho : o < g.bo
    · rw [G.old o ho] at hb
      have htl : t < g.bo := hl.ltS ((hl.fin o b hb).tgt t ht)
      rw [if_pos htl, if_pos ho]
      exact mul_lt_l (by omega) (hr hk o b hb t ht)
    · have N := (G.new o b (Nat.le_of_not_lt ho) hb).2
      rw [finTargets_jmps] at ht
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ht
      obtain ⟨h1, h2, -⟩ := N.jmp j hj
      rw [if_neg ho]
      by_cases htl : j.there < g.bo
      · rw [if_pos htl]
        have hle := Nat.mul_le_mul_left B' (hm hk j.there (h2.resolve_right (Nat.not_le_of_lt htl)) htl)
        omega
      · rw [if_neg htl]; omega
  · show (if x < g.bo then B' * r1 x else B' * m + (x - g.bo) + 1) < B' * (m + 1)
    rw [Nat.mul_succ]
    have hxl := L.lt
    by_cases hx : x < g.bo
    · rw [if_pos hx]
      have hle := Nat.mul_le_mul_left B' (hm hk x (L.tgt.resolve_right (Nat.not_le_of_lt hx)) hx)
      omega
    · rw [if_neg hx]; omega

/-- **A block that is there gets another body and terminator** (`+emir` at `head`, `last`, `plain`, `epil`): the
same parameters, a terminator that is well formed, and targets of a smaller rank. -/
theorem Inv.put {rk : Prop} {Q : Nat → Prop} {gi g : Gen TM} {r r1 : Nat → Nat} {B : Nat} (I : Inv Q rk gi r g B r1) {o : Nat}
    {b0 b : Blob} (hb : HoonMap.get g.blocks o = some b0) (hp : b.par = b0.par) (hf : FinOK g.blocks b.fin)
    (hr : rk → ∀ t ∈ finTargets b.fin, r1 t < r1 o)
    (hq : (∀ t ∈ finTargets b.fin, Q t) ∧ (∀ t, bomLabel b.fin = some t → Q t)) :
    Inv Q rk gi r { g with blocks := HoonMap.put g.blocks o b } B r1 := by
  refine ⟨I.drop, I.loc.put_old hb hf (fun h => by rw [hp]; exact h), I.bo, fun k x h => ?_, I.pos,
    fun hk k x hx t ht => ?_, I.sc, I.tq.put hq⟩
  · obtain ⟨b', hb', hp'⟩ := I.par k x h
    show ∃ b'', HoonMap.get (HoonMap.put g.blocks o b) k = some b'' ∧ b''.par = x.par
    rw [HoonMap.get_put]
    by_cases e : k = o
    · rw [if_pos e]
      rw [e, hb] at hb'; cases hb'
      exact ⟨b, rfl, hp.trans hp'⟩
    · rw [if_neg e]; exact ⟨b', hb', hp'⟩
  · have hx' : HoonMap.get (HoonMap.put g.blocks o b) k = some x := hx
    rw [HoonMap.get_put] at hx'
    by_cases e : k = o
    · rw [if_pos e] at hx'; cases hx'
      rw [e]; exact hr hk t ht
    · rw [if_neg e] at hx'; exact I.rank hk k x hx' t ht

theorem emir_eqF {g : Gen TM} (o : Nat) (b : Blob) (hd : g.drop = false) :
    emir o b g = some ((), { g with blocks := HoonMap.put g.blocks o b }) := by
  simp [emir, hd]

theorem hopOf_some {o : Nat} {body : Bool} {g g' : Gen TM} {b : Blob} {t : Jmp}
    (h : hopOf o body g = some ((b, t), g')) :
    g' = g ∧ HoonMap.get g.blocks o = some b ∧ b.par = [] ∧ b.fin = Termin.hop t ∧ t.args = [] := by
  unfold Comp.hopOf at h
  cases hb : HoonMap.get g.blocks o with
  | none => simp [hb] at h
  | some b0 =>
    simp only [hb, Option.bind_some] at h
    split at h
    · rename_i hc
      split at h
      · rename_i t0 hfin
        split at h
        · rename_i ha
          cases h
          exact ⟨rfl, rfl, hc.1, hfin, ha⟩
        · cases h
      · cases h
    · cases h

theorem blobAt_some {o : Nat} {g g' : Gen TM} {b : Blob} (h : blobAt o g = some (b, g')) :
    g' = g ∧ HoonMap.get g.blocks o = some b := by
  unfold Comp.blobAt at h
  cases hb : HoonMap.get g.blocks o with
  | none => simp [hb] at h
  | some b0 =>
    simp only [hb, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl⟩

theorem jumpOpR_leaf (b : Bell) (rin : Option Noun) (rub : Nat) :
    jmpsOf (jumpOpR b rin (some rub) []) = [] ∧ bomLabel (jumpOpR b rin (some rub) []) = none := by
  cases rin <;> exact ⟨rfl, rfl⟩

/-- **`flag`** (Hoon 5361): the tries in front of `head`, the flag tested at `last`.  `head` and `last` are the
two hops that `+soft-emit` read at its entry state `gi`. -/
theorem softFlag_inv {rk : Prop} {Q : Nat → Prop} {gi : Gen TM} {r : Nat → Nat} {s : SoftCall} {ops : List Pole}
    {tries : List (Nat × Nat × Need)} {ht lt : Jmp} {fail : Nat} {g g' : Gen TM} {f : Nat} {B : Nat}
    {r1 : Nat → Nat} {hed las : Blob}
    (h : softFlag s ops tries ht lt fail g = some (f, g')) (I : Inv Q rk gi r g B r1)
    (hH : HoonMap.get gi.blocks s.head = some hed) (hHp : hed.par = []) (hHf : hed.fin = Termin.hop ht)
    (hL : HoonMap.get gi.blocks s.last = some las) (hLp : las.par = []) (hLf : las.fin = Termin.hop lt)
    (hLa : lt.args = []) (hgi : TermL gi.blocks gi.bo) (hri : rk → RankOK gi.blocks r)
    (hF : fail < g.bo ∧ (HoonMap.get g.blocks fail).isSome = true) (hFr : rk → r1 fail < r1 s.last)
    (hqi : TgQ Q gi.blocks) (hn : ∀ t, gi.bo ≤ t → Q t) (hFQ : Q fail) :
    ∃ B' r2, Inv Q rk gi r g' B' r2 := by
  have hQht : Q ht.there := (hqi _ _ hH).1 _ (by rw [hHf]; exact hop_mem ht)
  have hQlt : Q lt.there := (hqi _ _ hL).1 _ (by rw [hLf]; exact hop_mem lt)
  have hhead : s.head < gi.bo := (hgi.lab _ _ hH).2
  have hlast : s.last < gi.bo := (hgi.lab _ _ hL).2
  have hhtS : (HoonMap.get gi.blocks ht.there).isSome = true :=
    (hgi.fin _ _ hH).tgt _ (by rw [hHf]; exact hop_mem ht)
  have hltS : (HoonMap.get gi.blocks lt.there).isSome = true :=
    (hgi.fin _ _ hL).tgt _ (by rw [hLf]; exact hop_mem lt)
  have hrh : rk → r ht.there < r s.head := fun hk => hri hk _ _ hH _ (by rw [hHf]; exact hop_mem ht)
  have hrl : rk → r lt.there < r s.last := fun hk => hri hk _ _ hL _ (by rw [hLf]; exact hop_mem lt)
  unfold Comp.softFlag at h
  obtain ⟨f0, g1, e1, h⟩ := bindC_some h
  obtain ⟨hb1, hbo1, hd1⟩ := NoB.re g f0 g1 e1
  obtain ⟨fla, g2, e2, h⟩ := bindC_some h
  obtain ⟨hb2, hbo2, hd2⟩ := NoB.reN _ g1 fla g2 e2
  have I2 : Inv Q rk gi r g2 B r1 := (I.nob hb1 hbo1 hd1).nob hb2 hbo2 hd2
  have hF2 : fail < g2.bo ∧ (HoonMap.get g2.blocks fail).isSome = true := by
    rw [hbo2, hbo1, hb2, hb1]; exact hF
  obtain ⟨x, g3, e3, h⟩ := bindC_some h
  obtain ⟨first, f1⟩ := x
  have G2 : Grow (fun t => t = ht.there) g2 g2 := Grow.refl _ I2.drop (fun k b hb => (I2.loc.lab k b hb).2)
  have Lht : Lp (fun t => t = ht.there) g2 g2 ht.there :=
    ⟨I2.loc.ltS (I2.ext.isSome hhtS), I2.ext.isSome hhtS, Or.inl rfl⟩
  obtain ⟨G3, S3, L3⟩ := softFlagLoop_grow f0 _ _ _ _ _ _ e3 G2 Lht
  obtain ⟨B3, r3, I3, hb3⟩ := G3.inv I2.loc I2.rank (r1 ht.there)
    (fun _ t ht' _ => by rw [ht']; exact Nat.le_refl _)
    I2.tq (fun t ht' => by rw [ht']; exact hQht) (fun t h => hn t (Nat.le_trans I2.bo h))
  have hQfirst : Q first := L3.tgt.elim (fun e => by have e' : first = ht.there := e; rw [e']; exact hQht)
    (fun h => hn _ (Nat.le_trans I2.bo h))
  have I03 := I2.trans I3
  have hhead2 : s.head < g2.bo := Nat.lt_of_lt_of_le hhead I2.bo
  have hlast2 : s.last < g2.bo := Nat.lt_of_lt_of_le hlast I2.bo
  obtain ⟨u, g4, e4, h⟩ := bindC_some h
  rw [emir_eqF _ _ I3.drop] at e4
  cases e4
  obtain ⟨bh, hbh, hph⟩ := I03.par _ _ hH
  have I4 := I03.put (b := ⟨[], ops ++ [Pole.imm (A 0) f0], Termin.hop (jmp0 first)⟩) hbh (hph.trans hHp).symm
    (FinOK.hop (t := jmp0 first) L3.blk rfl) (fun hk t ht' => by
      rw [mem_hop ht']
      show r3 first < r3 s.head
      rw [I3.sc _ hhead2]
      exact bnd (hb3 hk first L3) (I2.lt (hgi.ltS hhtS) hhead (hrh hk)))
    (tq_of rfl (fun t ht' => by have e := mem_hop ht'; subst e; exact hQfirst))
  obtain ⟨u', g5, e5, h⟩ := bindC_some h
  rw [emir_eqF _ _ I4.drop] at e5
  cases e5
  have h' : some (f1, _) = some (f, g') := h
  cases h'
  obtain ⟨bl, hbl, hpl⟩ := I4.par _ _ hL
  have hfS : (HoonMap.get g3.blocks fail).isSome = true := by rw [S3.old _ hF2.1]; exact hF2.2
  have I5 := I4.put (b := ⟨[], [], Termin.brz f lt (jmp0 fail)⟩) hbl (hpl.trans hLp).symm
    (FinOK.two (z := lt) (o := jmp0 fail) rfl (fun _ _ _ _ e => by cases e) (I4.ext.isSome hltS) hLa
      (isSome_put hfS) rfl) (fun hk t ht' => by
      have ht'' : t ∈ [lt.there, fail] := ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht''
      rcases ht'' with e | e
      · rw [e]; exact I03.lt (hgi.ltS hltS) hlast (hrl hk)
      · rw [e]
        show r3 fail < r3 s.last
        rw [I3.sc _ hF2.1, I3.sc _ hlast2]
        exact mul_lt_l I3.pos (hFr hk))
    (tq_of rfl (fun t ht' => by
      have ht'' : t ∈ [lt.there, fail] := ht'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht''
      rcases ht'' with e | e
      · rw [e]; exact hQlt
      · rw [e]; exact hFQ))
  exact ⟨_, _, I5⟩

theorem emir_facts {g g' : Gen TM} {o : Nat} {b : Blob} {u : Unit} (he : emir o b g = some (u, g'))
    (hd : g.drop = false) : g' = { g with blocks := HoonMap.put g.blocks o b } := by
  rw [emir_eqF _ _ hd] at he; cases he; rfl

theorem Inv.emir {rk : Prop} {Q : Nat → Prop} {gi g g' : Gen TM} {r r1 : Nat → Nat} {B : Nat} (I : Inv Q rk gi r g B r1) {o : Nat}
    {b0 b : Blob} {u : Unit} (he : emir o b g = some (u, g')) (hb : HoonMap.get g.blocks o = some b0)
    (hp : b.par = b0.par) (hf : FinOK g.blocks b.fin) (hr : rk → ∀ t ∈ finTargets b.fin, r1 t < r1 o)
    (hq : (∀ t ∈ finTargets b.fin, Q t) ∧ (∀ t, bomLabel b.fin = some t → Q t)) :
    Inv Q rk gi r g' B r1 := by
  rw [emir_facts he I.drop]; exact I.put hb hp hf hr hq

theorem emir_bo {g g' : Gen TM} {o : Nat} {b : Blob} {u : Unit} (he : emir o b g = some (u, g'))
    (hd : g.drop = false) : g'.bo = g.bo := by rw [emir_facts he hd]

theorem emir_isSome {g g' : Gen TM} {o : Nat} {b : Blob} {u : Unit} (he : emir o b g = some (u, g'))
    (hd : g.drop = false) {x : Nat} (h : (HoonMap.get g.blocks x).isSome = true) :
    (HoonMap.get g'.blocks x).isSome = true := by rw [emir_facts he hd]; exact isSome_put h

theorem emir_ne {g g' : Gen TM} {o : Nat} {b : Blob} {u : Unit} (he : emir o b g = some (u, g'))
    (hd : g.drop = false) {x : Nat} (hx : x ≠ o) : HoonMap.get g'.blocks x = HoonMap.get g.blocks x := by
  rw [emir_facts he hd]
  show HoonMap.get (HoonMap.put g.blocks o b) x = _
  rw [HoonMap.get_put, if_neg hx]

/-- **The `%mean` branch of `+soft-emit`** (Hoon 5411 to 5431) with the flag path of the tries. -/
theorem softEmitMean_inv {rk : Prop} {Q : Nat → Prop} {gi : Gen TM} {r : Nat → Nat} {s : SoftCall} {ops : List Pole}
    {tries : List (Nat × Nat × Need)} {ht lt : Jmp} {aux : Option (Nat × Noun)} {out plain : Nat}
    {wal : List SoftWalk} {kon : List Pole} {rub : Nat} {g g' : Gen TM} {B : Nat} {r1 : Nat → Nat}
    {hed las : Blob}
    (h : softEmitMean aux out plain (fun fail => softFlag s ops tries ht lt fail) wal kon rub g = some ((), g'))
    (I : Inv Q rk gi r g B r1)
    (hH : HoonMap.get gi.blocks s.head = some hed) (hHp : hed.par = []) (hHf : hed.fin = Termin.hop ht)
    (hL : HoonMap.get gi.blocks s.last = some las) (hLp : las.par = []) (hLf : las.fin = Termin.hop lt)
    (hLa : lt.args = []) (hgi : TermL gi.blocks gi.bo) (hri : rk → RankOK gi.blocks r)
    (E1 : (HoonMap.get gi.blocks out).isSome = true) (E2 : (HoonMap.get gi.blocks plain).isSome = true)
    (E3 : rk → r out < r s.last ∧ r out < r plain)
    (hqi : TgQ Q gi.blocks) (hn : ∀ t, gi.bo ≤ t → Q t) (hQo : Q out) :
    ∃ B' r2, Inv Q rk gi r g' B' r2 := by
  cases aux with
  | none => unfold Comp.softEmitMean at h; cases h
  | some p =>
    obtain ⟨epil, body⟩ := p
    unfold Comp.softEmitMean at h
    obtain ⟨rum, g1, e1, h⟩ := bindC_some h
    obtain ⟨hb1, hbo1, hd1⟩ := NoB.re g rum g1 e1
    have I1 : Inv Q rk gi r g1 B r1 := I.nob hb1 hbo1 hd1
    have hout : out < gi.bo := hgi.ltS E1
    have hplain : plain < gi.bo := hgi.ltS E2
    have hlast : s.last < gi.bo := (hgi.lab _ _ hL).2
    have G1 : Grow (fun t => t = out) g1 g1 := Grow.refl _ I1.drop (fun k b hb => (I1.loc.lab k b hb).2)
    have Lout : Lp (fun t => t = out) g1 g1 out :=
      ⟨I1.loc.ltS (I1.ext.isSome E1), I1.ext.isSome E1, Or.inl rfl⟩
    obtain ⟨join, g2, e2, h⟩ := bindC_some h
    obtain ⟨G2, S2, L2, Bj, -⟩ := emit_hop0 e2 G1 Lout
    obtain ⟨fail0, g3, e3, h⟩ := bindC_some h
    obtain ⟨G3, S3, L3, -, -⟩ := emit_hopA e3 G2 L2 Bj (by simp)
    obtain ⟨fail, g4, e4, h⟩ := bindC_some h
    obtain ⟨G4, S4, L4⟩ := softWalksM_grow _ _ _ _ _ e4 G3 L3
    obtain ⟨Ba, ra, Ia, hba⟩ := G4.inv I1.loc I1.rank (r1 out) (fun _ t ht' _ => by rw [ht']; exact Nat.le_refl _)
      I1.tq (fun t ht' => by rw [ht']; exact hQo) (fun t h => hn t (Nat.le_trans I1.bo h))
    have hQjoin : Q join := L2.tgt.elim (fun e => by rw [e]; exact hQo) (fun h => hn _ (Nat.le_trans I1.bo h))
    have hQfail : Q fail := L4.tgt.elim (fun e => by rw [e]; exact hQo) (fun h => hn _ (Nat.le_trans I1.bo h))
    have I04 := I1.trans Ia
    have Lj4 : Lp (fun t => t = out) g1 g4 join := (L2.stay S3).stay S4
    have Bj4 := (S3.trans S4).get L2.lt Bj
    have hplain1 : plain < g1.bo := Nat.lt_of_lt_of_le hplain I1.bo
    have hlast1 : s.last < g1.bo := Nat.lt_of_lt_of_le hlast I1.bo
    obtain ⟨pla, g5, e5, h⟩ := bindC_some h
    obtain ⟨eg5, hpla⟩ := blobAt_some e5
    rw [eg5] at h
    split at h
    · cases h
    · rename_i hc
      have hpp : pla.par = [] := Classical.byContradiction fun hne => hc (Or.inl hne)
      obtain ⟨u, g6, e6, h⟩ := bindC_some h
      have I6 := I04.emir e6 hpla hpp.symm
        (FinOK.hopA (t := ⟨[Option.none], join⟩) Bj4 (fun _ => by simp)) (fun hk t ht' => by
          rw [mem_hop ht']
          show ra join < ra plain
          rw [Ia.sc _ hplain1]
          exact bnd (hba hk join Lj4) (I1.lt hout hplain (E3 hk).2))
        (tq_of rfl (fun t ht' => by rw [mem_hop ht']; exact hQjoin))
      obtain ⟨f, g7, e7, h⟩ := bindC_some h
      obtain ⟨B7, r7, I7⟩ := softFlag_inv e7 I6 hH hHp hHf hL hLp hLf hLa hgi hri
        ⟨(by rw [emir_bo e6 Ia.drop]; exact L4.lt), emir_isSome e6 Ia.drop L4.blk⟩
        (fun hk => by
          show ra fail < ra s.last
          rw [Ia.sc _ hlast1]
          exact bnd (hba hk fail L4) (I1.lt hout hlast (E3 hk).1))
        hqi hn hQfail
      obtain ⟨epi, g8, e8, h⟩ := bindC_some h
      obtain ⟨eg8, hepi⟩ := blobAt_some e8
      rw [eg8] at h
      split at h
      · cases h
      · rename_i hc2
        have hep : epi.par = [] := Classical.byContradiction fun hne => hc2 (Or.inl hne)
        obtain ⟨t, hfin⟩ : ∃ t, epi.fin = Termin.hop t := by
          cases hf : epi.fin <;> first | exact ⟨_, rfl⟩ | (exfalso; exact hc2 (Or.inr (by rw [hf]; rfl)))
        have hF := I7.loc.fin _ _ hepi
        have hepil : epil < g7.bo := (I7.loc.lab _ _ hepi).2
        have G7 : Grow (fun x => x = t.there) g7 g7 := Grow.refl _ I7.drop (fun k b hb => (I7.loc.lab k b hb).2)
        have key : ∀ g'' : Gen TM, Stay g7 g'' → ∀ j ∈ jmpsOf epi.fin, Lp (fun x => x = t.there) g7 g'' j.there ∧
            (j.args ≠ [] → ∃ b', HoonMap.get g''.blocks j.there = some b' ∧ b'.par ≠ []) := by
          intro g'' S j hj
          obtain ⟨b', hb', hp'⟩ : ∃ b', HoonMap.get g7.blocks j.there = some b' ∧ (j.args ≠ [] → b'.par ≠ []) := by
            by_cases hn : j.args = []
            · obtain ⟨b', hb'⟩ := Option.isSome_iff_exists.mp
                (hF.tgt j.there (by rw [finTargets_jmps]; exact List.mem_map.mpr ⟨j, hj, rfl⟩))
              exact ⟨b', hb', fun h => absurd hn h⟩
            · obtain ⟨b', hb', hp'⟩ := hF.arity j hj hn
              exact ⟨b', hb', fun _ => hp'⟩
          have hjl : j.there < g7.bo := (I7.loc.lab _ _ hb').2
          have hje : j.there = t.there := by
            rw [hfin] at hj
            have hj' : j ∈ [t] := hj
            simp only [List.mem_singleton] at hj'
            rw [hj']
          exact ⟨⟨Nat.lt_of_lt_of_le hjl S.bo, (by rw [S.old _ hjl, hb']; rfl), Or.inl hje⟩,
            fun hn => ⟨b', S.get hjl hb', hp' hn⟩⟩
        have hbm : bomLabel epi.fin = none := by rw [hfin]; rfl
        have hnl : ∀ n r z o, epi.fin ≠ Termin.lti n r z o := fun n r z o e => by rw [hfin] at e; cases e
        obtain ⟨epa, g9, e9, h⟩ := bindC_some h
        obtain ⟨G9, S9, L9, -, -⟩ := emit_grow e9 G7 hbm hnl (key g7 (Stay.refl _))
        obtain ⟨epb, g10, e10, h⟩ := bindC_some h
        obtain ⟨G10, S10, L10, -, -⟩ := emit_grow e10 G9 hbm hnl (key g9 S9)
        have hQt : Q t.there := (I7.tq _ _ hepi).1 _ (by rw [hfin]; exact hop_mem t)
        obtain ⟨Bb, rb, Ib, hbb⟩ := G10.inv I7.loc I7.rank (r7 t.there)
          (fun _ x hx _ => by rw [hx]; exact Nat.le_refl _)
          I7.tq (fun x hx => by rw [hx]; exact hQt) (fun x h => hn x (Nat.le_trans I7.bo h))
        have hQa : Q epa := L9.tgt.elim (fun e => by rw [e]; exact hQt) (fun h => hn _ (Nat.le_trans I7.bo h))
        have hQb : Q epb := L10.tgt.elim (fun e => by rw [e]; exact hQt) (fun h => hn _ (Nat.le_trans I7.bo h))
        have I010 := I7.trans Ib
        have hepi10 := (S9.trans S10).get hepil hepi
        have I11 := I010.emir h hepi10 hep.symm
          (FinOK.two (z := jmp0 epa) (o := jmp0 epb) rfl (fun _ _ _ _ e => by cases e) (L9.stay S10).blk rfl
            L10.blk rfl)
          (fun hk x hx => by
            have hx' : x ∈ [epa, epb] := hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
            have hlt : r7 t.there < r7 epil := I7.rank hk _ _ hepi _ (by rw [hfin]; exact hop_mem t)
            show rb x < rb epil
            rw [Ib.sc _ hepil]
            rcases hx' with e | e
            · rw [e]; exact bnd (hbb hk epa (L9.stay S10)) hlt
            · rw [e]; exact bnd (hbb hk epb L10) hlt)
          (tq_of rfl (fun x hx => by
            have hx' : x ∈ [epa, epb] := hx
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
            rcases hx' with e | e
            · rw [e]; exact hQa
            · rw [e]; exact hQb))
        exact ⟨_, _, I11⟩

/-! ## `+soft-emit` and `+soft-done` -/

/-- **(SOFT-ENT)**: what `+soft-emit` needs of an entry that is not a tail call (`kin` 1) at the state `g` with
the rank `r`, besides its own return: `out`, `plain` and `last` are blocks, `plain` has no parameter, and (where
ranks are asked for) `out` is below `last` and below `plain`. -/
structure SoftEnt (rk : Prop) (g : Gen TM) (r : Nat → Nat) (s : SoftCall) : Prop where
  out : s.kin ≠ 1 → (HoonMap.get g.blocks s.out).isSome = true
  plain : s.kin ≠ 1 → ∃ b, HoonMap.get g.blocks s.plain = some b ∧ b.par = []
  last : s.kin ≠ 1 → (HoonMap.get g.blocks s.last).isSome = true
  rank : rk → s.kin ≠ 1 → r s.out < r s.last ∧ r s.out < r s.plain

theorem SoftEnt.lift {rk : Prop} {Q : Nat → Prop} {g g1 : Gen TM} {r r1 : Nat → Nat} {B : Nat} {s : SoftCall}
    (E : SoftEnt rk g r s) (I : Inv Q rk g r g1 B r1) (hl : TermL g.blocks g.bo) : SoftEnt rk g1 r1 s :=
  ⟨fun hk => I.ext.isSome (E.out hk), fun hk => (by
      obtain ⟨b, hb, hp⟩ := E.plain hk
      obtain ⟨b', hb', hp'⟩ := I.par _ _ hb
      exact ⟨b', hb', hp'.trans hp⟩), fun hk => I.ext.isSome (E.last hk), fun hr hk => (by
      obtain ⟨b, hb, -⟩ := E.plain hk
      exact ⟨I.lt (hl.ltS (E.out hk)) (hl.ltS (E.last hk)) (E.rank hr hk).1,
        I.lt (hl.ltS (E.out hk)) (hl.lab _ _ hb).2 (E.rank hr hk).2⟩)⟩

/-- **`+soft-emit` keeps (TERM), from its return**: at a state that does not drop code, with (TERM) on single
blocks and (where `rk`) a rank that falls along the jumps, and an entry with (SOFT-ENT). -/
theorem softEmit_inv {rk : Prop} {Q : Nat → Prop} {o : Nat} {s : SoftCall} {g g' : Gen TM} {r : Nat → Nat}
    (h : softEmit o s g = some ((), g')) (hd : g.drop = false) (hl : TermL g.blocks g.bo)
    (hr : rk → RankOK g.blocks r) (E : SoftEnt rk g r s)
    (hq : TgQ Q g.blocks) (hn : ∀ t, g.bo ≤ t → Q t) (hQo : s.kin ≠ 1 → Q s.out) :
    ∃ B r', Inv Q rk g r g' B r' := by
  have I0 : Inv Q rk g r g 1 r := Inv.refl hd hl hr hq
  unfold Comp.softEmit at h
  split at h
  · have h' : some ((), g) = some ((), g') := h
    cases h'; exact ⟨1, r, I0⟩
  · cases hax : softAxes s.ned 1 [] with
    | none => rw [hax] at h; cases h
    | some axs =>
      rw [hax] at h
      dsimp only at h
      obtain ⟨x, g1, e1, h⟩ := bindC_some h
      obtain ⟨opsC, topsC⟩ := x
      obtain ⟨hb1, hbo1, hd1⟩ := NoB.softCutsM _ _ _ _ _ _ _ _ _ _ e1
      have I1 : Inv Q rk g r g1 1 r := I0.nob hb1 hbo1 hd1
      dsimp only at h
      split at h
      · cases h
      · obtain ⟨x, g2, e2, h⟩ := bindC_some h
        obtain ⟨hed, ht⟩ := x
        obtain ⟨eg2, hH1, hHp, hHf, hHa⟩ := hopOf_some e2
        rw [eg2] at h
        try dsimp only at h
        split at h
        · exact ⟨_, _, I1.emir h hH1 hHp.symm (I1.loc.fin s.head hed hH1)
            (fun hk t ht' => I1.rank hk s.head hed hH1 t ht') (I1.tq s.head hed hH1)⟩
        · obtain ⟨x, g3, e3, h⟩ := bindC_some h
          obtain ⟨las, lt⟩ := x
          obtain ⟨eg3, hL1, hLp, hLf, hLa⟩ := hopOf_some e3
          rw [eg3] at h
          try dsimp only at h
          obtain ⟨x, g4, e4, h⟩ := bindC_some h
          obtain ⟨wal, kon, rub⟩ := x
          obtain ⟨hb4, hbo4, hd4⟩ := NoB.softConsM _ _ _ _ _ _ _ e4
          have I4 : Inv Q rk g r g4 1 r := I1.nob hb4 hbo4 hd4
          have hH : HoonMap.get g.blocks s.head = some hed := by rw [← hb1]; exact hH1
          have hL : HoonMap.get g.blocks s.last = some las := by rw [← hb1]; exact hL1
          have hlast : s.last < g.bo := (hl.lab _ _ hL).2
          have hltS : (HoonMap.get g.blocks lt.there).isSome = true :=
            (hl.fin _ _ hL).tgt _ (by rw [hLf]; exact hop_mem lt)
          have hrl : rk → r lt.there < r s.last := fun hk => hr hk _ _ hL _ (by rw [hLf]; exact hop_mem lt)
          have hQlt : Q lt.there := (hq _ _ hL).1 _ (by rw [hLf]; exact hop_mem lt)
          try dsimp only at h
          split at h
          · rename_i hk2
            have hk1 : s.kin ≠ 1 := by omega
            exact softEmitMean_inv h I4 hH hHp hHf hL hLp hLf hLa hl hr (E.out hk1)
              (by obtain ⟨b, hb, -⟩ := E.plain hk1; rw [hb]; rfl) (fun hk => E.rank hk hk1) hq hn (hQo hk1)
          · obtain ⟨pes, g5, e5, h⟩ := bindC_some h
            have star : ∃ B5 r5, Inv Q rk g r g5 B5 r5 ∧ pes < g5.bo ∧ (HoonMap.get g5.blocks pes).isSome = true ∧
                Q pes ∧ (rk → r5 pes < r5 s.last) := by
              split at e5
              · have G : Grow (fun _ => False) g4 g4 := Grow.refl _ I4.drop (fun k b hb => (I4.loc.lab k b hb).2)
                obtain ⟨G5, S5, L5, -, -⟩ := emit_leaf e5 G (jumpOpR_leaf _ _ _).1 (jumpOpR_leaf _ _ _).2
                obtain ⟨B5, r5, I5, hb5⟩ := G5.inv I4.loc I4.rank 0 (fun _ t ht' _ => ht'.elim)
                  I4.tq (fun t ht' => ht'.elim) (fun t h => hn t (Nat.le_trans I4.bo h))
                refine ⟨_, _, I4.trans I5, L5.lt, L5.blk,
                  L5.tgt.elim (fun e => e.elim) (fun h => hn _ (Nat.le_trans I4.bo h)), fun hk => ?_⟩
                rw [I5.sc _ (Nat.lt_of_lt_of_le hlast I4.bo)]
                exact bnd (hb5 hk pes L5) (Nat.lt_of_le_of_lt (Nat.zero_le _) (hrl hk))
              · split at e5
                · rename_i hk0
                  have hk1 : s.kin ≠ 1 := by omega
                  obtain ⟨proOpt, ga, ea, e5⟩ := bindC_some e5
                  obtain ⟨hba, hboa, hda⟩ := NoB.re _ _ _ ea
                  obtain ⟨proPes, gb, eb, e5⟩ := bindC_some e5
                  obtain ⟨hbb, hbob, hdb⟩ := NoB.re _ _ _ eb
                  obtain ⟨merged, gc, ec, e5⟩ := bindC_some e5
                  obtain ⟨hbc, hboc, hdc⟩ := NoB.re _ _ _ ec
                  have Ic : Inv Q rk g r gc 1 r := ((I4.nob hba hboa hda).nob hbb hbob hdb).nob hbc hboc hdc
                  have E1 := E.out hk1
                  obtain ⟨bp, hbp, hpp⟩ := E.plain hk1
                  have hout : s.out < g.bo := hl.ltS E1
                  have hplain : s.plain < g.bo := (hl.lab _ _ hbp).2
                  have hplainc : s.plain < gc.bo := Nat.lt_of_lt_of_le hplain Ic.bo
                  have hlastc : s.last < gc.bo := Nat.lt_of_lt_of_le hlast Ic.bo
                  have G : Grow (fun t => t = s.out) gc gc :=
                    Grow.refl _ Ic.drop (fun k b hb => (Ic.loc.lab k b hb).2)
                  have Lout : Lp (fun t => t = s.out) gc gc s.out :=
                    ⟨Ic.loc.ltS (Ic.ext.isSome E1), Ic.ext.isSome E1, Or.inl rfl⟩
                  obtain ⟨merge, gd, ed, e5⟩ := bindC_some e5
                  obtain ⟨Gd, Sd, Ld, Bm, hmn⟩ := emit_hop0 ed G Lout
                  obtain ⟨Bd, rd, Id, hbd⟩ := Gd.inv Ic.loc Ic.rank (r s.out)
                    (fun _ t ht' _ => by rw [ht']; exact Nat.le_refl _)
                    Ic.tq (fun t ht' => by rw [ht']; exact hQo hk1) (fun t h => hn t (Nat.le_trans Ic.bo h))
                  have hQm : Q merge :=
                    Ld.tgt.elim (fun e => by rw [e]; exact hQo hk1) (fun h => hn _ (Nat.le_trans Ic.bo h))
                  have I0d := Ic.trans Id
                  obtain ⟨u, ge, ee, e5⟩ := bindC_some e5
                  obtain ⟨bp', hbp', hpp'⟩ := I0d.par _ _ hbp
                  have Ie := I0d.emir ee hbp' (hpp'.trans hpp).symm
                    (FinOK.hopA (t := ⟨[some proOpt], merge⟩) Bm (fun _ => by simp)) (fun hk t ht' => by
                      rw [mem_hop ht']
                      show rd merge < rd s.plain
                      rw [Id.sc _ hplainc]
                      exact bnd (hbd hk merge Ld) (E.rank hk hk1).2)
                    (tq_of rfl (fun t ht' => by rw [mem_hop ht']; exact hQm))
                  have hmne : merge ≠ s.plain := by omega
                  have Bm' := (emir_ne ee Id.drop hmne).trans Bm
                  have Ge : Grow (fun t => t = merge) ge ge :=
                    Grow.refl _ Ie.drop (fun k b hb => (Ie.loc.lab k b hb).2)
                  have Lm : Lp (fun t => t = merge) ge ge merge :=
                    ⟨(by rw [emir_bo ee Id.drop]; exact Ld.lt), emir_isSome ee Id.drop Ld.blk, Or.inl rfl⟩
                  obtain ⟨G5, S5, L5, -, -⟩ := emit_hopA e5 Ge Lm Bm' (by simp)
                  obtain ⟨B5, r5, I5, hb5⟩ := G5.inv Ie.loc Ie.rank (rd merge)
                    (fun _ t ht' _ => by rw [ht']; exact Nat.le_refl _)
                    Ie.tq (fun t ht' => by rw [ht']; exact hQm) (fun t h => hn t (Nat.le_trans Ie.bo h))
                  refine ⟨_, _, Ie.trans I5, L5.lt, L5.blk,
                    L5.tgt.elim (fun e => by rw [e]; exact hQm) (fun h => hn _ (Nat.le_trans Ie.bo h)),
                    fun hk => ?_⟩
                  have hlaste : s.last < ge.bo := by
                    rw [emir_bo ee Id.drop]; exact Nat.lt_of_lt_of_le hlastc Gd.bo
                  rw [I5.sc _ hlaste]
                  refine bnd (hb5 hk pes L5) ?_
                  show rd merge < rd s.last
                  rw [Id.sc _ hlastc]
                  exact bnd (hbd hk merge Ld) (E.rank hk hk1).1
                · cases e5
            obtain ⟨B5, r5, I5, hp5, hps5, hQp, hpr5⟩ := star
            have hlast5 : s.last < g5.bo := Nat.lt_of_lt_of_le hlast I5.bo
            have G5 : Grow (fun t => t = pes) g5 g5 := Grow.refl _ I5.drop (fun k b hb => (I5.loc.lab k b hb).2)
            obtain ⟨fail0, g6, e6, h⟩ := bindC_some h
            obtain ⟨G6, S6, L6, -, -⟩ := emit_hop0 e6 G5 ⟨hp5, hps5, Or.inl rfl⟩
            obtain ⟨fail, g7, e7, h⟩ := bindC_some h
            obtain ⟨G7, S7, L7⟩ := softWalksM_grow _ _ _ _ _ e7 G6 L6
            obtain ⟨B7, r7, I7, hb7⟩ := G7.inv I5.loc I5.rank (r5 pes)
              (fun _ t ht' _ => by rw [ht']; exact Nat.le_refl _)
              I5.tq (fun t ht' => by rw [ht']; exact hQp) (fun t h => hn t (Nat.le_trans I5.bo h))
            have hQfail : Q fail :=
              L7.tgt.elim (fun e => by rw [e]; exact hQp) (fun h => hn _ (Nat.le_trans I5.bo h))
            have I07 := I5.trans I7
            have hfr : rk → r7 fail < r7 s.last := fun hk => by
              rw [I7.sc _ hlast5]; exact bnd (hb7 hk fail L7) (hpr5 hk)
            try dsimp only at h
            obtain ⟨gg, g8, e8, h⟩ := bindC_some h
            have e8' : some (g7, g7) = some (gg, g8) := e8
            cases e8'
            generalize softFreeF (Map := TM) g7.blocks _ _ _ _ _ = fr at h
            rcases fr with _ | ⟨_ | _⟩
            · cases h
            · obtain ⟨f, g9, e9, h⟩ := bindC_some h
              obtain ⟨B9, r9, I9⟩ := softFlag_inv e9 I07 hH hHp hHf hL hLp hLf hLa hl hr ⟨L7.lt, L7.blk⟩ hfr
                hq hn hQfail
              have h' : some ((), g9) = some ((), g') := h
              cases h'
              exact ⟨_, _, I9⟩
            · obtain ⟨first, g9, e9, h⟩ := bindC_some h
              have hlt7 : (HoonMap.get g7.blocks lt.there).isSome = true := I07.ext.isSome hltS
              have G7' : Grow (fun t => t = lt.there ∨ t = fail) g7 g7 :=
                Grow.refl _ I07.drop (fun k b hb => (I07.loc.lab k b hb).2)
              obtain ⟨G9, S9, L9⟩ := triesFold_grow fail _ (fun nxt x => by obtain ⟨_, _, _⟩ := x; rfl)
                _ _ _ _ _ e9 G7' ⟨L7.lt, L7.blk, Or.inl (Or.inr rfl)⟩
                ⟨I07.loc.ltS hlt7, hlt7, Or.inl (Or.inl rfl)⟩
              obtain ⟨B9, r9, I9, hb9⟩ := G9.inv I07.loc I07.rank (max (r7 lt.there) (r7 fail))
                (fun _ t ht' _ => by
                  rcases ht' with e | e
                  · rw [e]; exact Nat.le_max_left _ _
                  · rw [e]; exact Nat.le_max_right _ _)
                I07.tq (fun t ht' => by
                  rcases ht' with e | e
                  · rw [e]; exact hQlt
                  · rw [e]; exact hQfail) (fun t h => hn t (Nat.le_trans I07.bo h))
              have hQfirst : Q first := L9.tgt.elim
                (fun e => e.elim (fun e => by rw [e]; exact hQlt) (fun e => by rw [e]; exact hQfail))
                (fun h => hn _ (Nat.le_trans I07.bo h))
              have I09 := I07.trans I9
              have hlast7 : s.last < g7.bo := Nat.lt_of_lt_of_le hlast I07.bo
              obtain ⟨u, g10, e10, h⟩ := bindC_some h
              obtain ⟨bh, hbh, hph⟩ := I09.par _ _ hH
              have I10 := I09.emir e10 hbh (hph.trans hHp).symm ((hl.fin _ _ hH).ext I09.ext) (fun hk t ht' =>
                I09.lt (hl.ltS ((hl.fin _ _ hH).tgt t ht')) (hl.lab _ _ hH).2 (hr hk _ _ hH t ht'))
                (hq s.head hed hH)
              obtain ⟨bl, hbl, hpl⟩ := I10.par _ _ hL
              have I11 := I10.emir h hbl (hpl.trans hLp).symm
                (FinOK.hop (t := jmp0 first) (emir_isSome e10 I9.drop L9.blk) rfl) (fun hk t ht' => by
                  rw [mem_hop ht']
                  show r9 first < r9 s.last
                  rw [I9.sc _ hlast7]
                  exact bnd (hb9 hk first L9) (Nat.max_lt.mpr ⟨I07.lt (hl.ltS hltS) hlast (hrl hk), hfr hk⟩))
                (tq_of rfl (fun t ht' => by rw [mem_hop ht']; exact hQfirst))
              exact ⟨_, _, I11⟩

/-- **The fold of `+soft-done` keeps (TERM), from its return.** -/
theorem softDoneL_inv {rk : Prop} {Q : Nat → Prop} : ∀ (l : List (Nat × SoftCall)) (g g' : Gen TM) (r : Nat → Nat),
    softDoneL softEmit l g = some ((), g') → g.drop = false → TermL g.blocks g.bo → (rk → RankOK g.blocks r) →
    (∀ x ∈ l, SoftEnt rk g r x.2) → TgQ Q g.blocks → (∀ t, g.bo ≤ t → Q t) →
    (∀ x ∈ l, x.2.kin ≠ 1 → Q x.2.out) → ∃ B r', Inv Q rk g r g' B r' := by
  intro l
  induction l with
  | nil =>
    intro g g' r h hd hl hr hE hq hn hO
    unfold Comp.softDoneL at h
    have h' : some ((), g) = some ((), g') := h
    cases h'; exact ⟨1, r, Inv.refl hd hl hr hq⟩
  | cons x rest ih =>
    intro g g' r h hd hl hr hE hq hn hO
    obtain ⟨o, s⟩ := x
    unfold Comp.softDoneL at h
    obtain ⟨u, g1, e1, h⟩ := bindC_some h
    obtain ⟨B1, r1, I1⟩ := softEmit_inv e1 hd hl hr (hE (o, s) (List.mem_cons_self ..)) hq hn
      (hO (o, s) (List.mem_cons_self ..))
    obtain ⟨B2, r2, I2⟩ := ih g1 g' r1 h I1.drop I1.loc I1.rank
      (fun x hx => (hE x (List.mem_cons_of_mem _ hx)).lift I1 hl) I1.tq (fun t h => hn t (Nat.le_trans I1.bo h))
      (fun x hx => hO x (List.mem_cons_of_mem _ hx))
    exact ⟨_, _, I1.trans I2⟩

/-- **(TERM) on single blocks through `+soft-done`, from its return**, under (SOFT-ENT) without ranks. -/
theorem softDone_termL {s3 : GenSf TM} {g3 : Gen TM} (h : softDone softEmit TreapMap.tap s3 = some g3)
    (hl : TermL s3.g.blocks s3.g.bo)
    (hE : ∀ x ∈ TreapMap.tap s3.soft, SoftEnt False s3.g (fun _ => 0) x.2) :
    TermL g3.blocks g3.bo ∧ Ext s3.g.blocks g3.blocks := by
  unfold Comp.softDone at h
  by_cases hd : s3.g.drop = true
  · rw [if_pos hd] at h; cases h; exact ⟨hl, Ext.refl _⟩
  · rw [if_neg hd] at h
    cases hL : softDoneL softEmit (TreapMap.tap s3.soft) s3.g with
    | none => rw [hL] at h; cases h
    | some p =>
      rw [hL] at h
      obtain ⟨u, g'⟩ := p
      have h' : some g' = some g3 := h
      cases h'
      obtain ⟨B, r', I⟩ := softDoneL_inv (rk := False) (Q := fun _ => True) _ _ _ (fun _ => 0) hL
        (by simpa using hd) hl (fun hk => hk.elim) hE (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩)
        (fun _ _ => trivial) (fun _ _ _ => trivial)
      exact ⟨I.loc, I.ext⟩

/-- **`+soft-done` makes no label below `bo-gen` a target that was none**, from its return: every label that a
block behind it jumps to, or names in a `%bom`, was a target before or is a new label, when the `out` of every
entry that is no tail call is a target before (its `plain` hops to it: (SOFT-BLK)). -/
theorem softDone_tgt {s3 : GenSf TM} {g3 : Gen TM} (h : softDone softEmit TreapMap.tap s3 = some g3)
    (hl : TermL s3.g.blocks s3.g.bo)
    (hE : ∀ x ∈ TreapMap.tap s3.soft, SoftEnt False s3.g (fun _ => 0) x.2)
    (hO : ∀ x ∈ TreapMap.tap s3.soft, x.2.kin ≠ 1 → Tgt s3.g.blocks x.2.out) :
    ∀ t, Tgt g3.blocks t → Tgt s3.g.blocks t ∨ s3.g.bo ≤ t := by
  have hq0 : TgQ (fun t => Tgt s3.g.blocks t ∨ s3.g.bo ≤ t) s3.g.blocks := fun k b hb =>
    ⟨fun t ht => Or.inl ⟨k, b, hb, Or.inl ht⟩, fun t ht => Or.inl ⟨k, b, hb, Or.inr ht⟩⟩
  have fin : TgQ (fun t => Tgt s3.g.blocks t ∨ s3.g.bo ≤ t) g3.blocks →
      ∀ t, Tgt g3.blocks t → Tgt s3.g.blocks t ∨ s3.g.bo ≤ t := fun hq t ⟨k, b, hb, ht⟩ =>
    ht.elim (fun ht => (hq k b hb).1 t ht) (fun ht => (hq k b hb).2 t ht)
  unfold Comp.softDone at h
  by_cases hd : s3.g.drop = true
  · rw [if_pos hd] at h; cases h; exact fin hq0
  · rw [if_neg hd] at h
    cases hL : softDoneL softEmit (TreapMap.tap s3.soft) s3.g with
    | none => rw [hL] at h; cases h
    | some p =>
      rw [hL] at h
      obtain ⟨u, g'⟩ := p
      have h' : some g' = some g3 := h
      cases h'
      obtain ⟨B, r', I⟩ := softDoneL_inv (rk := False) (Q := fun t => Tgt s3.g.blocks t ∨ s3.g.bo ≤ t) _ _ _
        (fun _ => 0) hL (by simpa using hd) hl (fun hk => hk.elim) hE hq0 (fun _ h => Or.inr h)
        (fun x hx hk => Or.inl (hO x hx hk))
      exact fin I.tq

/-- **(TERM) through `+soft-done`, from its return**, under (SOFT-ENT) with a rank. -/
theorem softDone_term {s3 : GenSf TM} {g3 : Gen TM} (h : softDone softEmit TreapMap.tap s3 = some g3)
    (ht : TermOK s3.g) {r : Nat → Nat} (hr : RankOK s3.g.blocks r)
    (hE : ∀ x ∈ TreapMap.tap s3.soft, SoftEnt True s3.g r x.2) :
    TermOK g3 ∧ Ext s3.g.blocks g3.blocks := by
  unfold Comp.softDone at h
  by_cases hd : s3.g.drop = true
  · rw [if_pos hd] at h; cases h; exact ⟨ht, Ext.refl _⟩
  · rw [if_neg hd] at h
    cases hL : softDoneL softEmit (TreapMap.tap s3.soft) s3.g with
    | none => rw [hL] at h; cases h
    | some p =>
      rw [hL] at h
      obtain ⟨u, g'⟩ := p
      have h' : some g' = some g3 := h
      cases h'
      obtain ⟨B, r', I⟩ := softDoneL_inv (rk := True) (Q := fun _ => True) _ _ _ r hL (by simpa using hd) ht.loc
        (fun _ => hr) hE (fun _ _ _ => ⟨fun _ _ => trivial, fun _ _ => trivial⟩) (fun _ _ => trivial)
        (fun _ _ _ => trivial)
      exact ⟨⟨I.loc, ⟨r', I.rank trivial⟩⟩, I.ext⟩

/-! ## `member`: what is proved of the tail, and what is left -/

/-- **(TERM) at the state of `member` in front of `+soft-done`**: behind the run of the body at mono `|`,
`+collapse-shape`, `+bake-need` and `+coerce-lazy`; the state does not drop code and the entry block is there. -/
theorem member_term {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3)) :
    TermOK st.g ∧ TermOK s3.g ∧ s3.g.drop = false ∧ (HoonMap.get s3.g.blocks r.o).isSome = true := by
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
    memberRes_ret he hh hc hx cape dat
  rw [hres] at hm
  cases hm
  have T1 : TermOK s1.g := P.keeps.g.keep.term termOK_gen0
  have T2 : TermOK g2 := ho.keepsR.keep.term T1
  obtain ⟨u, s', e, k⟩ := coerceLazy_member P hcol ho rg ab
  have h3' : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) := h3
  rw [e] at h3'
  cases h3'
  have T3 : TermOK s3.g := k.g.keep.term T2
  have d1 : s1.g.drop = false := P.keeps.g.keep.drop
  have d2 : g2.drop = false := ho.keepsR.keep.drop.trans d1
  have d3 : s3.g.drop = false := k.g.keep.drop.trans d2
  have b3 : Blk s3.g nex.th.there := (P.th.blk.keep ho.keepsR.keep).keep k.g.keep
  refine ⟨T2, T3, d3, b3.resolve_left (by rw [d3]; simp)⟩

/-- **(SOFT-ENT) from (SOFT-BLK)**: at a state that does not drop code, with (TERM) on single blocks and (where
`rk`) any rank that falls along the jumps, an entry with (SOFT-BLK) has (SOFT-ENT): `plain` hops to `out`, and
`last` is `plain` or hops to it, so the rank of `out` is below both. -/
theorem softEnt_of_blk {rk : Prop} {g : Gen TM} {c : SoftCall} {r : Nat → Nat} (hd : g.drop = false)
    (hl : TermL g.blocks g.bo) (hr : rk → RankOK g.blocks r) (h : SoftBlkP g c) : SoftEnt rk g r c := by
  have key : c.kin ≠ 1 → ∃ b, HoonMap.get g.blocks c.plain = some b ∧ b.par = [] ∧ c.out ∈ finTargets b.fin ∧
      (HoonMap.get g.blocks c.last).isSome = true ∧ (rk → r c.plain ≤ r c.last) := fun hk => by
    have E := h hd hk
    obtain ⟨b, t, hb, hp, hf, et⟩ := E.plain
    refine ⟨b, hb, hp, by rw [hf, ← et]; exact hop_mem t, ?_, fun hrk => ?_⟩
    · rcases E.last with e | ⟨-, -, bl, tl, hbl, -, -⟩
      · rw [e, hb]; rfl
      · rw [hbl]; rfl
    · rcases E.last with e | ⟨-, -, bl, tl, hbl, hfl, etl⟩
      · rw [e]; exact Nat.le_refl _
      · exact Nat.le_of_lt (hr hrk _ bl hbl c.plain (by rw [hfl, ← etl]; exact hop_mem tl))
  refine ⟨fun hk => ?_, fun hk => ?_, fun hk => ?_, fun hrk hk => ?_⟩
  · obtain ⟨b, hb, -, ho, -, -⟩ := key hk
    exact (hl.fin _ b hb).tgt c.out ho
  · obtain ⟨b, hb, hp, -, -, -⟩ := key hk
    exact ⟨b, hb, hp⟩
  · exact (key hk).choose_spec.2.2.2.1
  · obtain ⟨b, hb, -, ho, -, hle⟩ := key hk
    have h1 : r c.out < r c.plain := hr hrk _ b hb c.out ho
    exact ⟨Nat.lt_of_lt_of_le h1 (hle hrk), h1⟩

/-- **(SOFT-BLK) at the state of `member` in front of `+soft-done`** (behind the run at mono `|`,
`+collapse-shape`, `+bake-need`, `+coerce-lazy`): every entry of `soft.gen` has it. -/
theorem member_softBlk {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3)) : SoftBlkOK s3 := by
  obtain ⟨nex, s1, nedF, g2, bak, sur, hrun, P, hcol, ho, nd, rg, pn, ab, hbak, nb, hres⟩ :=
    memberRes_ret he hh hc hx cape dat
  rw [hres] at hm
  cases hm
  have S0 : SoftBlkOK (GenSf.ofGen (gen0 : Gen TM)) := fun l c hc => by
    have hc' : HoonMap.get (HoonMap.empty : TM SoftCall) l = some c := hc
    rw [HoonMap.get_empty] at hc'; cases hc'
  have S1 : SoftBlkOK s1 := S0.keep P.keeps.g.keep P.keeps.soft
  have S2 : SoftBlkOK ({ s1 with g := g2 } : GenSf TM) := fun l c hc => (S1 l c hc).keep ho.keepsR.keep
  obtain ⟨u, s', e, k⟩ := coerceLazy_member P hcol ho rg ab
  have h3' : coerceLazyLS nedF cape nex.th.there nex.laz { s1 with g := g2 } = some ((), s3) := h3
  rw [e] at h3'
  cases h3'
  exact S2.keep k.g.keep k.soft

/-- **(SOFT-ENT) is a theorem** at the state of `member` in front of `+soft-done`: for every entry of
`soft.gen`, with every rank that falls along the jumps of that state. -/
theorem member_softEnt {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3)) {rk : Prop} {rank : Nat → Nat}
    (hr : rk → RankOK s3.g.blocks rank) : ∀ x ∈ TreapMap.tap s3.soft, SoftEnt rk s3.g rank x.2 := by
  obtain ⟨-, T3, d3, -⟩ := member_term he hh hc hx hm h3
  have S3 := member_softBlk he hh hc hx hm h3
  intro x hx'
  obtain ⟨l, c⟩ := x
  exact softEnt_of_blk d3 T3.loc hr (S3 l c ((TreapMap.mem_tap _ _ _).1 hx'))

/-- **What is left of `TailHyp.straight`** besides the return of `+soft-done`: that no block behind `+soft-done`
jumps to the entry block or names it in a `%bom` (the clause `entry`).  (SOFT-ENT) is a theorem since run
thirteen (`member_softEnt`). -/
theorem tailStraight_of {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone softEmit TreapMap.tap s3 = some g3)
    (hent : ∀ k b, HoonMap.get g3.blocks k = some b →
      (∀ t ∈ finTargets b.fin, t ≠ r.o) ∧ bomLabel b.fin ≠ some r.o) :
    StraightPre g3 r.o := by
  obtain ⟨-, T3, d3, b3⟩ := member_term he hh hc hx hm h3
  obtain ⟨rank, hr⟩ := T3.acyc
  obtain ⟨T, E⟩ := softDone_term hs T3 hr (member_softEnt he hh hc hx hm h3 (fun _ => hr))
  exact straightPre_of_term T (E.isSome b3) hent

/-- **The clause `entry` through `+soft-done`** (run thirteen): `StraightPre` behind `+soft-done` from the statics,
the returns, and the clause `entry` at the state `s3` IN FRONT of `+soft-done`: the entry block is no target
there (no terminator jumps to it, no `%bom` names it; row `tailEntryS3`).  `+soft-done` makes no old label a
target that was none (`softDone_tgt`): the old labels its blocks jump to are the `out` of an entry, which `plain`
hops to ((SOFT-BLK)), and the targets of the hops it reads at `head` and `last`. -/
theorem tailStraight_of3 {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone softEmit TreapMap.tap s3 = some g3)
    (hent : ¬ Tgt s3.g.blocks r.o) : StraightPre g3 r.o := by
  obtain ⟨-, T3, d3, b3⟩ := member_term he hh hc hx hm h3
  have S3 := member_softBlk he hh hc hx hm h3
  have hE := member_softEnt he hh hc hx hm h3 (rk := False) (rank := fun _ => 0) (fun h => h.elim)
  have key := softDone_tgt hs T3.loc hE (fun x hx' hk => by
    obtain ⟨l, c⟩ := x
    obtain ⟨b, t, hb, -, hf, ht⟩ := (S3 l c ((TreapMap.mem_tap _ _ _).1 hx') d3 hk).plain
    exact ⟨c.plain, b, hb, Or.inl (by rw [hf, ← ht]; exact hop_mem t)⟩)
  have hno : ¬ Tgt g3.blocks r.o := fun h =>
    (key r.o h).elim hent (fun hle => absurd (T3.loc.ltS b3) (Nat.not_lt.mpr hle))
  exact tailStraight_of he hh hc hx hm h3 hs (fun k b hb =>
    ⟨fun t ht e => hno ⟨k, b, hb, Or.inl (e ▸ ht)⟩, fun e => hno ⟨k, b, hb, Or.inr e⟩⟩)

/-- **`PesHyp.lab` from the return of `+soft-done`**: every block behind it is below `bo-gen`. -/
theorem pesLab_of {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    {r : MemRes LS} {st s3 : GenSf TM} {g3 : Gen TM}
    (hm : memberRes env (sndOf code) nm (Sock.mk cape dat) = some (r, st))
    (h3 : coerceLazyLS r.nedFinal cape r.o r.laz st = some ((), s3))
    (hs : softDone softEmit TreapMap.tap s3 = some g3) :
    ∀ x b, HoonMap.get g3.blocks x = some b → x < g3.bo := by
  obtain ⟨-, T3, -, -⟩ := member_term he hh hc hx hm h3
  obtain ⟨T, -⟩ := softDone_termL hs T3.loc
    (member_softEnt he hh hc hx hm h3 (rk := False) (rank := fun _ => 0) (fun hk => hk.elim))
  exact fun x b hb => (T.lab x b hb).2

/-- **`PesHyp` is a theorem** under the statics (run thirteen): its one clause is `pesLab_of`. -/
theorem pesHyp_of {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code)) {nm : Nomm}
    (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) (cape : Cape) (dat : Noun) :
    PesHyp env (sndOf code) nm cape dat :=
  ⟨fun _ _ _ _ hm h3 hs => pesLab_of he hh hc hx hm h3 hs⟩

/-- **`member` at `%done` returns**, pessimized or not, under the statics, `TailHyp` and a strictly normal
previous shape: `memberDone_pes_ret` without `PesHyp`. -/
theorem memberDone_tail_ret {env : CallEnv} {code : Bell → Option Nomm} (he : SofOK env (sndOf code))
    {nm : Nomm} (hh : Hinted env.cod nm) (hc : Called env nm) (hx : Axis10 nm) {cape : Cape} {dat : Noun}
    (H : TailHyp env (sndOf code) nm cape dat)
    {b : Bell} (hb : b.less = Sock.mk cape dat) (keep : Bool) (was prev : Option NeedOrd) (topB : NeedOrd)
    (hp : ∀ p, prev = some p → SNormO p) :
    (memberDone env (sndOf code) b nm keep was prev topB).isSome = true :=
  memberDone_pes_ret he hh hc hx H (pesHyp_of he hh hc hx cape dat) hb keep was prev topB hp

end Formalization.SkaModel.Total
