import lemmas.RunS.RunLook

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (TERM): a terminator is well formed (track TOT, run twelve, 2026-12-21)

`+to-straight` chases every jump of every terminator (`+chase`, `+chase-fin`).  Its crash sites ask of the block
graph: a target is a block, the label of a `[%bom `o]` is a block, a jump into a block that `+bypassable` takes
carries no argument, no `%lti`, the jumps make no circle, the label 0 names no block.  `TermOK g` is those clauses
as ONE invariant of the state that every arm that writes a block keeps:

* `lab`: a block is at a label from 1 up, below `bo-gen`;
* `fin` (`FinOK`): every target of the terminator is a block; the label of a `%bom` is a block; the terminator is
  no `%lti`; a jump that carries an argument goes to a block that has a parameter (so not into a block that
  `+bypassable` takes: such a block has none);
* `acyc`: a rank falls along the targets.

The arms that write a block: `+emit` (`TermB.put_new`: a new label, the targets are blocks), `+emir` at a label
that `+oo` gave (the same), `+add-ops` and the `jab` of `+sect` (`TermB.put_old`, `Acyc.put_same`: the targets
stay), `+insert-hop` of `+meet-lax` (the one arm that moves a target: `TermB.insertHop` of `TermHop.lean`, by a rank
written out).

Executed (harness HT1, run V1): rows `totTermLab`, `totTermTgt`, `totTermBom`, `totTermNoLti`, `totTermArity`,
`totTermAcyc` at the first and at the last state of every sub-run, both modes.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)

/-- The label of a `[%bom `o]`. -/
def bomLabel : Termin → Option Nat
  | Termin.bom (some x) => some x
  | _ => none

/-- The jumps of a terminator. -/
def jmpsOf : Termin → List Jmp
  | Termin.lti _ _ z o => [z, o]
  | Termin.clq _ z o => [z, o]
  | Termin.eqq _ _ z o => [z, o]
  | Termin.brn _ z o => [z, o]
  | Termin.brz _ z o => [z, o]
  | Termin.hop t => [t]
  | _ => []

theorem finTargets_jmps (f : Termin) : finTargets f = (jmpsOf f).map (·.there) := by
  cases f <;> rfl

/-- A terminator is well formed in the block map `bl`. -/
structure FinOK (bl : TM Blob) (f : Termin) : Prop where
  tgt : ∀ t ∈ finTargets f, (HoonMap.get bl t).isSome = true
  bom : ∀ x, bomLabel f = some x → (HoonMap.get bl x).isSome = true
  nolti : ∀ n r z o, f ≠ Termin.lti n r z o
  arity : ∀ j ∈ jmpsOf f, j.args ≠ [] → ∃ b', HoonMap.get bl j.there = some b' ∧ b'.par ≠ []

/-- `bl'` has every block of `bl`, and a block with a parameter keeps having one. -/
def Ext (bl bl' : TM Blob) : Prop :=
  ∀ k b, HoonMap.get bl k = some b → ∃ b', HoonMap.get bl' k = some b' ∧ (b.par ≠ [] → b'.par ≠ [])

theorem Ext.refl (bl : TM Blob) : Ext bl bl := fun _ b h => ⟨b, h, id⟩

theorem Ext.isSome {bl bl' : TM Blob} (e : Ext bl bl') {k : Nat} (h : (HoonMap.get bl k).isSome = true) :
    (HoonMap.get bl' k).isSome = true := by
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨b', hb', -⟩ := e k b hb
  rw [hb']; rfl

theorem FinOK.ext {bl bl' : TM Blob} {f : Termin} (h : FinOK bl f) (e : Ext bl bl') : FinOK bl' f :=
  ⟨fun t ht => e.isSome (h.tgt t ht), fun x hx => e.isSome (h.bom x hx), h.nolti, fun j hj ha => by
    obtain ⟨b', hb', hp⟩ := h.arity j hj ha
    obtain ⟨b'', hb'', hp'⟩ := e _ b' hb'
    exact ⟨b'', hb'', hp' hp⟩⟩

/-- A block at a new label. -/
theorem Ext.put_new {bl : TM Blob} {o : Nat} (hn : HoonMap.get bl o = none) (b : Blob) :
    Ext bl (HoonMap.put bl o b) := fun k b0 h => by
  refine ⟨b0, ?_, id⟩
  rw [HoonMap.get_put, if_neg (fun e => by rw [e, hn] at h; cases h)]; exact h

/-- A block put over a block: a parameter stays. -/
theorem Ext.put_old {bl : TM Blob} {o : Nat} {b0 b : Blob} (hb : HoonMap.get bl o = some b0)
    (hp : b0.par ≠ [] → b.par ≠ []) : Ext bl (HoonMap.put bl o b) := fun k b1 h => by
  rw [HoonMap.get_put]
  by_cases e : k = o
  · rw [if_pos e]
    rw [e, hb] at h; cases h
    exact ⟨b, rfl, hp⟩
  · rw [if_neg e]; exact ⟨b1, h, id⟩

/-- The clauses of (TERM) on single blocks. -/
structure TermL (bl : TM Blob) (bo : Nat) : Prop where
  pos : 0 < bo
  lab : ∀ o b, HoonMap.get bl o = some b → 0 < o ∧ o < bo
  fin : ∀ o b, HoonMap.get bl o = some b → FinOK bl b.fin

/-- The jumps make no circle: a rank falls along the targets. -/
def Acyc (bl : TM Blob) : Prop :=
  ∃ rank : Nat → Nat, ∀ o b, HoonMap.get bl o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o

theorem TermL.le {bl : TM Blob} {bo bo' : Nat} (h : TermL bl bo) (hle : bo ≤ bo') : TermL bl bo' :=
  ⟨Nat.lt_of_lt_of_le h.pos hle, fun o b hb => ⟨(h.lab o b hb).1, Nat.lt_of_lt_of_le (h.lab o b hb).2 hle⟩, h.fin⟩

/-- The two maps answer `get` alike. -/
theorem TermL.congr {bl bl' : TM Blob} {bo : Nat} (h : TermL bl bo)
    (e : ∀ k, HoonMap.get bl' k = HoonMap.get bl k) : TermL bl' bo :=
  ⟨h.pos, fun o b hb => h.lab o b (by rw [← e]; exact hb), fun o b hb =>
    (h.fin o b (by rw [← e]; exact hb)).ext fun k b0 h0 => ⟨b0, by rw [e]; exact h0, id⟩⟩

theorem Acyc.congr {bl bl' : TM Blob} (h : Acyc bl) (e : ∀ k, HoonMap.get bl' k = HoonMap.get bl k) :
    Acyc bl' := by
  obtain ⟨rank, hr⟩ := h
  exact ⟨rank, fun o b hb => hr o b (by rw [← e]; exact hb)⟩

/-- **A block at a new label** (`+emit`, and `+emir` at a label that `+oo` gave): its terminator is well formed
in the map before. -/
theorem TermL.put_new {bl : TM Blob} {bo o : Nat} {b : Blob} (h : TermL bl bo)
    (hn : HoonMap.get bl o = none) (h0 : 0 < o) (hlt : o < bo) (hf : FinOK bl b.fin) :
    TermL (HoonMap.put bl o b) bo := by
  have e := Ext.put_new hn b
  refine ⟨h.pos, fun k x hx => ?_, fun k x hx => ?_⟩
  · rw [HoonMap.get_put] at hx
    by_cases ek : k = o
    · rw [ek]; exact ⟨h0, hlt⟩
    · rw [if_neg ek] at hx; exact h.lab k x hx
  · rw [HoonMap.get_put] at hx
    by_cases ek : k = o
    · rw [if_pos ek] at hx; cases hx; exact hf.ext e
    · rw [if_neg ek] at hx; exact (h.fin k x hx).ext e

/-- **A block put over a block**: the new terminator is well formed in the map before, and a parameter stays. -/
theorem TermL.put_old {bl : TM Blob} {bo o : Nat} {b0 b : Blob} (h : TermL bl bo)
    (hb : HoonMap.get bl o = some b0) (hf : FinOK bl b.fin) (hp : b0.par ≠ [] → b.par ≠ []) :
    TermL (HoonMap.put bl o b) bo := by
  have e := Ext.put_old (b := b) hb hp
  refine ⟨h.pos, fun k x hx => ?_, fun k x hx => ?_⟩
  · rw [HoonMap.get_put] at hx
    by_cases ek : k = o
    · rw [ek]; exact h.lab o b0 hb
    · rw [if_neg ek] at hx; exact h.lab k x hx
  · rw [HoonMap.get_put] at hx
    by_cases ek : k = o
    · rw [if_pos ek] at hx; cases hx; exact hf.ext e
    · rw [if_neg ek] at hx; exact (h.fin k x hx).ext e

/-- The largest rank of a list of labels. -/
def lmax (f : Nat → Nat) : List Nat → Nat
  | [] => 0
  | t :: ts => max (f t) (lmax f ts)

theorem le_lmax (f : Nat → Nat) : ∀ {l : List Nat} {t : Nat}, t ∈ l → f t ≤ lmax f l
  | [], _, h => by cases h
  | a :: l, t, h => by
    rcases List.mem_cons.mp h with e | h'
    · rw [e]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (le_lmax f h') (Nat.le_max_right _ _)

/-- A block at a new label whose targets are blocks of the map before: nothing jumps to it yet. -/
theorem Acyc.put_new {bl : TM Blob} {bo o : Nat} {b : Blob} (h : Acyc bl) (hl : TermL bl bo)
    (hn : HoonMap.get bl o = none) (ht : ∀ t ∈ finTargets b.fin, (HoonMap.get bl t).isSome = true) :
    Acyc (HoonMap.put bl o b) := by
  obtain ⟨rank, hr⟩ := h
  have hne : ∀ t, (HoonMap.get bl t).isSome = true → t ≠ o := fun t h e => by rw [e, hn] at h; cases h
  refine ⟨fun x => if x = o then lmax rank (finTargets b.fin) + 1 else rank x, fun k x hx t htt => ?_⟩
  rw [HoonMap.get_put] at hx
  by_cases ek : k = o
  · rw [if_pos ek] at hx; cases hx
    dsimp only
    rw [if_neg (hne t (ht t htt)), if_pos ek]
    exact Nat.lt_succ_of_le (le_lmax rank htt)
  · rw [if_neg ek] at hx
    dsimp only
    rw [if_neg (hne t ((hl.fin k x hx).tgt t htt)), if_neg ek]
    exact hr k x hx t htt

/-- A block put over a block with the same targets. -/
theorem Acyc.put_same {bl : TM Blob} {o : Nat} {b0 b : Blob} (h : Acyc bl)
    (hb : HoonMap.get bl o = some b0) (ht : finTargets b.fin = finTargets b0.fin) :
    Acyc (HoonMap.put bl o b) := by
  obtain ⟨rank, hr⟩ := h
  refine ⟨rank, fun k x hx t htt => ?_⟩
  rw [HoonMap.get_put] at hx
  by_cases ek : k = o
  · rw [if_pos ek] at hx; cases hx
    rw [ek]; exact hr o b0 hb t (by rw [← ht]; exact htt)
  · rw [if_neg ek] at hx; exact hr k x hx t htt

/-- (TERM) of a block map with its `bo-gen`. -/
structure TermB (bl : TM Blob) (bo : Nat) : Prop where
  loc : TermL bl bo
  acyc : Acyc bl

theorem TermB.le {bl : TM Blob} {bo bo' : Nat} (h : TermB bl bo) (hle : bo ≤ bo') : TermB bl bo' :=
  ⟨h.loc.le hle, h.acyc⟩

theorem TermB.congr {bl bl' : TM Blob} {bo : Nat} (h : TermB bl bo)
    (e : ∀ k, HoonMap.get bl' k = HoonMap.get bl k) : TermB bl' bo :=
  ⟨h.loc.congr e, h.acyc.congr e⟩

theorem TermB.put_new {bl : TM Blob} {bo o : Nat} {b : Blob} (h : TermB bl bo)
    (hn : HoonMap.get bl o = none) (h0 : 0 < o) (hlt : o < bo) (hf : FinOK bl b.fin) :
    TermB (HoonMap.put bl o b) bo :=
  ⟨h.loc.put_new hn h0 hlt hf, h.acyc.put_new h.loc hn hf.tgt⟩

/-- A block put over a block: the same targets, the same `%bom` label, a parameter stays, and its jumps with an
argument go to blocks with a parameter. -/
theorem TermB.put_old {bl : TM Blob} {bo o : Nat} {b0 b : Blob} (h : TermB bl bo)
    (hb : HoonMap.get bl o = some b0) (ht : finTargets b.fin = finTargets b0.fin)
    (hbm : bomLabel b.fin = bomLabel b0.fin) (hl : ∀ n r z o', b.fin ≠ Termin.lti n r z o')
    (hp : b0.par ≠ [] → b.par ≠ [])
    (ha : ∀ j ∈ jmpsOf b.fin, j.args ≠ [] → ∃ b', HoonMap.get bl j.there = some b' ∧ b'.par ≠ []) :
    TermB (HoonMap.put bl o b) bo :=
  ⟨h.loc.put_old hb ⟨fun t htt => (h.loc.fin o b0 hb).tgt t (by rw [← ht]; exact htt),
      fun x hx => (h.loc.fin o b0 hb).bom x (by rw [← hbm]; exact hx), hl, ha⟩ hp,
    h.acyc.put_same hb ht⟩

/-- The same terminator and the same parameters (`+add-ops`). -/
theorem TermB.put_body {bl : TM Blob} {bo o : Nat} {b0 : Blob} (h : TermB bl bo)
    (hb : HoonMap.get bl o = some b0) (body : List Pole) :
    TermB (HoonMap.put bl o { b0 with body := body }) bo :=
  h.put_old hb rfl rfl (h.loc.fin o b0 hb).nolti id (h.loc.fin o b0 hb).arity

/-- The empty map. -/
theorem TermB.empty {bo : Nat} (hbo : 0 < bo) : TermB (HoonMap.empty : TM Blob) bo :=
  ⟨⟨hbo, fun o b h => (by rw [HoonMap.get_empty] at h; cases h), fun o b h => (by rw [HoonMap.get_empty] at h; cases h)⟩,
    ⟨fun _ => 0, fun o b h => (by rw [HoonMap.get_empty] at h; cases h)⟩⟩

/-- **(TERM)** of a state: `TermB` of its blocks and its `bo-gen`. -/
abbrev TermOK (g : Gen TM) : Prop := TermB g.blocks g.bo

/-- No block is at `bo-gen` or above. -/
theorem TermB.fresh {bl : TM Blob} {bo o : Nat} (h : TermB bl bo) (ho : bo ≤ o) : HoonMap.get bl o = none := by
  cases hb : HoonMap.get bl o with
  | none => rfl
  | some b => exact absurd (h.loc.lab o b hb).2 (Nat.not_lt.mpr ho)

/-! ## The terminators that the arms emit -/

/-- A terminator with no jump and no label. -/
theorem FinOK.leaf {bl : TM Blob} {f : Termin} (hj : jmpsOf f = []) (hb : bomLabel f = none) : FinOK bl f := by
  refine ⟨fun t ht => ?_, fun x hx => ?_, fun n r z o e => ?_, fun j hj' => ?_⟩
  · rw [finTargets_jmps, hj] at ht; cases ht
  · rw [hb] at hx; cases hx
  · rw [e] at hj; cases hj
  · rw [hj] at hj'; cases hj'

/-- A hop with no argument to a block. -/
theorem FinOK.hop {bl : TM Blob} {t : Jmp} (hb : (HoonMap.get bl t.there).isSome = true) (ha : t.args = []) :
    FinOK bl (Termin.hop t) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun n r z o e => ?_, fun j hj hn => ?_⟩
  · simp only [finTargets, List.mem_singleton] at hx; rw [hx]; exact hb
  · cases hx
  · cases e
  · simp only [jmpsOf, List.mem_singleton] at hj; rw [hj] at hn; exact absurd ha hn

/-- A hop with arguments to a block that has a parameter. -/
theorem FinOK.hopA {bl : TM Blob} {t : Jmp} {b' : Blob} (hb : HoonMap.get bl t.there = some b')
    (hp : t.args ≠ [] → b'.par ≠ []) : FinOK bl (Termin.hop t) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun n r z o e => ?_, fun j hj hn => ?_⟩
  · simp only [finTargets, List.mem_singleton] at hx; rw [hx, hb]; rfl
  · cases hx
  · cases e
  · simp only [jmpsOf, List.mem_singleton] at hj; rw [hj] at hn ⊢; exact ⟨b', hb, hp hn⟩

/-- A terminator with two jumps, neither with an argument, to two blocks. -/
theorem FinOK.two {bl : TM Blob} {f : Termin} {z o : Jmp} (hj : jmpsOf f = [z, o])
    (hl : ∀ n r z' o', f ≠ Termin.lti n r z' o')
    (hz : (HoonMap.get bl z.there).isSome = true) (haz : z.args = [])
    (ho : (HoonMap.get bl o.there).isSome = true) (hao : o.args = []) : FinOK bl f := by
  have hbm : bomLabel f = none := by cases f <;> first | rfl | cases hj
  refine ⟨fun t ht => ?_, fun x hx => ?_, hl, fun j hj' hn => ?_⟩
  · rw [finTargets_jmps, hj] at ht
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with e | e <;> rw [e] <;> assumption
  · rw [hbm] at hx; cases hx
  · rw [hj] at hj'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj'
    rcases hj' with e | e
    · rw [e] at hn; exact absurd haz hn
    · rw [e] at hn; exact absurd hao hn

end Formalization.SkaModel.Total
