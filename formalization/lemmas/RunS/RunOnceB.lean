import lemmas.RunS.RunHop

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # Single assignment of the raw blocks: `RawOnceB` (track RN1, run forty-seven, 2026-12-23)

The clause (RAW-ONCE) of the walk's law, the field `once` of `BlkShape` (`RunBlkShape.lean`, which imports this
file): a register has one defining place (a parameter of a block or an op of a block) among all the blocks of the
state.  Track V's text is `RawOnce s = OnceAll (HoonMap.get s.g.blocks)` (`RunViewOf.lean` 965), which sits ABOVE
the laws (`RunViewOf.lean` imports `lemmas/Total/PreGraph`, which reaches `RunLaw.lean`), so the field is stated
here in its own text, the two halves of V's `onceAll_of_blocks`:

* `BlkOnceB b` (V's `BlkOnce`, `RunViewOfOnce.lean` 52, word for word): no destination twice in the body, and no
  parameter is a destination;
* `apart`: two blocks define no register in common.

`rawOnceB_iff : RawOnceB s ↔ Total.RawOnce s` is in `RunOnceBEq.lean` (above V's files).

The kit: `DefFresh s l` (no block of the state defines a register of `l`: what a site owes for the registers that
its new block or its new ops define; from `StOK.defs` for new registers, from (ONCE) `NoDef` for the registers of
a need), `RawOnceB.same`, `.emitS`, `.prep`, `.prep1`, `.fresh`, and the one step lemma `RawOnceB.ofMap` (the cut
of `+meet-lax` moves the body of a block to a new label).
-/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- A block defines a register at one place: no destination twice, and no parameter is a destination (track V's
`BlkOnce`, word for word). -/
def BlkOnceB (b : Blob) : Prop :=
  (b.body.filterMap Opt.aliasDst).Nodup ∧ ∀ r ∈ b.par, r ∉ b.body.filterMap Opt.aliasDst

/-- **(RAW-ONCE)**: a register has one defining place among all the blocks of the state. -/
structure RawOnceB (s : GenSf TM) : Prop where
  /-- every block defines a register at one place -/
  blk : ∀ o b, HoonMap.get s.g.blocks o = some b → BlkOnceB b
  /-- two blocks define no register in common -/
  apart : ∀ r o o' b b', HoonMap.get s.g.blocks o = some b → HoonMap.get s.g.blocks o' = some b' →
    r ∈ Opt.blockDefs b → r ∈ Opt.blockDefs b' → o = o'

/-- No block of the state defines a register of `l`. -/
def DefFresh (s : GenSf TM) (l : List Nat) : Prop :=
  ∀ r ∈ l, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ Opt.blockDefs b

theorem defFresh_nil (s : GenSf TM) : DefFresh s [] := fun _ h => by cases h

theorem DefFresh.append {s : GenSf TM} {l l' : List Nat} (h : DefFresh s l) (h' : DefFresh s l') :
    DefFresh s (l ++ l') := fun r hr => (List.mem_append.1 hr).elim (h r) (h' r)

theorem DefFresh.sub {s : GenSf TM} {l l' : List Nat} (h : DefFresh s l) (hl : ∀ r ∈ l', r ∈ l) : DefFresh s l' :=
  fun r hr => h r (hl r hr)

/-- Registers at or above a bound of the definitions of the state. -/
theorem DefFresh.of_ge {s : GenSf TM} {N : Nat} {l : List Nat}
    (hd : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ Opt.blockDefs b, x < N)
    (hl : ∀ r ∈ l, N ≤ r) : DefFresh s l := fun r hr o b hb hm => by
  have h1 := hd o b hb r (List.mem_append_right _ hm)
  have h2 := hl r hr
  omega

/-- Registers at or above `re-gen` of a well formed state. -/
theorem StOK.defFresh {s : GenSf TM} (h : StOK s) {l : List Nat} (hl : ∀ r ∈ l, s.g.re ≤ r) : DefFresh s l :=
  DefFresh.of_ge h.defs hl

theorem StOKw.defFresh {s : GenSf TM} (h : StOKw s) {l : List Nat} (hl : ∀ r ∈ l, s.g.re ≤ r) : DefFresh s l :=
  DefFresh.of_ge h.defs hl

/-- A register that nothing of the state writes ((ONCE), `NoDef`) and that is no proxy is defined by no raw
block. -/
theorem NoDef.fresh1 {s : GenSf TM} {x : Nat} (h : NoDef s x) (hx : HoonMap.get s.g.cond x = none) :
    ∀ o b, HoonMap.get s.g.blocks o = some b → x ∉ Opt.blockDefs b := fun o b hb hm => by
  have h1 := h.blk_raw hb x (List.mem_append_right _ hm)
  have h2 : unproxy s.g.cond x = x := by unfold unproxy; rw [hx]
  exact h1 h2

/-- Registers that nothing of the state writes and that are no proxies. -/
theorem DefFresh.of_noDef {s : GenSf TM} {l : List Nat}
    (hl : ∀ r ∈ l, NoDef s r ∧ HoonMap.get s.g.cond r = none) : DefFresh s l :=
  fun r hr => (hl r hr).1.fresh1 (hl r hr).2

/-- Each register is new or one that nothing writes. -/
theorem DefFresh.of_either {s : GenSf TM} (hok : StOK s) {l : List Nat}
    (hl : ∀ r ∈ l, s.g.re ≤ r ∨ (NoDef s r ∧ HoonMap.get s.g.cond r = none)) : DefFresh s l :=
  fun r hr o b hb hm => by
    rcases hl r hr with h | h
    · have := hok.defs o b hb r (List.mem_append_right _ hm); omega
    · exact h.1.fresh1 h.2 o b hb hm

theorem DefFresh.same {s s' : GenSf TM} {l : List Nat} (h : DefFresh s l) (e : s'.g.blocks = s.g.blocks) :
    DefFresh s' l := fun r hr o b hb => h r hr o b (by rw [← e]; exact hb)

/-- Across a step whose blocks define what blocks before defined, and registers that are none of `l`. -/
theorem DefFresh.step {s s' : GenSf TM} {l : List Nat} (h : DefFresh s l)
    (hb : ∀ o b', HoonMap.get s'.g.blocks o = some b' → ∀ r ∈ Opt.blockDefs b',
      r ∉ l ∨ ∃ o0 b, HoonMap.get s.g.blocks o0 = some b ∧ r ∈ Opt.blockDefs b) : DefFresh s' l :=
  fun r hr o b' hb' hm => by
    rcases hb o b' hb' r hm with h1 | ⟨o0, b, h0, h1⟩
    · exact h1 hr
    · exact h r hr o0 b h0 h1

/-- Across `+emit` of a block that defines none of the registers. -/
theorem DefFresh.emitS {s : GenSf TM} {l : List Nat} (h : DefFresh s l) {b : Blob}
    (hb : ∀ r ∈ l, r ∉ Opt.blockDefs b) : DefFresh (emitS s b) l := by
  refine h.step fun o b' hg r hr => ?_
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · cases hg
    exact Or.inl fun hl => hb r hl hr
  · exact Or.inr ⟨o, b', hg, hr⟩

/-- A block without ops. -/
theorem blkOnceB_nil (par : List Nat) (fin : Termin) : BlkOnceB ⟨par, [], fin⟩ :=
  ⟨List.nodup_nil, fun _ _ h => by simp at h⟩

/-- A block without parameters. -/
theorem blkOnceB_ops {ops : List Pole} (fin : Termin) (h : (ops.filterMap Opt.aliasDst).Nodup) :
    BlkOnceB ⟨[], ops, fin⟩ := ⟨h, fun _ hr => by cases hr⟩

theorem BlkOnceB.defs_nodup {b : Blob} (h : BlkOnceB b) (hp : b.par.Nodup) : (Opt.blockDefs b).Nodup := by
  unfold Opt.blockDefs
  exact List.nodup_append.2 ⟨hp, h.1, fun a ha b' hb' e => h.2 a ha (e ▸ hb')⟩

/-- Ops in front of a block: their destinations are distinct and none is a definition of the block. -/
theorem BlkOnceB.front {b : Blob} (h : BlkOnceB b) {K : List Pole} (hn : (K.filterMap Opt.aliasDst).Nodup)
    (hf : ∀ r ∈ K.filterMap Opt.aliasDst, r ∉ Opt.blockDefs b) : BlkOnceB ⟨b.par, K ++ b.body, b.fin⟩ := by
  refine ⟨?_, fun r hr hm => ?_⟩
  · show ((K ++ b.body).filterMap Opt.aliasDst).Nodup
    rw [List.filterMap_append]
    exact List.nodup_append.2 ⟨hn, h.1, fun a ha b' hb' e =>
      hf a ha (by unfold Opt.blockDefs; exact List.mem_append_right _ (e ▸ hb'))⟩
  · have hm' : r ∈ (K ++ b.body).filterMap Opt.aliasDst := hm
    rw [List.filterMap_append] at hm'
    rcases List.mem_append.1 hm' with h1 | h1
    · exact hf r h1 (by unfold Opt.blockDefs; exact List.mem_append_left _ hr)
    · exact h.2 r hr h1

theorem mem_blockDefs_front {b : Blob} {K : List Pole} {r : Nat}
    (h : r ∈ Opt.blockDefs (⟨b.par, K ++ b.body, b.fin⟩ : Blob)) :
    r ∈ K.filterMap Opt.aliasDst ∨ r ∈ Opt.blockDefs b := by
  simp only [Opt.blockDefs, List.filterMap_append, List.mem_append] at h ⊢
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h)

/-- **The one step lemma of (RAW-ONCE).**  Every block of the new state defines a register at one place; a
register that the block at `o` defines is one of the new definitions `D o`, or a definition of the old block at
`f o`; no two blocks of the new state come from one old block; the new definitions are defined by no old block,
and no two labels share one. -/
theorem RawOnceB.ofMap {s s' : GenSf TM} (h : RawOnceB s) (f : Nat → Option Nat) (D : Nat → List Nat)
    (hblk : ∀ o b', HoonMap.get s'.g.blocks o = some b' → BlkOnceB b')
    (hsrc : ∀ o b', HoonMap.get s'.g.blocks o = some b' → ∀ r ∈ Opt.blockDefs b',
      r ∈ D o ∨ ∃ o0 b, f o = some o0 ∧ HoonMap.get s.g.blocks o0 = some b ∧ r ∈ Opt.blockDefs b)
    (hinj : ∀ o o' o0, (HoonMap.get s'.g.blocks o).isSome = true → (HoonMap.get s'.g.blocks o').isSome = true →
      f o = some o0 → f o' = some o0 → o = o')
    (hD : ∀ o, (HoonMap.get s'.g.blocks o).isSome = true → DefFresh s (D o))
    (hDD : ∀ o o' r, (HoonMap.get s'.g.blocks o).isSome = true → (HoonMap.get s'.g.blocks o').isSome = true →
      r ∈ D o → r ∈ D o' → o = o') : RawOnceB s' := by
  refine ⟨hblk, fun r o o' b b' hb hb' hr hr' => ?_⟩
  have so : (HoonMap.get s'.g.blocks o).isSome = true := by rw [hb]; rfl
  have so' : (HoonMap.get s'.g.blocks o').isSome = true := by rw [hb']; rfl
  rcases hsrc o b hb r hr with h1 | ⟨o0, b0, e0, g0, m0⟩
  · rcases hsrc o' b' hb' r hr' with h2 | ⟨o1, b1, e1, g1, m1⟩
    · exact hDD o o' r so so' h1 h2
    · exact absurd m1 (hD o so r h1 o1 b1 g1)
  · rcases hsrc o' b' hb' r hr' with h2 | ⟨o1, b1, e1, g1, m1⟩
    · exact absurd m0 (hD o' so' r h2 o0 b0 g0)
    · have e : o0 = o1 := h.apart r o0 o1 b0 b1 g0 g1 m0 m1
      subst e
      exact hinj o o' o0 so so' e0 e1

/-- A step that changes no block. -/
theorem RawOnceB.same {s s' : GenSf TM} (h : RawOnceB s) (e : s'.g.blocks = s.g.blocks) : RawOnceB s' :=
  ⟨fun o b hb => h.blk o b (by rw [← e]; exact hb),
    fun r o o' b b' hb hb' => h.apart r o o' b b' (by rw [← e]; exact hb) (by rw [← e]; exact hb')⟩

/-- **A step in the shape of `StOK_grow`**: every block of the new state is the old block at its label, or a
block `N o` that defines a register at one place, defines nothing that an old block defines, and shares no
definition with another new block. -/
theorem RawOnceB.fresh {s s' : GenSf TM} (h : RawOnceB s)
    (hb : ∀ o b, HoonMap.get s'.g.blocks o = some b → HoonMap.get s.g.blocks o = some b ∨
      (BlkOnceB b ∧ DefFresh s (Opt.blockDefs b)))
    (hn : ∀ o o' b b', HoonMap.get s'.g.blocks o = some b → HoonMap.get s'.g.blocks o' = some b' →
      HoonMap.get s.g.blocks o ≠ some b → HoonMap.get s.g.blocks o' ≠ some b' →
      ∀ r ∈ Opt.blockDefs b, r ∈ Opt.blockDefs b' → o = o') : RawOnceB s' := by
  refine ⟨fun o b hg => ?_, fun r o o' b b' hg hg' hr hr' => ?_⟩
  · rcases hb o b hg with h1 | h1
    · exact h.blk o b h1
    · exact h1.1
  · by_cases c : HoonMap.get s.g.blocks o = some b
    · by_cases c' : HoonMap.get s.g.blocks o' = some b'
      · exact h.apart r o o' b b' c c' hr hr'
      · exact absurd hr (((hb o' b' hg').resolve_left c').2 r hr' o b c)
    · by_cases c' : HoonMap.get s.g.blocks o' = some b'
      · exact absurd hr' (((hb o b hg).resolve_left c).2 r hr o' b' c')
      · exact hn o o' b b' hg hg' c c' r hr hr'

/-- **The step of `+emit`**: the new block defines a register at one place, and no block of the state defines one
of its registers. -/
theorem RawOnceB.emitS {s : GenSf TM} (h : RawOnceB s) {b : Blob} (hb : BlkOnceB b)
    (hf : DefFresh s (Opt.blockDefs b)) : RawOnceB (emitS s b) := by
  have hg : ∀ k, HoonMap.get (RunSpec.emitS s b).g.blocks k =
      if k = s.g.bo then some b else HoonMap.get s.g.blocks k :=
    fun k => by
      show HoonMap.get (HoonMap.put s.g.blocks s.g.bo b) k = _
      rw [HoonMap.get_put]
  refine ⟨fun o b' hb' => ?_, fun r o o' b1 b2 h1 h2 hr hr' => ?_⟩
  · rw [hg] at hb'
    split at hb'
    · cases hb'; exact hb
    · exact h.blk o b' hb'
  · rw [hg] at h1 h2
    split at h1
    · rename_i e1
      cases h1
      split at h2
      · rename_i e2; rw [e1, e2]
      · exact absurd hr' (hf r hr o' b2 h2)
    · split at h2
      · cases h2
        exact absurd hr (hf r hr' o b1 h1)
      · exact h.apart r o o' b1 b2 h1 h2 hr hr'

/-- **Ops put in front of the blocks** (`Prep`, `+add-ops`, a walk): at every block the destinations of the ops
are distinct and defined by no block of the state, and no two blocks get one destination. -/
theorem RawOnceB.prep {s s' : GenSf TM} (h : RawOnceB s) {K : Nat → List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩)
    (hK : ∀ o, (HoonMap.get s.g.blocks o).isSome = true →
      ((K o).filterMap Opt.aliasDst).Nodup ∧ DefFresh s ((K o).filterMap Opt.aliasDst))
    (hKK : ∀ o o' r, (HoonMap.get s.g.blocks o).isSome = true → (HoonMap.get s.g.blocks o').isSome = true →
      r ∈ (K o).filterMap Opt.aliasDst → r ∈ (K o').filterMap Opt.aliasDst → o = o') : RawOnceB s' := by
  have old : ∀ o b', HoonMap.get s'.g.blocks o = some b' →
      ∃ b, HoonMap.get s.g.blocks o = some b ∧ b' = ⟨b.par, K o ++ b.body, b.fin⟩ := by
    intro o b' hg
    rw [hbl] at hg
    cases h0 : HoonMap.get s.g.blocks o with
    | none => rw [h0] at hg; cases hg
    | some b0 => rw [h0] at hg; cases hg; exact ⟨b0, rfl, rfl⟩
  have som : ∀ o, (HoonMap.get s'.g.blocks o).isSome = true → (HoonMap.get s.g.blocks o).isSome = true := by
    intro o ho
    rw [hbl] at ho
    cases h0 : HoonMap.get s.g.blocks o with
    | none => rw [h0] at ho; cases ho
    | some b0 => rfl
  refine h.ofMap some (fun o => (K o).filterMap Opt.aliasDst) (fun o b' hg => ?_) (fun o b' hg r hr => ?_)
    (fun o o' o0 _ _ e e' => by cases e; cases e'; rfl) (fun o ho => (hK o (som o ho)).2)
    (fun o o' r ho ho' => hKK o o' r (som o ho) (som o' ho'))
  · obtain ⟨b, h0, rfl⟩ := old o b' hg
    have hk := hK o (by rw [h0]; rfl)
    exact (h.blk o b h0).front hk.1 (fun r hr => hk.2 r hr o b h0)
  · obtain ⟨b, h0, rfl⟩ := old o b' hg
    rcases mem_blockDefs_front hr with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨o, b, rfl, h0, h1⟩

/-- Ops put in front of ONE block. -/
theorem RawOnceB.prep1 {s s' : GenSf TM} (h : RawOnceB s) {x : Nat} {K : List Pole}
    (hbl : ∀ o, HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, (if o = x then K else []) ++ b.body, b.fin⟩)
    (hn : (K.filterMap Opt.aliasDst).Nodup) (hf : DefFresh s (K.filterMap Opt.aliasDst)) : RawOnceB s' := by
  refine h.prep (K := fun o => if o = x then K else []) hbl (fun o _ => ?_) (fun o o' r _ _ hr hr' => ?_)
  · by_cases e : o = x
    · rw [if_pos e]; exact ⟨hn, hf⟩
    · rw [if_neg e]; exact ⟨List.nodup_nil, defFresh_nil s⟩
  · by_cases e : o = x
    · by_cases e' : o' = x
      · rw [e, e']
      · rw [if_neg e'] at hr'; cases hr'
    · rw [if_neg e] at hr; cases hr

/-- The definitions of the blocks behind a walk that only adds blocks (`+mono-try-call`): a register of `l`, a
register at or above `re-gen` of the state before, or a definition of a block before. -/
def DefsIn (s s' : GenSf TM) (l : List Nat) : Prop :=
  ∀ o b, HoonMap.get s'.g.blocks o = some b → ∀ d ∈ Opt.blockDefs b,
    d ∈ l ∨ s.g.re ≤ d ∨ ∃ o0 b0, HoonMap.get s.g.blocks o0 = some b0 ∧ d ∈ Opt.blockDefs b0

theorem DefsIn.refl (s : GenSf TM) (l : List Nat) : DefsIn s s l :=
  fun o b hb d hd => Or.inr (Or.inr ⟨o, b, hb, hd⟩)

theorem DefsIn.wide {s s' : GenSf TM} {l m : List Nat} (h : DefsIn s s' l) (hl : ∀ d ∈ l, d ∈ m) :
    DefsIn s s' m := fun o b hb d hd => (h o b hb d hd).imp_left (hl d)

/-- To a state with the same blocks. -/
theorem DefsIn.same {s s1 s2 : GenSf TM} {l : List Nat} (h : DefsIn s s1 l) (e : s2.g.blocks = s1.g.blocks) :
    DefsIn s s2 l := fun o b hb => h o b (by rw [← e]; exact hb)

/-- From an earlier base state with the same blocks. -/
theorem DefsIn.base {s0 s s' : GenSf TM} {l : List Nat} (h : DefsIn s s' l) (e : s.g.blocks = s0.g.blocks)
    (hre : s0.g.re ≤ s.g.re) : DefsIn s0 s' l :=
  fun o b hb d hd => by
    rcases h o b hb d hd with h1 | h1 | ⟨o0, b0, h0, h1⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl (Nat.le_trans hre h1))
    · exact Or.inr (Or.inr ⟨o0, b0, by rw [← e]; exact h0, h1⟩)

theorem DefsIn.trans {s s' s'' : GenSf TM} {l l' m : List Nat} (h1 : DefsIn s s' l) (h2 : DefsIn s' s'' l')
    (hre : s.g.re ≤ s'.g.re) (hl : ∀ d ∈ l, d ∈ m) (hl' : ∀ d ∈ l', d ∈ m) : DefsIn s s'' m :=
  fun o b hb d hd => by
    rcases h2 o b hb d hd with h | h | ⟨o0, b0, h0, h⟩
    · exact Or.inl (hl' d h)
    · exact Or.inr (Or.inl (Nat.le_trans hre h))
    · rcases h1 o0 b0 h0 d h with h' | h' | h'
      · exact Or.inl (hl d h')
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr h')

/-- `+emit` of a block that defines registers of `l` and registers at or above `re-gen` of the base. -/
theorem DefsIn.emitS {s s1 : GenSf TM} {l : List Nat} (h : DefsIn s s1 l) {b : Blob}
    (hb : ∀ d ∈ Opt.blockDefs b, d ∈ l ∨ s.g.re ≤ d) : DefsIn s (emitS s1 b) l := by
  intro o b' hg d hd
  simp only [RunSpec.emitS, HoonMap.get_put] at hg
  split at hg
  · cases hg
    rcases hb d hd with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  · exact h o b' hg d hd

/-- Registers below `re-gen` of the base that no block before defines and that are none of `l` are defined by
no block behind the walk. -/
theorem DefsIn.fresh {s s' : GenSf TM} {l m : List Nat} (h : DefsIn s s' l) (hf : DefFresh s m)
    (hm : ∀ k ∈ m, k ∉ l ∧ k < s.g.re) : DefFresh s' m :=
  fun r hr o b hb hd => by
    rcases h o b hb r hd with h1 | h1 | ⟨o0, b0, h0, h1⟩
    · exact (hm r hr).1 h1
    · have := (hm r hr).2; omega
    · exact hf r hr o0 b0 h0 h1

/-- The tactic of the auto-param `hon` of the emit lemmas of `BlkShape`: no op, or ops written out that have no
destination, or one destination. -/
macro "once_nd" : tactic => `(tactic| first
  | exact List.nodup_nil
  | simp [Opt.aliasDst])

/-- The tactic of the auto-param `hon` of `BlkShape.emitS` / `.emitSM`: a block without ops, or without
parameters and with ops written out. -/
macro "once_blk" : tactic => `(tactic| first
  | exact blkOnceB_nil _ _
  | exact blkOnceB_ops _ (by once_nd))

/-- The tactic of the auto-param `hfr` of the emit lemmas of `BlkShape`: the new block defines no register. -/
macro "def_fresh" : tactic => `(tactic| first
  | exact defFresh_nil _
  | (intro r hr; simp [Opt.blockDefs, Opt.aliasDst] at hr))

/-- `def_new hok`: the definitions written out are at or above `re-gen` of the well formed state of `hok`, which
has the blocks of the state of the goal. -/
macro "def_new" h:term : tactic =>
  `(tactic| exact DefFresh.same (StOK.defFresh $h (by simp [Opt.aliasDst, Opt.blockDefs] <;> omega)) rfl)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.RawOnceB.ofMap
#print axioms Formalization.SkaModel.RunSpec.RawOnceB.emitS
#print axioms Formalization.SkaModel.RunSpec.RawOnceB.prep
#print axioms Formalization.SkaModel.RunSpec.RawOnceB.fresh
#print axioms Formalization.SkaModel.RunSpec.DefFresh.of_noDef
