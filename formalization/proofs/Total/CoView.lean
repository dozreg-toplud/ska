import proofs.Total.BakeMid
import proofs.Total.GFree

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The path clauses across `+coerce-lazy`, on block graphs (`CoerceMid` part (a))

`+coerce-lazy` meets the need of the walk from the registers of `ned-final`.  In the view of the walk
(`preViewN`, `PreOptN.lean`) the need is met by FILLS: of the sure need in block 0, of an entry at a block in
front of that block, of an entry at a soft label at the end of the head block of its call.  In the view behind
`+coerce-lazy` (`midView`, `FinishMid.lean`) block 0 fills the registers of `ned-final`, and the registers of the
need are defined by real ops: in front of the block of `then.nex` (the sure need), in front of the block of an
entry, in front of the BOND of the call of an entry at a soft label, or by a new request at the end of the head.
So a definition stays in its block or moves from a block to the front of the one block it hops to.

This file is the graph side, with no compiler in it.

* **`CoExt G G' m sur giv F C`**: the local facts.  `G` and `G'` have the same blocks with the same parameters and
  ends; block 0 fills `sur` in `G` and `giv` in `G'` and hops to `m` without arguments; `F x r` says that `r` is
  defined in FRONT of block `x` of `G'`; `C x r` says that `r` is a register that `G'` alone has (a noun consed of
  parts by `+whole-pre`), defined in front of ANOTHER block, and that it is there at the entry of block `x`.
  (`read`) a read of `G'` at block `x` is of a given register, or behind a definition of the block, or of a `C x`
  register, or an OLD read of `G` at the same block such that what was defined before it in `G` and every `F x`
  register is defined before it in `G'`; (`defs`) a definition of `G` at block `x` is one of `G'` at `x`, or the
  end of `x` is a hop without arguments to a block `t` and `F t r`; (`sure`) the registers of `sur` are `F m`;
  (`front`) an `F x` register is defined by block `x` of `G'`; (`cent`, `cedge`, `cdef`) `C` is a local
  availability of `G'`: nothing at block 0, what is `C` at the target of a jump is `C` at its source or defined by
  its source, and a `C` register has a definition.
* **`gInv_co`**: under `CoExt`, the clauses `down`, `first` and `reads` of `GInv` pass from `G` to `G'`; `once`
  is a hypothesis (it is a fact of the lists, proved where they are known).

The clause `first` goes through the local form `AvOK` (`GAvail.lean`) with
`Av' x r := (x ≠ 0 ∧ r ∈ giv) ∨ (avOf G 0 x r ∧ ¬ F x r) ∨ C x r`.

Why `C` is stated by edges and not by a named block: the conses of the sure need stand in front of block `m`, which
block 0 hops to, so they are there at every block but 0 and `m`; the conses of an entry at a soft label stand in
front of the head block of its call and are read in front of the bond, whose one jump in is the hop of the head.
Both are instances of (`cent`, `cedge`); a head block that is also the head of a loop changes nothing, because the
clauses speak of the jumps INTO the block where the register is read, not of the jumps into the block that
defines it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.Opt (ReadAt)

/-- **The local facts of `+coerce-lazy` on the two views** (see the head of the file). -/
structure CoExt (G G' : BG) (m : Nat) (sur giv : List Nat) (F : Nat → Nat → Prop) (C : Nat → Nat → Prop) :
    Prop where
  /-- block 0 of the view of the walk fills the sure need and hops to `m` -/
  g0 : G 0 = some ⟨[], fillOps sur, Termin.hop ⟨[], m⟩⟩
  /-- block 0 of the view behind fills the given registers and hops to `m` -/
  g0' : G' 0 = some ⟨[], fillOps giv, Termin.hop ⟨[], m⟩⟩
  /-- a block of `G'` is a block of `G` with the same parameters and the same end -/
  same : ∀ k, k ≠ 0 → ∀ b', G' k = some b' → ∃ b, G k = some b ∧ b.par = b'.par ∧ b.fin = b'.fin
  /-- a block of `G` is a block of `G'` -/
  same' : ∀ k, k ≠ 0 → ∀ b, G k = some b → ∃ b', G' k = some b'
  /-- a read of `G'`: of a given register, behind a definition of the block, of a register consed in front of
  another block that is there at the entry of this one, or an old read that keeps what was defined before it and
  has the front of the block before it -/
  read : ∀ x, x ≠ 0 → ∀ b b', G x = some b → G' x = some b' → ∀ i r, ReadAt b' i r →
    r ∈ giv ∨ r ∈ (b'.body.take i).filterMap aliasDst ∨ C x r ∨
      ∃ i0, ReadAt b i0 r ∧
        (∀ r', r' ∈ (b.body.take i0).filterMap aliasDst → r' ∈ (b'.body.take i).filterMap aliasDst) ∧
        (∀ r', F x r' → r' ∈ (b'.body.take i).filterMap aliasDst)
  /-- a definition of `G` stays in its block, or moves to the front of the one block its block hops to -/
  defs : ∀ x, x ≠ 0 → ∀ b b', G x = some b → G' x = some b' → ∀ r, r ∈ blockDefs b →
    r ∈ blockDefs b' ∨ ∃ t, b.fin = Termin.hop ⟨[], t⟩ ∧ F t r
  /-- the registers of the sure need are defined in front of block `m` -/
  sure : ∀ r ∈ sur, F m r
  /-- a register of the front of a block is defined by the block -/
  front : ∀ x r, F x r → ∃ b', G' x = some b' ∧ r ∈ blockDefs b'
  /-- no consed register is there at the entry of block 0 -/
  cent : ∀ r, ¬ C 0 r
  /-- a consed register that is there at the target of a jump is there at the entry of its source, or the source
  defines it -/
  cedge : ∀ x b' j, GFrom G' 0 x → G' x = some b' → j ∈ getJmps b'.fin → ∀ r, C j.there r →
    C x r ∨ r ∈ blockDefs b'
  /-- a consed register has a definition -/
  cdef : ∀ x r, C x r → GDefd G' r

variable {G G' : BG} {m : Nat} {sur giv : List Nat} {F : Nat → Nat → Prop} {C : Nat → Nat → Prop}

/-- A block of `G'`, block 0 too, is a block of `G` with the same parameters and the same end. -/
theorem CoExt.blk (X : CoExt G G' m sur giv F C) (k : Nat) (b' : Blob) (h : G' k = some b') :
    ∃ b, G k = some b ∧ b.par = b'.par ∧ b.fin = b'.fin := by
  by_cases h0 : k = 0
  · subst h0
    rw [X.g0'] at h
    cases h
    exact ⟨_, X.g0, rfl, rfl⟩
  · exact X.same k h0 b' h

/-- Reach in `G'` is reach in `G`. -/
theorem CoExt.reach (X : CoExt G G' m sur giv F C) {x z : Nat} (h : GFrom G' x z) : GFrom G x z :=
  gFrom_same (fun k b' hb' => by
    obtain ⟨b, hb, -, hf⟩ := X.blk k b' hb'
    exact ⟨b, hb, hf⟩) h

/-- A register with a definition in `G` has one in `G'`. -/
theorem CoExt.defd (X : CoExt G G' m sur giv F C) {r : Nat} (h : GDefd G r) : GDefd G' r := by
  obtain ⟨o, b, hb, hr⟩ := h
  by_cases h0 : o = 0
  · subst h0
    rw [X.g0] at hb
    cases hb
    rw [blockDefs_fill] at hr
    obtain ⟨b', hb', hd⟩ := X.front m r (X.sure r hr)
    exact ⟨m, b', hb', hd⟩
  · obtain ⟨b', hb'⟩ := X.same' o h0 b hb
    rcases X.defs o h0 b b' hb hb' r hr with c | ⟨t, -, hF⟩
    · exact ⟨o, b', hb', c⟩
    · obtain ⟨b2, hb2, hd⟩ := X.front t r hF
      exact ⟨t, b2, hb2, hd⟩

/-- **The availability of the view behind `+coerce-lazy`**: a given register, anywhere but in block 0; or a
register that was available in the view of the walk and is not defined in front of the block; or a consed
register that is there. -/
def avCo (G : BG) (giv : List Nat) (F : Nat → Nat → Prop) (C : Nat → Nat → Prop) (x r : Nat) : Prop :=
  (x ≠ 0 ∧ r ∈ giv) ∨ (avOf G 0 x r ∧ ¬ F x r) ∨ C x r

/-- `avCo` is a local availability of `G'`. -/
theorem CoExt.avOK (X : CoExt G G' m sur giv F C) (hG : GInv (fun _ => False) G 0) :
    AvOK G' 0 (avCo G giv F C) := by
  have hA := av_of_first hG.gFirst
  refine ⟨fun r hr => ?_, fun x b' j hx hb' hj r hr => ?_, fun x b' i r hx hb' hr hd => ?_⟩
  · rcases hr with ⟨h0, -⟩ | ⟨ha, -⟩ | hc
    · exact h0 rfl
    · exact hA.ent r ha
    · exact X.cent r hc
  · obtain ⟨b, hb, hpar, hfin⟩ := X.blk x b' hb'
    rcases hr with ⟨-, hg⟩ | ⟨ha, hnF⟩ | hc
    rotate_left 2
    · exact (X.cedge x b' j hx hb' hj r hc).imp (fun c => Or.inr (Or.inr c)) id
    · by_cases h0 : x = 0
      · subst h0
        rw [X.g0'] at hb'
        cases hb'
        right
        rw [blockDefs_fill]
        exact hg
      · exact Or.inl (Or.inl ⟨h0, hg⟩)
    · have hj0 : j ∈ getJmps b.fin := by rw [hfin]; exact hj
      rcases hA.edge x b j (X.reach hx) hb hj0 r ha with c | c
      · by_cases hF : F x r
        · obtain ⟨b2, hb2, hd⟩ := X.front x r hF
          rw [hb'] at hb2
          cases hb2
          exact Or.inr hd
        · exact Or.inl (Or.inr (Or.inl ⟨c, hF⟩))
      · by_cases h0 : x = 0
        · subst h0
          rw [X.g0] at hb
          cases hb
          rw [blockDefs_fill] at c
          have e : j = ⟨[], m⟩ := hop_jmp hj0
          subst e
          exact absurd (X.sure r c) hnF
        · rcases X.defs x h0 b b' hb hb' r c with c2 | ⟨t, ht, hF⟩
          · exact Or.inr c2
          · rw [ht] at hj0
            have e : j = ⟨[], t⟩ := hop_jmp hj0
            subst e
            exact absurd hF hnF
  · by_cases h0 : x = 0
    · subst h0
      rw [X.g0'] at hb'
      cases hb'
      exact (fill_noread hr rfl).elim
    · obtain ⟨b, hb, hpar, hfin⟩ := X.same x h0 b' hb'
      rcases X.read x h0 b b' hb hb' i r hr with c | c | c | ⟨i0, hr0, hkeep, hfr⟩
      · exact Or.inr (Or.inr (Or.inl ⟨h0, c⟩))
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr (Or.inr (Or.inr c)))
      · have hd0 : GDefd G r := by
          rcases hG.reads x b i0 r (X.reach hx) hb hr0 with c | c
          · exact c
          · exact c.elim
        rcases hA.read x b i0 r (X.reach hx) hb hr0 hd0 with c | c | c
        · exact Or.inl (by rw [← hpar]; exact c)
        · exact Or.inr (Or.inl (hkeep r c))
        · by_cases hF : F x r
          · exact Or.inr (Or.inl (hfr r hF))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hF⟩)))

/-- **The path clauses across `+coerce-lazy`**: `down`, `first` and `reads` pass from the view of the walk to
the view behind; `once` is a fact of the lists. -/
theorem gInv_co (X : CoExt G G' m sur giv F C) (hG : GInv (fun _ => False) G 0)
    (honce : ∀ r s s', GFrom G' 0 s.1 → GDefSite G' r s → GFrom G' 0 s'.1 → GDefSite G' r s' → s = s') :
    GInv (fun _ => False) G' 0 := by
  refine ⟨fun y b' j hb' hj r hr z bz' hz hbz' => ?_, first_of_av (X.avOK hG), honce,
    fun o b' i r ho hb' hr => ?_⟩
  · obtain ⟨b, hb, -, hfin⟩ := X.blk y b' hb'
    obtain ⟨bz, hbz, hpar, -⟩ := X.blk z bz' hbz'
    rw [← hpar]
    exact hG.down y b j hb (by rw [hfin]; exact hj) r hr z bz (X.reach hz) hbz
  · left
    by_cases h0 : o = 0
    · subst h0
      rw [X.g0'] at hb'
      cases hb'
      exact (fill_noread hr rfl).elim
    · obtain ⟨b, hb, hpar, hfin⟩ := X.same o h0 b' hb'
      rcases X.read o h0 b b' hb hb' i r hr with c | c | c | ⟨i0, hr0, -, -⟩
      · exact ⟨0, _, X.g0', by rw [blockDefs_fill]; exact c⟩
      · refine ⟨o, b', hb', List.mem_append_right _ ?_⟩
        obtain ⟨op, hop, hd⟩ := List.mem_filterMap.mp c
        exact List.mem_filterMap.mpr ⟨op, List.mem_of_mem_take hop, hd⟩
      · exact X.cdef o r c
      · rcases hG.reads o b i0 r (X.reach ho) hb hr0 with c | c
        · exact X.defd c
        · exact c.elim

end Formalization.SkaModel.Total
