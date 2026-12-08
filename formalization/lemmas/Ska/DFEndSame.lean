import lemmas.Ska.DFEndStep
import lemmas.Ska.DFEndBare

/-! # `DFG` through the steps that keep the stack (track O51w)

`KUStepsGS.sameS` (`kuStepsGS_of`'s `hsame`) asks the state invariant at every stack to follow every step of the
class `NCRh Hh` (`NCR` at the default): every `NC` step that keeps `RG`.  `DFG` cannot follow every such step: `NC`
admits `+emit` of any block with no parameter (a block that defines an orphan's original) and `+add-ops` of any
ops in front.  The steps the run puts through `same` / `sameS` are six (`+re`, `+id`, `getCond`, `+set-tag`,
`doneBlocks`, `+need-ord-alloc-regs`; `RawInvCLKURunS.lean`, `RawInvCLKURunCases.lean`), and each meets the class
**`NeuDF`** (`NeuK` at every pre-state that does not drop): the blocks below `bo`, `cond` and the drop flag kept,
`bo` and `re` grown, and every new block below the new `bo`, jumping to new labels, defining and reading only
registers below the new `re`, the definitions fresh.

* **`dfGS_neuK`**: `DFG` and `DFSide` after a step that meets `NeuK` (`dfG_neutral` and `dfSide_walk` with no op in
  front, the soft map kept, no exempt read).
* **`dfGS_sameS`**: `sameS` at `DI := DFG ∧ DFSide`, the class `NeuDF`, the flag `False` and `Nw = true` (at
  `Nw = false` `+soft-new` alone is asked, after which `DFSt` is false: `not_dfSt_softNew`), every potential `Rq`.
* `neuDF_re`, `neuDF_idM`, `neuDF_getCond`, `neuDF_setTag`, `neuDF_doneBlocks`, `neuDF_needOrdAllocRegs`: the six
  steps are in the class.

`kuStepsGS_of` asks `hsame` at the class `NCR`; `dfGS_sameS` fits it once the calculus narrows the class of
`same` / `sameS` by `NeuDF` (as `NCRh false` narrows it by `NoTr`): the ONE premise of the field (KIND: class
narrowing; the six run steps PROVED in it).

FINDING (track O51w, scratch `track-o51/w/w1.lean`): `+forl` (`kuStepsGS_of`'s `hforl`) does NOT keep `DFG` as a step of
its own: at 60 of 118 `+forl` steps of the registered compiles and the 396 witnesses `DFOrph` fails after it (its
join defines `+collapse-lazy-atom`'s fresh `r`, and a register whose original is `r` is live at an entry), and holds again after
the `%clq` / `%eqq` tail that follows (118 of 118). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A step from `g` to `g'` as `DFG` reads a step that keeps the stack** (track O51w): `bo` and `re` grow, the
drop flag stays off, `cond` and every block below the old `bo` are kept; every new block (from the old `bo` on) is
below the new `bo`, jumps to labels from the old `bo` on and below the new one, defines only fresh registers (from
the old `re` on) and reads first only registers below the new `re`. -/
structure NeuK (g g' : Comp.Gen Map) : Prop where
  bo : g.bo ≤ g'.bo
  re : g.re ≤ g'.re
  drop : g'.drop = false
  cond : g'.cond = g.cond
  old : ∀ k, k < g.bo → HoonMap.get g'.blocks k = HoonMap.get g.blocks k
  lab : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → k < g'.bo
  jmp : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ j ∈ getJmps b.fin, g.bo ≤ j.there ∧ j.there < g'.bo
  def_ : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ d ∈ blockDefs b, g.re ≤ d ∧ d < g'.re
  rd : ∀ k b, g.bo ≤ k → HoonMap.get g'.blocks k = some b → ∀ z, BlockRF b z → z < g'.re

/-- **The class of the steps that keep `DFG`** (track O51w): `NeuK` from every state that does not drop and has every
block below `bo` (`LabLt`, `RG`'s). -/
def NeuDF {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', g.drop = false → LabLt g → m g = some (x, g') → NeuK g g'

/-- `NeuK` with no change of the blocks, `bo`, `cond` or the drop flag. -/
theorem NeuK.of_blocks {g g' : Comp.Gen Map} (hl : LabLt g) (hd : g.drop = false) (hb : g'.blocks = g.blocks) (hbo : g'.bo = g.bo)
    (hc : g'.cond = g.cond) (hdr : g'.drop = g.drop) (hr : g.re ≤ g'.re) : NeuK g g' where
  bo := Nat.le_of_eq hbo.symm
  re := hr
  drop := hdr.trans hd
  cond := hc
  old k _ := by rw [hb]
  lab k b hk h := by rw [hb] at h; exact absurd (hl k b h) (by omega)
  jmp k b hk h := by rw [hb] at h; exact absurd (hl k b h) (by omega)
  def_ k b hk h := by rw [hb] at h; exact absurd (hl k b h) (by omega)
  rd k b hk h := by rw [hb] at h; exact absurd (hl k b h) (by omega)

/-- `NeuK` keeps `LabLt`. -/
theorem NeuK.labLt {g g' : Comp.Gen Map} (h : NeuK g g') (hl : LabLt g) : LabLt g' := fun k b hb => by
  by_cases hk : k < g.bo
  · rw [h.old k hk] at hb; exact Nat.lt_of_lt_of_le (hl k b hb) h.bo
  · exact h.lab k b (Nat.not_lt.mp hk) hb

/-- `NeuK` is transitive. -/
theorem NeuK.trans {g g1 g2 : Comp.Gen Map} (h1 : NeuK g g1) (h2 : NeuK g1 g2) : NeuK g g2 := by
  have hold2 : ∀ k, k < g1.bo → HoonMap.get g2.blocks k = HoonMap.get g1.blocks k := h2.old
  refine ⟨Nat.le_trans h1.bo h2.bo, Nat.le_trans h1.re h2.re, h2.drop, h2.cond.trans h1.cond,
    fun k hk => (hold2 k (Nat.lt_of_lt_of_le hk h1.bo)).trans (h1.old k hk), ?_, ?_, ?_, ?_⟩
  all_goals intro k b hk hb
  all_goals by_cases hk1 : k < g1.bo
  all_goals first
    | (rw [hold2 k hk1] at hb) | skip
  · exact Nat.lt_of_lt_of_le hk1 h2.bo
  · exact h2.lab k b (Nat.not_lt.mp hk1) hb
  · exact fun j hj => ⟨(h1.jmp k b hk hb j hj).1, Nat.lt_of_lt_of_le (h1.jmp k b hk hb j hj).2 h2.bo⟩
  · exact fun j hj => ⟨Nat.le_trans h1.bo (h2.jmp k b (Nat.not_lt.mp hk1) hb j hj).1,
      (h2.jmp k b (Nat.not_lt.mp hk1) hb j hj).2⟩
  · exact fun d hd => ⟨(h1.def_ k b hk hb d hd).1, Nat.lt_of_lt_of_le (h1.def_ k b hk hb d hd).2 h2.re⟩
  · exact fun d hd => ⟨Nat.le_trans h1.re (h2.def_ k b (Nat.not_lt.mp hk1) hb d hd).1,
      (h2.def_ k b (Nat.not_lt.mp hk1) hb d hd).2⟩
  · exact fun z hz => Nat.lt_of_lt_of_le (h1.rd k b hk hb z hz) h2.re
  · exact h2.rd k b (Nat.not_lt.mp hk1) hb

/-- `NeuDF` of a bind. -/
theorem NeuDF.bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : NeuDF m) (hf : ∀ a, NeuDF (f a)) :
    NeuDF (m >>= f) := fun g x g' hd hl e => by
  rw [bind_apply] at e
  obtain ⟨⟨a, g1⟩, e1, e2⟩ := Option.bind_eq_some_iff.mp e
  have k1 := hm g a g1 hd hl e1
  exact k1.trans (hf a g1 x g' k1.drop (k1.labLt hl) e2)

/-- **`DFG` and `DFSide` after a step that meets `NeuK`** (track O51w): `dfG_neutral` and `dfSide_walk` with no op
in front (`F := []`), the soft map kept (`noAsk`), no exempt read and the same stack.  A new definition is no key
of `cond`: it is fresh, and a key from `re` on is its own original (`DFSt.unp`) while every original is below `re`
(`DFSide.cond`). -/
theorem dfGS_neuK [MapKeys Map] {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map}
    (D : DFG Gs s) (St : DFSide Gs s) (K : NeuK s.g g') : DFG Gs ⟨g', s.soft⟩ ∧ DFSide Gs ⟨g', s.soft⟩ := by
  have hP : ∀ k, k < s.g.bo → HoonMap.get g'.blocks k = (HoonMap.get s.g.blocks k).map (pre ([] : List Pole)) :=
    fun k hk => by rw [K.old k hk]; cases HoonMap.get s.g.blocks k <;> simp [pre_nil]
  have hnk : ∀ d, s.g.re ≤ d → HoonMap.get g'.cond d = Option.none := fun d hd => by
    rw [K.cond]
    cases hc : HoonMap.get s.g.cond d with
    | none => rfl
    | some p =>
      have h1 := St.cond d p.1 p.2 hc
      have h2 := D.unp d (Or.inl hd)
      have h3 : unproxy s.g.cond d = p.1 := by simp [unproxy, hc]
      omega
  have N : DFNeu (elsV Gs) (elsV Gs) (fun t => ∃ e ∈ Gs, t ∈ gTgts e.1) (fun _ => ([] : List Pole)) s.g g'
      (fun _ _ => False) :=
    { bo := K.bo, re := K.re, body := hP
      newDef := fun k b hk hb d hd => ⟨(K.def_ k b hk hb d hd).1, (K.def_ k b hk hb d hd).2,
        hnk d (K.def_ k b hk hb d hd).1⟩
      frontDef := fun k d hd => by simp [defsOf] at hd
      key := fun r h => absurd (by rw [K.cond]) h
      read := fun k z h => h.elim
      jmp := fun k b hk hb j hj => Or.inl (K.jmp k b hk hb j hj).1 }
  refine ⟨dfG_neutral (Gs' := Gs) (X := noAsk) D St N (ReqGrow.refl _ _) (fun _ _ _ h => absurd h List.not_mem_nil)
    (fun _ => Iff.rfl) (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h) (fun _ _ h => h.elim) (candC_false _ _ _)
    (MarkSub.refl _) D.apart,
    dfSide_walk (Gs' := Gs) (X := noAsk) (E := fun _ _ => False) St hP
      (fun k b hk hb => ⟨K.lab k b hk hb, fun j hj => (K.jmp k b hk hb j hj).2, fun z hz =>
        hz.elim (K.rd k b hk hb z) fun hd => (K.def_ k b hk hb z hd).2⟩)
      K.bo K.re K.drop (fun r w l h => Or.inl (by rw [← K.cond]; exact h)) (ReqGrow.refl _ _) (fun _ _ h => h.elim)
      (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ => Iff.rfl) (fun _ _ h => Or.inl h)
      (fun z q hz => (St.vbo z q (Nat.le_trans K.bo hz)).2) (fun k z h => by simp [OpsRF, defsOf] at h)⟩

/-- **An orphan stays an orphan through a step that meets `NeuK`** (track DF1): `OrphA` (`DFOrph`'s first
alternative: the original below `re`, undefined modulo `unproxy`, of no stack tree and of no req need) at the same
stack after the step.  `cond` is kept, so the original is; an old block is kept; a new block defines only registers
from the old `re` on, each its own original (`DFSt.unp`), and the orphan's original is below the old `re`.  For the
steps outside the class (the block-emitting fields) the same frame is inside each field lemma and is not exported. -/
theorem orphA_neuK [MapKeys Map] {Γ : Type} [GMark Γ] {Gs : List (GEl S Γ)} {s : GenSf Map} {g' : Comp.Gen Map} {z : Nat}
    (D : DFG Gs s) (K : NeuK s.g g') (h : OrphA Gs s.g s.soft z) : OrphA Gs g' s.soft z := by
  unfold OrphA at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  rw [K.cond]
  refine ⟨Nat.lt_of_lt_of_le h1 K.re, fun hd => ?_, h3⟩
  obtain ⟨y, hy, hdy⟩ := defd_unpM_back hd
  obtain ⟨o, b, hb, hm⟩ := defd_iff.mp hdy
  rw [K.cond] at hy
  by_cases ho : o < s.g.bo
  · rw [K.old o ho] at hb
    exact h2 (hy ▸ defd_unpM_of (defd_iff.mpr ⟨o, b, hb, hm⟩))
  · have hd' := (K.def_ o b (Nat.le_of_not_gt ho) hb y hm).1
    have := D.unp y (Or.inl hd')
    omega

#check @orphA_neuK

/-- **`sameS` at `DFG ∧ DFSide ∧ DFBare`** (track O51w; `kuStepsGS_of`'s `hsame`): every step of the class `NeuDF`
keeps the family at every stack (`dfGS_neuK`; track DF3: `DFBare` reads the stack and the soft map, which the step
keeps); `+forl`, `+soft-ask` and the soft move are asked under the flag `False`, and `+soft-new` under `NewReq true`
(`False`); the potential of the soft map is the premise `hR`. -/
theorem dfGS_sameS [MapKeys Map] {Γ : Type} [GMark Γ] {Rq : Map SoftCall → List Nat} (hR : SoftPot Rq) (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (fun s => DFG Gs s ∧ DFSide Gs s ∧ DFBare Gs s) Rq (fun _ m => NeuDF m) False true where
  neutral := fun hm _ s x s' _ e i _ => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    have h := dfGS_neuK i.1 i.2.1 (hm s.g x g' i.2.1.drop i.2.1.lab e')
    exact ⟨h.1, h.2, i.2.2.same i.2.2.bare (fun h => h) fun p c hc => ⟨c, hc⟩⟩
  forl := fun h => h.elim
  ask := fun h => h.elim
  new := fun _ _ _ h => h.elim
  move := fun h => h.elim
  pot := hR

/-! ## The six steps of the run in the class -/

theorem neuDF_re : NeuDF (re : CM Map Nat) := fun g x g' hd hl e => by
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact NeuK.of_blocks hl hd rfl rfl rfl rfl (Nat.le_succ _)

theorem neuDF_idM : NeuDF (idM : CM Map Nat) := fun g x g' hd hl e => by
  simp only [idM, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact NeuK.of_blocks hl hd rfl rfl rfl rfl (Nat.le_refl _)

theorem neuDF_getCond : NeuDF (getCond : CM Map (Map (Nat × List Nat))) := fun g x g' hd hl e => by
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact NeuK.of_blocks hl hd rfl rfl rfl rfl (Nat.le_refl _)

theorem neuDF_setTag (o : Nat) (region : List Nat) : NeuDF (setTag o region : CM Map Unit) := fun g x g' hd hl e => by
  obtain ⟨hb, hbo, hr, hdr⟩ := setTag_eq e
  exact NeuK.of_blocks hl hd hb hbo (setTag_cond e) hdr (Nat.le_of_eq hr.symm)

theorem neuDF_needOrdAllocRegs (ord : NeedOrd) : NeuDF (needOrdAllocRegs ord : CM Map Need) := fun g x g' hd hl e => by
  obtain ⟨⟨k, rfl⟩, hr, -⟩ := needOrdAllocRegs_spec ord g _ x e
  exact NeuK.of_blocks hl hd rfl rfl rfl rfl hr

/-- `doneBlocks`: two blocks at `bo` and `bo + 1`, each defining its fresh register (`re`, `re + 1`) by an `%imm`
and returning it; no jump. -/
theorem neuDF_doneBlocks : NeuDF (doneBlocks : CM Map (Nat × Nat)) := fun g x g' hd hl e => by
  simp only [doneBlocks, bind_apply, re_apply, emit_apply, Option.bind_some, pure_apply, Option.some.injEq,
    Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  simp only [Gen.emitted, hd, Bool.false_eq_true, if_false]
  have hb : ∀ k b, g.bo ≤ k → HoonMap.get (HoonMap.put (HoonMap.put g.blocks g.bo
      (⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩ : Blob)) (g.bo + 1)
      (⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩ : Blob)) k = some b →
      ∃ r, (k = g.bo ∨ k = g.bo + 1) ∧ g.re ≤ r ∧ r < g.re + 1 + 1 ∧
        ∃ v, b = (⟨[], [Pole.imm v r], Termin.don r⟩ : Blob) := fun k b hk h => by
    simp only [HoonMap.get_put] at h
    split at h
    · rename_i h1
      exact ⟨g.re + 1, Or.inr h1, by omega, by omega, _, (Option.some.inj h).symm⟩
    · split at h
      · rename_i h0
        exact ⟨g.re, Or.inl h0, by omega, by omega, _, (Option.some.inj h).symm⟩
      · exact absurd (hl k b h) (by omega)
  refine ⟨by simp only; omega, by simp only; omega, rfl, rfl, fun k hk => ?_, fun k b hk h => ?_, fun k b hk h => ?_,
    fun k b hk h => ?_, fun k b hk h => ?_⟩
  · simp only [HoonMap.get_put]
    rw [if_neg (by omega), if_neg (by omega)]
  all_goals obtain ⟨r, hk', h1, h2, v, rfl⟩ := hb k b hk h
  · simp only; omega
  · intro j hj; simp [getJmps] at hj
  · intro d hd; simp [blockDefs, aliasDst] at hd; subst hd; exact ⟨h1, h2⟩
  · intro z hz
    simp [BlockRF, OpsRF, aliasReads, aliasDst, defsOf, finRegs, Opt.poleRegs] at hz

/-- **The run's own steps (`SameStep`) are in `NeuDF`** (tracks C16, DF1): the six `neuDF_*`; `kuStepsGS_of`'s `hC` at
the switch `Ns = true`. -/
theorem sameStep_neuDF {α : Type} {m : CM Map α} (h : SameStep m) : NeuDF m := by
  cases h
  · exact neuDF_re
  · exact neuDF_idM
  · exact neuDF_getCond
  · exact neuDF_setTag _ _
  · exact neuDF_needOrdAllocRegs _
  · exact neuDF_doneBlocks

#check @sameStep_neuDF
#check @NeuK
#check @NeuDF
#check @dfGS_neuK
#check @dfGS_sameS
#check @neuDF_doneBlocks
#print axioms dfGS_sameS

end Raw
end SkaModel
end Formalization
