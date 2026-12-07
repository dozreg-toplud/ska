import lemmas.Ska.RawInvCLKURun
import lemmas.Ska.RawInvBase

/-!
# The count over the definitions of the blocks (track O34): `DefUniq` from the count

`kurT` (`RawInvCLKURun.lean`) reads its count against a measure `D` of the state.  Here `D = defD`,
how often a register is defined in the blocks (a parameter or an op's destination, `sarDc`).  A run
whose count holds at `defD`, from a state whose potential is at most one for the goal's tree (`GXD
defD`: every register is defined, in the tree, or at or above `re` at most once in all), ends in such a
state for its result's tree (`gxd_of_count`), and that is `DefUniq`, every definition below `re`, and
the result's tree undefined (`du_of_gxd`): the run invariant of `checks/Ska/RawStRunCheck.lean` modes
`1024` and `512` (track O30; the author's rule of 2026-12-07: a register allocated from `+re` is
either satisfied at once or put into the need to be satisfied later).

* `defD`; `defSite_two` (two places that define one register count twice); **`du_of_gxd`**;
  **`du_of_kurT`** (after a run with the count at `defD`), `gxd_gen0` (the start).
* `SCR` (`RawInvCLSARunBase.lean`, the count of single assignment) is the instance of `kurT` at `id`,
  `SarSt` before and after, and `defD`, for a step that grows `bo` (`kurD_ofSCR`, `scr_ofKurD`).
* The leaves at `defD`: `kurD_same` (a step that keeps the blocks has the count of its registers),
  `kurD_emit` and `kurD_addOps` (the definitions they make are counted out of `ri`).
* `DAx D`: those three primitives at a measure `D`; `dAx_noD`, `dAx_defD`.  A leaf of the run proved
  from `DAx` holds at both (the next step of `DefUniq` through every run: the leaves of `KUSteps`,
  `KUStepsS` and the soft steps over `DAx`, and `kurs_run` at `D`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-- **The definitions of the blocks** as the measure of the count: how often `y` is a parameter or an
op's destination over all blocks. -/
def defD (g : Comp.Gen Map) (y : Nat) : Nat := sarDc g.blocks y

/-! ## Two definitions count twice -/

theorem fm_count_two {r : Nat} : ∀ (l : List Pole) (i j : Nat), i ≠ j →
    (∃ op, l[i]? = some op ∧ aliasDst op = some r) → (∃ op, l[j]? = some op ∧ aliasDst op = some r) →
    2 ≤ (l.filterMap aliasDst).count r
  | [], i, _, _, ⟨op, h, _⟩, _ => by simp at h
  | _ :: _, 0, 0, ne, _, _ => absurd rfl ne
  | a :: t, 0, j + 1, _, ⟨op, h, ha⟩, ⟨op', h', ha'⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    simp only [List.getElem?_cons_succ] at h'
    have := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨op', List.mem_of_getElem? h', ha'⟩)
    rw [List.filterMap_cons_some ha, List.count_cons_self]; omega
  | a :: t, i + 1, 0, _, ⟨op, h, ha⟩, ⟨op', h', ha'⟩ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h'
    subst h'
    simp only [List.getElem?_cons_succ] at h
    have := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? h, ha⟩)
    rw [List.filterMap_cons_some ha', List.count_cons_self]; omega
  | a :: t, i + 1, j + 1, ne, ⟨op, h, ha⟩, ⟨op', h', ha'⟩ => by
    simp only [List.getElem?_cons_succ] at h h'
    have := fm_count_two t i j (fun e => ne (by rw [e])) ⟨op, h, ha⟩ ⟨op', h', ha'⟩
    have := ((List.sublist_cons_self a t).filterMap aliasDst).count_le r
    omega

/-- **Two places that define one register count twice** in the definitions of the blocks. -/
theorem defSite_two {bl : Map Blob} {r : Nat} :
    ∀ {s s' : Nat × Option Nat}, DefSite bl r s → DefSite bl r s' → s ≠ s' → 2 ≤ sarDc bl r := by
  rintro ⟨o, a⟩ ⟨o', a'⟩ hs hs' ne
  by_cases ho : o = o'
  · subst ho
    have key : ∀ b, HoonMap.get bl o = some b → 2 ≤ (blockDefs b).count r → 2 ≤ sarDc bl r :=
      fun b hb h => Nat.le_trans h (sar_count_le_dc hb r)
    cases a with
    | none =>
      cases a' with
      | none => exact absurd rfl ne
      | some j =>
        obtain ⟨b, hb, hm⟩ := hs
        obtain ⟨b', op, hb', hj, hd⟩ := hs'
        rw [hb] at hb'; cases hb'
        refine key b hb ?_
        have := List.count_pos_iff.mpr hm
        have := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hj, hd⟩)
        simp only [blockDefs, List.count_append]; omega
    | some i =>
      cases a' with
      | none =>
        obtain ⟨b, hb, hm⟩ := hs'
        obtain ⟨b', op, hb', hi, hd⟩ := hs
        rw [hb] at hb'; cases hb'
        refine key b hb ?_
        have := List.count_pos_iff.mpr hm
        have := List.count_pos_iff.mpr (List.mem_filterMap.mpr ⟨op, List.mem_of_getElem? hi, hd⟩)
        simp only [blockDefs, List.count_append]; omega
      | some j =>
        obtain ⟨b, op, hb, hi, hd⟩ := hs
        obtain ⟨b', op', hb', hj, hd'⟩ := hs'
        rw [hb] at hb'; cases hb'
        refine key b hb ?_
        have := fm_count_two b.body i j (fun e => ne (by rw [e])) ⟨op, hi, hd⟩ ⟨op', hj, hd'⟩
        simp only [blockDefs, List.count_append]; omega
  · obtain ⟨b, hb, hm⟩ := defSite_mem hs
    obtain ⟨b', hb', hm'⟩ := defSite_mem hs'
    have := sar_count_two hb hb' ho r
    have := List.count_pos_iff.mpr hm
    have := List.count_pos_iff.mpr hm'
    omega

/-- **The potential at most one over the definitions** is `DefUniq`, every definition below `re`, and
no register of `l` defined. -/
theorem du_of_gxd {g : Comp.Gen Map} {l : List Nat} (h : GXD defD g l) :
    DefUniq g.blocks ∧ (∀ y, Defd g.blocks y → y < g.re) ∧ ∀ y ∈ l, ¬ Defd g.blocks y := by
  have pos : ∀ y, Defd g.blocks y → 1 ≤ sarDc g.blocks y := fun y ⟨s, hs⟩ => by
    obtain ⟨b, hb, hm⟩ := defSite_mem hs
    exact Nat.le_trans (List.count_pos_iff.mpr hm) (sar_count_le_dc hb y)
  refine ⟨fun r s s' hs hs' => ?_, fun y hy => ?_, fun y hy hd => ?_⟩
  · by_cases ne : s = s'
    · exact ne
    · have := defSite_two hs hs' ne
      have := h r
      simp only [defD] at this
      omega
  · have := pos y hy
    have := h y
    simp only [defD] at this
    split at this <;> omega
  · have := pos y hd
    have := List.count_pos_iff.mpr hy
    have := h y
    simp only [defD] at this
    omega

/-- **`DefUniq` after a run with the count at `defD`** from the potential at most one before: every
definition below `re` and the result's registers undefined too (with `gxd_gen0` at the start). -/
theorem du_of_kurT {σ α : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} (h : kurT π I P ri m Q ro defD)
    {s : σ} {x : α} {s' : σ} (p : P s) (e : m s = some (x, s')) (hg : GXD defD (π s) ri) :
    DefUniq (π s').blocks ∧ (∀ y, Defd (π s').blocks y → y < (π s').re) ∧ ∀ y ∈ ro x, ¬ Defd (π s').blocks y := by
  obtain ⟨l, -, c, -, -⟩ := h s x s' p e
  exact du_of_gxd (gxd_of_count hg l c)

/-- **The start of a run**: no block, no tree. -/
theorem gxd_gen0 : GXD defD (gen0 : Comp.Gen Map) [] := fun y => by
  simp only [defD, sarDc_gen0, List.count_nil]
  split <;> omega

/-! ## `SCR` is an instance -/

/-- **`SCR` is the count at `defD`** with `SarSt` before and after, for a step that grows `bo`. -/
theorem kurD_ofSCR {α : Type} {ri : List Nat} {m : CM Map α} {ro : α → List Nat} (h : SCR (Map := Map) ri m ro)
    (hb : RB (Map := Map) m) : kurT id (fun _ => True) SarSt ri m (fun _ => SarSt) ro defD := by
  intro g x g' p e
  obtain ⟨s, l, c⟩ := h g x g' p e
  exact ⟨l, (hb g x g' e).2, c, s, fun _ _ => trivial⟩

theorem scr_ofKurD {α : Type} {ri : List Nat} {m : CM Map α} {ro : α → List Nat}
    (h : kurT id (fun _ => True) SarSt ri m (fun _ => SarSt) ro defD) : SCR (Map := Map) ri m ro := by
  intro g x g' p e
  obtain ⟨l, -, c, s, -⟩ := h g x g' p e
  exact ⟨s, l, c⟩

/-! ## The leaves at `defD` -/

/-- **A step that keeps the blocks** has the count at `defD` from the count of its registers. -/
theorem kurD_same {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α}
    {Q : α → Comp.Gen Map → Prop} {ro : α → List Nat} (h : kurT id (fun _ => True) P ri m Q ro)
    (hb : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks) : kurT id (fun _ => True) P ri m Q ro defD := by
  intro g x g' p e
  obtain ⟨l, b, c, q, -⟩ := h g x g' p e
  refine ⟨l, b, fun y => ?_, q, fun _ _ => trivial⟩
  have := cnt_ofNoD c y
  show sarDc g'.blocks y + _ ≤ sarDc g.blocks y + _ + _
  rw [hb g x g' e]; omega

/-- **`+emit`**: the block's definitions are counted out of `ri`. -/
theorem kurD_emit {b : Blob} {ri ro : List Nat} (hc : ∀ y, (blockDefs b).count y + ro.count y ≤ ri.count y) :
    kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ro) defD := by
  intro g x g' _ e
  rw [emit_apply] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  refine ⟨by simp [Gen.emitted], by simp [Gen.emitted], fun y => ?_, trivial, fun _ _ => trivial⟩
  have := hc y
  have hf : fr g.re g.re y = 0 := by unfold fr; split <;> omega
  show sarDc (g.emitted b).blocks y + ro.count y ≤ sarDc g.blocks y + ri.count y + fr g.re g.re y
  rw [hf]
  cases hd : g.drop
  · have := sar_dc_put g.blocks g.bo b y
    simp only [Gen.emitted, hd, Bool.false_eq_true, if_false]
    omega
  · simp only [Gen.emitted, hd, if_true]
    omega

/-- **`+add-ops`**: the ops' definitions are counted out of `ri`. -/
theorem kurD_addOps {o : Nat} {A : List Pole} {ri ro : List Nat}
    (hc : ∀ y, (defsOf A).count y + ro.count y ≤ ri.count y) :
    kurT id (fun _ => True) (fun _ => True) ri (addOps o A : CM Map Unit) (fun _ _ => True) (fun _ => ro) defD := by
  intro g x g' _ e
  cases hd : g.drop
  · obtain ⟨b, hb, rfl⟩ := addOps_spec e hd
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
    have := hc y
    have hf : fr g.re g.re y = 0 := by simp [fr]
    show sarDc (HoonMap.put g.blocks o { b with body := A ++ b.body }) y + ro.count y ≤
      sarDc g.blocks y + ri.count y + fr g.re g.re y
    rw [sar_dc_ops hb, hf]; omega
  · unfold addOps at e
    rw [if_pos hd] at e
    cases e
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
    have := hc y
    have hf : fr g.re g.re y = 0 := by simp [fr]
    show sarDc g.blocks y + ro.count y ≤ sarDc g.blocks y + ri.count y + fr g.re g.re y
    rw [hf]; omega

#check @defD
#check @defSite_two
#check @du_of_gxd
#check @du_of_kurT
#check @gxd_gen0
#check @kurD_ofSCR
#check @scr_ofKurD
#check @kurD_same
#check @kurD_emit
#check @kurD_addOps
#print axioms du_of_gxd
#print axioms du_of_kurT
#print axioms kurD_emit
#print axioms kurD_addOps

/-! ## The measures that move as the definitions do

A leaf of the run proved once from `DAx D` holds at `noD` (the count of the registers, `dAx_noD`) and
at `defD` (`dAx_defD`, the count behind `DefUniq`): its registers are counted as `defD` asks (what a
block defines is counted out of `ri`), which `noD` allows too. -/

/-- **The primitives of `CM` at the measure `D`**: a step that keeps the blocks keeps its count, and
`+emit` and `+add-ops` count the definitions they make out of `ri`. -/
structure DAx (D : Comp.Gen Map → Nat → Nat) : Prop where
  same : ∀ {α : Type} {P : Comp.Gen Map → Prop} {ri : List Nat} {m : CM Map α} {Q : α → Comp.Gen Map → Prop}
    {ro : α → List Nat}, kurT id (fun _ => True) P ri m Q ro → (∀ g x g', m g = some (x, g') → g'.blocks = g.blocks) →
      kurT id (fun _ => True) P ri m Q ro D
  emit : ∀ (b : Blob) (ri ro : List Nat), (∀ y, (blockDefs b).count y + ro.count y ≤ ri.count y) →
    kurT id (fun _ => True) (fun _ => True) ri (emit b : CM Map Nat) (fun _ _ => True) (fun _ => ro) D
  addOps : ∀ (o : Nat) (A : List Pole) (ri ro : List Nat), (∀ y, (defsOf A).count y + ro.count y ≤ ri.count y) →
    kurT id (fun _ => True) (fun _ => True) ri (addOps o A : CM Map Unit) (fun _ _ => True) (fun _ => ro) D

theorem dAx_noD : DAx (Map := Map) noD where
  same := fun h _ => h
  emit := fun b ri ro hc => kur_conseq (kur_ku (P := fun _ => True) (Q := fun _ _ => True) (ku_emit ri b)
    fun _ _ _ _ _ _ => trivial) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    fun _ y => by have := hc y; omega
  addOps := fun o A ri ro hc => kur_conseq (kur_ku (P := fun _ => True) (Q := fun _ _ => True) (ku_addOps ri o A)
    fun _ _ _ _ _ _ => trivial) (fun _ h => h) (fun _ _ h => h) (fun _ => Nat.le_refl _)
    fun _ y => by have := hc y; omega

theorem dAx_defD : DAx (Map := Map) defD :=
  ⟨fun h hb => kurD_same h hb, fun _ _ _ hc => kurD_emit hc, fun _ _ _ _ hc => kurD_addOps hc⟩

#check @DAx
#check @dAx_noD
#check @dAx_defD
#print axioms dAx_defD

end Raw
end SkaModel
end Formalization
