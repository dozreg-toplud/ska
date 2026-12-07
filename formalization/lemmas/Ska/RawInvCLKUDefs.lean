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
  `kurD_emir` and `kurD_addOps` (the definitions they make are counted out of `ri`; `+emit` is `+oo`
  then `+emir`, `DAx.emit`).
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
    {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {X : σ → List Nat} (h : kurT π I P ri m Q ro defD X)
    {s : σ} {x : α} {s' : σ} (p : P s) (e : m s = some (x, s')) (hg : GXD defD (π s) (X s ++ ri)) :
    DefUniq (π s').blocks ∧ (∀ y, Defd (π s').blocks y → y < (π s').re) ∧
      ∀ y ∈ X s' ++ ro x, ¬ Defd (π s').blocks y := by
  obtain ⟨l, -, c, -, -⟩ := h s x s' p e
  exact du_of_gxd (gxd_of_countX hg l c)

/-- **The potential at most one after a run with the count** (any measure; track O46). -/
theorem gxd_of_kurT {σ α : Type} {π : σ → Comp.Gen Map} {I : σ → Prop} {P : σ → Prop} {ri : List Nat}
    {m : StateT σ Option α} {Q : α → σ → Prop} {ro : α → List Nat} {D : Comp.Gen Map → Nat → Nat} {X : σ → List Nat}
    (h : kurT π I P ri m Q ro D X) {s : σ} {x : α} {s' : σ} (p : P s) (e : m s = some (x, s'))
    (hg : GXD D (π s) (X s ++ ri)) : GXD D (π s') (X s' ++ ro x) :=
  let ⟨l, _, c, _⟩ := h s x s' p e; gxd_of_countX hg l c

/-- **The start of a run**: no block, no tree. -/
theorem gxd_gen0 : GXD defD (gen0 : Comp.Gen Map) [] := fun y => by
  simp only [defD, sarDc_gen0, List.count_nil]
  split <;> omega

/-! ## `SCR` is an instance -/

/-- **`SCR` is the count at `defD`** with its state clause `St` before and after (`SarSt`, or `True`
since track O39), for a step that grows `bo`. -/
theorem kurD_ofSCR {α : Type} {ri : List Nat} {m : CM Map α} {ro : α → List Nat} {St : Comp.Gen Map → Prop}
    (h : SCR (Map := Map) ri m ro St) (hb : RB (Map := Map) m) : kurT id (fun _ => True) St ri m (fun _ => St) ro defD := by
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

/-- **`+emir`** (put a block at a label): the block's definitions are counted out of `ri`, the old
block's are freed (`sar_dc_put`). -/
theorem kurD_emir {o : Nat} {b : Blob} {ri ro : List Nat} (hc : ∀ y, (blockDefs b).count y + ro.count y ≤ ri.count y) :
    kurT id (fun _ => True) (fun _ => True) ri (emir o b : CM Map Unit) (fun _ _ => True) (fun _ => ro) defD := by
  intro g x g' _ e
  unfold emir at e
  cases e
  have hf : ∀ y, fr g.re g.re y = 0 := fun y => by unfold fr; split <;> omega
  cases hd : g.drop
  · simp only [hd, Bool.false_eq_true, if_false]
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
    have := hc y; have := sar_dc_put g.blocks o b y; have := hf y
    show sarDc (HoonMap.put g.blocks o b) y + ro.count y ≤ sarDc g.blocks y + ri.count y + fr g.re g.re y
    omega
  · simp only [hd, if_true]
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
    have := hc y; have := hf y
    show sarDc g.blocks y + ro.count y ≤ sarDc g.blocks y + ri.count y + fr g.re g.re y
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

/-- **`+insert-hop`** (track O39): the body of `a` moves to `o2` and `a` keeps no op, so no
definition is added (`a` has no parameter, else it crashes); the old block at `o2` is freed. -/
theorem kurD_insertHop (a o1 o2 : Nat) (ri : List Nat) :
    kurT id (fun _ => True) (fun _ => True) ri (insertHop a o1 o2 : CM Map Unit) (fun _ _ => True) (fun _ => ri) defD := by
  intro g x g' _ e
  have hf : ∀ y, fr g.re g.re y = 0 := fun y => by unfold fr; split <;> omega
  unfold insertHop at e
  split at e
  · cases e
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
    have := hf y
    show defD g y + ri.count y ≤ defD g y + ri.count y + fr g.re g.re y
    omega
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    rename_i hp
    cases e
    refine ⟨Nat.le_refl _, Nat.le_refl _, fun y => ?_, trivial, fun _ _ => trivial⟩
    have hp' : b.par = [] := Classical.not_not.mp hp
    have h1 := sar_dc_put g.blocks o2 ⟨[], b.body, b.fin⟩ y
    have h2 := sar_dc_put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a { b with body := [], fin := Termin.hop ⟨[], o1⟩ } y
    have h3 : (sarF (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a).count y = (blockDefs ⟨[], b.body, b.fin⟩).count y := by
      by_cases ha : a = o2
      · subst ha; simp [sarF, get_put_self]
      · simp [sarF, get_put_ne ha, hb, blockDefs, hp']
    have h4 : (blockDefs { b with body := [], fin := Termin.hop ⟨[], o1⟩ }).count y = 0 := by simp [blockDefs, hp']
    have := hf y
    show sarDc (HoonMap.put (HoonMap.put g.blocks o2 ⟨[], b.body, b.fin⟩) a
      { b with body := [], fin := Termin.hop ⟨[], o1⟩ }) y + ri.count y ≤ sarDc g.blocks y + ri.count y + fr g.re g.re y
    omega
  · cases e

/-! ### The threading of `+sect` at `defD` (track O39) -/

/-- **One step of a `rep` of `+sect`**: the blocks stay, and the join's parameter list grows by the
fresh register it takes, if any. -/
theorem sectStep_dc (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat)
    {g g' : Comp.Gen Map} {acc' : SectAcc Map} (e : sectStep rid yes made acc k g = some (acc', g')) :
    g.re ≤ g'.re ∧ g'.blocks = g.blocks ∧ ∀ y, acc'.2.2.2.count y ≤ acc.2.2.2.count y + fr g.re g'.re y := by
  unfold sectStep at e
  dsimp only at e
  split at e
  · cases e; exact ⟨Nat.le_refl _, rfl, fun y => Nat.le_add_right _ _⟩
  · split at e
    · cases e; exact ⟨Nat.le_refl _, rfl, fun y => Nat.le_add_right _ _⟩
    · split at e
      · cases e; exact ⟨Nat.le_refl _, rfl, fun y => Nat.le_add_right _ _⟩
      · cases e
        refine ⟨Nat.le_succ _, rfl, fun y => ?_⟩
        have h : ∀ L : List Nat, (g.re :: L).count y ≤ L.count y + fr g.re (g.re + 1) y := fun L => by
          rw [List.count_cons]; unfold fr; split <;> split <;> simp_all <;> omega
        split <;> exact h _

theorem foldlM_sectStep_dc (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) :
    ∀ (ks : List Nat) (acc : SectAcc Map) {g g' : Comp.Gen Map} {acc' : SectAcc Map},
      (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') →
      g.re ≤ g'.re ∧ g'.blocks = g.blocks ∧ ∀ y, acc'.2.2.2.count y ≤ acc.2.2.2.count y + fr g.re g'.re y
  | [], acc, g, g', acc', e => by
    simp only [List.foldlM, pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨Nat.le_refl _, rfl, fun y => Nat.le_add_right _ _⟩
  | k :: ks, acc, g, g', acc', e => by
    simp only [List.foldlM] at e
    obtain ⟨a1, g1, e1, e2⟩ := bind_some e
    obtain ⟨l1, b1, c1⟩ := sectStep_dc rid yes made acc k e1
    obtain ⟨l2, b2, c2⟩ := foldlM_sectStep_dc rid yes made ks a1 e2
    refine ⟨Nat.le_trans l1 l2, b2.trans b1, fun y => ?_⟩
    have := c1 y; have := c2 y; have := fr_add l1 l2 y; omega

/-- **`~(jab by blocks)`** puts `f` of the block at `o`. -/
theorem jabBlock_spec {o : Nat} {f : Blob → Option Blob} {g g' : Comp.Gen Map} {u : Unit}
    (e : jabBlock o f g = some (u, g')) :
    ∃ b b', HoonMap.get g.blocks o = some b ∧ f b = some b' ∧ g' = { g with blocks := HoonMap.put g.blocks o b' } := by
  unfold jabBlock at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.mp e
  cases e
  exact ⟨b, b', hb, hb', rfl⟩

theorem lensHop_defs {args : List (Option Nat)} {b b' : Blob} (h : lensHop args b = some b') :
    blockDefs b' = blockDefs b := by
  unfold lensHop at h
  split at h
  · cases h; rfl
  · cases h

/-- **The threading of `+sect` at `defD`**: the folds keep the blocks and take fresh registers, the
join block's parameters become the old ones and those fresh registers, `+lens-hop` keeps every
definition. -/
theorem kurD_sectThread (rid o0end o1end : Nat) (cB cW : Map (Nat × List Nat)) :
    kurT id (fun _ => True) (fun _ => True) [] (sectThread rid o0end o1end cB cW : CM Map Unit) (fun _ _ => True)
      (fun _ => []) defD := by
  intro g x g' _ e
  unfold sectThread at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · rename_i t0 t1 _ _
    split at e
    · cases e
    obtain ⟨bt, hbt, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨acc1, g1, e1, e⟩ := bind_some e
    obtain ⟨acc2, g2, e2, e⟩ := bind_some e
    obtain ⟨u3, g3, e3, e⟩ := bind_some e
    obtain ⟨u4, g4, e4, e5⟩ := bind_some e
    obtain ⟨l1, k1, c1⟩ := foldlM_sectStep_dc rid true _ _ _ e1
    obtain ⟨l2, k2, c2⟩ := foldlM_sectStep_dc rid false _ _ _ e2
    have o1 := (rb_foldlM_sectStep (Map := Map) rid true _ _ _ g acc1 g1 e1).2
    have o2 := (rb_foldlM_sectStep (Map := Map) rid false _ _ _ g1 acc2 g2 e2).2
    obtain ⟨bA, bA', hA, fA, rfl⟩ := jabBlock_spec e3
    obtain ⟨bB, bB', hB, fB, rfl⟩ := jabBlock_spec e4
    obtain ⟨bC, bC', hC, fC, rfl⟩ := jabBlock_spec e5
    have hg : g2.blocks = g.blocks := k2.trans k1
    rw [hg, hbt] at hA
    cases hA
    obtain rfl : bA' = { bt with par := acc2.2.2.2 } := (Option.some.inj fA).symm
    refine ⟨Nat.le_trans l1 l2, Nat.le_trans o1 o2, fun y => ?_, trivial, fun _ _ => trivial⟩
    have pA := sar_dc_put g2.blocks t0.there { bt with par := acc2.2.2.2 } y
    have pB := sar_dc_put (HoonMap.put g2.blocks t0.there { bt with par := acc2.2.2.2 }) o0end bB' y
    have pC := sar_dc_put (HoonMap.put (HoonMap.put g2.blocks t0.there { bt with par := acc2.2.2.2 }) o0end bB')
      o1end bC' y
    have eB : (sarF (HoonMap.put g2.blocks t0.there { bt with par := acc2.2.2.2 }) o0end).count y =
        (blockDefs bB').count y := by
      simp [sarF, hB, lensHop_defs fB]
    have eC : (sarF (HoonMap.put (HoonMap.put g2.blocks t0.there { bt with par := acc2.2.2.2 }) o0end bB') o1end).count y =
        (blockDefs bC').count y := by
      simp [sarF, hC, lensHop_defs fC]
    have eA : (sarF g2.blocks t0.there).count y = (blockDefs bt).count y := by simp [sarF, hg, hbt]
    have dA : (blockDefs { bt with par := acc2.2.2.2 }).count y + bt.par.count y =
        acc2.2.2.2.count y + (blockDefs bt).count y := by
      simp only [blockDefs, List.count_append]; omega
    have := c1 y; have := c2 y; have := fr_add l1 l2 y
    show sarDc (HoonMap.put (HoonMap.put (HoonMap.put g2.blocks t0.there { bt with par := acc2.2.2.2 }) o0end bB')
      o1end bC') y + List.count y [] ≤ sarDc g.blocks y + List.count y [] + fr g.re g2.re y
    rw [← hg]
    simp only [List.count_nil] at *
    omega
  · cases e

#check @defD
#check @defSite_two
#check @du_of_gxd
#check @du_of_kurT
#check @gxd_gen0
#check @kurD_ofSCR
#check @scr_ofKurD
#check @kurD_same
#check @kurD_emir
#check @kurD_insertHop
#check @kurD_sectThread
#check @kurD_addOps
#print axioms du_of_gxd
#print axioms du_of_kurT
#print axioms kurD_emir
#print axioms kurD_insertHop
#print axioms kurD_sectThread
#print axioms kurD_addOps

/-! ## The measures that move as the definitions do

A leaf of the run proved once from `DAx D` holds at `noD` (the count of the registers, `dAx_noD`) and
at `defD` (`dAx_defD`, the count behind `DefUniq`): its registers are counted as `defD` asks (what a
block defines is counted out of `ri`), which `noD` allows too. -/

theorem dAx_defD : DAx (Map := Map) defD :=
  ⟨fun h hb _ => kurD_same h hb, fun _ _ _ _ hc => kurD_emir hc, fun _ _ _ _ hc => kurD_addOps hc,
    fun a o1 o2 ri => kurD_insertHop a o1 o2 ri, fun rid o0 o1 cB cW _ => kurD_sectThread rid o0 o1 cB cW,
    fun r o ri => kurD_same (kur_ku (ku_proxy ri r o) fun _ _ _ _ _ _ => trivial) (proxy_blocks r o)⟩

#check @DAx
#check @dAx_noD
#check @dAx_defD
#print axioms dAx_defD

end Raw
end SkaModel
end Formalization
