import lemmas.Ska.MeanRun
import lemmas.Ska.ForkSpec

/-!
# What `MeanTie` reads, through `+fork` and `+sect` (track C9l)

W28r's open state facts `hforkK` and `hsectK` of `kuStepsGS_DMO` (`MeanRunProd.lean`), in the pattern of
C9k's `forkSureO_tie`: from a state whose blocks are below `bo` (`LabLt`), the step keeps what `MeanTie`
reads (`TieKeep`), keeps `LabLt`, and takes `bo` up.

* `TKS m`: that triple for every run of `m` from a `LabLt` state, with the laws `bind`, `pure'`, `fail`,
  `ite'`, `ofSame`, `foldlM'` and the leaves `emit'`, `get'`, `setTag'`, `jab` (a `jabBlock` whose gate keeps
  the body), `sectStep'`, and `sect'`, an instance (`sectSteps`) of the walk of `Ska/ArmWalk.lean` (track
  M16).  **`sect_tie`**: `hsectK`.
* **`forkL_tie`**: `hforkK` (with `bo` up and `LabLt` after), from the one spec of `+fork`
  (`Comp.forkL_spec`, `Ska/ForkSpec.lean`, track M18).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A put keeps every key of a map. -/
theorem isSome_get_put {ν : Type} {c : Map ν} {k r : Nat} {v : ν} (h : (HoonMap.get c r).isSome = true) :
    (HoonMap.get (HoonMap.put c k v) r).isSome = true := by
  rw [HoonMap.get_put]
  split
  · rfl
  · exact h

/-- No block from `bo` on (`LabLt`). -/
theorem labLt_none {g : Comp.Gen Map} (L : LabLt g) {k : Nat} (hk : g.bo ≤ k) : HoonMap.get g.blocks k = Option.none := by
  cases h : HoonMap.get g.blocks k with
  | none => rfl
  | some b => have := L k b h; omega

/-! ## Steps that keep what `MeanTie` reads -/

/-- **A step that keeps what `MeanTie` reads, the labels below `bo`, and takes `bo` up**, from every
state whose labels are below `bo`. -/
def TKS {α : Type} (m : CM Map α) : Prop :=
  ∀ g x g', LabLt g → m g = some (x, g') → TieKeep g g' ∧ LabLt g' ∧ g.bo ≤ g'.bo

namespace TKS

theorem bind {α β : Type} {m : CM Map α} {f : α → CM Map β} (hm : TKS m) (hf : ∀ a, TKS (f a)) :
    TKS (m >>= f) := by
  intro g x g' L e
  obtain ⟨a, g1, e1, e2⟩ := bind_some e
  obtain ⟨t1, l1, b1⟩ := hm g a g1 L e1
  obtain ⟨t2, l2, b2⟩ := hf a g1 x g' l1 e2
  exact ⟨t1.trans t2, l2, Nat.le_trans b1 b2⟩

theorem pure' {α : Type} (a : α) : TKS (pure a : CM Map α) := fun g x g' L e => by
  simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨-, rfl⟩ := e
  exact ⟨TieKeep.refl g, L, Nat.le_refl _⟩

theorem fail {α : Type} : TKS (fun _ => Option.none : CM Map α) := fun _ _ _ _ e => by cases e

theorem ite' {α : Type} (c : Prop) [Decidable c] {a b : CM Map α} (ha : TKS a) (hb : TKS b) :
    TKS (if c then a else b) := by
  split
  · exact ha
  · exact hb

/-- A step that changes no block, keeps every key of `cond` and takes `bo` up. -/
theorem ofSame {α : Type} {m : CM Map α}
    (h : ∀ g x g', m g = some (x, g') → g'.blocks = g.blocks ∧ g.bo ≤ g'.bo ∧
      ∀ r, (HoonMap.get g.cond r).isSome = true → (HoonMap.get g'.cond r).isSome = true) : TKS m :=
  fun g x g' L e => by
    obtain ⟨hb, hbo, hc⟩ := h g x g' e
    refine ⟨⟨fun r ⟨o, i, b, op, h1, hi, hd⟩ => ⟨o, i, b, op, by rw [hb]; exact h1, hi, hd⟩, hc⟩,
      fun k b hk => Nat.lt_of_lt_of_le (L k b (by rw [hb] at hk; exact hk)) hbo, hbo⟩

theorem emit' (b : Blob) : TKS (emit b : CM Map Nat) := fun _ _ _ L e => tieKeep_emit_lab e L

theorem get' : TKS (get : CM Map (Comp.Gen Map)) :=
  ofSame fun g x g' e => by rw [get_apply] at e; cases e; exact ⟨rfl, Nat.le_refl _, fun _ h => h⟩

theorem setTag' (o : Nat) (region : List Nat) : TKS (setTag o region : CM Map Unit) :=
  ofSame fun g x g' e => by
    cases e; split <;> exact ⟨rfl, Nat.le_refl _, fun _ h => h⟩

/-- `jabBlock` with a gate that keeps the body. -/
theorem jab {o : Nat} {f : Blob → Option Blob} (hf : ∀ b b', f b = some b' → b'.body = b.body) :
    TKS (jabBlock o f : CM Map Unit) := fun g x g' L e => by
  unfold jabBlock at e
  obtain ⟨b, hb, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b', hb', e⟩ := Option.map_eq_some_iff.mp e
  cases e
  have ho := L o b hb
  refine ⟨⟨fun r ⟨k, i, c, op, hc, hi, hd⟩ => ?_, fun _ h => h⟩, fun k c hc => ?_, Nat.le_refl _⟩
  · by_cases hk : k = o
    · subst hk
      rw [hb] at hc; cases hc
      exact ⟨k, i, b', op, by simp [HoonMap.get_put], by rw [hf _ _ hb']; exact hi, hd⟩
    · exact ⟨k, i, c, op, by simp [HoonMap.get_put, hk, hc], hi, hd⟩
  · simp only [HoonMap.get_put] at hc
    split at hc
    · rename_i h; rw [h]; exact ho
    · exact L k c hc

theorem foldlM' {α β : Type} {F : α → β → CM Map α} (hF : ∀ a b, TKS (F a b)) :
    ∀ (l : List β) (init : α), TKS (l.foldlM F init : CM Map α)
  | [], init => by rw [List.foldlM_nil]; exact pure' init
  | b :: l, init => by rw [List.foldlM_cons]; exact bind (hF init b) fun a => foldlM' hF l a

/-- One step of a `rep` of `+sect`: `cond` and `re` only. -/
theorem sectStep' (rid : Nat) (yes : Bool) (made : Map (Nat × List Nat)) (acc : SectAcc Map) (k : Nat) :
    TKS (sectStep rid yes made acc k) :=
  ofSame fun g x g' e => by
    unfold sectStep at e
    split at e
    · cases e; exact ⟨rfl, Nat.le_refl _, fun _ h => h⟩
    · split at e
      · cases e; exact ⟨rfl, Nat.le_refl _, fun _ h => h⟩
      · split at e
        · cases e; exact ⟨rfl, Nat.le_refl _, fun _ h => isSome_get_put h⟩
        · cases e; exact ⟨rfl, Nat.le_refl _, fun _ h => isSome_get_put h⟩

/-- **`TKS` has the laws of `+sect`** (`BindSteps`, `SectSteps`, `Ska/ArmWalk.lean`): `sect'` is an instance of
its walk (track M16). -/
theorem bindSteps : BindSteps (σ := Comp.Gen Map) (fun _ _ m => TKS m) where
  pure := fun a => TKS.pure' a
  bind := fun hm hf => TKS.bind hm hf
  fail := TKS.fail

theorem sectSteps : SectSteps (Map := Map) (fun _ _ m => TKS m) where
  get := TKS.get'
  setTag := fun r _ => TKS.setTag' _ r
  sectStep := fun rid yes made a k => TKS.sectStep' rid yes made a k
  jabPar := fun _ _ => TKS.jab fun b b' h => by cases h; rfl
  jabLens := fun _ _ => TKS.jab fun _ _ h => lensHop_body h

/-- **`+sect`** (any branch ends, any `cond` snapshots). -/
theorem sect' (nex0 nex1 : NextL S) (o0end o1end : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) :
    TKS (sect nex0 nex1 o0end o1end rb cb cw : CM Map (Lazy S × Nat × Nat)) :=
  aw_sect (E := fun _ => True) bindSteps sectSteps (fun hf => TKS.bind (TKS.emit' _) hf)

end TKS

/-- **`+sect` keeps what `MeanTie` reads** (W28r's `hsectK`): from a state whose blocks are below `bo`, its
two hops are fresh blocks, its threading puts keys of `cond` and edits only parameters and ends. -/
theorem sect_tie {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {s s' : GenSf Map} {t : Lazy S × Nat × Nat} (L : LabLt s.g)
    (e : liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (t, s')) :
    TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo :=
  TKS.sect' nex0 nex1 o0 o1 rb cb cw s.g t s'.g L (liftS_run e).1

/-! ## `+fork` -/

/-- **`+fork` keeps what `MeanTie` reads** (W28r's `hforkK`): from a state whose blocks are below `bo`
and whose goal's entries are below `bo` (`LL`), by the spec of `+fork` (`Comp.forkL_spec`,
`Ska/ForkSpec.lean`): a block it changes below `bo` has its body at a new label, a key of `cond` it changes
is new. -/
theorem forkL_tie {nex : NextL S} {rc : Nat} {s s' : GenSf Map} {x : NextL S × NextL S} (L : LabLt s.g)
    (hl : LL nex.laz s.g) (e : liftS (forkL nex rc) s = some (x, s')) :
    TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo := by
  obtain ⟨-, -, -, O, St⟩ := Comp.forkL_spec (liftS_run e).1
  have hbo : s.g.bo ≤ s'.g.bo := by have := O.cnt.bo; omega
  cases hd : s.g.drop
  · obtain ⟨ρ, X, -⟩ := St hd L hl.2
    refine ⟨⟨fun r ⟨o, i, b, op, h1, hi, hdf⟩ => ?_, fun r h => ?_⟩, X.lab, hbo⟩
    · by_cases h2 : HoonMap.get s'.g.blocks o = some b
      · exact ⟨o, i, b, op, h2, hi, hdf⟩
      · obtain ⟨w, -, -, -, hw⟩ := X.site o b (L o b h1) h1 h2
        exact ⟨w, i, _, op, hw, hi, hdf⟩
    · rcases X.cond r with h' | ⟨-, -, a, t, -, -, h'⟩ <;> rw [h']
      · exact h
      · rfl
  · obtain ⟨B, -, C⟩ := O.drop hd
    exact ⟨⟨fun r h => by rw [B]; exact h, fun r h => by rw [C]; exact h⟩,
      fun k b hk => by rw [B] at hk; have := L k b hk; omega, hbo⟩

#check @TKS
#check @TKS.sect'
#check @sect_tie
#check @forkL_tie

end Raw
end SkaModel
end Formalization
