import lemmas.Ska.MeanRun

/-!
# What `MeanTie` reads, through `+fork` and `+sect` (track C9l)

W28r's open state facts `hforkK` and `hsectK` of `kuStepsGS_DMO` (`MeanRunProd.lean`), in the pattern of
C9k's `forkSureO_tie`: from a state whose blocks are below `bo` (`LabLt`), the step keeps what `MeanTie`
reads (`TieKeep`), keeps `LabLt`, and takes `bo` up.

* `TKS m`: that triple for every run of `m` from a `LabLt` state, with the laws `bind`, `pure'`, `fail`,
  `ite'`, `ofSame`, `foldlM'` and the leaves `emit'`, `get'`, `setTag'`, `jab` (a `jabBlock` whose gate keeps
  the body), `sectStep'`, `sectThread'`, `sect'`.  **`sect_tie`**: `hsectK`.
* `TKF A g g'`: the same triple from `g` to `g'` with a frame (every block below `g.bo` off `A` unchanged),
  so that a label reserved by `oo` stays empty until `+fork` writes it.  The steps: `tkf_same`, `tkf_emit`,
  `tkf_insertHop` (its new label empty), `tkf_forkSure` (its two labels empty); `+fork`'s loop
  `tkf_forkLoop`, `tkf_forkForks`, `tkf_forkBonds` (one mutual induction, as `rg_forkLoop`).
  **`forkL_tie`**: `hforkK` (with `bo` up and `LabLt` after).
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

/-- The threading of `+sect`: `cond` keys, then the join's parameters and the two ends' arguments. -/
theorem sectThread' (rid o0end o1end : Nat) (cb cw : Map (Nat × List Nat)) :
    TKS (sectThread rid o0end o1end cb cw : CM Map Unit) := fun g x g' L e => by
  unfold sectThread at e
  dsimp only at e
  obtain ⟨b0, -, e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨b1, -, e⟩ := Option.bind_eq_some_iff.mp e
  split at e
  · split at e
    · cases e
    · obtain ⟨bt, -, e⟩ := Option.bind_eq_some_iff.mp e
      refine (?_ : TKS _) g x g' L e
      have hl : ∀ (a : List (Option Nat)) (b b' : Blob), lensHop a b = some b' → b'.body = b.body := by
        intro a b b' h
        unfold lensHop at h
        split at h
        · cases h; rfl
        · cases h
      exact bind (foldlM' (sectStep' rid true _) _ _) fun acc => bind (foldlM' (sectStep' rid false _) _ _) fun acc' =>
        bind (jab fun b b' h => by cases h; rfl) fun _ => bind (jab (hl _)) fun _ => jab (hl _)
  · cases e

/-- **`+sect`** (any branch ends, any `cond` snapshots). -/
theorem sect' (nex0 nex1 : NextL S) (o0end o1end : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) :
    TKS (sect nex0 nex1 o0end o1end rb cb cw : CM Map (Lazy S × Nat × Nat)) := by
  unfold sect
  split
  · exact fail
  · refine bind (emit' _) fun _ => bind (emit' _) fun _ => bind (setTag' _ _) fun _ => bind (setTag' _ _) fun _ =>
      bind get' fun _ => ?_
    dsimp only
    split
    · exact ite' _ fail (ite' _ fail (pure' _))
    · exact bind (sectThread' _ _ _ _ _) fun _ => ite' _ fail (ite' _ fail (pure' _))

end TKS

/-- **`+sect` keeps what `MeanTie` reads** (W28r's `hsectK`): from a state whose blocks are below `bo`, its
two hops are fresh blocks, its threading puts keys of `cond` and edits only parameters and ends. -/
theorem sect_tie {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {s s' : GenSf Map} {t : Lazy S × Nat × Nat} (L : LabLt s.g)
    (e : liftS (sect nex0 nex1 o0 o1 rb cb cw) s = some (t, s')) :
    TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo :=
  TKS.sect' nex0 nex1 o0 o1 rb cb cw s.g t s'.g L (liftS_run e).1

/-! ## `+fork`: a frame for the reserved labels -/

/-- **What `MeanTie` reads kept from `g` to `g'`**, the labels of `g'` below its `bo`, `bo` up, and
every block below `g.bo` off `A` unchanged. -/
structure TKF (A : Nat → Prop) (g g' : Comp.Gen Map) : Prop where
  tk : TieKeep g g'
  lab : LabLt g'
  bo : g.bo ≤ g'.bo
  fr : ∀ x, x < g.bo → ¬ A x → HoonMap.get g'.blocks x = HoonMap.get g.blocks x

namespace TKF
variable {A A' : Nat → Prop} {g g' g1 g2 : Comp.Gen Map}

theorem refl (L : LabLt g) : TKF A g g := ⟨TieKeep.refl g, L, Nat.le_refl _, fun _ _ _ => rfl⟩

theorem trans (h1 : TKF A g g1) (h2 : TKF A g1 g2) : TKF A g g2 :=
  ⟨h1.tk.trans h2.tk, h2.lab, Nat.le_trans h1.bo h2.bo,
    fun x hx ha => (h2.fr x (Nat.lt_of_lt_of_le hx h1.bo) ha).trans (h1.fr x hx ha)⟩

theorem mono (h : TKF A g g') (hA : ∀ x, A x → A' x) : TKF A' g g' :=
  ⟨h.tk, h.lab, h.bo, fun x hx ha => h.fr x hx fun a => ha (hA x a)⟩

/-- The labels from `g.bo` on are no part of the frame. -/
theorem cut (h : TKF (fun x => A x ∨ g.bo ≤ x) g g') : TKF A g g' :=
  ⟨h.tk, h.lab, h.bo, fun x hx ha => h.fr x hx fun a => a.elim ha fun h' => absurd hx (Nat.not_lt.mpr h')⟩

/-- The block at a label below `g.bo` off `A`. -/
theorem get_eq (h : TKF A g g') {x : Nat} (hx : x < g.bo) (ha : ¬ A x) :
    HoonMap.get g'.blocks x = HoonMap.get g.blocks x := h.fr x hx ha

end TKF

theorem tkf_same {A : Nat → Prop} {g g' : Comp.Gen Map} (L : LabLt g) (hb : g'.blocks = g.blocks) (hbo : g.bo ≤ g'.bo)
    (hc : ∀ r, (HoonMap.get g.cond r).isSome = true → (HoonMap.get g'.cond r).isSome = true) : TKF A g g' :=
  ⟨⟨fun r ⟨o, i, b, op, h1, hi, hd⟩ => ⟨o, i, b, op, by rw [hb]; exact h1, hi, hd⟩, hc⟩,
    fun k b hk => Nat.lt_of_lt_of_le (L k b (by rw [hb] at hk; exact hk)) hbo, hbo, fun x _ _ => by rw [hb]⟩

theorem tkf_emit {A : Nat → Prop} {b : Blob} {g g' : Comp.Gen Map} {o : Nat} (L : LabLt g)
    (e : (emit b : CM Map Nat) g = some (o, g')) : TKF A g g' :=
  have T := tieKeep_emit_lab e L
  ⟨T.1, T.2.1, T.2.2, fun _ hx _ => emit_get e hx⟩

theorem oo_eq {g g' : Comp.Gen Map} {a : Nat} (e : (oo : CM Map Nat) g = some (a, g')) :
    a = g.bo ∧ g'.bo = g.bo + 1 ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond := by
  simp only [oo, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem copyTag_eq {frm : Nat} {tos : List Nat} {g g' : Comp.Gen Map} {u : Unit}
    (e : (copyTag frm tos : CM Map Unit) g = some (u, g')) :
    g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond := by
  unfold copyTag at e
  split at e
  · cases e; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ⟨rfl, rfl, rfl⟩

theorem proxy_eq {r o : Nat} {g g' : Comp.Gen Map} {p : Nat} (e : (proxy r o : CM Map Nat) g = some (p, g')) :
    g'.bo = g.bo ∧ g'.blocks = g.blocks ∧
      ∀ k, (HoonMap.get g.cond k).isSome = true → (HoonMap.get g'.cond k).isSome = true := by
  unfold proxy at e
  simp only at e
  split at e
  · cases e; exact ⟨rfl, rfl, fun _ h => h⟩
  · obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.mp e
    cases e; exact ⟨rfl, rfl, fun _ h => isSome_get_put h⟩

/-- **`+insert-hop` into an empty label below `bo`**: the frame is `a` and `o2`. -/
theorem tkf_insertHop {a o1 o2 : Nat} {g g' : Comp.Gen Map} {u : Unit} (L : LabLt g)
    (h2 : HoonMap.get g.blocks o2 = Option.none) (ho : o2 < g.bo)
    (e : insertHop a o1 o2 g = some (u, g')) : TKF (fun x => x = a ∨ x = o2) g g' := by
  have tk := tieKeep_insertHop h2 e
  unfold insertHop at e
  split at e
  · cases e; exact ⟨tk, L, Nat.le_refl _, fun _ _ _ => rfl⟩
  · obtain ⟨b0, hb0, e'⟩ := Option.bind_eq_some_iff.mp e
    have ha := L a b0 hb0
    split at e'
    · split at e'
      · cases e'
      · cases e'
        refine ⟨tk, fun k b hk => ?_, Nat.le_refl _, fun x hx hA => ?_⟩
        · simp only [HoonMap.get_put] at hk
          split at hk
          · rename_i h; rw [h]; exact ha
          · split at hk
            · rename_i h; rw [h]; exact ho
            · exact L k b hk
        · have n1 : x ≠ a := fun h => hA (Or.inl h)
          have n2 : x ≠ o2 := fun h => hA (Or.inr h)
          simp [HoonMap.get_put, n1, n2]
    · cases e'

/-- **`+fork-sure` at two empty labels below `bo`**: the frame is those two (C9k's `forkSure_frame`). -/
theorem tkf_forkSure {sur : Sure S} {o o0 o1 : Nat} {g g' : Comp.Gen Map} {p : Sure S × Sure S} (L : LabLt g)
    (h0 : HoonMap.get g.blocks o0 = Option.none) (h1 : HoonMap.get g.blocks o1 = Option.none) (l0 : o0 < g.bo)
    (l1 : o1 < g.bo) (e : (forkSure sur o o0 o1 : CM Map (Sure S × Sure S)) g = some (p, g')) :
    TKF (fun x => x = o0 ∨ x = o1) g g' := by
  obtain ⟨hbo, hc, hk⟩ := forkSure_frame e
  have keep : ∀ y b, HoonMap.get g.blocks y = some b → HoonMap.get g'.blocks y = some b := fun y b hb => by
    have hy := L y b hb
    rw [hk y (fun h => by subst h; rw [h0] at hb; cases hb) (fun h => by subst h; rw [h1] at hb; cases hb) (by omega)]
    exact hb
  refine ⟨⟨fun r ⟨k, i, b, op, hb, hi, hd⟩ => ⟨k, i, b, op, keep k b hb, hi, hd⟩, fun r h => by rw [hc]; exact h⟩,
    fun k b hb => ?_, by omega, fun x hx hA => hk x (fun h => hA (Or.inl h)) (fun h => hA (Or.inr h)) (by omega)⟩
  by_cases k0 : k = o0
  · omega
  by_cases k1 : k = o1
  · omega
  by_cases kb : k = g.bo
  · omega
  rw [hk k k0 k1 kb] at hb
  have := L k b hb
  omega

section Fork
variable (rc : Nat)

set_option maxRecDepth 4096 in
mutual
/-- **`+fork`'s loop keeps what `MeanTie` reads** from two empty labels `o0`, `o1` below `bo` and the
entries of `l` below `bo`: the frame is `o0`, `o1` and the labels of the entries (`+insert-hop` moves
their bodies to reserved labels, empty until then). -/
theorem tkf_forkLoop : ∀ (l : Lazy S) (o o0 o1 : Nat) (g g' : Comp.Gen Map) (p : Lazy S × Lazy S), LabLt g →
    HoonMap.get g.blocks o0 = Option.none → HoonMap.get g.blocks o1 = Option.none → o0 < g.bo → o1 < g.bo →
    (∀ e, e ∈ Labs (entries l) → e < g.bo) →
    (forkLoop rc l o o0 o1 : CM Map (Lazy S × Lazy S)) g = some (p, g') →
    TKF (fun x => x = o0 ∨ x = o1 ∨ x ∈ Labs (entries l)) g g'
  | mk sur fk bd, o, o0, o1, g, g', p, L, h0, h1, l0, l1, E, e => by
    rw [forkLoop] at e
    obtain ⟨⟨s0, s1⟩, gs, es, e⟩ := bind_some e
    have Ts := tkf_forkSure L h0 h1 l0 l1 es
    dsimp only at e
    obtain ⟨⟨f0, f1⟩, g2, e2, e⟩ := bind_some e
    dsimp only at e
    obtain ⟨⟨b0, b1⟩, g3, e3, e⟩ := bind_some e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have EF : ∀ x, x ∈ Labs (forkEntries fk) → x ∈ Labs (entries (mk sur fk bd)) :=
      fun x hx => (labs_entries sur fk bd x).2 (Or.inr hx)
    have EB : ∀ x, x ∈ Labs (bondEntries bd) → x ∈ Labs (entries (mk sur fk bd)) :=
      fun x hx => (labs_entries sur fk bd x).2 (Or.inl hx)
    have T2 := tkf_forkForks fk gs g2 _ Ts.lab (fun x hx => Nat.lt_of_lt_of_le (E x (EF x hx)) Ts.bo) e2
    have T3 := tkf_forkBonds bd g2 g3 _ T2.lab
      (fun x hx => Nat.lt_of_lt_of_le (E x (EB x hx)) (Nat.le_trans Ts.bo T2.bo)) e3
    exact (Ts.mono fun x h => h.elim Or.inl fun h => Or.inr (Or.inl h)).trans
      ((T2.mono fun x h => Or.inr (Or.inr (EF x h))).trans (T3.mono fun x h => Or.inr (Or.inr (EB x h))))

/-- **`+fork`'s loop over the forks**: the frame is the labels of the entries. -/
theorem tkf_forkForks : ∀ (fk : List (ForkE S)) (g g' : Comp.Gen Map) (p : List (ForkE S) × List (ForkE S)), LabLt g →
    (∀ e, e ∈ Labs (forkEntries fk) → e < g.bo) →
    (forkForks rc fk : CM Map (List (ForkE S) × List (ForkE S))) g = some (p, g') →
    TKF (fun x => x ∈ Labs (forkEntries fk)) g g'
  | [], g, g', p, L, E, e => by
    rw [forkForks] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact TKF.refl L
  | ((oy, y), (on, n)) :: rest, g, g', p, L, E, e => by
    have EL := labs_forkCons oy on y n rest
    have Eoy : oy < g.bo := E oy ((EL oy).2 (Or.inl rfl))
    have Eon : on < g.bo := E on ((EL on).2 (Or.inr (Or.inr (Or.inl rfl))))
    have Ey : ∀ x, x ∈ Labs (entries y) → x < g.bo := fun x hx => E x ((EL x).2 (Or.inr (Or.inl hx)))
    have En : ∀ x, x ∈ Labs (entries n) → x < g.bo := fun x hx =>
      E x ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inl hx)))))
    have Er : ∀ x, x ∈ Labs (forkEntries rest) → x < g.bo := fun x hx =>
      E x ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
    let A' : Nat → Prop := fun x => x ∈ Labs (forkEntries (((oy, y), (on, n)) :: rest)) ∨ g.bo ≤ x
    rw [forkForks] at e
    -- six `+oo`, two `+copy-tag`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, bo1, bl1, c1⟩ := oo_eq e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, bo2, bl2, c2⟩ := oo_eq e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, bo3, bl3, c3⟩ := oo_eq e3
    obtain ⟨a4, g4, e4, e⟩ := bind_some e
    obtain ⟨rfl, bo4, bl4, c4⟩ := oo_eq e4
    obtain ⟨a5, g5, e5, e⟩ := bind_some e
    obtain ⟨rfl, bo5, bl5, c5⟩ := oo_eq e5
    obtain ⟨a6, g6, e6, e⟩ := bind_some e
    obtain ⟨rfl, bo6, bl6, c6⟩ := oo_eq e6
    obtain ⟨u7, g7, e7, e⟩ := bind_some e
    obtain ⟨bo7, bl7, c7⟩ := copyTag_eq e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    obtain ⟨bo8, bl8, c8⟩ := copyTag_eq e8
    have B8 : g8.blocks = g.blocks := by rw [bl8, bl7, bl6, bl5, bl4, bl3, bl2, bl1]
    have C8 : g8.cond = g.cond := by rw [c8, c7, c6, c5, c4, c3, c2, c1]
    have T8 : TKF A' g g8 := tkf_same L B8 (by omega) fun r h => by rw [C8]; exact h
    have n8 : ∀ x, g.bo ≤ x → HoonMap.get g8.blocks x = Option.none := fun x hx => by rw [B8]; exact labLt_none L hx
    -- the yes kid
    obtain ⟨⟨ly0, ly1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    have T9 := tkf_forkLoop y g4.bo g.bo g1.bo g8 g9 (ly0, ly1) T8.lab (n8 _ (by omega)) (n8 _ (by omega))
      (by omega) (by omega) (fun x hx => by have := Ey x hx; omega) e9
    -- the no kid
    obtain ⟨⟨ln0, ln1⟩, g10, e10, e⟩ := bind_some e
    dsimp only at e
    have n9 : ∀ x, g.bo + 2 ≤ x → x < g8.bo → HoonMap.get g9.blocks x = Option.none := fun x h1 h2 => by
      rw [T9.get_eq h2 (by
        rintro (h | h | h)
        · omega
        · omega
        · have := Ey x h; omega)]
      exact n8 x (by omega)
    have T10 := tkf_forkLoop n g5.bo g2.bo g3.bo g9 g10 (ln0, ln1) T9.lab (n9 _ (by omega) (by omega))
      (n9 _ (by omega) (by omega)) (by have := T9.bo; omega) (by have := T9.bo; omega)
      (fun x hx => by have := En x hx; have := T9.bo; omega) e10
    have n10 : ∀ x, g.bo + 4 ≤ x → x < g8.bo → HoonMap.get g10.blocks x = Option.none := fun x h1 h2 => by
      rw [T10.get_eq (by have := T9.bo; omega) (by
        rintro (h | h | h)
        · omega
        · omega
        · have := En x h; omega)]
      exact n9 x (by omega) h2
    -- two `+proxy`, two `+emit`
    obtain ⟨py, g11, e11, e⟩ := bind_some e
    obtain ⟨bo11, bl11, c11⟩ := proxy_eq e11
    obtain ⟨pn, g12, e12, e⟩ := bind_some e
    obtain ⟨bo12, bl12, c12⟩ := proxy_eq e12
    have T12 : TKF (fun _ => False) g10 g12 := tkf_same T10.lab (by rw [bl12, bl11]) (by omega) fun r h => c12 r (c11 r h)
    obtain ⟨oi1y, g13, e13, e⟩ := bind_some e
    have T13 : TKF (fun _ => False) g12 g13 := tkf_emit T12.lab e13
    obtain ⟨oi1n, g14, e14, e⟩ := bind_some e
    have T14 : TKF (fun _ => False) g13 g14 := tkf_emit T13.lab e14
    have n14 : ∀ x, g.bo + 4 ≤ x → x < g8.bo → HoonMap.get g14.blocks x = Option.none := fun x h1 h2 => by
      have b10 := T10.bo; have b9 := T9.bo; have b13 := T13.bo
      rw [T14.get_eq (by omega) id, T13.get_eq (by omega) id, T12.get_eq (by omega) id]
      exact n10 x h1 h2
    -- two `+insert-hop`
    obtain ⟨u15, g15, e15, e⟩ := bind_some e
    have b14 : g8.bo ≤ g14.bo := by have := T9.bo; have := T10.bo; have := T12.bo; have := T13.bo; have := T14.bo; omega
    have T15 := tkf_insertHop T14.lab (n14 _ (by omega) (by omega)) (by omega) e15
    obtain ⟨u16, g16, e16, e⟩ := bind_some e
    have T16 := tkf_insertHop T15.lab (by
        rw [T15.get_eq (by omega) (by rintro (h | h) <;> omega)]
        exact n14 _ (by omega) (by omega))
      (by have := T15.bo; omega) e16
    -- the rest
    obtain ⟨⟨r0, r1⟩, g17, e17, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have T17 := tkf_forkForks rest g16 g17 _ T16.lab
      (fun x hx => by have := Er x hx; have := T15.bo; have := T16.bo; omega) e17
    have F12 := T12.mono (A' := A') fun _ h => h.elim
    have F13 := T13.mono (A' := A') fun _ h => h.elim
    have F14 := T14.mono (A' := A') fun _ h => h.elim
    refine TKF.cut (T8.trans (((((((T9.mono ?_).trans (T10.mono ?_)).trans F12).trans F13).trans F14).trans
      ((T15.mono ?_).trans ((T16.mono ?_).trans (T17.mono ?_))))))
    · rintro x (h | h | h)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl ((EL x).2 (Or.inr (Or.inl h)))
    · rintro x (h | h | h)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · rintro x (h | h)
      · exact Or.inl ((EL x).2 (Or.inl h))
      · exact Or.inr (by omega)
    · rintro x (h | h)
      · exact Or.inl ((EL x).2 (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (by omega)
    · exact fun x h => Or.inl ((EL x).2 (Or.inr (Or.inr (Or.inr (Or.inr h)))))

/-- **`+fork`'s loop over the bonds**: the frame is the labels of the entries. -/
theorem tkf_forkBonds : ∀ (bd : List (Nat × Lazy S)) (g g' : Comp.Gen Map)
    (p : List (Nat × Lazy S) × List (Nat × Lazy S)), LabLt g → (∀ e, e ∈ Labs (bondEntries bd) → e < g.bo) →
    (forkBonds rc bd : CM Map (List (Nat × Lazy S) × List (Nat × Lazy S))) g = some (p, g') →
    TKF (fun x => x ∈ Labs (bondEntries bd)) g g'
  | [], g, g', p, L, E, e => by
    rw [forkBonds] at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    exact TKF.refl L
  | (ob, lb) :: rest, g, g', p, L, E, e => by
    have EL := labs_bondCons ob lb rest
    have Eob : ob < g.bo := E ob ((EL ob).2 (Or.inl rfl))
    have El : ∀ x, x ∈ Labs (entries lb) → x < g.bo := fun x hx => E x ((EL x).2 (Or.inr (Or.inl hx)))
    have Er : ∀ x, x ∈ Labs (bondEntries rest) → x < g.bo := fun x hx => E x ((EL x).2 (Or.inr (Or.inr hx)))
    let A' : Nat → Prop := fun x => x ∈ Labs (bondEntries ((ob, lb) :: rest)) ∨ g.bo ≤ x
    rw [forkBonds] at e
    -- three `+oo`, a `+copy-tag`
    obtain ⟨a1, g1, e1, e⟩ := bind_some e
    obtain ⟨rfl, bo1, bl1, c1⟩ := oo_eq e1
    obtain ⟨a2, g2, e2, e⟩ := bind_some e
    obtain ⟨rfl, bo2, bl2, c2⟩ := oo_eq e2
    obtain ⟨a3, g3, e3, e⟩ := bind_some e
    obtain ⟨rfl, bo3, bl3, c3⟩ := oo_eq e3
    obtain ⟨u4, g4, e4, e⟩ := bind_some e
    obtain ⟨bo4, bl4, c4⟩ := copyTag_eq e4
    have B4 : g4.blocks = g.blocks := by rw [bl4, bl3, bl2, bl1]
    have C4 : g4.cond = g.cond := by rw [c4, c3, c2, c1]
    have T4 : TKF A' g g4 := tkf_same L B4 (by omega) fun r h => by rw [C4]; exact h
    have n4 : ∀ x, g.bo ≤ x → HoonMap.get g4.blocks x = Option.none := fun x hx => by rw [B4]; exact labLt_none L hx
    -- the bond's loop
    obtain ⟨⟨l0, l1⟩, g5, e5, e⟩ := bind_some e
    dsimp only at e
    have T5 := tkf_forkLoop lb g2.bo g.bo g1.bo g4 g5 (l0, l1) T4.lab (n4 _ (by omega)) (n4 _ (by omega))
      (by omega) (by omega) (fun x hx => by have := El x hx; omega) e5
    -- `+proxy`, `+emit`, `+insert-hop`
    obtain ⟨pb, g6, e6, e⟩ := bind_some e
    obtain ⟨bo6, bl6, c6⟩ := proxy_eq e6
    have T6 : TKF (fun _ => False) g5 g6 := tkf_same T5.lab bl6 (by omega) c6
    obtain ⟨oi1, g7, e7, e⟩ := bind_some e
    have T7 : TKF (fun _ => False) g6 g7 := tkf_emit T6.lab e7
    obtain ⟨u8, g8, e8, e⟩ := bind_some e
    have b7 : g4.bo ≤ g7.bo := by have := T5.bo; have := T6.bo; have := T7.bo; omega
    have T8 := tkf_insertHop T7.lab (by
        have b5 := T5.bo; have b6 := T6.bo
        rw [T7.get_eq (by omega) id, T6.get_eq (by omega) id,
          T5.get_eq (by omega) (by
            rintro (h | h | h)
            · omega
            · omega
            · have := El _ h; omega)]
        exact n4 _ (by omega))
      (by omega) e8
    -- the rest
    obtain ⟨⟨r0, r1⟩, g9, e9, e⟩ := bind_some e
    dsimp only at e
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨-, rfl⟩ := e
    have T9 := tkf_forkBonds rest g8 g9 _ T8.lab (fun x hx => by have := Er x hx; have := T8.bo; omega) e9
    have F6 := T6.mono (A' := A') fun _ h => h.elim
    have F7 := T7.mono (A' := A') fun _ h => h.elim
    refine TKF.cut (T4.trans ((((T5.mono ?_).trans F6).trans F7).trans ((T8.mono ?_).trans (T9.mono ?_))))
    · rintro x (h | h | h)
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
      · exact Or.inl ((EL x).2 (Or.inr (Or.inl h)))
    · rintro x (h | h)
      · exact Or.inl ((EL x).2 (Or.inl h))
      · exact Or.inr (by omega)
    · exact fun x h => Or.inl ((EL x).2 (Or.inr (Or.inr h)))
end

end Fork

/-- **`+fork` keeps what `MeanTie` reads** (W28r's `hforkK`): from a state whose blocks are below `bo`
and whose goal's entries are below `bo` (`LL`), the two `oo` take empty labels and the loop writes only
there, at fresh labels, and at the entries (their bodies moved to reserved labels). -/
theorem forkL_tie {nex : NextL S} {rc : Nat} {s s' : GenSf Map} {x : NextL S × NextL S} (L : LabLt s.g)
    (hl : LL nex.laz s.g) (e : liftS (forkL nex rc) s = some (x, s')) :
    TieKeep s.g s'.g ∧ LabLt s'.g ∧ s.g.bo ≤ s'.g.bo := by
  have e' := (liftS_run e).1
  unfold forkL at e'
  obtain ⟨a1, g1, e1, e'⟩ := bind_some e'
  obtain ⟨rfl, bo1, bl1, c1⟩ := oo_eq e1
  obtain ⟨a2, g2, e2, e'⟩ := bind_some e'
  obtain ⟨rfl, bo2, bl2, c2⟩ := oo_eq e2
  split at e'
  · cases e'
  · obtain ⟨⟨l0, l1⟩, g3, e3, e'⟩ := bind_some e'
    dsimp only at e'
    simp only [pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨-, rfl⟩ := e'
    have B2 : g2.blocks = s.g.blocks := by rw [bl2, bl1]
    have L2 : LabLt g2 := fun k b hk => by rw [B2] at hk; have := L k b hk; omega
    have n2 : ∀ k, s.g.bo ≤ k → HoonMap.get g2.blocks k = Option.none := fun k hk => by rw [B2]; exact labLt_none L hk
    have T := tkf_forkLoop rc nex.laz nex.th.there s.g.bo g1.bo g2 _ (l0, l1) L2 (n2 _ (by omega)) (n2 _ (by omega))
      (by omega) (by omega) (fun x hx => by
        obtain ⟨e0, he0, rfl⟩ := List.mem_map.mp hx
        have := hl.2 e0 he0; omega) e3
    refine ⟨TieKeep.trans ⟨fun r ⟨o, i, b, op, h1, hi, hd⟩ => ⟨o, i, b, op, by rw [B2]; exact h1, hi, hd⟩,
      fun r h => by rw [c2, c1]; exact h⟩ T.tk, T.lab, by have := T.bo; omega⟩

#check @TKS
#check @TKS.sect'
#check @sect_tie
#check @TKF
#check @tkf_insertHop
#check @tkf_forkSure
#check @tkf_forkLoop
#check @tkf_forkForks
#check @tkf_forkBonds
#check @forkL_tie

end Raw
end SkaModel
end Formalization
