import lemmas.Glue.EntryPoisSect
import lemmas.Ska.DownParVCond
import lemmas.Ska.CompUnproxyBelow

/-!
# `+sect`'s threading on the state: the view after it is `poisCtx_sect`'s lookup (track H13, 2026-12-09)

`poisCtx_sect` (`Glue/EntryPoisSect.lean`) is `+sect`'s threading on a lookup `bl'` given by five equations
(`hbl0`, `hbl1`, `hblj`, `hblD`, `hblO`).  Here `bl'` is the view of the state `sectThread` leaves.

* **`SectTh`**, `(tn, df, yes)`: one new parameter of the join, the definition it carries, and the branch whose
  end passes it (the other end passes `~`).  `thTns`, `thX`: the join's new parameters and the ends'
  new arguments.  **`swapL`**: the swap of each `df` and its `tn`; `SwapOK` (all distinct) makes it injective
  (`swapL_inj`), `swapL_df`, `swapL_tn`, `swapL_out`.
* **`SectInv`**: the invariant of the two `rep`s of `sectStep` (`sectInv_step`, `sectInv_fold`): the
  accumulator is the list `ths`, each re-pointed key `k` (`Sel`) reads its `tn`.
* **`SectDesc`**, **`sectThread_desc`**: what `sectThread` did: the ends and the join, the blocks after it,
  `cond` re-pointed exactly at the threaded proxies (`SectSel`: made by a branch, region without `rid`).
* **`sectView`**: the view of the state after is `poisCtx_sect`'s `bl'` with `f = swapL ths`, from the state
  facts: no threaded proxy read outside `D` (`hO`), a register of `D` whose view is a threaded definition
  is a threaded proxy (`hDin`), the join's parameters plain (`hjp`), keys and view registers below `re`.
* **`poisBlk_sectOut`**: `poisCtx_sect`'s `hB` (a block outside `D` that jumps into it) by the finer frame
  (`PoisBlk.mono` and `PoisBlk.ren_fixed` generalized in `Glue/EntryPoisCtx.lean`: only the guards of the
  registers the block may poison at the target, `PoisEdge`).
* **`poisCtx_sectThread`**: the state step of `+sect` on the static annotation.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Path Comp Raw

/-! ## The swap of the definitions and the new parameters -/

/-- One new parameter of the join: `(tn, df, yes)`, the definition `df` it carries from the end of the
branch `yes` (the other end passes `~`). -/
abbrev SectTh := Nat × Nat × Bool

/-- The join's new parameters. -/
def thTns (ths : List SectTh) : List Nat := ths.map (·.1)

/-- The new arguments of the end of the branch `b` (`true`: the yes end): the definition where the parameter
carries one from this end, `~` where from the other. -/
def thX (b : Bool) (ths : List SectTh) : List (Option Nat) :=
  ths.map fun t => if t.2.2 = b then some t.2.1 else Option.none

/-- Every parameter and definition distinct from every other. -/
def SwapOK : List SectTh → Prop
  | [] => True
  | t :: ths => t.1 ≠ t.2.1 ∧ (∀ u ∈ ths, u.1 ≠ t.1 ∧ u.1 ≠ t.2.1 ∧ u.2.1 ≠ t.1 ∧ u.2.1 ≠ t.2.1) ∧ SwapOK ths

/-- **The swap** of each definition and its new parameter. -/
def swapL : List SectTh → Nat → Nat
  | [], r => r
  | t :: ths, r => if r = t.2.1 then t.1 else if r = t.1 then t.2.1 else swapL ths r

theorem swapL_out : ∀ {ths : List SectTh} {r : Nat}, (∀ t ∈ ths, r ≠ t.1 ∧ r ≠ t.2.1) → swapL ths r = r
  | [], r, _ => rfl
  | t :: ths, r, h => by
    have h0 := h t List.mem_cons_self
    simp only [swapL, if_neg h0.2, if_neg h0.1]
    exact swapL_out fun u hu => h u (List.mem_cons_of_mem _ hu)

theorem swapL_cases : ∀ (ths : List SectTh) (r : Nat),
    swapL ths r = r ∨ ∃ t ∈ ths, swapL ths r = t.1 ∨ swapL ths r = t.2.1
  | [], r => Or.inl rfl
  | t :: ths, r => by
    simp only [swapL]
    split
    · exact Or.inr ⟨t, List.mem_cons_self, Or.inl rfl⟩
    · split
      · exact Or.inr ⟨t, List.mem_cons_self, Or.inr rfl⟩
      · rcases swapL_cases ths r with e | ⟨u, hu, e⟩
        · exact Or.inl e
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu, e⟩

theorem swapL_df : ∀ {ths : List SectTh}, SwapOK ths → ∀ {t : SectTh}, t ∈ ths → swapL ths t.2.1 = t.1
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: ths, ⟨h0, h1, h2⟩, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [swapL]
    · obtain ⟨-, -, a, b⟩ := h1 u hu
      simp only [swapL, if_neg b, if_neg a]
      exact swapL_df h2 hu

theorem swapL_tn : ∀ {ths : List SectTh}, SwapOK ths → ∀ {t : SectTh}, t ∈ ths → swapL ths t.1 = t.2.1
  | [], _, _, h => absurd h List.not_mem_nil
  | t :: ths, ⟨h0, h1, h2⟩, u, hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [swapL, h0]
    · obtain ⟨a, b, -, -⟩ := h1 u hu
      simp only [swapL, if_neg b, if_neg a]
      exact swapL_tn h2 hu

theorem swapL_inv : ∀ {ths : List SectTh}, SwapOK ths → ∀ r, swapL ths (swapL ths r) = r
  | [], _, r => rfl
  | t :: ths, h, r => by
    by_cases e1 : r = t.2.1
    · subst e1; rw [swapL_df h List.mem_cons_self, swapL_tn h List.mem_cons_self]
    by_cases e2 : r = t.1
    · subst e2; rw [swapL_tn h List.mem_cons_self, swapL_df h List.mem_cons_self]
    obtain ⟨h0, h1, h2⟩ := h
    have es : swapL (t :: ths) r = swapL ths r := by simp only [swapL, if_neg e1, if_neg e2]
    have hs : swapL ths r ≠ t.2.1 ∧ swapL ths r ≠ t.1 := by
      rcases swapL_cases ths r with e | ⟨u, hu, e | e⟩ <;> rw [e]
      · exact ⟨e1, e2⟩
      · exact ⟨(h1 u hu).2.1, (h1 u hu).1⟩
      · exact ⟨(h1 u hu).2.2.2, (h1 u hu).2.2.1⟩
    rw [es]
    simp only [swapL, if_neg hs.1, if_neg hs.2]
    exact swapL_inv h2 r

theorem swapL_inj {ths : List SectTh} (h : SwapOK ths) : Comp.Inj (swapL ths) := fun a b e => by
  rw [← swapL_inv h a, e, swapL_inv h b]

theorem swapOK_nodup : ∀ {ths : List SectTh}, SwapOK ths → (thTns ths).Nodup
  | [], _ => List.nodup_nil
  | t :: ths, ⟨_, h1, h2⟩ => by
    simp only [thTns, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun u hu e => (h1 u hu).1 e, swapOK_nodup h2⟩


theorem mem_zip_thX {b : Bool} : ∀ {ths : List SectTh} {x : Nat} {y : Option Nat},
    (x, y) ∈ (thTns ths).zip (thX b ths) → ∃ t ∈ ths, x = t.1 ∧ y = if t.2.2 = b then some t.2.1 else Option.none
  | [], _, _, h => by simp [thTns, thX] at h
  | t :: ths, x, y, h => by
    simp only [thTns, thX, List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact ⟨t, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨u, hu, e1, e2⟩ := mem_zip_thX (ths := ths) h
      exact ⟨u, List.mem_cons_of_mem _ hu, e1, e2⟩

theorem length_thX (b : Bool) (ths : List SectTh) : (thTns ths).length = (thX b ths).length := by
  simp [thTns, thX]

/-! ## The `rep`s of `+sect` -/

section
variable {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The invariant of `+sect`'s `rep`s** from the blocks `B`, `re0`, `cond` `c0`, the join's parameters `par0` and
the ends' arguments `a0`, `a1`: the accumulator holds the list `ths` (new parameters fresh from `re0`, definitions
below it, all distinct; `acc.1` maps each definition to its parameter; `Src` of each); `cond` is `c0` but at keys
that `Sel` re-points to a parameter of `ths`, and every key of `Done` that `Sel` selects is re-pointed. -/
structure SectInv (B : Map Blob) (re0 : Nat) (c0 : Map (Nat × List Nat)) (Sel : Nat → Nat → List Nat → Prop)
    (Src : Bool → Nat → Prop) (Done : Nat → Prop) (par0 : List Nat) (a0 a1 : List (Option Nat))
    (acc : SectAcc Map) (g : Comp.Gen Map) (ths : List SectTh) : Prop where
  blocks : g.blocks = B
  par : acc.2.2.2 = thTns ths ++ par0
  x0 : acc.2.1 = thX true ths ++ a0
  x1 : acc.2.2.1 = thX false ths ++ a1
  le : re0 ≤ g.re
  rng : ∀ t ∈ ths, t.2.1 < re0 ∧ re0 ≤ t.1 ∧ t.1 < g.re
  ok : SwapOK ths
  map : ∀ df tn, HoonMap.get acc.1 df = some tn ↔ ∃ y, (tn, df, y) ∈ ths
  src : ∀ t ∈ ths, Src t.2.2 t.2.1
  cond : ∀ k, HoonMap.get g.cond k = HoonMap.get c0 k ∨
    ∃ tag, ∃ t ∈ ths, Sel k t.2.1 tag ∧ HoonMap.get g.cond k = some (t.1, tag)
  done : ∀ k df tag, Done k → Sel k df tag → ∃ t ∈ ths, t.2.1 = df ∧ HoonMap.get g.cond k = some (t.1, tag)

theorem SectInv.done_anti {B : Map Blob} {re0 : Nat} {c0 : Map (Nat × List Nat)} {Sel : Nat → Nat → List Nat → Prop}
    {Src : Bool → Nat → Prop} {Done Done' : Nat → Prop} {par0 : List Nat} {a0 a1 : List (Option Nat)}
    {acc : SectAcc Map} {g : Comp.Gen Map} {ths : List SectTh}
    (h : SectInv B re0 c0 Sel Src Done par0 a0 a1 acc g ths) (hD : ∀ k, Done' k → Done k) :
    SectInv B re0 c0 Sel Src Done' par0 a0 a1 acc g ths :=
  { h with done := fun k df tag hk hs => h.done k df tag (hD k hk) hs }

/-- The start of the `rep`s. -/
theorem sectInv_start (g : Comp.Gen Map) (Sel : Nat → Nat → List Nat → Prop) (Src : Bool → Nat → Prop)
    (par0 : List Nat) (a0 a1 : List (Option Nat)) :
    SectInv g.blocks g.re g.cond Sel Src (fun _ => False) par0 a0 a1
      ((HoonMap.empty, a0, a1, par0) : SectAcc Map) g [] where
  blocks := rfl
  par := rfl
  x0 := rfl
  x1 := rfl
  le := Nat.le_refl _
  rng := fun _ h => absurd h List.not_mem_nil
  ok := trivial
  map := fun df tn => by simp [HoonMap.get_empty]
  src := fun _ h => absurd h List.not_mem_nil
  cond := fun _ => Or.inl rfl
  done := fun _ _ _ h => h.elim

/-- A key re-pointed to `t.1`: the `cond` clause. -/
theorem sectCond_put {c0 c : Map (Nat × List Nat)} {Sel : Nat → Nat → List Nat → Prop} {ths ths' : List SectTh}
    (hc : ∀ k, HoonMap.get c k = HoonMap.get c0 k ∨ ∃ tag, ∃ t ∈ ths, Sel k t.2.1 tag ∧ HoonMap.get c k = some (t.1, tag))
    (hsub : ∀ t ∈ ths, t ∈ ths') {k : Nat} {t : SectTh} {tag : List Nat} (hs : Sel k t.2.1 tag) (ht : t ∈ ths') :
    ∀ k', HoonMap.get (HoonMap.put c k (t.1, tag)) k' = HoonMap.get c0 k' ∨
      ∃ tag', ∃ t' ∈ ths', Sel k' t'.2.1 tag' ∧ HoonMap.get (HoonMap.put c k (t.1, tag)) k' = some (t'.1, tag') := by
  intro k'
  rw [HoonMap.get_put]
  split
  · subst k'; exact Or.inr ⟨tag, t, ht, hs, rfl⟩
  · rcases hc k' with e | ⟨tag', t', ht', hs', e⟩
    · exact Or.inl e
    · exact Or.inr ⟨tag', t', hsub t' ht', hs', e⟩

/-- A key re-pointed to `t.1`: the `done` clause. -/
theorem sectDone_put {c : Map (Nat × List Nat)} {Sel : Nat → Nat → List Nat → Prop} {Done : Nat → Prop}
    {ths ths' : List SectTh} {P : Prop}
    (hd : ∀ k df tag, Done k → Sel k df tag → ∃ t ∈ ths, t.2.1 = df ∧ HoonMap.get c k = some (t.1, tag))
    (hu : ∀ k df tag df' tag', Sel k df tag → Sel k df' tag' → df = df' ∧ tag = tag')
    (hsub : ∀ t ∈ ths, t ∈ ths') {k : Nat} {t : SectTh} {tag : List Nat} (hs : Sel k t.2.1 tag) (ht : t ∈ ths') :
    ∀ k' df tag', (Done k' ∨ (k' = k ∧ P)) → Sel k' df tag' →
      ∃ t' ∈ ths', t'.2.1 = df ∧ HoonMap.get (HoonMap.put c k (t.1, tag)) k' = some (t'.1, tag') := by
  intro k' df tag' hk hs'
  rw [HoonMap.get_put]
  split
  · subst k'
    obtain ⟨e1, e2⟩ := hu k _ _ _ _ hs hs'
    subst e1 e2
    exact ⟨t, ht, rfl, rfl⟩
  · rename_i hne
    rcases hk with hk | ⟨rfl, -⟩
    · obtain ⟨t', ht', e1, e2⟩ := hd k' df tag' hk hs'
      exact ⟨t', hsub t' ht', e1, e2⟩
    · exact absurd rfl hne

/-- **One step of a `rep` of `+sect`** (over the proxies `made` of the branch `yes`). -/
theorem sectInv_step {B : Map Blob} {re0 : Nat} {c0 : Map (Nat × List Nat)} {Sel : Nat → Nat → List Nat → Prop}
    {Src : Bool → Nat → Prop} {Done : Nat → Prop} {par0 : List Nat} {a0 a1 : List (Option Nat)}
    {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)}
    (hm : ∀ k df tag, HoonMap.get made k = some (df, tag) → tag.any (· == rid) = false → Sel k df tag ∧ Src yes df)
    (hlt : ∀ k df tag, Sel k df tag → df < re0)
    (hr : ∀ k df tag, Sel k df tag → tag.any (· == rid) = false)
    (hu : ∀ k df tag df' tag', Sel k df tag → Sel k df' tag' → df = df' ∧ tag = tag')
    {acc acc' : SectAcc Map} {g g' : Comp.Gen Map} {ths : List SectTh} {k : Nat}
    (hI : SectInv B re0 c0 Sel Src Done par0 a0 a1 acc g ths)
    (h : sectStep rid yes made acc k g = some (acc', g')) :
    ∃ ths', SectInv B re0 c0 Sel Src
      (fun k' => Done k' ∨ (k' = k ∧ ∀ df tag, Sel k df tag → HoonMap.get made k = some (df, tag)))
      par0 a0 a1 acc' g' ths' := by
  -- a step that re-points nothing: `k` is no selected key of `made`
  have skip : (∀ df tag, Sel k df tag → HoonMap.get made k = some (df, tag) → False) →
      SectInv B re0 c0 Sel Src
        (fun k' => Done k' ∨ (k' = k ∧ ∀ df tag, Sel k df tag → HoonMap.get made k = some (df, tag)))
        par0 a0 a1 acc g ths :=
    fun hn => by
      refine { hI with done := ?_ }
      intro k' df tag hk hs
      rcases hk with hk | ⟨rfl, hk⟩
      · exact hI.done k' df tag hk hs
      · exact (hn df tag hs (hk df tag hs)).elim
  unfold sectStep at h
  split at h
  · rename_i hk
    cases h
    exact ⟨ths, skip fun df tag _ e => by rw [hk] at e; cases e⟩
  · rename_i df tag hk
    split at h
    · rename_i hrid
      cases h
      refine ⟨ths, skip fun df' tag' hs e => ?_⟩
      rw [hk] at e
      cases e
      rw [hr k df tag hs] at hrid
      exact absurd hrid (by decide)
    · rename_i hrid
      have hs : Sel k df tag ∧ Src yes df := hm k df tag hk (Bool.eq_false_iff.mpr hrid)
      split at h
      · -- the definition has its parameter already
        rename_i tn htn
        cases h
        obtain ⟨y, hy⟩ := (hI.map df tn).mp htn
        exact ⟨ths, { hI with
          cond := sectCond_put hI.cond (fun t ht => ht) (t := (tn, df, y)) hs.1 hy
          done := sectDone_put hI.done hu (fun t ht => ht) (t := (tn, df, y)) hs.1 hy }⟩
      · -- a new parameter `re`
        rename_i hn
        cases h
        have hdf : df < re0 := hlt k df tag hs.1
        have hnd : ∀ u ∈ ths, u.2.1 ≠ df := fun u hu' e => by
          have := (hI.map df u.1).mpr ⟨u.2.2, by rw [← e]; exact hu'⟩
          rw [hn] at this; cases this
        have hmem : (g.re, df, yes) ∈ (g.re, df, yes) :: ths := List.mem_cons_self
        have hsub : ∀ t ∈ ths, t ∈ (g.re, df, yes) :: ths := fun t ht => List.mem_cons_of_mem _ ht
        refine ⟨(g.re, df, yes) :: ths, ?_⟩
        cases yes <;> simp only [Bool.false_eq_true, ↓reduceIte]
        all_goals exact {
          blocks := hI.blocks
          par := by simp [hI.par, thTns]
          x0 := by simp [hI.x0, thX]
          x1 := by simp [hI.x1, thX]
          le := Nat.le_trans hI.le (Nat.le_succ _)
          rng := fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact ⟨hdf, hI.le, Nat.lt_succ_self _⟩
            · obtain ⟨a, b, c⟩ := hI.rng t ht; exact ⟨a, b, Nat.lt_succ_of_lt c⟩
          ok := ⟨by have := hI.le; simp only; omega, fun u hu' => by
              obtain ⟨a, b, c⟩ := hI.rng u hu'
              have := hI.le
              exact ⟨by simp only; omega, by simp only; omega, by simp only; omega, hnd u hu'⟩, hI.ok⟩
          map := fun df' tn => by
            simp only [HoonMap.get_put, List.mem_cons, Prod.mk.injEq]
            split
            · subst df'
              constructor
              · intro e; cases e; exact ⟨_, Or.inl ⟨rfl, rfl, rfl⟩⟩
              · rintro ⟨y, ⟨rfl, -, -⟩ | hy⟩
                · rfl
                · exact absurd rfl (hnd _ hy)
            · rename_i hne
              rw [hI.map df' tn]
              constructor
              · rintro ⟨y, hy⟩; exact ⟨y, Or.inr hy⟩
              · rintro ⟨y, ⟨-, rfl, -⟩ | hy⟩
                · exact absurd rfl hne
                · exact ⟨y, hy⟩
          src := fun t ht => by
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hs.2
            · exact hI.src t ht
          cond := sectCond_put hI.cond hsub hs.1 hmem
          done := sectDone_put hI.done hu hsub hs.1 hmem }

/-- **A `rep` of `+sect`** over the keys `ks`: every key of `ks` that `Sel` selects only from `made` is done. -/
theorem sectInv_fold {B : Map Blob} {re0 : Nat} {c0 : Map (Nat × List Nat)} {Sel : Nat → Nat → List Nat → Prop}
    {Src : Bool → Nat → Prop} {par0 : List Nat} {a0 a1 : List (Option Nat)}
    {rid : Nat} {yes : Bool} {made : Map (Nat × List Nat)}
    (hm : ∀ k df tag, HoonMap.get made k = some (df, tag) → tag.any (· == rid) = false → Sel k df tag ∧ Src yes df)
    (hlt : ∀ k df tag, Sel k df tag → df < re0)
    (hr : ∀ k df tag, Sel k df tag → tag.any (· == rid) = false)
    (hu : ∀ k df tag df' tag', Sel k df tag → Sel k df' tag' → df = df' ∧ tag = tag') :
    ∀ (ks : List Nat) {Done : Nat → Prop} {acc acc' : SectAcc Map} {g g' : Comp.Gen Map} {ths : List SectTh},
    SectInv B re0 c0 Sel Src Done par0 a0 a1 acc g ths →
    (ks.foldlM (sectStep rid yes made) acc : CM Map (SectAcc Map)) g = some (acc', g') →
    ∃ ths', SectInv B re0 c0 Sel Src
      (fun k' => Done k' ∨ (k' ∈ ks ∧ ∀ df tag, Sel k' df tag → HoonMap.get made k' = some (df, tag)))
      par0 a0 a1 acc' g' ths'
  | [], Done, acc, acc', g, g', ths, hI, h => by
    simp only [List.foldlM_nil, pure_apply, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ths, hI.done_anti fun k hk => hk.elim id fun h => absurd h.1 List.not_mem_nil⟩
  | k :: ks, Done, acc, acc', g, g', ths, hI, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨a1', g1, e1, e2⟩ := bind_some h
    obtain ⟨ths1, h1⟩ := sectInv_step hm hlt hr hu hI e1
    obtain ⟨ths2, h2⟩ := sectInv_fold hm hlt hr hu ks h1 e2
    refine ⟨ths2, h2.done_anti fun k' hk' => ?_⟩
    rcases hk' with hk' | ⟨hm', hk'⟩
    · exact Or.inl (Or.inl hk')
    · rcases List.mem_cons.mp hm' with rfl | hm'
      · exact Or.inl (Or.inr ⟨rfl, hk'⟩)
      · exact Or.inr ⟨hm', hk'⟩


/-! ## What `+sect`'s threading did -/

/-- **The proxies `+sect` threads**: made by a branch (the yes branch: `c` minus `cW`; the no branch: `cW` minus
`cB`), with a region that does not hold `rid`. -/
def SectSel (c : Map (Nat × List Nat)) (rid : Nat) (cB cW : Map (Nat × List Nat)) (k df : Nat) (tag : List Nat) :
    Prop :=
  (HoonMap.get (difM c cW) k = some (df, tag) ∨ HoonMap.get (difM cW cB) k = some (df, tag)) ∧
    tag.any (· == rid) = false

/-- The definition `df` comes from a threaded proxy of the branch `y`. -/
def SectSrc (c : Map (Nat × List Nat)) (rid : Nat) (cB cW : Map (Nat × List Nat)) (y : Bool) (df : Nat) : Prop :=
  ∃ k tag, HoonMap.get (bif y then difM c cW else difM cW cB) k = some (df, tag) ∧ tag.any (· == rid) = false

theorem sectSel_of_src {c : Map (Nat × List Nat)} {rid : Nat} {cB cW : Map (Nat × List Nat)} {y : Bool} {df : Nat}
    (h : SectSrc c rid cB cW y df) : ∃ k tag, SectSel c rid cB cW k df tag := by
  obtain ⟨k, tag, e, hr⟩ := h
  cases y
  · exact ⟨k, tag, Or.inr e, hr⟩
  · exact ⟨k, tag, Or.inl e, hr⟩

theorem sectSel_uniq {c : Map (Nat × List Nat)} {rid : Nat} {cB cW : Map (Nat × List Nat)} {k df df' : Nat}
    {tag tag' : List Nat} (h : SectSel c rid cB cW k df tag) (h' : SectSel c rid cB cW k df' tag') :
    df = df' ∧ tag = tag' := by
  have key : ∀ {m : Map (Nat × List Nat)}, HoonMap.get m k = some (df, tag) → HoonMap.get m k = some (df', tag') →
      df = df' ∧ tag = tag' := fun e e' => by rw [e] at e'; cases e'; exact ⟨rfl, rfl⟩
  rcases h.1 with e | e <;> rcases h'.1 with e' | e'
  · exact key e e'
  · have a := (get_difM e).2; rw [(get_difM e').1] at a; cases a
  · have a := (get_difM e').2; rw [(get_difM e).1] at a; cases a
  · exact key e e'

/-- **What `+sect`'s threading did** (from `g` to `g'`): the ends `o0e`, `o1e` hop to the join `jn` (blocks `b0`,
`b1`, `bt`); the join gets the parameters `thTns ths` in front, the ends the arguments `thX true ths`,
`thX false ths`; the new parameters are fresh, the definitions below `re`, all distinct; `cond` re-points every
threaded proxy (`SectSel`) to the parameter of its definition and nothing else. -/
structure SectDesc (g g' : Comp.Gen Map) (rid o0e o1e : Nat) (cB cW : Map (Nat × List Nat)) (b0 b1 bt : Blob)
    (a0 a1 : List (Option Nat)) (jn : Nat) (ths : List SectTh) : Prop where
  hb0 : HoonMap.get g.blocks o0e = some b0
  hf0 : b0.fin = Termin.hop ⟨a0, jn⟩
  hb1 : HoonMap.get g.blocks o1e = some b1
  hf1 : b1.fin = Termin.hop ⟨a1, jn⟩
  hbt : HoonMap.get g.blocks jn = some bt
  h01 : o0e ≠ o1e
  hj0 : o0e ≠ jn
  hj1 : o1e ≠ jn
  blocks : ∀ k, HoonMap.get g'.blocks k =
    if k = o1e then some { b1 with fin := Termin.hop ⟨thX false ths ++ a1, jn⟩ }
    else if k = o0e then some { b0 with fin := Termin.hop ⟨thX true ths ++ a0, jn⟩ }
    else if k = jn then some { bt with par := thTns ths ++ bt.par } else HoonMap.get g.blocks k
  le : g.re ≤ g'.re
  rng : ∀ t ∈ ths, t.2.1 < g.re ∧ g.re ≤ t.1 ∧ t.1 < g'.re
  ok : SwapOK ths
  src : ∀ t ∈ ths, SectSrc g.cond rid cB cW t.2.2 t.2.1
  cond : ∀ k, HoonMap.get g'.cond k = HoonMap.get g.cond k ∨
    ∃ tag, ∃ t ∈ ths, SectSel g.cond rid cB cW k t.2.1 tag ∧ HoonMap.get g'.cond k = some (t.1, tag)
  done : ∀ k df tag, SectSel g.cond rid cB cW k df tag →
    ∃ t ∈ ths, t.2.1 = df ∧ HoonMap.get g'.cond k = some (t.1, tag)

theorem lensHop_hop {args : List (Option Nat)} {b b' : Blob} {t : Jmp} (hf : b.fin = Termin.hop t)
    (h : lensHop args b = some b') : b' = { b with fin := Termin.hop ⟨args, t.there⟩ } := by
  unfold lensHop at h
  rw [hf] at h
  cases h; rfl

/-- **`+sect`'s threading described** (`SectDesc`), from the definitions of the threaded proxies below `re`
and the two ends distinct and apart from the join. -/
theorem sectThread_desc {g g' : Comp.Gen Map} {rid o0e o1e : Nat} {cB cW : Map (Nat × List Nat)} {u : Unit}
    (h : sectThread rid o0e o1e cB cW g = some (u, g'))
    (hlt : ∀ k df tag, SectSel g.cond rid cB cW k df tag → df < g.re)
    (hc : ∀ b0 t0, HoonMap.get g.blocks o0e = some b0 → b0.fin = Termin.hop t0 →
      o0e ≠ t0.there ∧ o1e ≠ t0.there ∧ o0e ≠ o1e) :
    ∃ b0 b1 bt a0 a1 jn ths, SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths := by
  unfold sectThread at h
  obtain ⟨b0, hb0, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b1, hb1, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  rotate_left
  · cases h
  rename_i t0 t1 hf0 hf1
  split at h
  · cases h
  rename_i hne
  have ht : t0.there = t1.there := Classical.byContradiction hne
  obtain ⟨hj0, hj1, h01⟩ := hc b0 t0 hb0 hf0
  obtain ⟨bt, hbt, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨acc1, g1, e1, h⟩ := bind_some h
  obtain ⟨acc2, g2, e2, h⟩ := bind_some h
  have hm : ∀ (y : Bool) k df tag, HoonMap.get (bif y then difM g.cond cW else difM cW cB) k = some (df, tag) →
      tag.any (· == rid) = false → SectSel g.cond rid cB cW k df tag ∧ SectSrc g.cond rid cB cW y df :=
    fun y k df tag e hr => by
      refine ⟨?_, k, tag, e, hr⟩
      cases y
      · exact ⟨Or.inr e, hr⟩
      · exact ⟨Or.inl e, hr⟩
  obtain ⟨ths1, I1⟩ := sectInv_fold (yes := true) (hm true) hlt (fun _ _ _ h => h.2)
    (fun _ _ _ _ _ h h' => sectSel_uniq h h') _
    (sectInv_start g (SectSel g.cond rid cB cW) (SectSrc g.cond rid cB cW) bt.par t0.args t1.args) e1
  obtain ⟨ths, I2⟩ := sectInv_fold (yes := false) (hm false) hlt (fun _ _ _ h => h.2)
    (fun _ _ _ _ _ h h' => sectSel_uniq h h') _ I1 e2
  obtain ⟨⟨⟩, g3, e3, h⟩ := bind_some h
  obtain ⟨⟨⟩, g4, e4, e5⟩ := bind_some h
  obtain ⟨bt', bt'', hbt', hbt'', rfl⟩ := jabBlock_some e3
  rw [I2.blocks, hbt] at hbt'
  cases hbt'
  cases hbt''
  obtain ⟨b0', b0'', hb0', hb0'', rfl⟩ := jabBlock_some e4
  simp only [HoonMap.get_put, if_neg hj0, I2.blocks, hb0] at hb0'
  cases hb0'
  obtain ⟨b1', b1'', hb1', hb1'', rfl⟩ := jabBlock_some e5
  simp only [HoonMap.get_put, if_neg (Ne.symm h01), if_neg (show o1e ≠ t0.there from hj1), I2.blocks, hb1] at hb1'
  cases hb1'
  rw [lensHop_hop hf0 hb0''] at *
  rw [lensHop_hop hf1 hb1''] at *
  refine ⟨b0, b1, bt, t0.args, t1.args, t0.there, ths, ?_⟩
  have hf0' : b0.fin = Termin.hop ⟨t0.args, t0.there⟩ := by rw [hf0]
  have hf1' : b1.fin = Termin.hop ⟨t1.args, t0.there⟩ := by rw [hf1, ht]
  exact {
    hb0 := hb0
    hf0 := hf0'
    hb1 := hb1
    hf1 := hf1'
    hbt := hbt
    h01 := h01
    hj0 := hj0
    hj1 := hj1
    blocks := fun k => by
      simp only [HoonMap.get_put, I2.blocks, I2.par, I2.x0, I2.x1, ht]
    le := I2.le
    rng := I2.rng
    ok := I2.ok
    src := I2.src
    cond := I2.cond
    done := fun k df tag hs => I2.done k df tag (by
      rcases hs.1 with e | e
      · refine Or.inl (Or.inr ⟨(HoonMapKeys.mem_keys _ k).mpr (by rw [e]; rfl), fun df' tag' hs' => ?_⟩)
        obtain ⟨rfl, rfl⟩ := sectSel_uniq hs hs'
        exact e
      · refine Or.inr ⟨(HoonMapKeys.mem_keys _ k).mpr (by rw [e]; rfl), fun df' tag' hs' => ?_⟩
        obtain ⟨rfl, rfl⟩ := sectSel_uniq hs hs'
        exact e) hs }


/-! ## The view after the threading -/

/-- The view map of a `cond`: a proxy read as its definition (`PoisCtxKerf`'s). -/
def vmap (c : Map (Nat × List Nat)) : Nat → Nat := fun r => if hasProxies c then unproxy c r else r

theorem hasProxies_of_get {c : Map (Nat × List Nat)} {k : Nat} {v : Nat × List Nat} (h : HoonMap.get c k = some v) :
    hasProxies c = true := by
  unfold hasProxies
  have hk : k ∈ HoonMapKeys.keys c := (HoonMapKeys.mem_keys c k).mpr (by rw [h]; rfl)
  cases e : HoonMapKeys.keys c with
  | nil => rw [e] at hk; exact absurd hk List.not_mem_nil
  | cons x xs => rfl

theorem hasProxies_congr {c c' : Map (Nat × List Nat)}
    (h : ∀ k, (HoonMap.get c k).isSome = (HoonMap.get c' k).isSome) : hasProxies c = hasProxies c' := by
  have key : ∀ {c c' : Map (Nat × List Nat)}, (∀ k, (HoonMap.get c k).isSome = (HoonMap.get c' k).isSome) →
      hasProxies c = true → hasProxies c' = true := fun {c c'} h hc => by
    unfold hasProxies at hc
    cases e : HoonMapKeys.keys c with
    | nil => rw [e] at hc; cases hc
    | cons x xs =>
      have hx : (HoonMap.get c x).isSome := (HoonMapKeys.mem_keys c x).mp (by rw [e]; exact List.mem_cons_self)
      rw [h x] at hx
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hx
      exact hasProxies_of_get hv
  cases e : hasProxies c with
  | true => exact (key h e).symm
  | false =>
    cases e' : hasProxies c' with
    | true => rw [key (fun k => (h k).symm) e'] at e; cases e
    | false => rfl

theorem vmap_key {c : Map (Nat × List Nat)} {k df : Nat} {tag : List Nat} (h : HoonMap.get c k = some (df, tag)) :
    vmap c k = df := by
  simp only [vmap, hasProxies_of_get h, if_true, unproxy, h]

theorem vmap_none {c : Map (Nat × List Nat)} {k : Nat} (h : HoonMap.get c k = Option.none) : vmap c k = k := by
  unfold vmap unproxy; split <;> simp [h]

/-- A threaded proxy's definition in `cond` (the no branch's proxies keep their definitions since `cW`). -/
theorem sectSel_cond {c : Map (Nat × List Nat)} {rid : Nat} {cB cW : Map (Nat × List Nat)}
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get c k = some v) {k df : Nat} {tag : List Nat}
    (h : SectSel c rid cB cW k df tag) : HoonMap.get c k = some (df, tag) := by
  rcases h.1 with e | e
  · exact (get_difM e).1
  · exact hW k _ e

section View
variable {g g' : Comp.Gen Map} {rid o0e o1e : Nat} {cB cW : Map (Nat × List Nat)} {b0 b1 bt : Blob}
  {a0 a1 : List (Option Nat)} {jn : Nat} {ths : List SectTh}

theorem SectDesc.hasProxies (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v) :
    hasProxies g'.cond = hasProxies g.cond :=
  hasProxies_congr fun k => by
    rcases d.cond k with e | ⟨tag, t, -, hs, e⟩
    · rw [e]
    · rw [e, sectSel_cond hW hs]; rfl

/-- A register that is no threaded proxy keeps its view. -/
theorem SectDesc.vmap_same (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v) {r : Nat}
    (hr : ∀ df tag, ¬ SectSel g.cond rid cB cW r df tag) : vmap g'.cond r = vmap g.cond r := by
  rcases d.cond r with e | ⟨tag, t, -, hs, -⟩
  · simp only [vmap, unproxy, d.hasProxies hW, e]
  · exact absurd hs (hr _ _)

/-- A threaded proxy is viewed as its new parameter, which the swap gives its old view. -/
theorem SectDesc.vmap_sel (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v) {r df : Nat} {tag : List Nat}
    (hs : SectSel g.cond rid cB cW r df tag) : vmap g'.cond r = swapL ths (vmap g.cond r) := by
  obtain ⟨t, ht, e1, e2⟩ := d.done r df tag hs
  rw [vmap_key e2, vmap_key (sectSel_cond hW hs), ← e1, swapL_df d.ok ht]

/-- A definition `+sect` threads is no proxy: its view stays. -/
theorem SectDesc.vmap_df (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v)
    (hdk : ∀ k df tag, SectSel g.cond rid cB cW k df tag → HoonMap.get g.cond df = Option.none)
    {t : SectTh} (ht : t ∈ ths) : vmap g'.cond t.2.1 = t.2.1 := by
  obtain ⟨k, tag, hs⟩ := sectSel_of_src (d.src t ht)
  have e0 := hdk k _ tag hs
  apply vmap_none
  rcases d.cond t.2.1 with e | ⟨tag', t', -, hs', -⟩
  · rw [e, e0]
  · rw [sectSel_cond hW hs'] at e0; cases e0

/-- A new parameter is no proxy: its view stays. -/
theorem SectDesc.vmap_tn (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v)
    (hck : ∀ k v, HoonMap.get g.cond k = some v → k < g.re) {t : SectTh} (ht : t ∈ ths) :
    vmap g'.cond t.1 = t.1 := by
  have hl := (d.rng t ht).2.1
  apply vmap_none
  rcases d.cond t.1 with e | ⟨tag', t', -, hs', -⟩
  · rw [e]
    cases e' : HoonMap.get g.cond t.1 with
    | none => rfl
    | some v => exact absurd (hck _ v e') (Nat.not_lt.mpr hl)
  · exact absurd (hck _ _ (sectSel_cond hW hs')) (Nat.not_lt.mpr hl)

theorem thX_map {w : Nat → Nat} (b : Bool) (h : ∀ t ∈ ths, w t.2.1 = t.2.1) :
    (thX b ths).map (Option.map w) = thX b ths := by
  simp only [thX, List.map_map]
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp]
  split <;> simp [h t ht]

/-- **The view after `+sect`'s threading** is `poisCtx_sect`'s lookup: the ends with the new arguments in front,
the join renamed by the swap with the new parameters in front, the other blocks of `D` renamed by the swap,
the rest unchanged.  State facts: the no branch's proxies keep their definitions since `cW` (`hW`), keys below
`re` (`hck`), threaded definitions no proxies (`hdk`); no block outside `D` reads a threaded proxy (`hO`); a
register of a block of `D` is a threaded proxy or its view is no threaded definition and below `re` (`hDin`);
the join's parameters are no threaded proxies, their views no threaded definitions and below `re` (`hjp`). -/
theorem sectView (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v)
    (hck : ∀ k v, HoonMap.get g.cond k = some v → k < g.re)
    (hdk : ∀ k df tag, SectSel g.cond rid cB cW k df tag → HoonMap.get g.cond df = Option.none)
    {D : Nat → Prop} (h0D : ¬ D o0e) (h1D : ¬ D o1e) (hjD : D jn)
    (hO : ∀ o b, ¬ D o → HoonMap.get g.blocks o = some b →
      BlobIn (fun r => ∀ df tag, ¬ SectSel g.cond rid cB cW r df tag) b)
    (hDin : ∀ o b, D o → HoonMap.get g.blocks o = some b → BlobIn (fun r => (∃ df tag, SectSel g.cond rid cB cW r df tag) ∨
      ((∀ k df tag, SectSel g.cond rid cB cW k df tag → vmap g.cond r ≠ df) ∧ vmap g.cond r < g.re)) b)
    (hjp : ∀ r ∈ bt.par, (∀ df tag, ¬ SectSel g.cond rid cB cW r df tag) ∧
      (∀ k df tag, SectSel g.cond rid cB cW k df tag → vmap g.cond r ≠ df) ∧ vmap g.cond r < g.re) :
    renView g'.blocks (vmap g'.cond) o0e =
      some { renBlob (vmap g.cond) b0 with fin := Termin.hop ⟨thX true ths ++ a0.map (Option.map (vmap g.cond)), jn⟩ } ∧
    renView g'.blocks (vmap g'.cond) o1e =
      some { renBlob (vmap g.cond) b1 with fin := Termin.hop ⟨thX false ths ++ a1.map (Option.map (vmap g.cond)), jn⟩ } ∧
    renView g'.blocks (vmap g'.cond) jn =
      some { renBlob (swapL ths) (renBlob (vmap g.cond) bt) with par := thTns ths ++ (renBlob (vmap g.cond) bt).par } ∧
    (∀ o, D o → o ≠ jn → renView g'.blocks (vmap g'.cond) o = (renView g.blocks (vmap g.cond) o).map (renBlob (swapL ths))) ∧
    (∀ o, ¬ D o → o ≠ o0e → o ≠ o1e → renView g'.blocks (vmap g'.cond) o = renView g.blocks (vmap g.cond) o) := by
  have hsame : ∀ r, (∀ df tag, ¬ SectSel g.cond rid cB cW r df tag) → vmap g'.cond r = vmap g.cond r :=
    fun r hr => d.vmap_same hW hr
  have hD : ∀ r, ((∃ df tag, SectSel g.cond rid cB cW r df tag) ∨
      ((∀ k df tag, SectSel g.cond rid cB cW k df tag → vmap g.cond r ≠ df) ∧ vmap g.cond r < g.re)) →
      vmap g'.cond r = (swapL ths ∘ vmap g.cond) r := fun r hr => by
    by_cases hs : ∃ df tag, SectSel g.cond rid cB cW r df tag
    · obtain ⟨df, tag, hs⟩ := hs
      exact d.vmap_sel hW hs
    · rcases hr with hr | ⟨hn, hl⟩
      · exact absurd hr hs
      rw [hsame r fun df tag h => hs ⟨df, tag, h⟩, Function.comp, swapL_out]
      intro t ht
      obtain ⟨k, tag, hk⟩ := sectSel_of_src (d.src t ht)
      exact ⟨fun e => absurd (d.rng t ht).2.1 (Nat.not_le.mpr (e ▸ hl)), hn k _ tag hk⟩
  -- the ends
  have hend : ∀ (o : Nat) (b : Blob) (a : List (Option Nat)) (y : Bool), ¬ D o → HoonMap.get g.blocks o = some b →
      b.fin = Termin.hop ⟨a, jn⟩ →
      (some { b with fin := Termin.hop ⟨thX y ths ++ a, jn⟩ } : Option Blob).map (renBlob (vmap g'.cond)) =
        some { renBlob (vmap g.cond) b with fin := Termin.hop ⟨thX y ths ++ a.map (Option.map (vmap g.cond)), jn⟩ } :=
    fun o b a y hDo hb hf => by
      have hc := renBlob_congr hsame (hO o b hDo hb)
      have hp := congrArg Blob.par hc
      have hbd := congrArg Blob.body hc
      have hfn := congrArg Blob.fin hc
      simp only [renBlob, hf, renFin, renJmp, Termin.hop.injEq, Jmp.mk.injEq, and_true] at hp hbd hfn
      simp only [Option.map_some, renBlob, renFin, renJmp, List.map_append, hp, hbd, hfn,
        thX_map y fun t ht => d.vmap_df hW hdk ht]
  have hj0 := d.hj0
  have hj1 := d.hj1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [renView, d.blocks, if_neg d.h01, if_true]
    exact hend o0e b0 a0 true h0D d.hb0 d.hf0
  · simp only [renView, d.blocks, if_true]
    exact hend o1e b1 a1 false h1D d.hb1 d.hf1
  · simp only [renView, d.blocks, if_neg (Ne.symm hj1), if_neg (Ne.symm hj0), if_true, Option.map_some]
    have hc := renBlob_congr hD (hDin jn bt hjD d.hbt)
    rw [renBlob_comp, ← hc]
    have htn : (thTns ths).map (vmap g'.cond) = thTns ths := by
      simp only [thTns, List.map_map]
      exact List.map_congr_left fun t ht => d.vmap_tn hW hck ht
    have hpar : bt.par.map (vmap g'.cond) = bt.par.map (vmap g.cond) :=
      List.map_congr_left fun r hr => hsame r (hjp r hr).1
    simp only [renBlob, List.map_append, htn, hpar]
  · intro o hDo hoj
    have h0 : o ≠ o0e := fun e => h0D (e ▸ hDo)
    have h1 : o ≠ o1e := fun e => h1D (e ▸ hDo)
    simp only [renView, d.blocks, if_neg h0, if_neg h1, if_neg hoj, Option.map_map]
    cases hb : HoonMap.get g.blocks o with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Function.comp, renBlob_comp]
      exact congrArg some (renBlob_congr hD (hDin o b hDo hb))
  · intro o hDo h0 h1
    have hoj : o ≠ jn := fun e => hDo (e ▸ hjD)
    simp only [renView, d.blocks, if_neg h0, if_neg h1, if_neg hoj]
    cases hb : HoonMap.get g.blocks o with
    | none => rfl
    | some b => exact congrArg some (renBlob_congr hsame (hO o b hDo hb))

/-- **The swap's side conditions** of `poisCtx_sect`, from `SectDesc` and the join's parameters (`hjp`). -/
theorem SectDesc.swap (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hjp : ∀ r ∈ bt.par, (∀ k df tag, SectSel g.cond rid cB cW k df tag → vmap g.cond r ≠ df) ∧ vmap g.cond r < g.re) :
    Comp.Inj (swapL ths) ∧ (thTns ths).Nodup ∧
    (∀ r ∈ (renBlob (vmap g.cond) bt).par, swapL ths r = r) ∧
    (∀ r ∈ thTns ths, r ∉ (renBlob (vmap g.cond) bt).par) ∧ (∀ r ∈ thTns ths, swapL ths r ≠ r) ∧
    ∀ (y : Bool) x r, (x, some r) ∈ (thTns ths).zip (thX y ths) → swapL ths r = x := by
  refine ⟨swapL_inj d.ok, swapOK_nodup d.ok, fun r hr => ?_, fun r hr hr' => ?_, fun r hr => ?_,
    fun y x r hx => ?_⟩
  · simp only [renBlob, List.mem_map] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    apply swapL_out
    intro t ht
    obtain ⟨k, tag, hk⟩ := sectSel_of_src (d.src t ht)
    exact ⟨fun e => absurd (d.rng t ht).2.1 (Nat.not_le.mpr (e ▸ (hjp p hp).2)), (hjp p hp).1 k _ tag hk⟩
  · simp only [thTns, List.mem_map] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    simp only [renBlob, List.mem_map] at hr'
    obtain ⟨p, hp, e⟩ := hr'
    exact absurd (d.rng t ht).2.1 (Nat.not_le.mpr (e ▸ (hjp p hp).2))
  · simp only [thTns, List.mem_map] at hr
    obtain ⟨t, ht, rfl⟩ := hr
    rw [swapL_tn d.ok ht]
    exact Nat.ne_of_lt (Nat.lt_of_lt_of_le (d.rng t ht).1 (d.rng t ht).2.1)
  · obtain ⟨t, ht, rfl, e⟩ := mem_zip_thX hx
    split at e
    · cases e; exact swapL_df d.ok ht
    · cases e

/-- **A block outside `D` that is no end of the branches, after `+sect`'s threading** (`poisCtx_sect`'s `hB`), by
the finer frame (`PoisBlk.ren_fixed` with `PoisEdge`): it jumps not to the join, and at each target in `D` the
swap fixes the parameters, the registers of the facts, and the guards of the registers the block may poison. -/
theorem poisBlk_sectOut {bl bl' : Nat → Option Blob} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    {F : BrFacts} {G : Nat → Nat → Bool → Prop} {b : Blob} (H : PoisBlk bl ctx gd F G b) {f : Nat → Nat}
    (hf : Comp.Inj f) {D : Nat → Prop} [DecidablePred D] {XG : Nat → Nat → Nat → Bool → Prop}
    {jn o0e o1e : Nat} {b0 b1 : Blob} {y0 y1 : Termin} (hb0 : bl o0e = some b0) (hb1 : bl o1e = some b1)
    (hbl0 : bl' o0e = some { b0 with fin := y0 }) (hbl1 : bl' o1e = some { b1 with fin := y1 })
    (hblD : ∀ o, D o → o ≠ jn → bl' o = (bl o).map (Comp.renBlob f))
    (hblO : ∀ o, ¬ D o → o ≠ o0e → o ≠ o1e → bl' o = bl o)
    (hnj : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ jn)
    (hB : ∀ j bo, (j, bo) ∈ edgeOuts b.fin → D j.there → ∀ bt, bl j.there = some bt →
      (∀ r ∈ bt.par, f r = r) ∧ (∀ r v, ctx j.there r = some v → f r = r) ∧
        ∀ x t v, gd j.there x t v → PoisEdge G b bt.par j.args x → f x = x ∧ f t = t) :
    PoisBlk bl' (renOn D ctx fun o => renFacts f (ctx o)) (renOn D gd fun o x t v => renGd f gd o x t v ∨ XG o x t v)
      F G b := by
  refine (H.ren_fixed hf hB).mono (fun _ _ e => e) (fun _ _ _ e => e) fun j bo bt' hj hbt' => ⟨?_, fun _ _ e => e,
    fun x t v e _ => ?_⟩
  · unfold renOn
    by_cases hDj : D j.there
    · rw [if_pos hDj]; exact ⟨bt', (hblD j.there hDj (hnj j bo hj)).symm.trans hbt', rfl⟩
    · rw [if_neg hDj]
      by_cases h0 : j.there = o0e
      · rw [h0, hbl0] at hbt'; cases hbt'; rw [h0]; exact ⟨b0, hb0, rfl⟩
      by_cases h1 : j.there = o1e
      · rw [h1, hbl1] at hbt'; cases hbt'; rw [h1]; exact ⟨b1, hb1, rfl⟩
      rw [← hblO j.there hDj h0 h1]; exact ⟨bt', hbt', rfl⟩
  · unfold renOn at e ⊢
    split
    · rename_i hDj; rw [if_pos hDj] at e; exact Or.inl e
    · rename_i hDj; rw [if_neg hDj] at e; exact e

/-- **The state step of `+sect`'s threading on the static annotation**: `poisCtx_sect` on the views of the state
before and after `sectThread` (`sectView`, `SectDesc.swap`), the swap `swapL ths`, the new parameters
`thTns ths`, the new arguments `thX true ths`, `thX false ths`.  The state facts are `sectView`'s; `D`, closed
under the jumps of the view, holds the join and not the ends, and no block of `D` jumps to the join; the
region facts (`rC`, `hA*`, `hAg*`, `hP*`, `hU`) are `poisCtx_sect`'s, on the view; its `hB` (the blocks outside
`D` that jump into it) is the finer frame `poisBlk_sectOut` (`hBj`, `hBf`, on the old annotation). -/
theorem poisCtx_sectThread {Rq : Nat → Option BrFacts} {ctx : Nat → BrFacts} {gd : Nat → Nat → Nat → Bool → Prop}
    (hP : PoisCtx (renView g.blocks (vmap g.cond)) Rq ctx gd)
    (d : SectDesc g g' rid o0e o1e cB cW b0 b1 bt a0 a1 jn ths)
    (hW : ∀ k v, HoonMap.get (difM cW cB) k = some v → HoonMap.get g.cond k = some v)
    (hck : ∀ k v, HoonMap.get g.cond k = some v → k < g.re)
    (hdk : ∀ k df tag, SectSel g.cond rid cB cW k df tag → HoonMap.get g.cond df = Option.none)
    {D : Nat → Prop} [DecidablePred D]
    (hDc : ∀ o b, D o → renView g.blocks (vmap g.cond) o = some b → ∀ j bo, (j, bo) ∈ edgeOuts b.fin → D j.there)
    (hjD : D jn) (h0D : ¬ D o0e) (h1D : ¬ D o1e)
    (hnj : ∀ o b j bo, D o → renView g.blocks (vmap g.cond) o = some b → (j, bo) ∈ edgeOuts b.fin → j.there ≠ jn)
    (hO : ∀ o b, ¬ D o → HoonMap.get g.blocks o = some b →
      BlobIn (fun r => ∀ df tag, ¬ SectSel g.cond rid cB cW r df tag) b)
    (hDin : ∀ o b, D o → HoonMap.get g.blocks o = some b → BlobIn (fun r => (∃ df tag, SectSel g.cond rid cB cW r df tag) ∨
      ((∀ k df tag, SectSel g.cond rid cB cW k df tag → vmap g.cond r ≠ df) ∧ vmap g.cond r < g.re)) b)
    (hjp : ∀ r ∈ bt.par, (∀ df tag, ¬ SectSel g.cond rid cB cW r df tag) ∧
      (∀ k df tag, SectSel g.cond rid cB cW k df tag → vmap g.cond r ≠ df) ∧ vmap g.cond r < g.re)
    {rC : Nat} {v0 v1 : Bool} (hfr : swapL ths rC = rC)
    (hrD : ∀ o b, D o → renView g.blocks (vmap g.cond) o = some b → rC ∉ b.par ∧ NoWriteBefore b.body b.body.length rC)
    (hrt : rC ∉ thTns ths) (hrj : rC ∉ (renBlob (vmap g.cond) bt).par)
    (hr0 : ctx o0e rC = some v0)
    (hw0 : NoWriteBefore (renBlob (vmap g.cond) b0).body (renBlob (vmap g.cond) b0).body.length rC)
    (hr1 : ctx o1e rC = some v1)
    (hw1 : NoWriteBefore (renBlob (vmap g.cond) b1).body (renBlob (vmap g.cond) b1).body.length rC)
    (hA0 : ∀ s v, ctx o0e s = some v → swapL ths s ≠ s → (swapL ths s, some s) ∈ (thTns ths).zip (thX true ths))
    (hA1 : ∀ s v, ctx o1e s = some v → swapL ths s ≠ s → (swapL ths s, some s) ∈ (thTns ths).zip (thX false ths))
    (hAg0 : ∀ q t v, gd o0e q t v → swapL ths t ≠ t → (swapL ths t, some t) ∈ (thTns ths).zip (thX true ths))
    (hAg1 : ∀ q t v, gd o1e q t v → swapL ths t ≠ t → (swapL ths t, some t) ∈ (thTns ths).zip (thX false ths))
    (hP0 : ∀ q t v x, gd o0e q t v → poisAt (renBlob (vmap g.cond) b0).body (· = q) (renBlob (vmap g.cond) b0).body.length x →
      swapL ths x ≠ x → (swapL ths x, some x) ∈ (thTns ths).zip (thX true ths))
    (hP1 : ∀ q t v x, gd o1e q t v → poisAt (renBlob (vmap g.cond) b1).body (· = q) (renBlob (vmap g.cond) b1).body.length x →
      swapL ths x ≠ x → (swapL ths x, some x) ∈ (thTns ths).zip (thX false ths))
    (hU : ∀ o b' x v, D o → renView g'.blocks (vmap g'.cond) o = some b' →
      sectG (swapL ths) rC (thTns ths) (thX true ths) (thX false ths) v0 v1 x rC v → ctx o rC ≠ some (!v) →
      Untouched b' x)
    (hBj : ∀ o b, ¬ D o → o ≠ o0e → o ≠ o1e → renView g.blocks (vmap g.cond) o = some b →
      ∀ j bo, (j, bo) ∈ edgeOuts b.fin → j.there ≠ jn)
    (hBf : ∀ o b, ¬ D o → o ≠ o0e → o ≠ o1e → renView g.blocks (vmap g.cond) o = some b →
      ∀ j bo, (j, bo) ∈ edgeOuts b.fin → D j.there → ∀ bt, renView g.blocks (vmap g.cond) j.there = some bt →
        (∀ r ∈ bt.par, swapL ths r = r) ∧ (∀ r v, ctx j.there r = some v → swapL ths r = r) ∧
          ∀ x t v, gd j.there x t v → PoisEdge (gd o) b bt.par j.args x → swapL ths x = x ∧ swapL ths t = t) :
    PoisCtx (renView g'.blocks (vmap g'.cond)) (renOn D Rq fun o => (Rq o).map (renFacts (swapL ths)))
      (renOn D ctx fun o => renFacts (swapL ths) (ctx o))
      (renOn D gd fun o x t v => renGd (swapL ths) gd o x t v ∨
        sectG (swapL ths) rC (thTns ths) (thX true ths) (thX false ths) v0 v1 x t v) := by
  obtain ⟨V0, V1, Vj, VD, VO⟩ := sectView d hW hck hdk h0D h1D hjD hO hDin hjp
  obtain ⟨hf, hnd, hfix, htp, htf, hx⟩ := d.swap fun r hr => (hjp r hr).2
  have hb : ∀ o b, HoonMap.get g.blocks o = some b → renView g.blocks (vmap g.cond) o = some (renBlob (vmap g.cond) b) :=
    fun o b e => by simp only [renView, e, Option.map_some]
  have hfn : ∀ (b : Blob) (a : List (Option Nat)), b.fin = Termin.hop ⟨a, jn⟩ →
      (renBlob (vmap g.cond) b).fin = Termin.hop ⟨a.map (Option.map (vmap g.cond)), jn⟩ :=
    fun b a e => by simp only [renBlob, e, renFin, renJmp]
  exact poisCtx_sect hP hf hDc hjD h0D h1D hnj (hb jn bt d.hbt) (hb o0e b0 d.hb0) (hb o1e b1 d.hb1)
    (hfn b0 a0 d.hf0) (hfn b1 a1 d.hf1) (length_thX true ths) (length_thX false ths) hnd hfix htp htf
    (hx true) (hx false) V0 V1 Vj VD VO hfr hrD hrt hrj hr0 hw0 hr1 hw1 hA0 hA1 hAg0 hAg1 hP0 hP1 hU
    fun o b hDo h0 h1 hbo _ => poisBlk_sectOut (hP.blk o b hbo) hf (hb o0e b0 d.hb0) (hb o1e b1 d.hb1) V0 V1 VD VO
      (hBj o b hDo h0 h1 hbo) (hBf o b hDo h0 h1 hbo)

end View

end

end Glue
end SkaModel
end Formalization

open Formalization SkaModel Glue in
#check @Glue.SectTh
open Formalization SkaModel Glue in
#check @Glue.thTns
open Formalization SkaModel Glue in
#check @Glue.thX
open Formalization SkaModel Glue in
#check @Glue.SwapOK
open Formalization SkaModel Glue in
#check @Glue.swapL
open Formalization SkaModel Glue in
#check @Glue.swapL_out
open Formalization SkaModel Glue in
#check @Glue.swapL_cases
open Formalization SkaModel Glue in
#check @Glue.swapL_df
open Formalization SkaModel Glue in
#check @Glue.swapL_tn
open Formalization SkaModel Glue in
#check @Glue.swapL_inv
open Formalization SkaModel Glue in
#check @Glue.swapL_inj
open Formalization SkaModel Glue in
#check @Glue.swapOK_nodup
open Formalization SkaModel Glue in
#check @Glue.mem_zip_thX
open Formalization SkaModel Glue in
#check @Glue.length_thX
open Formalization SkaModel Glue in
#check @Glue.SectInv
open Formalization SkaModel Glue in
#check @Glue.SectInv.done_anti
open Formalization SkaModel Glue in
#check @Glue.sectInv_start
open Formalization SkaModel Glue in
#check @Glue.sectCond_put
open Formalization SkaModel Glue in
#check @Glue.sectDone_put
open Formalization SkaModel Glue in
#check @Glue.sectInv_step
open Formalization SkaModel Glue in
#check @Glue.sectInv_fold
open Formalization SkaModel Glue in
#check @Glue.SectSel
open Formalization SkaModel Glue in
#check @Glue.SectSrc
open Formalization SkaModel Glue in
#check @Glue.sectSel_of_src
open Formalization SkaModel Glue in
#check @Glue.sectSel_uniq
open Formalization SkaModel Glue in
#check @Glue.SectDesc
open Formalization SkaModel Glue in
#check @Glue.lensHop_hop
open Formalization SkaModel Glue in
#check @Glue.sectThread_desc
open Formalization SkaModel Glue in
#check @Glue.vmap
open Formalization SkaModel Glue in
#check @Glue.hasProxies_of_get
open Formalization SkaModel Glue in
#check @Glue.hasProxies_congr
open Formalization SkaModel Glue in
#check @Glue.vmap_key
open Formalization SkaModel Glue in
#check @Glue.vmap_none
open Formalization SkaModel Glue in
#check @Glue.sectSel_cond
open Formalization SkaModel Glue in
#check @Glue.SectDesc.hasProxies
open Formalization SkaModel Glue in
#check @Glue.SectDesc.vmap_same
open Formalization SkaModel Glue in
#check @Glue.SectDesc.vmap_sel
open Formalization SkaModel Glue in
#check @Glue.SectDesc.vmap_df
open Formalization SkaModel Glue in
#check @Glue.SectDesc.vmap_tn
open Formalization SkaModel Glue in
#check @Glue.thX_map
open Formalization SkaModel Glue in
#check @Glue.sectView
open Formalization SkaModel Glue in
#check @Glue.SectDesc.swap
open Formalization SkaModel Glue in
#check @Glue.poisCtx_sectThread

open Formalization SkaModel Glue in
#check @Glue.poisBlk_sectOut
open Formalization SkaModel Glue in
#check @Glue.PoisEdge
