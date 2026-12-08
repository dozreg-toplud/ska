import lemmas.Ska.DFEndIsland

/-! # `DFG` through the steps of `+fork`'s loop (track O51p)

`+fork`'s loop (`forkLoop` / `forkForks` / `forkBonds`) runs, per lazy entry `a` of the forked tree: six `+oo`,
two `+copy-tag`, the nested loop at the entry's sure need (its `+fork-sure` at labels reserved before it), a
`+proxy` of `rc` in `a`'s region, the `%brz` emit of the island's head, and `+insert-hop a i1 o2`
(`dfGS_island`, `Ska/DFEndIsland.lean`).  This file has the other steps at `DFG` and `DFSide`:

* `dfGS_proxy`: `+proxy` is a neutral step (`dfG_neutral` with nothing in front, the one new key fresh and
  no key before), at any stack.  The keys' pseudo-definitions (`keysTo`) grow by the fresh key only
  (`keysTo_grow`), so the order of `HoonMapKeys.keys` after `put` does not matter.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## `+proxy` -/

/-- **`+proxy`'s state** (no drop): the key is the old `re`, `re` one more, `cond` gets the key with the
original `r`, and nothing else changes. -/
theorem proxy_gen {g g' : Comp.Gen Map} {r o p : Nat} (hd : g.drop = false)
    (e : (proxy r o : CM Map Nat) g = some (p, g')) :
    ∃ tag, p = g.re ∧ g' = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } := by
  unfold proxy at e
  simp only [hd, Bool.false_eq_true, if_false] at e
  obtain ⟨tag, -, e⟩ := Option.map_eq_some_iff.mp e
  simp only [Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨tag, rfl, by rw [hd]⟩

/-- `re` is no key of `cond` under `DFSt` and `DFSide` (the fresh registers are their own originals, every
original is below `re`). -/
theorem cond_re_none {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (D : DFSt Gs s) (St : DFSide Gs s) :
    HoonMap.get s.g.cond s.g.re = Option.none := by
  cases h : HoonMap.get s.g.cond s.g.re with
  | none => rfl
  | some v =>
    obtain ⟨w, l⟩ := v
    have hw := St.cond _ w l h
    have hu := D.unp s.g.re (Or.inl (Nat.le_refl _))
    simp only [unproxy, h] at hu
    omega

/-- **`DFG` and `DFSide` through `+proxy r o`** (track O51p), at any stack, `r` below `re`: a neutral step
(`dfG_neutral`): no block changes, the one new key `re` was no key. -/
theorem dfGS_proxy [MapKeys Map] {Γ : Type} {Gs : List (GEl S Γ)} {s s' : GenSf Map} {r o p : Nat}
    (e : liftS (proxy r o : CM Map Nat) s = some (p, s')) (D : DFG Gs s) (St : DFSide Gs s) (hr : r < s.g.re) :
    DFG Gs s' ∧ DFSide Gs s' ∧ p = s.g.re ∧ s'.g.re = s.g.re + 1 ∧ s'.g.blocks = s.g.blocks ∧
      s'.g.bo = s.g.bo ∧ s'.soft = s.soft ∧ (∃ tag, HoonMap.get s'.g.cond p = some (r, tag)) ∧
      ∀ k, k ≠ p → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k := by
  obtain ⟨e', hsf⟩ := liftS_run e
  obtain ⟨tag, rfl, hg⟩ := proxy_gen St.drop e'
  obtain ⟨g', sf⟩ := s'
  dsimp only at hsf hg ⊢
  subst hsf hg
  have hnone := cond_re_none D.toDFSt St
  have N : DFNeu (elsV Gs) (elsV Gs) (fun t => ∃ e ∈ Gs, t ∈ gTgts e.1) (fun _ => []) s.g
      { s.g with re := s.g.re + 1, cond := HoonMap.put s.g.cond s.g.re (r, tag) } (fun _ _ => False) := {
    bo := Nat.le_refl _
    re := Nat.le_succ _
    body := fun k hk => by
      show HoonMap.get s.g.blocks k = _
      cases HoonMap.get s.g.blocks k <;> simp [pre]
    newDef := fun k b' hk hb' => absurd (St.lab k b' hb') (Nat.not_lt.mpr hk)
    frontDef := fun k d hd => by simp [defsOf] at hd
    key := fun k h => by
      show s.g.re ≤ k ∧ k < s.g.re + 1 ∧ _
      by_cases hk : k = s.g.re
      · subst hk; exact ⟨Nat.le_refl _, Nat.lt_succ_self _, hnone⟩
      · exact absurd (by simp only [HoonMap.get_put, if_neg hk]) h
    read := fun k z h => (h : False).elim
    jmp := fun k b' hk hb' => absurd (St.lab k b' hb') (Nat.not_lt.mpr hk) }
  have D1 := dfG_neutral D St N (ReqGrow.refl _ s.soft) (fun _ _ _ h => absurd h List.not_mem_nil) (fun _ => Iff.rfl)
    (fun _ _ h => Or.inl h) (fun _ _ h => Or.inl h) (fun _ _ h => h.elim) (candC_false _ _ _)
  refine ⟨D1, ?_, rfl, rfl, rfl, rfl, rfl, ⟨tag, by simp [HoonMap.get_put]⟩, fun k hk => by simp [HoonMap.get_put, hk]⟩
  exact {
    drop := St.drop
    lab := St.lab
    jmp := St.jmp
    tgt := St.tgt
    vlt := fun z q h => Nat.lt_succ_of_lt (St.vlt z q h)
    vbo := St.vbo
    soft := St.soft
    ment := fun x b z hb h => Nat.lt_succ_of_lt (St.ment x b z hb h)
    cond := fun k w l h => by
      dsimp only at h
      rw [HoonMap.get_put] at h
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, -⟩ := h; exact Nat.lt_succ_of_lt hr
      · exact Nat.lt_succ_of_lt (St.cond k w l h)
    head := St.head }

#check @proxy_gen
#check @cond_re_none
#check @dfGS_proxy
