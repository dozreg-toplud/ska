import lemmas.Ska.CompHintSur
import lemmas.Ska.CompHintDirectReg

/-!
# `[4 p]` and `[3 p]` at a `RegLike` goal in `SurGBT` (README Gaps 24.21)

The texts of `regGBT_four`, `regGBT_three` (CompHintRegOps.lean) at the goal
`RegLike` (a `this` need, its lock with no element: `+collapse-lazy-atom` is
then as for `lazy-from-reg`), the operand in `RegGBT`.  The kept static hint
and the quiet kept dynamic tag in `SurGBT` are in CompHintSurKeep.lean.

* `collapseL_regLike`, `fitsS_regLikeT`; **`surGBT_four`**, **`surGBT_three`**.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

local macro "romega" : tactic =>
  `(tactic| first | omega | (simp only [emitted_re, emitted_bo] at *; omega) | (dsimp only at *; omega))

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

section Ops
variable {snd : Nomm → NeedOrd → Bool}

/-- `+collapse-lazy-atom` of a `this` need with an empty lock is `(r,
th.there)`, the state unchanged (the text of `collapseL_lazyReg`). -/
theorem collapseL_regLike {rg : Nat} {lok : S} (hl : HoonSet.toList lok = []) {th : Jmp} (hta : th.args = [])
    (g : Gen Map) (d0 : g.drop = false) :
    collapseLazyAtomL (S := S) ⟨ofSure ⟨Need.this rg, lok⟩, th⟩ g = some (some (rg, th.there), g) := by
  have hne : noneEquivalentL (ofSure (⟨Need.this rg, lok⟩ : Sure S)) = false := by
    rw [noneEquivalentL_ofSure]; simp [noneEquivalent]
  unfold collapseLazyAtomL
  simp only [hta, ne_eq, not_true_eq_false, if_false, hne, Bool.false_eq_true]
  simp [sureRequireLook, ofSure, hl, bind_apply, pure_apply, walkLazy, collapseGate]
  rfl

/-- Every noun fits a `this` need with an empty lock. -/
theorem fitsS_regLikeT {rg : Nat} {lok : S} (hl : HoonSet.toList lok = []) (x : Noun) :
    FitsS (⟨Need.this rg, lok⟩ : Sure S) x :=
  ⟨trivial, fun a ha => absurd ha (by rw [hl]; exact List.not_mem_nil)⟩

/-- **`[4 p]` under `%next (ofSure sur) th`, `sur` `RegLike`, over a member
of `RegGBT`** (the text of `regGBT_four`: the operand runs under `%next
(lazy-from-reg a)` of a fresh `a`, the increment writes the goal's
register). -/
theorem surGBT_four {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (Sp : RegGBT (S := S) (Map := Map) snd lib N env P fb p) (M : MinkC4 lib P f fb) :
    SurGBT (S := S) (Map := Map) snd lib N env P RegLike f (Nomm.n4 p) := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨rg, hk, hl⟩ := hA
  rcases sur with ⟨ned, lok⟩
  simp only at hk hl
  subst hk
  have hr0 : rg < g0.re := (hsl rg rfl).1
  have hc0 : HoonMap.get g0.cond rg = Option.none := (hsl rg rfl).2
  rw [runLCH_n4_next] at hr
  simp only [bind_apply, collapseL_regLike hl hta g0 d0, Option.bind_some, collPick, pure_apply, re_apply,
    emit_apply] at hr
  rw [jmp0_there hta] at hr
  have GU : GrowU g0 ({ g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩) :=
    ((grow_re g0).trans (grow_emit (g := { g0 with re := g0.re + 1 }) (jumpsBelow_hop th1 th2))).toU hu
  have RG := Sp (by simp only [emitted_bo]; omega) (by simpa [emitted_drop] using d0) (GU.up hu) (hcl.growU GU)
    (CondFresh.below (condFresh_of_eq (g0 := g0)
      (g1 := { g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩)
      (by simp only [emitted_re]; omega) rfl) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0, emitted_bo]; omega) rfl (by simp [emitted_re])
    (by simp only [Gen.emitted]; exact condBelow_none hcb (Nat.le_refl _)) hr
  have hfin : ∀ P : Nat → Prop, FinIn P (Termin.hop th) := fun P x hx => by rw [hta] at hx; cases hx
  have KA : KeepsA (fun r => HoonMap.get g0.cond r = Option.none) g0
      ({ g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩) :=
    (keepsA_reg _ g0 _ (by romega)).trans (keepsA_emitted d0 (blobIn_one (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl
      · exact condBelow_none hcb (by romega)
      · exact hc0) (hfin _)))
  have KB : Keeps g0 ({ g0 with re := g0.re + 1 }.emitted ⟨[], [Pole.inc g0.re rg], Termin.hop th⟩) :=
    (keeps_reg g0 _ (by romega)).trans (keeps_emitted d0 (blobIn_one (fun x hx => by
      simp only [poleRegs, List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl <;> romega) (hfin _)))
  refine unaryGBT_ok M ((ext_re _).trans (ext_emit _ _)) GU rfl
    ⟨Nat.le_refl _, by simp [emitted_re]⟩ (by simp [emitted_bo]) (fresh_emitted (by simpa using d0) rfl rfl) RG
    (fix_of_keeps (gs := g0) rfl KA KB) ?_
  intro c hc σ Inv ν O gul st regs t tm x hI htr hx
  have hb := emitted_get' (by simpa using d0) (hc _ (by simp) (by simp [emitted_bo]))
  have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
  cases x with
  | atom n =>
    rw [show [Pole.inc _ _] = [Pole.inc _ _] ++ [] from rfl, runs_inc hx] at hj
    refine ⟨fun _ => ⟨st, store rg (A (n + 1)) regs, hI, Needs.le_refl _, read_store_eq _ _ _, fun y hy => ?_, ?_⟩,
      fun hf => absurd (fitsS_regLikeT hl _) hf⟩
    · exact read_store_ne (fun e => hy.2 e) _ _
    · rw [hj, execBlob_hop]
  | cell u v =>
    rw [show [Pole.inc _ _] = [Pole.inc _ _] ++ [] from rfl, crashes_inc hx] at hj
    exact ⟨Tone.two t, st, hI, Needs.le_refl _, hj, ToneRel.two htr⟩

/-- **`[3 p]` under `%next (ofSure sur) th`, `sur` `RegLike`, over a member
of `RegGBT`** (the text of `regGBT_three`). -/
theorem surGBT_three {lib : Lib} {N : Needs} {env : CallEnv} {P : Noun → Prop} {f fb : Noun} {p : Nomm}
    (Sp : RegGBT (S := S) (Map := Map) snd lib N env P fb p) (M : MinkC3 lib P f fb) :
    SurGBT (S := S) (Map := Map) snd lib N env P RegLike f (Nomm.n3 p) := by
  intro sup sur th region g0 g1 nex hA b0 d0 hu hcl hcb th1 th2 hta hsd hcs hsl hr
  obtain ⟨rg, hk, hl⟩ := hA
  rcases sur with ⟨ned, lok⟩
  simp only at hk hl
  subst hk
  have hr0 : rg < g0.re := (hsl rg rfl).1
  have hc0 : HoonMap.get g0.cond rg = Option.none := (hsl rg rfl).2
  have hne : noneEquivalentL (ofSure (⟨Need.this rg, lok⟩ : Sure S)) = false := by
    rw [noneEquivalentL_ofSure]; simp [noneEquivalent]
  rw [runLCH_n3_next, hne] at hr
  simp only [Bool.false_eq_true, if_false, bind_apply, collapseL_regLike hl hta g0 d0, Option.bind_some] at hr
  obtain ⟨⟨⟨z, o'⟩, g2⟩, hf, hr⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨E2, re2, bo2, F⟩ := forl_ok hf hr0
  have Fd := forl_down hf th1 th2 (by omega)
  have c2 : g2.cond = g0.cond := (kc_forl rg th.there).keep g0 _ g2 hf
  have d2 : g2.drop = false := E2.2.2.1.trans d0
  simp only [re_apply, emit_apply, Option.bind_some] at hr
  have G : Grow g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩) :=
    Fd.1.trans ((grow_re _).trans (grow_emit (jumpsBelow_two rfl Fd.2.1 Fd.2.2)))
  have GU := G.toU hu
  have RG := Sp (by simp only [emitted_bo]; omega) (by simpa [emitted_drop] using d2) (GU.up hu) (hcl.growU GU)
    (CondFresh.below (condFresh_of_eq (g0 := g0)
      (g1 := { g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩)
      (by simp only [emitted_re]; omega) c2) hcb)
    (by simp only [jmp0]; omega) (by simp only [jmp0, emitted_bo]; omega) rfl (by simp [emitted_re])
    (by simp only [Gen.emitted]; rw [c2]; exact condBelow_none hcb (by omega)) hr
  have KA : KeepsA (fun r => HoonMap.get g0.cond r = Option.none) g0
      ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩) :=
    (keepsA_forl d0 hc0 (fun x hx => condBelow_none hcb hx) hf).trans ((keepsA_reg _ g2 _ (Nat.le_succ _)).trans
      (keepsA_emitted d2 (blobIn_fin ⟨condBelow_none hcb (by omega), jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)))
  have KB : Keeps g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩) :=
    (keeps_forl d0 hr0 hf).trans ((keeps_reg g2 _ (Nat.le_succ _)).trans (keeps_emitted d2
      (blobIn_fin ⟨Nat.lt_succ_self _, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩)))
  refine unaryGTBT_ok (T := fun _ => wutTone) wutTone_keep M.fwd M.bwd (E2.trans ((ext_re _).trans (ext_emit _ _)))
    GU (by simp only [Gen.emitted]; exact c2) ⟨by omega, by simp [emitted_re]⟩ (by simp [emitted_bo])
    (fresh_emitted (by simpa using d2) rfl rfl) RG (fix_of_keeps (gs := g0) (by omega) KA KB) ?_
  intro c hc σ Inv ν O gul st regs t tm x hI htr hx
  have hb := emitted_get' (by simpa using d2) (hc _ (by show g0.bo ≤ g2.bo; omega) (by simp [emitted_bo]))
  have hj := goJ_jmp0 (lib := lib) (O := O) (gul := gul) (st := st) regs t _ _ hb
  rw [execBlob_clq, hx, Option.bind_some] at hj
  have F' := F d0 c (hc.left E2 ((ext_re _).trans (ext_emit _ _))) lib σ O st regs t gul
  rw [jmp0_there hta] at F'
  have hk : ∀ y, Keep g0 ({ g2 with re := g2.re + 1 }.emitted ⟨[], [], Termin.clq g2.re (jmp0 z) (jmp0 o')⟩)
      (CGoal.next (⟨Need.this rg, lok⟩ : Sure S) th) y → ∀ (k : Nat) (v w : Noun), (k = g0.re ∨ k = g0.re + 1) →
      SkaModel.read y (store rg v (store k w regs)) = SkaModel.read y regs := fun y hy k v w hk' => by
    have h1 : y ≠ rg := fun e => hy.2 e
    have h2 : y ≠ k := fun e => by
      have := hy.1; simp only [emitted_re] at this; rcases hk' with rfl | rfl <;> omega
    rw [read_store_ne h1, read_store_ne h2]
  cases x with
  | atom n =>
    refine ⟨fun _ => ⟨st, _, hI, Needs.le_refl _, read_store_eq _ _ _, fun y hy => hk y hy _ _ _ (Or.inr rfl),
      hj.trans F'.2⟩, fun hf => absurd (fitsS_regLikeT hl _) hf⟩
  | cell u v =>
    refine ⟨fun _ => ⟨st, _, hI, Needs.le_refl _, read_store_eq _ _ _, fun y hy => hk y hy _ _ _ (Or.inl rfl),
      hj.trans F'.1⟩, fun hf => absurd (fitsS_regLikeT hl _) hf⟩

end Ops

end Comp
end SkaModel
end Formalization
