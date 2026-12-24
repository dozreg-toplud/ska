import lemmas.RunS.RunFrontVHalf
import lemmas.RunS.RunLerfSoft
import lemmas.RunS.RunMeetRd
import lemmas.RunS.RunVwFold
import lemmas.RunS.RunVwLSide
import lemmas.RunS.RunVwCopyNeed

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The view of the walk of `+lerf` reading `sofp.gen` (track W, run six, 2026-12-24)

`+lerf` (Hoon 4896; model `lerfS`, `CollapseSpecSoft.lean`) takes one need `l` in new registers, emits the hop
block, and at every entry runs its gate (`lerfGateS`): at an entry at a block the gate is that of the model
without soft labels (`lerfGate`, `twin_lerfGate`); at an entry at a SOFT LABEL (Hoon 4912 to 4924) it puts the
ops of `+meet-moves` in front of the block of the bond of the label's call and retires the label.

1. `FrontW.ofFronts`, `FrontW.wideC`: a step that puts fronts and files no record; more requests named, when
   the sources cover them.
2. `lerfGateS_soft_fw`: `FrontW` of the gate at an entry at a soft label, from `meetMoves_rd`: the sources are
   the registers of `l`, the registers of the entry are requests at the block of the bond, no record.
3. `lerfSoft_entStep`: the step of the fold of track VL (`EntStep`, `RunVwFold.lean`) at such an entry, by
   `VwG.ofFrontMS` (`RunFrontVHalf.lean`: the entry read as its half at the block of the bond) with the kept
   sources `flattenNeed l`, which nothing of the state defines (`LerfVI`).
4. `lerfWalkS_steps`: the walk as `EntSteps`, with `LSide` (`RunVwLSide.lean`) kept.  The view clause of the
   step at an entry AT A BLOCK is a hypothesis of this lemma (`hplain`): it is the view law of `+meet` of track
   VL (`lerfGate_ent`); the other fields of that step are from `lerfW_one`.
5. `lerfS_vw`: the three view clauses of `+lerf`: the hop block (`VwG.emit`), the fold (`EntSteps.vw`), the
   moves of the merge in front of the hop block (`VwG.copyNeedFront`), under the same `hplain`.

`#print axioms` at the end.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxRecDepth 8000

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

/-! ## 1. Fronts and no record -/

/-- **A step that puts ops in front of blocks and files no record**: the fronts `K x`; they read `S` or
themselves, cover `C`, define new registers or registers of `C` at their block, which are no proxies behind. -/
theorem FrontW.ofFronts {S : Nat → Prop} {C : Nat → Nat → Prop} {s s' : GenSf TM} (K : Nat → List Pole)
    (hb : ∀ y, HoonMap.get s'.g.blocks y =
      (HoonMap.get s.g.blocks y).map fun b => (⟨b.par, K y ++ b.body, b.fin⟩ : Blob))
    (hs : s'.soft = s.soft) (hre : s.g.re ≤ s'.g.re)
    (hco : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hrd : ∀ y b, HoonMap.get s.g.blocks y = some b → RdOps S ((K y).map (renPole (unproxy s'.g.cond))))
    (hcv : ∀ y b ρ, HoonMap.get s.g.blocks y = some b → C y ρ → S ρ ∨ ρ ∈ (K y).filterMap aliasDst)
    (hat : ∀ y b, HoonMap.get s.g.blocks y = some b → ∀ d ∈ (K y).filterMap aliasDst, s.g.re ≤ d ∨ C y d)
    (hreg : ∀ y b, HoonMap.get s.g.blocks y = some b → ∀ p ∈ K y, ∀ r ∈ Opt.poleRegs p, r < s'.g.re)
    (hnp : ∀ y b, HoonMap.get s.g.blocks y = some b → ∀ d ∈ (K y).filterMap aliasDst,
      HoonMap.get s'.g.cond d = none) :
    FrontW S C (fun _ _ => False) s s' := by
  have eK : ∀ y b K', HoonMap.get s.g.blocks y = some b →
      HoonMap.get s'.g.blocks y = some ⟨b.par, K' ++ b.body, b.fin⟩ → K' = K y := fun y b K' h0 h1 =>
    front_inj h1 (by rw [hb, h0]; rfl)
  have nR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → R = [] := fun c e R h0 h1 => by
    rw [hs] at h1
    exact recs_inj h1 (show HoonMap.get s.soft c = some { e with req := [] ++ e.req } from h0)
  refine ⟨⟨fun y b h0 => ⟨K y, by rw [hb, h0]; rfl, hrd y b h0, fun ρ h => hcv y b ρ h0 h⟩,
      fun y hy => by rw [hb, hy]; rfl,
      fun o e he => ⟨[], by rw [hs, he]; rfl, fun y hy => absurd hy (by simp), fun ρ h => h.elim⟩⟩,
    ⟨fun y b K' h0 h1 d hd => ?_, fun c e R h0 h1 y hy => ?_⟩, hre, hco,
    fun y b K' h0 h1 p hp => ?_, fun y b K' h0 h1 d hd => ?_, fun c e R h0 h1 y hy => ?_,
    fun c e R h0 h1 y hy => ?_, fun c h => by rw [hs]; exact h⟩
  · rw [eK y b K' h0 h1] at hd; exact hat y b h0 d hd
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)
  · rw [eK y b K' h0 h1] at hp; exact hreg y b h0 p hp
  · rw [eK y b K' h0 h1] at hd; exact hnp y b h0 d hd
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)
  · rw [nR c e R h0 h1] at hy; exact absurd hy (by simp)

/-- **More requests named at the blocks**, each a request named before or a source. -/
theorem FrontW.wideC {S : Nat → Prop} {C C' D : Nat → Nat → Prop} {s s' : GenSf TM} (h : FrontW S C D s s')
    (hC : ∀ x ρ, C x ρ → C' x ρ)
    (hC' : ∀ x b ρ, HoonMap.get s.g.blocks x = some b → C' x ρ → C x ρ ∨ S ρ) : FrontW S C' D s s' :=
  ⟨⟨fun x b hb => by
      obtain ⟨K, h1, h2, h3⟩ := h.fv.blk x b hb
      exact ⟨K, h1, h2, fun ρ hρ => (hC' x b ρ hb hρ).elim (h3 ρ) Or.inl⟩,
      h.fv.new, h.fv.req⟩,
    ⟨fun x b K hb hb' d hd => (h.fa.blk x b K hb hb' d hd).imp id (hC x d), h.fa.req⟩,
    h.re_le, h.cond_old, h.regs, h.npK, h.rreg, h.npR, h.soft_new⟩

/-- No block jumps to `t` behind the steps. -/
theorem EntSteps.nj {t : Nat} {gL : List Nat} {s s' : GenSf TM} {es : List (LazyEnt LS)}
    (M : EntSteps t gL s s' es) :
    (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) →
    ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → t ∉ finTargets b0.fin := by
  induction M with
  | nil s => exact fun h => h
  | cons step rest ih => exact fun h => ih (step.nj h)

/-- `t` is no block of a bond behind the steps. -/
theorem EntSteps.st {t : Nat} {gL : List Nat} {s s' : GenSf TM} {es : List (LazyEnt LS)}
    (M : EntSteps t gL s s' es) : HoonMap.get s.soft t = none → HoonMap.get s'.soft t = none := by
  induction M with
  | nil s => exact fun h => h
  | cons step rest ih => exact fun h => ih (step.st h)

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 2. `FrontW` of the gate at an entry at a soft label -/

set_option maxHeartbeats 1600000 in
/-- **`FrontW` of the gate of `+lerf` at an entry at a soft label** (Hoon 4912 to 4924): the ops of
`+meet-moves` in front of the block of the bond read the registers of `l` (through the new proxies) and define
the registers of the entry; no record; the label is retired. -/
theorem lerfGateS_soft_fw {N : Nat} {l : Need} {s s' : GenSf TM} {x : Nat} {sur : Sure LS} {sp : SoftPart}
    {c : SoftCall} (h : lerfGateS l x sur s = some ((), s')) (pre : GPreS N l s x sur sp c) :
    Total.FrontW (· ∈ flattenNeed l) (Total.FrD s.sofp x sur) (fun _ _ => False) s s' ∧
      s'.soft = s.soft ∧ s'.sofp = HoonMap.del s.sofp x := by
  unfold lerfGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp x, s) = some (sof, s1) := h0
  rw [pre.lab] at h0'
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  obtain ⟨hlook, hs2⟩ := softLookA_some hl
  rw [hs2] at h
  obtain ⟨⟨t, lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  have hok := pre.ok
  have hN := pre.hN
  have hd := hok.nodrop
  obtain ⟨hg1, hre1, hnd', hreg', _⟩ := sureRequireLook_sem sur s.g g1 t lop h3' pre.nodup
    (fun y hy => Nat.lt_of_lt_of_le (pre.sreg y hy).1 pre.hN)
  obtain ⟨_, hcov, _, hl0⟩ := Total.sureRequireLook_rd h3'
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have hb1 : g1.blocks = s.g.blocks := by rw [hg1]
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  have hcl : ∀ k e, HoonMap.get g1.cond k = some e → k < g1.re := fun k e hk => by
    rw [hc1] at hk; exact Nat.lt_of_lt_of_le (hok.cond k e hk).1 hre1
  have htreg : ∀ y ∈ flattenNeed t, y < g1.re ∧ HoonMap.get g1.cond y = none ∧ y ∉ flattenNeed l := by
    intro y hy
    rcases hreg' y hy with h1 | h1
    · have := pre.sreg y h1
      exact ⟨by omega, by rw [hc1]; exact this.2, fun hl => by have := (pre.lreg y hl).1; omega⟩
    · exact ⟨h1.2, by rw [hc1]; exact cond_none_of_ge hok h1.1,
        fun hl => by have := (pre.lreg y hl).2; omega⟩
  by_cases hne : t = Need.none
  · rw [if_pos hne] at h
    subst hne
    have hlop := hl0 rfl
    subst hlop
    have hs' := softEnd_some h
    subst hs'
    have fs : Total.FrontW (· ∈ flattenNeed l) (fun _ _ => False) (fun _ _ => False) s
        (⟨g1, s.soft, HoonMap.del s.sofp x⟩ : GenSf TM) := Total.FrontW.same _ hb1 rfl hc1 hre1
    refine ⟨fs.congr (fun y ρ => ⟨fun hC => ?_, False.elim⟩) (fun _ _ => Iff.rfl), rfl, rfl⟩
    obtain ⟨_, _, _, hρ⟩ := hC
    rcases hcov ρ hρ with h' | h'
    · simp [flattenNeed] at h'
    · simp [opDsts] at h'
  · rw [if_neg hne] at h
    by_cases hlop : lop = []
    · subst hlop
      rw [if_neg (by simp)] at h
      obtain ⟨K, s4, hm, h⟩ := bind_some h
      obtain ⟨g2, hm', rfl⟩ := liftS_some hm
      obtain ⟨u2, s5, ha, h⟩ := bind_some h
      obtain ⟨g3, ha', rfl⟩ := liftS_some ha
      have hs' := softEnd_some h
      subst hs'
      obtain ⟨hrd, hcv, hdst, M⟩ := meetMoves_rd hm' hd1 hcl
        (fun y hy => Nat.lt_of_lt_of_le (pre.lreg y hy).2 hre1) (fun y hy => (htreg y hy).1) hnd'
        (fun y hy hy' => (htreg y hy').2.2 hy) (fun y hy => (htreg y hy).2.1)
      have hd2 : g2.drop = false := by rw [M.rest]; exact hd1
      have P := prep_addOps g2 g3 sp.o K hd2 ha'
      have hc3 : g3.cond = g2.cond := by rw [P.rest]
      have hb2 : g2.blocks = s.g.blocks := by rw [M.rest]; exact hb1
      have hblk : ∀ y, HoonMap.get g3.blocks y = (HoonMap.get s.g.blocks y).map fun b =>
          (⟨b.par, (fun z => if z = sp.o then K else []) y ++ b.body, b.fin⟩ : Blob) := fun y => by
        rw [P.blocks y, hb2]
      refine ⟨Total.FrontW.ofFronts (fun z => if z = sp.o then K else []) hblk rfl
        (Nat.le_trans hre1 (Nat.le_trans M.re_le P.re_le))
        (fun k hk => by
          show HoonMap.get g3.cond k = _
          rw [hc3, M.cond_old k (Nat.lt_of_lt_of_le hk hre1), hc1])
        (fun y b hb => ?_) (fun y b ρ hb hC => ?_) (fun y b hb d hd' => ?_) (fun y b hb p hp r hr => ?_)
        (fun y b hb d hd' => ?_), rfl, rfl⟩
      · show Total.RdOps _ ((if y = sp.o then K else []).map (renPole (unproxy g3.cond)))
        by_cases hy : y = sp.o
        · rw [if_pos hy, hc3]; exact hrd
        · rw [if_neg hy]; exact Total.RdOps.nil _
      · obtain ⟨p, hp, hpo, hρ⟩ := hC
        rw [pre.lab] at hp
        cases hp
        refine Or.inr ?_
        show ρ ∈ (if y = sp.o then K else []).filterMap Opt.aliasDst
        rw [if_pos hpo.symm]
        rcases hcov ρ hρ with h' | h'
        · exact hcv ρ h'
        · simp [opDsts] at h'
      · have hd'' : d ∈ (if y = sp.o then K else []).filterMap Opt.aliasDst := hd'
        by_cases hy : y = sp.o
        · rw [if_pos hy] at hd''
          rcases hreg' d (hdst d hd'').1 with h1 | h1
          · exact Or.inr ⟨sp, pre.lab, hy.symm, h1⟩
          · exact Or.inl h1.1
        · rw [if_neg hy] at hd''; cases hd''
      · have hp' : p ∈ (if y = sp.o then K else []) := hp
        by_cases hy : y = sp.o
        · rw [if_pos hy] at hp'
          exact Nat.lt_of_lt_of_le (M.kregs p hp' r hr) P.re_le
        · rw [if_neg hy] at hp'; cases hp'
      · have hd'' : d ∈ (if y = sp.o then K else []).filterMap Opt.aliasDst := hd'
        by_cases hy : y = sp.o
        · rw [if_pos hy] at hd''
          show HoonMap.get g3.cond d = none
          rw [hc3]; exact (hdst d hd'').2
        · rw [if_neg hy] at hd''; cases hd''
    · rw [if_pos hlop] at h
      cases h

/-! ## 3. The step of the fold at an entry at a soft label -/

set_option maxHeartbeats 1600000 in
/-- **The step of the fold at an entry at a soft label**: the gate of `+lerf` there meets the entry out of the
registers of `l`, which stay sure registers of the side. -/
theorem lerfSoft_entStep {N : Nat} {l : Need} {s s' : GenSf TM} {e : LazyEnt LS} {sp : SoftPart} {c : SoftCall}
    {t : Nat} (h : lerfGateS l e.o e.sure s = some ((), s')) (pre : GPreS N l s e.o e.sure sp c)
    (hlD : ∀ r ∈ flattenNeed l, NoDB s.g r)
    (hlR : ∀ r ∈ flattenNeed l, ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
      unproxy s.g.cond z ≠ r) :
    Total.EntStep t (flattenNeed l) s s' e := by
  obtain ⟨fw, hso, hsp⟩ := lerfGateS_soft_fw h pre
  obtain ⟨st1, ok1, _, _, _⟩ := lerfGate_softR h pre
  have hok := pre.ok
  have nR : ∀ c0 e0 R, HoonMap.get s.soft c0 = some e0 →
      HoonMap.get s'.soft c0 = some { e0 with req := R ++ e0.req } → R = [] := fun c0 e0 R h0 h1 => by
    rw [hso] at h1
    exact Total.recs_inj h1 (show HoonMap.get s.soft c0 = some { e0 with req := [] ++ e0.req } from h0)
  have hnjB : (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) →
      ∀ y b0, HoonMap.get s'.g.blocks y = some b0 → t ∉ finTargets b0.fin := fun hnj y b0 hb0 => by
    cases hr : HoonMap.get s.g.blocks y with
    | none => rw [fw.fv.new y hr] at hb0; cases hb0
    | some b1 =>
      obtain ⟨K, hK, _⟩ := fw.fv.blk y b1 hr
      rw [hK] at hb0
      cases hb0
      exact hnj y b1 hr
  refine ⟨fun hnj hst => ?_, hnjB, fun h0 => by rw [hso]; exact h0, st1.bo_le, fw.re_le, fun l' _ h1 => ?_, ok1⟩
  · -- the three clauses
    have fw' : Total.FrontW (· ∈ flattenNeed l)
        (fun y ρ => ((y = t ∧ ρ ∈ flattenNeed l) ∨ ∃ e' ∈ [e], e'.o = y ∧ ρ ∈ flattenNeed e'.sure.ned) ∨
          (Total.FrDs s.sofp [e] y ρ ∧ (fun _ => True) ρ))
        (fun c0 ρ => Total.FrDs s.sofp [e] c0 ρ ∧ ¬ (fun _ => True) ρ) s s' :=
      (fw.wideC (C' := fun y ρ => ((y = t ∧ ρ ∈ flattenNeed l) ∨
            ∃ e' ∈ [e], e'.o = y ∧ ρ ∈ flattenNeed e'.sure.ned) ∨
          (Total.FrDs s.sofp [e] y ρ ∧ (fun _ => True) ρ))
        (fun y ρ hC => by
          obtain ⟨p, hp, hpo, hρ⟩ := hC
          exact Or.inr ⟨⟨e, List.mem_singleton.2 rfl, p, hp, hpo, hρ⟩, trivial⟩)
        (fun y b ρ hb hC => by
          rcases hC with (⟨_, hρ⟩ | ⟨e', he', heo, _⟩) | ⟨⟨e', he', p, hp, hpo, hρ⟩, _⟩
          · exact Or.inr hρ
          · rw [List.mem_singleton.1 he'] at heo
            rw [← heo, (hok.soft.lab e.o sp pre.lab).2] at hb
            cases hb
          · rw [List.mem_singleton.1 he'] at hp hρ
            exact Or.inl ⟨p, hp, hpo, hρ⟩)).congr (fun _ _ => Iff.rfl)
        (fun c0 ρ => ⟨fun h0 => h0.2 trivial, False.elim⟩)
    exact Total.VwG.ofFrontMS (fun _ => True) fw' hok
      (fun l' => by
        rw [hsp, HoonMap.get_del]
        by_cases hl' : l' = e.o
        · rw [if_pos hl']; exact Or.inr ⟨rfl, e, List.mem_singleton.2 rfl, hl'.symm⟩
        · rw [if_neg hl']; exact Or.inl rfl)
      hst hnj
      (fun c0 e0 R y h0 h1 hy => by rw [nR c0 e0 R h0 h1] at hy; cases hy)
      (fun r hr => hr)
      (fun y b K hb hb' d hd hm => by
        rcases fw.fa.blk y b K hb hb' d hd with h1 | ⟨_, _, _, h1⟩
        · have := (pre.lreg d hm).2; omega
        · have := (pre.sreg d h1).1; have := (pre.lreg d hm).1; omega)
      (fun c0 e0 R h0 h1 y hy => by rw [nR c0 e0 R h0 h1] at hy; cases hy)
      (fun r hr => ⟨hlD r hr, hlR r hr, fun e' he' hm => by
        rw [List.mem_singleton.1 he'] at hm
        have := (pre.sreg r hm).1; have := (pre.lreg r hr).1; omega⟩)
  · rw [hsp, HoonMap.get_del] at h1
    by_cases hl' : l' = e.o
    · rw [if_pos hl'] at h1; cases h1
    · rw [if_neg hl'] at h1; exact h1

/-! ## 4. The walk as the steps of the fold -/

set_option maxHeartbeats 1600000 in
include libS in
/-- **The walk of `+lerf` over the entries, as the steps of the fold** (`EntSteps` of `RunVwFold.lean`) toward
the block `t` with the sure registers `flattenNeed l`; the side of the walk (`LSide`) is kept.  `hplain` is the
view clause of the step at an entry at a block (the view law of `+meet`, track VL), asked in a state of the
walk. -/
theorem lerfWalkS_steps {N : Nat} {l : Need} {t : Nat}
    (hplain : ∀ (e : LazyEnt LS) (s s1 : GenSf TM), lerfGate l e.o e.sure s.g = some ((), s1.g) →
      s1.soft = s.soft → s1.sofp = s.sofp → HoonMap.get s.sofp e.o = none → WPreS N l s [e] →
      Total.LSide l t s → (∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin) →
      HoonMap.get s.soft t = none →
      Total.VwG s s1 [e] t (flattenNeed l) [] t (flattenNeed l)) :
    ∀ (ents : List (LazyEnt LS)) (s s' : GenSf TM), walkEntsS (lerfGateS l) ents s = some ((), s') →
      WPreS N l s ents → Total.LSide l t s → Total.EntSteps t (flattenNeed l) s s' ents ∧ Total.LSide l t s'
  | [], s, s', h, pre, vi => by
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨Total.EntSteps.nil s, vi⟩
  | e :: rest, s, s', h, pre, vi => by
    have h' : (lerfGateS l e.o e.sure >>= fun _ => walkEntsS (lerfGateS l) rest) s = some ((), s') := h
    obtain ⟨u, s1, hg, hw⟩ := bind_some h'
    have w1 := lerfW_one hg pre.head
    have pre1 := pre.tail w1
    have hm' : e ∈ e :: rest := List.mem_cons_self
    have step : Total.EntStep t (flattenNeed l) s s1 e := by
      cases hp : HoonMap.get s.sofp e.o with
      | none =>
        obtain ⟨e1, e2, hg0⟩ := twin_lerfGate (D := fun x => x = e.o) l e.o e.sure rfl s () s1 hg
          (fun o ho => by rw [ho]; exact hp)
        refine ⟨fun hnj hst => hplain e s s1 hg0 e1 e2 hp pre.head vi hnj hst, w1.step.jmp t vi.tlt,
          fun h0 => by rw [w1.soft]; exact h0, w1.step.bo_le, w1.step.re_le, fun l' _ h1 => ?_, w1.ok⟩
        by_cases hl' : l' = e.o
        · rw [hl', w1.sofp_in e (List.mem_singleton.2 rfl)] at h1; cases h1
        · rw [w1.sofp_out l' (fun a ha => by
            rw [List.mem_singleton.1 ha]; exact fun h2 => hl' h2.symm)] at h1
          exact h1
      | some sp =>
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (pre.ok.sofp e.o sp hp)
        exact lerfSoft_entStep hg ⟨pre.ok, pre.hN, pre.lreg, pre.sreg e hm', pre.nodup e hm', hp, hc0,
          pre.piece e hm' sp hp c0 hc0, pre.lnc, pre.snd e hm'⟩ vi.gnd vi.gnr
    have vi1 : Total.LSide l t s1 := by
      refine ⟨Nat.lt_of_lt_of_le vi.tlt step.bo, fun r hr => ?_, fun r hr c0 e0 hc q hq z hz => ?_⟩
      · exact w1.dfs r (pre.lreg r hr).2 (fun ⟨a, ha, hin⟩ => by
          rw [List.mem_singleton.1 ha] at hin
          have := (pre.sreg e hm' r hin).1; have := (pre.lreg r hr).1; omega) (vi.gnd r hr)
      · rw [w1.soft] at hc
        have hz' := (pre.ok.soft.req c0 e0 hc q hq).2 z hz
        rw [unproxy_congr (w1.step.cond_old z hz')]
        exact vi.gnr r hr c0 e0 hc q hq z hz
    obtain ⟨M, vi'⟩ := lerfWalkS_steps hplain rest s1 s' hw pre1 vi1
    exact ⟨Total.EntSteps.cons step M, vi'⟩

/-! ## 5. `+lerf` -/

set_option maxHeartbeats 3200000 in
include libS in
/-- **The three view clauses of `+lerf` reading `sofp.gen`** (Hoon 4896), under the hypotheses of its law
(`lerf_lawS`): from the side of the goal's need at `then` to the side of the merged need, with no entry, at the
hop block.  `hplain` is the view clause of the gate at an entry at a block (track VL), asked in the states of
the walk. -/
theorem lerfS_vw {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {q r : Nomm} {n : NextL LS}
    (h : lerfS ⟨laz, th⟩ q r s = some (some n, s')) (hpc : SoftPiece s laz) (hok : StOK s) (hG : GoalN s laz th)
    (hkeys : KeysOK laz) (hlax : laxOK laz = true) (hnorm : NoPNN laz.sure.ned)
    (hnormB : NoBNN laz.sure.ned)
    (hplain : ∀ (l : Need) (e : LazyEnt LS) (sx sy : GenSf TM), lerfGate l e.o e.sure sx.g = some ((), sy.g) →
      sy.soft = sx.soft → sy.sofp = sx.sofp → HoonMap.get sx.sofp e.o = none → WPreS s.g.re l sx [e] →
      Total.LSide l s.g.bo sx → (∀ y b0, HoonMap.get sx.g.blocks y = some b0 → s.g.bo ∉ finTargets b0.fin) →
      HoonMap.get sx.soft s.g.bo = none →
      Total.VwG sx sy [e] s.g.bo (flattenNeed l) [] s.g.bo (flattenNeed l)) :
    Total.VwG s s' laz.ents th.there (flattenNeed laz.sure.ned) [] s.g.bo (flattenNeed n.laz.sure.ned) := by
  obtain ⟨lo, l, g1, s3, ned, K, g4, g', hlo, hal, hw, hc, ha, rfl, rfl⟩ := lerfS_open h hok
  -- the one need, in new registers
  obtain ⟨hg1, hre1, hlnd, hlreg, hlord, hlnorm⟩ := alloc_sem lo s.g g1 l hal
  have hbo1 : g1.bo = s.g.bo := by rw [hg1]
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hU1 : unpM g1 = unpM s.g := by rw [hg1]; rfl
  rw [hbo1] at ha
  have hok1 : StOK (⟨g1, s.soft, s.sofp⟩ : GenSf TM) := by
    rw [hg1]; exact StOK_prep hok (Prep.re s.g _ hre1) (fun _ p hp => by cases hp) (NoPl.nil _)
  -- the hop block
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  obtain ⟨bt0, hbt0⟩ : ∃ b : Blob, b = renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩ := ⟨_, rfl⟩
  have hp0 : bt0.par = [] := by rw [hbt0]; rfl
  have hj0 : ∀ j ∈ Opt.getJmps bt0.fin, j.there = th.there ∧ j.args = [] := by
    intro j hj
    rw [hbt0] at hj
    simp only [renBlob, renFin, Opt.getJmps, List.mem_singleton] at hj
    subst hj
    exact ⟨rfl, by simp [renJmp, hG.th_args]⟩
  obtain ⟨s2, hs2⟩ : ∃ s2 : GenSf TM, s2 = hopS ⟨g1, s.soft, s.sofp⟩ th := ⟨_, rfl⟩
  rw [← hs2] at hw
  have hso2 : s2.soft = s.soft := by rw [hs2]; rfl
  have hsp2 : s2.sofp = s.sofp := by rw [hs2]; rfl
  have hre2 : s2.g.re = g1.re := by rw [hs2]; rfl
  have hbo2 : s2.g.bo = s.g.bo + 1 := by rw [hs2]; show g1.bo + 1 = _; rw [hbo1]
  have hc2 : s2.g.cond = s.g.cond := by rw [hs2]; exact hc1
  have ht2 : s2.g.tags = s.g.tags := by rw [hs2]; exact ht1
  have hok2 : StOK s2 := by
    rw [hs2]
    exact StOK_emit hok1 _ (by simp [finTargets]; omega) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U2 : ∀ x, HoonMap.get (unpM s2.g) x =
      if x = s.g.bo then some bt0 else HoonMap.get (unpM s.g) x := by
    intro x
    have := get_unpM_emitS (⟨g1, s.soft, s.sofp⟩ : GenSf TM) ⟨[], [], Termin.hop th⟩ x
    rw [hs2, hbt0]
    show HoonMap.get (unpM (emitS ⟨g1, s.soft, s.sofp⟩ ⟨[], [], Termin.hop th⟩).g) x = _
    rw [this]
    show (if x = g1.bo then some (renBlob (unproxy g1.cond) _) else HoonMap.get (unpM g1) x) = _
    rw [hbo1, hc1, hU1]
  -- the entries
  obtain ⟨hsnd, hend, hepw, hesn⟩ := lazyRegs_parts laz hG.nodup
  have hk : (laz.ents.map (fun e => e.o)).Nodup := by
    have := hkeys
    unfold KeysOK entries at this
    rw [List.map_map] at this
    exact this
  have hentlt : ∀ e ∈ laz.ents, e.o < s.g.bo := fun e he =>
    (hG.ent ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩)).lt hok
  have hentm : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  -- an entry at a block is not at the block of a bond
  have hentso : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none → HoonMap.get s.soft e.o = none := fun e he hn => by
    rcases hG.ent ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) with ⟨_, h⟩ | h
    · exact h
    · rw [hn] at h; cases h
  -- the block of the bond of the call of an entry at a soft label
  have hbond : ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p →
      ∃ c, HoonMap.get s.soft p.o = some c ∧ p.o < s.g.bo ∧ (HoonMap.get (unpM s.g) p.o).isSome = true := by
    intro e he p hp
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hok.sofp e.o p hp)
    exact ⟨c, hc, hok.key_lt hc, by rw [isSome_unpM]; exact hok.soft.key p.o c hc⟩
  have hentreg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y ∈ lazyRegs laz := fun e he y hy =>
    mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hy⟩)
  have hsnreg : ∀ y ∈ flattenNeed laz.sure.ned, y ∈ lazyRegs laz := fun y hy => mem_lazyRegs.2 (Or.inl hy)
  have hlaxe : ∀ e ∈ laz.ents, laxIn false e.sure.ned = true := (laxOK_iff.1 hlax).2
  have hlaxs : laxIn false laz.sure.ned = true := (laxOK_iff.1 hlax).1
  -- the walk
  have wpre : WPreS s.g.re l s2 laz.ents :=
    ⟨hok2, by rw [hre2]; exact hre1, fun y hy => by rw [hre2]; exact hlreg y hy, hk,
      fun e he hn => ⟨by rw [hbo2]; exact Nat.lt_succ_of_lt (hentlt e he),
        by rw [hso2]; exact hentso e he (by rw [← hsp2]; exact hn)⟩,
      fun e he y hy => ⟨hG.regs y (hentreg e he y hy), by rw [hc2]; exact hG.ncond y (hentreg e he y hy)⟩,
      hend, hlaxe, hepw,
      fun e he p hp c hc' => by
        have := hpc ⟨e.o, e.sure, A 0, whole⟩ (hentm e he) p (by rw [← hsp2]; exact hp) c
          (by rw [← hso2]; exact hc')
        exact this.1,
      fun e he o c hc => by
        rw [hso2] at hc
        have hO := hG.own.ent _ (hentm e he) o c hc
        exact ⟨fun e' => hO.2.1 e'.symm, fun e' => hO.1 e'.symm⟩,
      fun y hy => by rw [hc2]; exact cond_none_of_ge hok (hlreg y hy).1,
      fun e he y hy => by
        rw [hs2]
        exact NoDB.emitS (s := ⟨g1, s.soft, s.sofp⟩)
          (by rw [hg1]; exact fun o b hb => (hG.once y (hentreg e he y hy)).blk_raw hb) _
          (by simp [Opt.blockDefs])⟩
  have W := lerfWalkS_law (N := s.g.re) laz.ents s2 s3 hw wpre
  have sw := W.step
  have hsoL : s3.soft = s.soft := W.soft.trans hso2
  -- the blocks that the walk changes, said of the state before
  have hWT : ∀ x, WalkT s2 laz.ents x →
      (∃ e ∈ laz.ents, HoonMap.get s.sofp e.o = none ∧ e.o = x) ∨
      ∃ e ∈ laz.ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = x := by
    intro x ⟨e, he, r⟩
    rw [hsp2] at r
    rcases r with r | r
    · exact Or.inl ⟨e, he, r⟩
    · exact Or.inr ⟨e, he, r⟩
  have ok3 : GOK s3.g := W.ok.gok
  have h3re : g1.re ≤ s3.g.re := by have := sw.re_le; rw [hre2] at this; exact this
  have h3bo : s.g.bo + 1 ≤ s3.g.bo := by have := sw.bo_le; rw [hbo2] at this; exact this
  -- the merge with the sure need
  obtain ⟨wn, la, lb, hla, hlb, hlo3⟩ := loOf_parts hlo
  have hlx : laxIn false l = true := by rw [laxIn_ord, hlord, hlo3]; exact laxOrd_laxIn wn la lb
  have hndsl : (flattenNeed laz.sure.ned ++ flattenNeed l).Nodup :=
    List.nodup_append.2 ⟨hsnd, hlnd, fun a ha b hb hab => by
      have h1 := hG.regs a (hsnreg a ha)
      have h2 := (hlreg b hb).1
      omega⟩
  have hltsl : ∀ x ∈ flattenNeed laz.sure.ned ++ flattenNeed l, x < s3.g.re := by
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · have := hG.regs x (hsnreg x hx); omega
    · have := (hlreg x hx).2; omega
  obtain ⟨K', hK', C⟩ := copyNeed_sem laz.sure.ned l [] s3.g g4 ned K hc (pairOK_of_noPNN _ _ hlnorm) hlaxs hlx
    hndsl hltsl
  rw [List.append_nil] at hK'
  subst hK'

  have hok3 : StOK s3 := W.ok
  -- (A) the hop block: the side at the new block, the registers of `l` beside the sure registers
  have A : Total.VwG s s2 laz.ents th.there (flattenNeed laz.sure.ned) laz.ents s.g.bo
      (flattenNeed l ++ flattenNeed laz.sure.ned) := by
    have A0 := Total.VwG.emit (s1 := s) (s0 := ⟨g1, s.soft, s.sofp⟩) (b := ⟨[], [], Termin.hop th⟩)
      (E := laz.ents) (t := th.there) (gs := flattenNeed laz.sure.ned)
      (sr := flattenNeed l ++ flattenNeed laz.sure.ned)
      (by rw [hg1]) hc1 rfl rfl hbo1 hok1 (by show g1.bo ≠ 0; omega)
      (by intro t ht'; simp [finTargets] at ht'; rw [ht']; show th.there < g1.bo; omega)
      (by intro j hj; simp [Opt.getJmps] at hj; rw [hj]; exact hG.th_args)
      (by
        intro i r hr _ _
        rcases Total.readAt_iff.1 hr with ⟨op', hop, h⟩ | ⟨-, h⟩
        · simp [renBlob] at hop
        · simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args] at h)
      (by intro t ht'; simp [finTargets] at ht'; exact ht')
      (fun r hr _ => List.mem_append_right _ hr) hentlt
    rw [hs2, ← hbo1]
    exact A0
  -- (B) the walk: the fold of the steps
  have vi2 : Total.LSide l s.g.bo s2 := by
    refine ⟨by rw [hbo2]; omega, fun r hr => ?_, fun r hr c0 e0 hc0 q0 hq0 z hz => ?_⟩
    · rw [hs2]
      refine NoDB.emitS (s := ⟨g1, s.soft, s.sofp⟩) (fun o b hb d hd => ?_) _ (by simp [Opt.blockDefs])
      have hb' : HoonMap.get s.g.blocks o = some b := by rw [hg1] at hb; exact hb
      have h1 := unproxy_lt hok (hok.defs o b hb' d hd)
      have h2 := (hlreg r hr).1
      show unproxy g1.cond d ≠ r
      rw [hc1]; omega
    · rw [hso2] at hc0
      have h1 := unproxy_lt hok ((hok.soft.req c0 e0 hc0 q0 hq0).2 z hz)
      have h2 := (hlreg r hr).1
      rw [hc2]; omega
  have hnj2 : ∀ y b0, HoonMap.get s2.g.blocks y = some b0 → s.g.bo ∉ finTargets b0.fin := by
    rw [hs2, ← hbo1]
    exact Total.hop_noJmpV hok1 (by show th.there < g1.bo; rw [hbo1]; exact ht)
  have hst2 : HoonMap.get s2.soft s.g.bo = none := by rw [hso2]; exact hok.soft_none (Nat.le_refl _)
  obtain ⟨M, vi3⟩ := lerfWalkS_steps (N := s.g.re) (t := s.g.bo) (hplain l) laz.ents s2 s3 hw wpre vi2
  have B0 := M.vw [] (flattenNeed laz.sure.ned)
    (fun e he => by rw [List.append_nil] at he; have := hentlt e he; rw [hbo2]; omega)
    (fun e he y hy => by
      rw [List.append_nil] at he
      have h1 := (wpre.sreg e he y hy).1
      have h2 := wpre.hN
      exact ⟨by omega, fun hm => by have := (hlreg y hm).1; omega⟩)
    (fun y hy => by
      have h1 := hG.regs y (hsnreg y hy)
      have h2 := wpre.hN
      exact ⟨by omega, fun hm => by have := (hlreg y hm).1; omega⟩)
    ((List.pairwise_map.1 (show List.Pairwise (· ≠ ·) (laz.ents.map fun e => e.o) from hk)).and hepw)
    (fun e he q0 hq0 => by cases hq0)
    hesn hnj2 hst2
  rw [List.append_nil] at B0
  have B := B0.congrB (Eb' := []) (gb' := flattenNeed laz.sure.ned ++ flattenNeed l) (fun e => Iff.rfl)
    (fun y => by simp only [List.mem_append]; exact Or.comm)
  -- (C) the moves of the merge in front of the hop block
  have C5 := Total.VwG.copyNeedFront (s := s3) (s' := ⟨g', s3.soft, s3.sofp⟩) (o := s.g.bo) hok3 C ha rfl rfl
    (fun x hx => by
      rcases hx with h1 | h1
      · have := hG.regs x (hsnreg x h1)
        rw [sw.cond_old x (by rw [hre2]; omega), hc2]; exact hG.ncond x (hsnreg x h1)
      · have := hlreg x h1
        rw [sw.cond_old x (by rw [hre2]; exact this.2), hc2]; exact cond_none_of_ge hok this.1)
    (M.nj hnj2) (M.st hst2)
  have AB := A.then B (by rw [hbo2]; omega) (by rw [hre2]; exact hre1)
    (fun q0 hq0 => Or.inr ⟨q0, hq0, rfl⟩) (fun l' _ h1 => by rw [hsp2] at h1; exact h1)
    (fun y hy => by
      rcases Total.mem_sideRegs.1 hy with h1 | h1
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact Or.inl (hlreg y h2).1
        · exact Or.inr (Total.mem_sideRegs.2 (Or.inl h2))
      · exact Or.inr (Total.mem_sideRegs.2 (Or.inr h1)))
  exact AB.then C5 (by omega) (by omega) (fun q0 hq0 => by cases hq0)
    (fun l' _ h1 => by
      by_cases hl' : ∃ e ∈ laz.ents, e.o = l'
      · obtain ⟨e, he, rfl⟩ := hl'
        rw [W.sofp_in e he] at h1; cases h1
      · rw [W.sofp_out l' (fun e he h2 => hl' ⟨e, he, h2⟩), hsp2] at h1
        exact h1)
    (fun y hy => by
      rcases Total.mem_sideRegs.1 hy with h1 | ⟨e, he, _⟩
      · rcases List.mem_append.1 h1 with h2 | h2
        · exact Or.inr (Total.mem_sideRegs.2 (Or.inl h2))
        · exact Or.inl (hlreg y h2).1
      · cases he)

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.FrontW.ofFronts
#print axioms Formalization.SkaModel.Total.FrontW.wideC
#print axioms Formalization.SkaModel.RunSpec.lerfGateS_soft_fw
#print axioms Formalization.SkaModel.RunSpec.lerfSoft_entStep
#print axioms Formalization.SkaModel.RunSpec.lerfWalkS_steps
#print axioms Formalization.SkaModel.RunSpec.lerfS_vw
