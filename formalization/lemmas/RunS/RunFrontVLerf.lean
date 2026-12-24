import lemmas.RunS.RunFrontVMede
import lemmas.RunS.RunMeetRd
import lemmas.RunS.RunVwFold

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
   `VwG.ofFrontMS` (`RunFrontVMede.lean`: the entry read as its half at the block of the bond) with the kept
   sources `flattenNeed l`, which nothing of the state defines (`LerfVI`).
4. `lerfWalkS_steps`: the walk as `EntSteps`.  The step at an entry AT A BLOCK is a hypothesis of this lemma
   (`hplain`): it is the view law of `+meet` of track VL.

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

/-- **What the walk of `+lerf` carries for the view, beside `WPreS`**: nothing of the state defines a register
of `l` (no block, no need of a record), no block jumps to `t`, and `t` is no block of a bond. -/
structure LerfVI (l : Need) (t : Nat) (s : GenSf TM) : Prop where
  ld : ∀ r ∈ flattenNeed l, NoDB s.g r
  lr : ∀ r ∈ flattenNeed l, ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
    unproxy s.g.cond z ≠ r
  nj : ∀ y b0, HoonMap.get s.g.blocks y = some b0 → t ∉ finTargets b0.fin
  st : HoonMap.get s.soft t = none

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
the block `t` with the sure registers `flattenNeed l`.  `hplain` is the step at an entry at a block (the view
law of `+meet`, track VL), asked in a state of the walk. -/
theorem lerfWalkS_steps {N : Nat} {l : Need} {t : Nat}
    (hplain : ∀ (e : LazyEnt LS) (s s1 : GenSf TM), lerfGate l e.o e.sure s.g = some ((), s1.g) →
      s1.soft = s.soft → s1.sofp = s.sofp → HoonMap.get s.sofp e.o = none → WPreS N l s [e] → LerfVI l t s →
      Total.EntStep t (flattenNeed l) s s1 e) :
    ∀ (ents : List (LazyEnt LS)) (s s' : GenSf TM), walkEntsS (lerfGateS l) ents s = some ((), s') →
      WPreS N l s ents → LerfVI l t s → Total.EntSteps t (flattenNeed l) s s' ents ∧ LerfVI l t s'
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
        exact hplain e s s1 hg0 e1 e2 hp pre.head vi
      | some sp =>
        obtain ⟨c0, hc0⟩ := Option.isSome_iff_exists.1 (pre.ok.sofp e.o sp hp)
        exact lerfSoft_entStep hg ⟨pre.ok, pre.hN, pre.lreg, pre.sreg e hm', pre.nodup e hm', hp, hc0,
          pre.piece e hm' sp hp c0 hc0, pre.lnc, pre.snd e hm'⟩ vi.ld vi.lr
    have vi1 : LerfVI l t s1 := by
      refine ⟨fun r hr => ?_, fun r hr c0 e0 hc q hq z hz => ?_, step.nj vi.nj, step.st vi.st⟩
      · exact w1.dfs r (pre.lreg r hr).2 (fun ⟨a, ha, hin⟩ => by
          rw [List.mem_singleton.1 ha] at hin
          have := (pre.sreg e hm' r hin).1; have := (pre.lreg r hr).1; omega) (vi.ld r hr)
      · rw [w1.soft] at hc
        have hz' := (pre.ok.soft.req c0 e0 hc q hq).2 z hz
        rw [unproxy_congr (w1.step.cond_old z hz')]
        exact vi.lr r hr c0 e0 hc q hq z hz
    obtain ⟨M, vi'⟩ := lerfWalkS_steps hplain rest s1 s' hw pre1 vi1
    exact ⟨Total.EntSteps.cons step M, vi'⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.Total.FrontW.ofFronts
#print axioms Formalization.SkaModel.Total.FrontW.wideC
#print axioms Formalization.SkaModel.RunSpec.lerfGateS_soft_fw
#print axioms Formalization.SkaModel.RunSpec.lerfSoft_entStep
#print axioms Formalization.SkaModel.RunSpec.lerfWalkS_steps
