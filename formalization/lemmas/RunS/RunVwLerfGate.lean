import lemmas.RunS.RunVwMeet
import lemmas.RunS.RunLerfGate

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The view law of the gate of `+lerf` at an entry at a block (track VL, run two, 2026-12-24)

The gate of the walk of `+lerf` (Hoon line 4909) at an entry at a block that is no soft label
(`lerfGate l e.o e.sure`): the ops of the looks of the entry (`+sure-require-look`) go in front of the block,
then `+meet` meets the need with the looks out of the registers of `l`.  For the view the entry `e` is met out
of the sure registers `flattenNeed l` of the block `t` (the hop block of `+lerf`), which is the clause of one
step of the fold (`EntStep` of `RunVwFold.lean`).

* `lerfGate_open`: the gate taken apart, with what `+meet` may assume behind the looks (the facts that the proof
  of `lerfGate_law` builds inside).
* `lerfGate_ent`: the step of the entry, over any soft tables, and the three side facts behind it: the block `t`
  is old, no block defines a register of `l`, no request of a soft record reads a register of `l` through the
  proxies (the clauses of `LSide` of track W, `RunVwLSide.lean`, unbundled here until that file is merged).
  The cut of `+meet-lax` is the hypothesis `CutVw` (track V's `cut_vw`).
* `lerfWalk_ents`: the walk over entries at blocks, as the steps `EntSteps`.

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
open Formalization.SkaModel.TotOpt.Opt (ReadAt)
open Lazy

/-! ## 1. The gate taken apart -/

/-- **The gate of `+lerf` taken apart**: `+sure-require-look` moves the counter of registers only; with nothing
asked the gate ends there; else the ops of the looks go in front of the block, a step that defines registers of
the entry's need and new ones, and `+meet` runs behind it where it may (`MPre`), toward a need whose registers
are of the entry's need or new. -/
theorem lerfGate_open {N : Nat} {l : Need} {g g' : Gen TM} {x : Nat} {sur : Sure LS}
    (h : lerfGate l x sur g = some ((), g')) (pre : GPre N l g x sur) :
    ∃ (t : Need) (lop : List Pole) (g1 : Gen TM), sureRequireLook sur g = some ((t, lop), g1) ∧
      g1 = { g with re := g1.re } ∧ g.re ≤ g1.re ∧
      ((t = Need.none ∧ lop = [] ∧ g' = g1) ∨
        ∃ g2, addOps x lop g1 = some ((), g2) ∧ meet x l t g2 = some ((), g') ∧ MPre x g2 l t ∧
          Step g g2 (· = x) (fun tag => HoonMap.get g.tags x = some tag) ∧
          DefsG g g2 (fun y => y ∈ flattenNeed sur.ned) ∧
          (∀ y ∈ flattenNeed t, y ∈ flattenNeed sur.ned ∨ g.re ≤ y)) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  unfold lerfGate at h
  obtain ⟨⟨t, lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hd := pre.ok.nodrop
  have hN := pre.hN
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, _, _⟩ := sureRequireLook_sem sur g g1 t lop h1 pre.nodup
    (fun y hy => Nat.lt_of_lt_of_le (pre.sreg y hy).1 pre.hN)
  have s1 : Step g g1 (· = x) (fun tag => HoonMap.get g.tags x = some tag) := by
    rw [hg1]; exact step_reN g hd _ hre1 _ _
  have ok1 : GOK g1 := s1.ok pre.ok
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have hb1 : g1.bo = g.bo := by rw [hg1]
  have hreg1 : ∀ y, y ∈ flattenNeed sur.ned ∨ (g.re ≤ y ∧ y < g1.re) →
      y < g1.re ∧ HoonMap.get g1.cond y = none ∧ y ∉ flattenNeed l := by
    intro y hy
    rcases hy with hy | hy
    · have := pre.sreg y hy
      exact ⟨by omega, by rw [hc1]; exact this.2, fun hl => by have := (pre.lreg y hl).1; omega⟩
    · exact ⟨hy.2, by rw [hc1]; exact pre.ok.cond_none hy.1, fun hl => by have := (pre.lreg y hl).2; omega⟩
  refine ⟨t, lop, g1, h1, hg1, hre1, ?_⟩
  by_cases hne : t = Need.none
  · rw [if_pos hne] at h
    obtain ⟨_, hgg⟩ := pureC_some h
    subst hgg
    subst hne
    exact Or.inl ⟨rfl, sureRequireLook_none sur g g1 lop h1, rfl⟩
  · rw [if_neg hne] at h
    obtain ⟨u, g2, ha, hm⟩ := bindC_some h
    have hLo := sureRequireLook_once h1 pre.nodup (fun y hy => Nat.lt_of_lt_of_le (pre.sreg y hy).1 pre.hN)
    obtain ⟨s2, hc2, hre2, hbo2, _⟩ := step_addOps (Tg := fun tag => HoonMap.get g.tags x = some tag) ha ok1
      (fun p hp y hy => (hreg1 y (hlreg p hp y hy)).1)
      (OpsCel.of_noSplit (sureRequireLook_noSplit h1))
      (fun d hd => by
        obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
        exact (hreg1 d (hlreg p hp d (aliasDst_mem hpd))).2.1)
      hLo.1
      (fun r hr o b hb => by
        rw [hg1] at hb
        rcases (hLo.2 r hr).1 with h' | h'
        · exact (pre.snd r h').fresh (pre.sreg r h').2 o b hb
        · exact pre.ok.fresh_ge h'.1 o b hb)
    have ok2 : GOK g2 := s2.ok ok1
    have mpre : MPre x g2 l t :=
      ⟨ok2, by rw [hbo2, hb1]; exact pre.ho,
        fun y hy => by rw [hre2]; have := (pre.lreg y hy).2; omega,
        fun y hy => by rw [hre2, hc2]; exact ⟨(hreg1 y (hreg' y hy)).1, (hreg1 y (hreg' y hy)).2.1⟩,
        hnd', fun y hy hy' => (hreg1 y (hreg' y hy')).2.2 hy,
        sureRequireLook_lax sur g g1 t lop h1 pre.lax,
        fun y hy => by rw [hc2, hc1]; exact pre.lnc y hy,
        fun y hy => by
          have h0 : NoDB g y := (hreg' y hy).elim (pre.snd y) (fun h' => pre.ok.noDB_ge h'.1)
          have h1' : NoDB g1 y := by rw [hg1]; exact h0
          refine noDB_addOps ha ok1.nodrop h1' (fun p hp d hd e => ?_)
          have hdm : d ∈ opDsts lop := List.mem_filterMap.2 ⟨p, hp, hd⟩
          rw [unproxy_fix (hreg1 d (hlreg p hp d (aliasDst_mem hd))).2.1] at e
          exact (hLo.2 d hdm).2 (e ▸ hy)⟩
    have D2 : DefsG g g2 (fun y => y ∈ flattenNeed sur.ned) := fun y hy hn hN' =>
      defsG_addOps ha ok1.nodrop g.re (fun y => y ∈ flattenNeed sur.ned) (fun p hp d hd => by
        have hd' := hlreg p hp d (aliasDst_mem hd)
        rw [unproxy_fix (hreg1 d hd').2.1]
        exact hd'.elim Or.inr (fun h' => Or.inl h'.1)) y hy hn (by rw [hg1]; exact hN')
    exact Or.inr ⟨g2, ha, hm, mpre, s1.trans s2 (fun _ _ h => h), D2,
      fun y hy => (hreg' y hy).imp id (fun h' => h'.1)⟩

/-! ## 2. The step of an entry at a block -/

/-- **The step of the fold at an entry at a block** (the gate `lerfGate`), over any soft tables: the entry `e`
is met out of the sure registers `flattenNeed l` of the block `t`; and the three side facts hold behind the
gate. -/
theorem lerfGate_ent (HC : CutVw) {N : Nat} {l : Need} {t : Nat} (e : LazyEnt LS) (s s1 : GenSf TM)
    (h : lerfGate l e.o e.sure s.g = some ((), s1.g)) (hso : s1.soft = s.soft) (hsp : s1.sofp = s.sofp)
    (hpl : HoonMap.get s.sofp e.o = none) (hok : StOK s) (pre : GPre N l s.g e.o e.sure) (hb : Bare s e.o)
    (htl : t < s.g.bo) (hgd : ∀ r ∈ flattenNeed l, NoDB s.g r)
    (hgr : ∀ r ∈ flattenNeed l, ∀ c e0, HoonMap.get s.soft c = some e0 → ∀ q ∈ e0.req,
      ∀ z ∈ flattenNeed q.2.1, unproxy s.g.cond z ≠ r) :
    EntStep t (flattenNeed l) s s1 e ∧ t < s1.g.bo ∧ (∀ r ∈ flattenNeed l, NoDB s1.g r) ∧
      (∀ r ∈ flattenNeed l, ∀ c e0, HoonMap.get s1.soft c = some e0 → ∀ q ∈ e0.req,
        ∀ z ∈ flattenNeed q.2.1, unproxy s1.g.cond z ≠ r) := by
  obtain ⟨g, so, sp⟩ := s
  obtain ⟨g', so', sp'⟩ := s1
  have hso' : so = so' := hso.symm
  have hsp' : sp = sp' := hsp.symm
  subst hso' hsp'
  have h' : lerfGate l e.o e.sure g = some ((), g') := h
  have pre' : GPre N l g e.o e.sure := pre
  have hpl' : HoonMap.get sp e.o = none := hpl
  have htl' : t < g.bo := htl
  obtain ⟨S, DF⟩ : Step g g' (· = e.o) (fun tag => HoonMap.get g.tags e.o = some tag) ∧
      DefsG g g' (fun y => y ∈ flattenNeed e.sure.ned) := by
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨S, _, DF, _⟩ := lerfGate_law h' pre'
    exact ⟨S, DF⟩
  have hlS : ∀ r ∈ flattenNeed l, r < g.re := fun r hr => (pre'.lreg r hr).2
  have hapart : ∀ r ∈ flattenNeed l, r ∉ flattenNeed e.sure.ned := fun r hr hm => by
    have := (pre'.lreg r hr).1
    have := (pre'.sreg r hm).1
    omega
  have hokS : StOK ⟨g', so, sp⟩ := S.okS ⟨g, so, sp⟩ rfl hok (fun x _ hx => by rw [hx]; exact hb)
  refine ⟨⟨fun hnj hst => ?_, fun hnj => S.jmp t htl' hnj, fun hst => hst, S.bo_le, S.re_le, fun _ _ h => h,
    hokS⟩, Nat.lt_of_lt_of_le htl' S.bo_le, fun r hr => DF r (hlS r hr) (hapart r hr) (hgd r hr),
    fun r hr c e0 hc q hq z hz => by
      have hz' : z < g.re := (hok.soft.req c e0 hc q hq).2 z hz
      show unproxy g'.cond z ≠ r
      rw [unproxy_congr (S.cond_old z hz')]
      exact hgr r hr c e0 hc q hq z hz⟩
  have M : MSide ⟨g, so, sp⟩ t (flattenNeed l) := ⟨hok, htl', hnj, hst, hlS, hgd, hgr⟩
  obtain ⟨tn, lop, g1, h1, hg1, hre1, hcase⟩ := lerfGate_open h' pre'
  have hltS : ∀ x ∈ flattenNeed e.sure.ned, x < g.re := fun y hy =>
    Nat.lt_of_lt_of_le (pre'.sreg y hy).1 pre'.hN
  have V := sureRequireLook_opsV h1 pre'.nodup hltS
  have eb1 : g1.blocks = g.blocks := by rw [hg1]
  rcases hcase with ⟨hn, hl, hgg⟩ | ⟨g2, ha, hm, mpre, S2, D2, hnew⟩
  · subst hn hl hgg
    have P : Prep (at1 e.o []) g g' := ⟨fun x => by
        rw [eb1]
        have e0 : at1 e.o ([] : List Pole) x = [] := by unfold at1; split <;> rfl
        rw [e0]
        cases HoonMap.get g.blocks x <;> rfl,
      by rw [eb1]; exact hg1, hre1⟩
    exact front2_vw (s := ⟨g, so, sp⟩) (gb := g') (Eb := []) (nw := flattenNeed Need.none) (K := []) M hokS P V
      (fun r hr => (pre'.sreg r hr).2) hpl' pre'.ho (fun q hq => by cases hq)
      (fun ρ => by simp [flattenNeed]) (fun ρ hρ => by simp [flattenNeed] at hρ)
      (fun r hr hm => hapart r hm hr)
  · obtain ⟨e', he'⟩ : ∃ x : LazyEnt LS, x = { e with sure := ⟨tn, e.sure.lok⟩ } := ⟨_, rfl⟩
    have eo' : e'.o = e.o := by rw [he']
    have en' : e'.sure.ned = tn := by rw [he']
    have hd1 : g1.drop = false := by rw [hg1]; exact pre'.ok.nodrop
    have P0 := prep_addOps g1 g2 e.o lop hd1 ha
    have P : Prep (at1 e.o lop) g g2 := ⟨fun x => by
        have := P0.blocks x
        rw [eb1] at this
        exact this,
      by
        have h2 := P0.rest
        rw [hg1] at h2
        exact h2,
      Nat.le_trans hre1 P0.re_le⟩
    have hok2 : StOK ⟨g2, so, sp⟩ := S2.okS ⟨g, so, sp⟩ rfl hok (fun x _ hx => by rw [hx]; exact hb)
    have R := front2_vw (s := ⟨g, so, sp⟩) (gb := g2) (Eb := [e']) (nw := flattenNeed tn) (K := lop) M hok2 P V
      (fun r hr => (pre'.sreg r hr).2) hpl' pre'.ho
      (fun q hq => by rw [List.mem_singleton.1 hq]; exact eo')
      (fun ρ => ⟨fun hρ => ⟨e', List.mem_cons_self, by rw [en']; exact hρ⟩, fun ⟨q, hq, hρ⟩ => by
        rw [List.mem_singleton.1 hq, en'] at hρ; exact hρ⟩)
      (fun ρ hρ => (mpre.treg ρ hρ).1)
      (fun r hr hm => hapart r hm hr)
    have M2 : MSide ⟨g2, so, sp⟩ t (flattenNeed l) := M.step S2 hb D2 (fun r hr h' => hapart r hr h')
    have H := meet_vw HC e.o l tn g2 g' so sp hm mpre t (flattenNeed l) e' M2 hpl' hb (fun r hr => hr)
      (fun r hr hm' => mpre.apart r hm' hr) eo' en'
    exact then_at R H S2.bo_le S2.re_le (fun q hq => by rw [List.mem_singleton.1 hq]; exact eo')
      (fun _ _ h => h)
      (fun q hq r hr => by
        rw [List.mem_singleton.1 hq, en'] at hr
        exact (hnew r hr).symm)

/-! ## 3. The walk over entries at blocks -/

/-- **The walk of `+lerf` over entries at blocks, as the steps of the fold**: every entry is at a block that is
no soft label and bare; the three side facts go from gate to gate. -/
theorem lerfWalk_ents (HC : CutVw) {N : Nat} {l : Need} {t : Nat} {so : TM SoftCall} {sp : TM SoftPart} :
    ∀ (ents : List (LazyEnt LS)) (g g' : Gen TM), walkEnts (lerfGate l) ents g = some ((), g') →
      WPre N l g ents → StOK ⟨g, so, sp⟩ →
      (∀ e ∈ ents, HoonMap.get sp e.o = none ∧ Bare ⟨g, so, sp⟩ e.o) → t < g.bo →
      (∀ r ∈ flattenNeed l, NoDB g r) →
      (∀ r ∈ flattenNeed l, ∀ c e0, HoonMap.get so c = some e0 → ∀ q ∈ e0.req,
        ∀ z ∈ flattenNeed q.2.1, unproxy g.cond z ≠ r) →
      EntSteps t (flattenNeed l) ⟨g, so, sp⟩ ⟨g', so, sp⟩ ents
  | [], g, g', h, _, _, _, _, _, _ => by
    obtain ⟨_, hgg⟩ := pureC_some h
    subst hgg
    exact EntSteps.nil _
  | e :: rest, g, g', h, pre, hok, hE, htl, hgd, hgr => by
    obtain ⟨u, g1, hg, hw⟩ := bindC_some h
    obtain ⟨st, htl1, hgd1, hgr1⟩ := lerfGate_ent HC (N := N) (l := l) (t := t) e ⟨g, so, sp⟩ ⟨g1, so, sp⟩ hg
      rfl rfl (hE e List.mem_cons_self).1 hok pre.head (hE e List.mem_cons_self).2 htl hgd hgr
    exact EntSteps.cons st (lerfWalk_ents HC rest g1 g' hw (pre.tail hg) st.ok
      (fun e' he' => ⟨(hE e' (List.mem_cons_of_mem _ he')).1,
        (show Bare ⟨g1, so, sp⟩ e'.o from (hE e' (List.mem_cons_of_mem _ he')).2)⟩) htl1 hgd1 hgr1)

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.lerfGate_open
#print axioms Formalization.SkaModel.Total.lerfGate_ent
#print axioms Formalization.SkaModel.Total.lerfWalk_ents
