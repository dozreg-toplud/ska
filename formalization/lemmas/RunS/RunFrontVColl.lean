import lemmas.RunS.RunCollapse
import lemmas.RunS.RunVwSplit
import lemmas.RunS.RunFrontVSite

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-!
# The gate facts of `+collapse-lazy-atom` for the view (track W, run five, 2026-12-23)

The twins of `RunCollapse.lean` for the view pass, in the text of `RunFrontV.lean` (`FrontV`: (READ) and (COVER);
`FrontAt`: (DEFS-AT); `FrontW`: the whole fact of a step; `FrontSrc`: the sources of the new records).

1. `crashOps_rd` (the ops of `+crash-need` on a register), `srcStep_rd` (the source: `r`, or a new proxy of it),
   `frontV_gate` (a front `K ++ lop` at one block, from its two halves), and **`collapseGate_frontV`**: (READ) and
   (COVER) of the gate at a block, with the one source `r`, for an entry whose need does not name `r` and for the
   head `[[%this r] lok]` (a need with no `%lax`).
2. `collapseGate_fw`, `collapseGateS_soft_fw`, `collapseGateS_fw`: `FrontW` of the gate at one entry, at a block
   or at a soft label; `CollFwI`, `collapseGateS_stepFw`: the step of the walk; **`collapseWalkS_fw`**: `FrontW`
   and `FrontSrc` of `+walk-lazy` over `[[%this r] lok]` at `o` and the entries.
3. For the consumers (`VwG.ofFront` of `RunVwGate.lean`, `VwG.ofFront2` of `RunVwGate2.lean` on
   `OpsV.frontSure` of `RunVwSplit.lean`): `viewE_defs_noDef`, `hsrD_noDef` (no block of the view defines a
   register that nothing of the state writes: the walk hands back `[r]` toward `[r]`, where `r` may be an OLD
   register), `FrontK.ofWkS` (`FrontK [r]` from the walk's `WkS`), `sureRequireLook_opsV` and `laxTail_opsV` (the
   ops that the head puts in front of the target, as `OpsV`).  No `src` field is proved here.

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

/-! ## 1. (READ) and (COVER) of the gate at a block -/

/-- **The ops of `+crash-need` on a register** (Hoon line 6173, branch `%|`): the `%cel` reads the register, the
fills read nothing, and every register of the need but that one is filled. -/
theorem crashOps_rd (src : Nat) (l : List Nat) :
    RdOps (· = src) (Pole.cel src :: (l.filter (· != src)).map fun x => Pole.imm (A 0) x) ∧
      ∀ ρ ∈ l, ρ = src ∨ ρ ∈ opDsts (Pole.cel src :: (l.filter (· != src)).map fun x => Pole.imm (A 0) x) := by
  refine ⟨RdOps.cons (fun ρ hρ => rdCel hρ) (RdOps.of_noReads fun op hop => ?_), fun ρ hρ => ?_⟩
  · obtain ⟨x, _, rfl⟩ := List.mem_map.1 hop
    exact rdImm _ _
  · by_cases e : ρ = src
    · exact Or.inl e
    · right
      rw [opDsts_crash rfl]
      exact List.mem_filter.2 ⟨hρ, by simpa using e⟩

/-- **The source of a gate at the block `oL`**: the register `r` at the block `o` handed back, a new proxy of it
elsewhere.  The blocks are kept; through the proxies behind the source is `r`. -/
theorem srcStep_rd {r o oL src : Nat} {ga g2 : Gen TM}
    (h2 : (if oL = o then pure r else proxy r oL : CM TM Nat) ga = some (src, g2)) (hda : ga.drop = false)
    (hcr : HoonMap.get ga.cond r = none) :
    g2.blocks = ga.blocks ∧ g2.drop = false ∧ unproxy g2.cond src = r ∧ (src = r ∨ src = ga.re) := by
  by_cases ho : oL = o
  · rw [if_pos ho] at h2
    have h2' : some (r, ga) = some (src, g2) := h2
    cases h2'
    exact ⟨rfl, hda, by unfold unproxy; rw [hcr], Or.inl rfl⟩
  · rw [if_neg ho] at h2
    have h2' : (if ga.drop = true then some (ga.re, ({ ga with re := ga.re + 1 } : Gen TM)) else
        (HoonMap.get ga.tags oL).map fun tag =>
          (ga.re, ({ ga with re := ga.re + 1, cond := HoonMap.put ga.cond ga.re (r, tag) } : Gen TM))) =
        some (src, g2) := h2
    rw [if_neg (by rw [hda]; simp)] at h2'
    cases htag : HoonMap.get ga.tags oL with
    | none => rw [htag] at h2'; cases h2'
    | some tag =>
      rw [htag] at h2'
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h2'
      obtain ⟨rfl, rfl⟩ := h2'
      refine ⟨rfl, hda, ?_, Or.inr rfl⟩
      show unproxy (HoonMap.put ga.cond ga.re (r, tag)) ga.re = r
      simp [unproxy, HoonMap.get_put]

/-- **A front `K ++ lop` at the one block `oL`**: the ops `lop` of the looks, then the ops `K` of the gate from the
source `src`, which reads as `r` through the proxies behind.  `K` reads `src` or itself and covers the need
`ned'` returned by the looks (but for `src`, when the need names it: then `src` is `r`); `lop` reads registers of
`ned'` and covers the rest of the need of the entry. -/
theorem frontV_gate {r src oL : Nat} {sur : Sure LS} {g g1 ga g2 g' : Gen TM} {K lop : List Pole} {ned' : Need}
    (so : TM SoftCall) (sp : TM SoftPart)
    (hb1 : g1.blocks = g.blocks) (hPa : Prep (fun x => if x = oL then lop else []) g1 ga)
    (hb2 : g2.blocks = ga.blocks) (hP4 : Prep (fun x => if x = oL then K else []) g2 g')
    (hf : unproxy g'.cond src = r)
    (hrK : RdOps (· = src) K) (hrl : RdOps (· ∈ flattenNeed ned') lop)
    (hcK : ∀ ρ ∈ flattenNeed ned', ρ = src ∨ ρ ∈ opDsts K)
    (hcl : ∀ ρ ∈ flattenNeed sur.ned, ρ ∈ flattenNeed ned' ∨ ρ ∈ opDsts lop)
    (hsn : src ∈ flattenNeed ned' → src = r) :
    FrontV (· = r) (FrC oL sur) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  have hall : RdOps (· = r) ((K ++ lop).map (renPole (unproxy g'.cond))) :=
    RdOps.map _ (RdOps.append hrK (hrl.mono fun ρ hρ => hcK ρ hρ)) (fun ρ hρ => by
      have e : ρ = src := hρ
      rw [e]; exact hf)
  refine FrontV.ofBlocks (K := at1 oL (K ++ lop)) (fun x => ?_) rfl (fun x => ?_) (fun x ρ hρ => ?_)
  · show HoonMap.get g'.blocks x = (HoonMap.get g.blocks x).map _
    rw [hP4.blocks, hb2, hPa.blocks, hb1]
    cases HoonMap.get g.blocks x with
    | none => rfl
    | some b =>
      simp only [Option.map_some, at1]
      by_cases hx : x = oL
      · simp [hx]
      · simp [hx]
  · show RdOps (· = r) ((at1 oL (K ++ lop) x).map (renPole (unproxy g'.cond)))
    unfold at1
    by_cases hx : x = oL
    · rw [if_pos hx]; exact hall
    · rw [if_neg hx]; exact RdOps.nil _
  · obtain ⟨hx, hρ⟩ := hρ
    show ρ = r ∨ ρ ∈ opDsts (at1 oL (K ++ lop) x)
    have e : at1 oL (K ++ lop) x = K ++ lop := by simp [at1, hx]
    rw [e, opDsts_append]
    rcases hcl ρ hρ with h' | h'
    · rcases hcK ρ h' with h'' | h''
      · exact Or.inl (by rw [h''] at h'; rw [h'']; exact hsn h')
      · exact Or.inr (List.mem_append_left _ h'')
    · exact Or.inr (List.mem_append_right _ h')

/-- **(READ) and (COVER) of the gate of `+collapse-lazy-atom` at a block** (Hoon lines 6055 to 6078), with the one
source `r`: for an entry whose need does not name `r`, and for the head `[[%this r] lok]` (a need with no `%lax`,
which the looks leave so and add no op to).  The front of the block `oL` is the ops of the gate from the source
(a move, the ops of `+lax-whole`, or the ops of `+crash-need`), then the ops of the looks.  No record. -/
theorem collapseGate_frontV {r o oL : Nat} {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall) (sp : TM SoftPart)
    (h : collapseGate r o oL sur g = some ((), g')) (hd : g.drop = false)
    (hcr : HoonMap.get g.cond r = none) (hrlt : r < g.re) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) (hr : r ∉ flattenNeed sur.ned ∨ noLax sur.ned = true) :
    FrontV (· = r) (FrC oL sur) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  unfold collapseGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  obtain ⟨hrl, hcl, hg1, hnl⟩ := sureRequireLook_rd h1
  obtain ⟨_, hre1, _, hreg', _⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd hlt
  have hb1 : g1.blocks = g.blocks := by rw [hg1]
  have hd1 : g1.drop = false := by rw [hg1]; exact hd
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have hlt1 : ∀ x ∈ flattenNeed ned', x < g1.re := fun x hx =>
    (hreg' x hx).elim (fun h' => Nat.lt_of_lt_of_le (hlt x h') hre1) (fun h' => h'.2)
  -- a `%lax` need whose own register is `r` does not come back
  have hlax : ∀ g0 hh t, ned' ≠ Need.lax g0 r hh t := by
    intro g0 hh t e
    rcases hr with hr | hr
    · have hm : r ∈ flattenNeed ned' := by rw [e]; simp [flattenNeed]
      rcases hreg' r hm with h' | h'
      · exact hr h'
      · omega
    · have h1' := h1
      rw [sureRequireLook_eq] at h1'
      obtain ⟨_, k2, _⟩ := lookFold_keep _ _ _ g g1 ned' lop h1' hr
      rw [e] at k2
      simp [noLax] at k2
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    have hgg : g1 = g' := by
      have h' : some ((), g1) = some ((), g') := h
      cases h'; rfl
    subst hgg
    subst hne
    have hl := hnl rfl
    subst hl
    refine FrontV.ofBlocks (K := fun _ => []) (fun x => ?_) rfl (fun x => RdOps.nil _) (fun x ρ hρ => ?_)
    · show HoonMap.get g1.blocks x = (HoonMap.get g.blocks x).map _
      rw [hb1]
      cases HoonMap.get g.blocks x <;> rfl
    · rcases hcl ρ hρ.2 with h' | h'
      · exact absurd h' (by simp [flattenNeed])
      · exact absurd h' (by simp)
  · rw [if_neg hne] at h
    obtain ⟨ua, ga, ha, h⟩ := bindC_some h
    have hPa := prep_addOps g1 ga oL lop hd1 ha
    have hda : ga.drop = false := by rw [hPa.rest]; exact hd1
    have hca : ga.cond = g.cond := by rw [hPa.rest]; exact hc1
    have hrea : g1.re ≤ ga.re := hPa.re_le
    have fin : ∀ (K : List Pole) (src : Nat) (g2 : Gen TM),
        (if oL = o then pure r else proxy r oL : CM TM Nat) ga = some (src, g2) →
        addOps oL K g2 = some ((), g') → RdOps (· = src) K →
        (∀ ρ ∈ flattenNeed ned', ρ = src ∨ ρ ∈ opDsts K) →
        FrontV (· = r) (FrC oL sur) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
      intro K src g2 h2 h4 hrK hcK
      obtain ⟨hb2, hd2, hur, hs⟩ := srcStep_rd h2 hda (by rw [hca]; exact hcr)
      have hP4 := prep_addOps g2 g' oL K hd2 h4
      have e4 : g'.cond = g2.cond := by rw [hP4.rest]
      exact frontV_gate so sp hb1 hPa hb2 hP4 (by rw [e4]; exact hur) hrK hrl hcK hcl (fun hm => by
        rcases hs with e | e
        · exact e
        · have := hlt1 src hm; omega)
    cases ned' with
    | none => exact absurd rfl hne
    | this r' =>
      dsimp only at h
      by_cases hrr : r = r'
      · rw [if_pos hrr] at h
        have hgg : ga = g' := by
          have h' : some ((), ga) = some ((), g') := h
          cases h'; rfl
        subst hgg
        exact frontV_gate (src := r) (K := []) so sp hb1 hPa rfl
          ((Prep.refl ga).of_eq (fun x => by show [] = if x = oL then [] else []; split <;> rfl))
          (by unfold unproxy; rw [hca, hcr]) (RdOps.nil _) hrl
          (fun ρ hρ => Or.inl (by rw [hrr]; simpa [flattenNeed] using hρ)) hcl (fun _ => rfl)
      · rw [if_neg hrr] at h
        obtain ⟨src, g2, h2, h4⟩ := bindC_some h
        refine fin [Pole.mov src r'] src g2 h2 h4 (RdOps.cons (fun ρ hρ => rdMov hρ) (RdOps.nil _))
          (fun ρ hρ => Or.inr ?_)
        have e : ρ = r' := by simpa [flattenNeed] using hρ
        rw [e]; exact dsts_cons_iff.2 (Or.inl rfl)
    | lax g0 r' hh t =>
      dsimp only at h
      have hrr : r ≠ r' := fun e => hlax g0 hh t (by rw [e])
      rw [if_neg hrr] at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine fin (laxWholeOps src g0 r' hh t) src g2 h2 h4 (rdOps_laxWhole src g0 r' hh t)
        (fun ρ hρ => Or.inr ?_)
      rw [opDsts_laxWhole]
      simp only [flattenNeed, List.mem_cons] at hρ ⊢
      rcases hρ with h0 | h0 | h0
      · exact Or.inr (Or.inl h0)
      · exact Or.inl h0
      · exact Or.inr (Or.inr h0)
    | pair p q =>
      dsimp only at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      exact fin (Pole.cel src :: ((flattenNeed (Need.pair p q)).filter (· != src)).map fun x => Pole.imm (A 0) x)
        src g2 h2 h4 (crashOps_rd src _).1 (crashOps_rd src _).2
    | both r' hh t =>
      dsimp only at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      exact fin (Pole.cel src :: ((flattenNeed (Need.both r' hh t)).filter (· != src)).map fun x => Pole.imm (A 0) x)
        src g2 h2 h4 (crashOps_rd src _).1 (crashOps_rd src _).2

end Formalization.SkaModel.Total

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 2. `FrontW` of the gate and of the walk -/

/-- **`FrontW` of the gate of `+collapse-lazy-atom` at an entry at a block** whose need does not name `r`: (READ)
/ (COVER) from the model (`collapseGate_frontV`), the rest from the law of the gate (`collapse_gate`). -/
theorem collapseGate_fw (N r o n : Nat) {oL : Nat} {sur : Sure LS} {g g' : Gen TM} (so : TM SoftCall)
    (sp : TM SoftPart) (h : collapseGate r o oL sur g = some ((), g'))
    (hJ : r < g.re ∧ HoonMap.get g.cond r = none) (hw : WalkPre N g [⟨oL, sur, A n, whole⟩])
    (hr : r ∉ flattenNeed sur.ned) :
    Total.FrontW (· = r) (Total.FrC oL sur) (fun _ _ => False) ⟨g, so, sp⟩ ⟨g', so, sp⟩ := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨⟨K, w⟩, _⟩ := collapse_gate (libS := Formalization.SkaModel.Comp.libRow) N r o n oL sur g g' h hJ hw hr
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨oL, sur, A n, whole⟩ : Req)] := fun x hx => by
    simp [regsOf, hx]
  exact Total.FrontW.ofWk so sp w
    (Total.collapseGate_frontV so sp h hw.drop hJ.2 hJ.1 hnd
      (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re) (Or.inl hr))
    (Total.FrontAt.ofWk1 w so sp)

/-- **`FrontW` of the gate of `+collapse-lazy-atom` at an entry at a soft label** that has no block (the text of
the gate of `+kern` there, `kernGateS_soft_fw` of `RunKernSoft.lean`, with the bound `N` of the walk free): no
op, at most one record at the call of the label, whose source is a new proxy of `r`. -/
theorem collapseGateS_soft_fw (N r o oL : Nat) (v : Noun) (sur : Sure LS) (s s' : GenSf TM) (p : SoftPart)
    (h : collapseGateS r o oL sur s = some ((), s')) (hp : HoonMap.get s.sofp oL = some p)
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g [⟨oL, sur, v, whole⟩])
    (hlab : HoonMap.get s.g.blocks oL = none) :
    Total.FrontW (· = r) (Total.FrC oL sur) (Total.FrD s.sofp oL sur) s s' ∧ Total.FrontSrc (· = r) s s' := by
  have hNre := hw.re
  unfold collapseGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp oL, s) = some (sof, s1) := h0
  rw [hp] at h0'
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  obtain ⟨hlook, hs2⟩ := softLookA_some hl
  rw [hs2] at h
  obtain ⟨⟨ned', lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨oL, sur, v, whole⟩ : Req)] := fun x hx => by simp [regsOf, hx]
  obtain ⟨hg1, hre1, hndn, hreg', _⟩ := sureRequireLook_sem sur s.g g1 ned' lop h3' hnd
    (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
  obtain ⟨_, hcov, _, hl0⟩ := Total.sureRequireLook_rd h3'
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have hb1 : g1.blocks = s.g.blocks := by rw [hg1]
  have hCn : ∀ x b ρ, HoonMap.get s.g.blocks x = some b → Total.FrC oL sur x ρ → ρ = r := fun x b ρ hb hc => by
    rw [hc.1, hlab] at hb; cases hb
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    obtain rfl := softEnd_some h
    have hlop := hl0 hne
    subst hlop
    have hs0 : ∀ c, HoonMap.get s.soft c =
        (HoonMap.get s.soft c).map fun e => { e with req := (fun _ => []) c ++ e.req } := fun c => by
      cases HoonMap.get s.soft c <;> rfl
    refine ⟨Total.FrontW.ofRecs (fun _ => []) hb1 hs0 hre1 (fun k _ => ?_)
      (fun _ y hy => absurd hy (by simp)) hCn (fun c ρ hd => ?_) (fun _ y hy => absurd hy (by simp))
      (fun _ y hy => absurd hy (by simp)) (fun _ y hy => absurd hy (by simp)),
      Total.FrontSrc.ofRecs (fun _ => []) hs0 (fun _ y hy => absurd hy (by simp))⟩
    · show HoonMap.get g1.cond k = _; rw [hc1]
    · obtain ⟨_, _, _, hρ⟩ := hd
      rcases hcov ρ hρ with h' | h'
      · rw [hne] at h'; simp [flattenNeed] at h'
      · simp [opDsts] at h'
  · rw [if_neg hne] at h
    by_cases hl1 : lop ≠ []
    · rw [if_pos hl1] at h
      have h2 : (Option.none : Option (Unit × GenSf TM)) = some ((), s') := h
      cases h2
    have hlop : lop = [] := Classical.not_not.1 hl1
    subst hlop
    rw [if_neg (fun hh => hh rfl)] at h
    obtain ⟨src, s4, h4, h⟩ := bind_some h
    obtain ⟨g2, h4', rfl⟩ := liftS_some h4
    obtain ⟨tag, htag, rfl, rfl⟩ := proxy_some h4' hd1
    obtain ⟨u2, s5, h5, h⟩ := bind_some h
    obtain ⟨p', node', pre', c, hp', hrel, hc, rfl⟩ := softAsk_some h5 hd1
    have hp'' : HoonMap.get s.sofp oL = some p' := hp'
    rw [hp] at hp''
    cases hp''
    have hc' : HoonMap.get s.soft p.o = some c := hc
    obtain rfl := softEnd_some h
    have hregn : ∀ y ∈ flattenNeed ned', y < g1.re := by
      intro y hy
      rcases hreg' y hy with h' | h'
      · have := hw.lt y (hin y h'); have := hw.re; omega
      · exact h'.2
    have hnpn : ∀ y ∈ flattenNeed ned', HoonMap.get s.g.cond y = none := by
      intro y hy
      rcases hreg' y hy with h' | h'
      · exact hw.nc y (hin y h')
      · cases hk : HoonMap.get s.g.cond y with
        | none => rfl
        | some e => have := hw.ck y e hk; omega
    have hR : ∀ {c0 : Nat} {y : Nat × Need × Nat × Nat},
        y ∈ (fun x => if x = p.o then [(g1.re, ned', node', pre')] else []) c0 →
        c0 = p.o ∧ y = (g1.re, ned', node', pre') := by
      intro c0 y hy
      have hy' : y ∈ (if c0 = p.o then [(g1.re, ned', node', pre')] else []) := hy
      by_cases ho : c0 = p.o
      · rw [if_pos ho] at hy'; exact ⟨ho, List.mem_singleton.1 hy'⟩
      · rw [if_neg ho] at hy'; cases hy'
    have hs0 : ∀ c0, HoonMap.get (HoonMap.put s.soft p.o { c with req := (g1.re, ned', node', pre') :: c.req }) c0 =
        (HoonMap.get s.soft c0).map fun e =>
          { e with req := (fun x => if x = p.o then [(g1.re, ned', node', pre')] else []) c0 ++ e.req } := by
      intro c0
      rw [HoonMap.get_put]
      by_cases ho : c0 = p.o
      · subst ho
        rw [if_pos rfl, hc']
        simp
      · rw [if_neg ho]
        simp only [if_neg ho]
        cases HoonMap.get s.soft c0 <;> rfl
    have hsrc0 : ∀ c0, ∀ y ∈ (fun x => if x = p.o then [(g1.re, ned', node', pre')] else []) c0,
        unproxy (HoonMap.put g1.cond g1.re (r, tag)) y.1 = r := by
      intro c0 y hy
      obtain ⟨_, ey⟩ := hR hy
      rw [ey]
      exact unproxy_put_self _ _ _ _
    refine ⟨Total.FrontW.ofRecs (fun x => if x = p.o then [(g1.re, ned', node', pre')] else []) hb1
      hs0 (Nat.le_succ_of_le hre1) (fun k hk => ?_) hsrc0 hCn (fun c0 ρ hd => ?_)
      (fun c0 y hy ρ hρ => ?_) (fun c0 y hy => ?_) (fun c0 y hy ρ hρ => ?_),
      Total.FrontSrc.ofRecs (fun x => if x = p.o then [(g1.re, ned', node', pre')] else []) hs0 hsrc0⟩
    · show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = _
      rw [HoonMap.get_put, if_neg (by omega), hc1]
    · obtain ⟨p0, hp0, hpo, hρ⟩ := hd
      rw [hp] at hp0
      have e0 : p0 = p := (Option.some.inj hp0).symm
      rw [e0] at hpo
      rcases hcov ρ hρ with h' | h'
      · refine Or.inr ⟨(g1.re, ned', node', pre'), ?_, h'⟩
        show _ ∈ (if c0 = p.o then [(g1.re, ned', node', pre')] else [])
        rw [if_pos hpo.symm]; exact List.mem_singleton.2 rfl
      · simp [opDsts] at h'
    · obtain ⟨ho, ey⟩ := hR hy
      rw [ey] at hρ
      rcases hreg' ρ hρ with h' | h'
      · exact Or.inr ⟨p, hp, ho.symm, h'⟩
      · exact Or.inl h'.1
    · obtain ⟨_, ey⟩ := hR hy
      rw [ey]
      exact ⟨Nat.lt_succ_self _, fun ρ hρ => Nat.lt_succ_of_lt (hregn ρ hρ)⟩
    · obtain ⟨_, ey⟩ := hR hy
      rw [ey] at hρ
      show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) ρ = none
      rw [HoonMap.get_put, if_neg (Nat.ne_of_lt (hregn ρ hρ)), hc1]
      exact hnpn ρ hρ

/-- **`FrontW` of the gate of `+collapse-lazy-atom` at one entry** whose need does not name `r`, at a block or at
a soft label that has no block. -/
theorem collapseGateS_fw (N r o n : Nat) (oL : Nat) (sur : Sure LS) (s s' : GenSf TM)
    (h : collapseGateS r o oL sur s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g [⟨oL, sur, A n, whole⟩]) (hr : r ∉ flattenNeed sur.ned)
    (hlab : ∀ p, HoonMap.get s.sofp oL = some p → HoonMap.get s.g.blocks oL = none) :
    Total.FrontW (· = r) (Total.FrC oL sur) (Total.FrD s.sofp oL sur) s s' ∧ Total.FrontSrc (· = r) s s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  rcases hp : HoonMap.get s.sofp oL with _ | p
  · obtain ⟨h1, h2, hk⟩ := twin_collapseGate (D := fun x => x = oL) r o oL sur rfl s () s' h
      (fun x hx => by rw [hx]; exact hp)
    have es : s' = ⟨s'.g, s.soft, s.sofp⟩ := by
      cases s'; simp only at h1 h2; subst h1; subst h2; rfl
    have fw := collapseGate_fw N r o n s.soft s.sofp hk hJ hw hr
    rw [es]
    exact ⟨fw.congr (fun x ρ => Iff.rfl)
      (fun c ρ => ⟨fun ⟨p, hp', _⟩ => (by rw [hp] at hp'; cases hp'), False.elim⟩),
      Total.FrontSrc.same _ rfl⟩
  · exact collapseGateS_soft_fw N r o oL (A n) sur s s' p h hp hJ hw (hlab p hp)

/-- The invariant of the walk of `+collapse-lazy-atom` for the view facts: what the gate asks at each entry still
to walk. -/
def CollFwI (N r : Nat) (es : List (LazyEnt LS)) (s : GenSf TM) : Prop :=
  (r < s.g.re ∧ HoonMap.get s.g.cond r = none) ∧
  WalkPre N s.g (es.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) ∧
  (∀ e ∈ es, r ∉ flattenNeed e.sure.ned) ∧
  ∀ x p, HoonMap.get s.sofp x = some p → HoonMap.get s.g.blocks x = none

/-- One step of the walk of `+collapse-lazy-atom`: the invariant, `FrontW` of the entry, the sources of its
records, and the soft labels (only the label of the entry may be retired). -/
theorem collapseGateS_stepFw (N r o : Nat) (e : LazyEnt LS) (rest : List (LazyEnt LS)) (s s1 : GenSf TM)
    (hI : CollFwI N r (e :: rest) s) (h1 : collapseGateS r o e.o e.sure s = some ((), s1)) :
    CollFwI N r rest s1 ∧ Total.FrontW (· = r) (Total.FrC e.o e.sure) (Total.FrD s.sofp e.o e.sure) s s1 ∧
      Total.FrontSrc (· = r) s s1 ∧
      ∀ x, x ≠ e.o → HoonMap.get s1.sofp x = HoonMap.get s.sofp x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨hJ0, hw0, hr0, hlab0⟩ := hI
  have hw1 : WalkPre N s.g ([(⟨e.o, e.sure, A 0, whole⟩ : Req)] ++
      rest.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) := hw0
  obtain ⟨⟨K1, R1, w1, _, _⟩, hJ1⟩ := collapse_gateS (libS := Formalization.SkaModel.Comp.libRow) N r o 0 e.o
    e.sure s s1 h1 hJ0 hw1.left (hr0 e List.mem_cons_self)
  obtain ⟨fw1, fs1⟩ := collapseGateS_fw N r o 0 e.o e.sure s s1 h1 hJ0 hw1.left (hr0 e List.mem_cons_self)
    (fun p hp => hlab0 _ p hp)
  have hold : ∀ x p, HoonMap.get s1.sofp x = some p → HoonMap.get s.sofp x = some p := fun x p hp => by
    rw [w1.sofp] at hp
    split at hp
    · cases hp
    · exact hp
  refine ⟨⟨hJ1, hw1.nextS w1, fun e' he' => hr0 e' (List.mem_cons_of_mem _ he'),
    fun x p hp => fw1.fv.new x (hlab0 x p (hold x p hp))⟩, fw1, fs1, fun x hx => ?_⟩
  rw [w1.sofp, if_neg (by simpa using hx)]

/-- **`FrontW` of `+walk-lazy` with the gate of `+collapse-lazy-atom`** over `[[%this r] lok]` at the block `o`
and the entries, at blocks or at soft labels, no two at one: the sources are the register `r`; the requests are
`r` at `o` and the entries at their blocks, and at a call the entries at its soft labels; the source of every
record filed is `r` through the proxies. -/
theorem collapseWalkS_fw (N r o : Nat) (lok : LS) (ents : List (LazyEnt LS)) (s s' : GenSf TM)
    (h : walkLazyS (collapseGateS r o) o ⟨⟨Need.this r, lok⟩, ents⟩ s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g (about (A 0) o ⟨⟨Need.this r, lok⟩, ents⟩ whole))
    (hkeys : KeysOK ⟨⟨Need.this r, lok⟩, ents⟩) (hno : HoonMap.get s.sofp o = none)
    (hlab : ∀ x p, HoonMap.get s.sofp x = some p → HoonMap.get s.g.blocks x = none) :
    Total.FrontW (· = r) (Total.FrCL o ⟨⟨Need.this r, lok⟩, ents⟩) (Total.FrDs s.sofp ents) s s' ∧
      Total.FrontSrc (· = r) s s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  unfold walkLazyS at h
  obtain ⟨u, s1, h1, h2⟩ := bind_some h
  have hw' : WalkPre N s.g ([(⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩ : Req)] ++
      ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hw
  obtain ⟨e1, e2, hk⟩ := twin_collapseGate (D := fun x => x = o) r o o ⟨Need.this r, lok⟩ rfl s () s1 h1
    (fun x hx => by rw [hx]; exact hno)
  obtain ⟨⟨K1, wk, _, _⟩, hJ1⟩ := collapse_gate_head (libS := Formalization.SkaModel.Comp.libRow) N r o 0 lok
    s.g s1.g hk hJ hw'.left
  have es : s1 = ⟨s1.g, s.soft, s.sofp⟩ := by
    cases s1; simp only at e1 e2; subst e1; subst e2; rfl
  have w1 : WkS N (fun a => read r a = some (A 0)) (fun x => x ≠ o) s s1
      [⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩] K1 (fun _ => []) := by
    rw [es]
    exact WkS.of_wk wk (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hno)
  have fw0 := (Total.FrontW.ofWk s.soft s.sofp wk
    (Total.collapseGate_frontV s.soft s.sofp hk hw'.drop hJ.2 hJ.1 (by simp [flattenNeed])
      (fun x hx => by
        have e : x = r := by simpa [flattenNeed] using hx
        rw [e]; exact hJ.1) (Or.inr rfl))
    (Total.FrontAt.ofWk1 wk s.soft s.sofp)).congr (C' := Total.FrC o ⟨Need.this r, lok⟩)
      (D' := Total.FrD s.sofp o ⟨Need.this r, lok⟩) (fun x ρ => Iff.rfl)
      (fun c ρ => ⟨fun ⟨p, hp', _⟩ => (by rw [hno] at hp'; cases hp'), False.elim⟩)
  have fw1 : Total.FrontW (· = r) (Total.FrC o ⟨Need.this r, lok⟩) (Total.FrD s.sofp o ⟨Need.this r, lok⟩) s s1 := by
    rw [es]; exact fw0
  have hsp1 : s1.sofp = s.sofp := by rw [es]
  have hso1 : s1.soft = s.soft := by rw [es]
  have fs1 : Total.FrontSrc (· = r) s s1 := Total.FrontSrc.same _ hso1
  have hk' : (ents.map (·.o)).Nodup := by
    have hk0 : ((ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
    rw [List.map_map] at hk0; exact hk0
  have hrE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned := fun e he =>
    hw'.apart _ (List.mem_singleton.2 rfl) ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map_of_mem he) r
      (by simp [flattenNeed])
  have hI1 : CollFwI N r ents s1 :=
    ⟨hJ1, hw'.nextS w1, hrE, fun x p hp => fw1.fv.new x (hlab x p (by rw [← hsp1]; exact hp))⟩
  obtain ⟨_, fw2, fs2⟩ := Total.walkEntsS_fw (S := (· = r)) (T := (· = r)) (CollFwI N r)
    (fun e rest s s1 hI h1 => collapseGateS_stepFw N r o e rest s s1 hI h1) ents s1 s' h2 hI1 hk'
  refine ⟨(fw1.append fw2).congr (fun x ρ => Iff.rfl) (fun c ρ => ?_), Total.FrontSrc.append fw1 fw2 fs1 fs2⟩
  constructor
  · rintro ⟨e, he, p, hp, hc, hρ⟩
    exact Or.inr ⟨e, he, p, by rw [hsp1]; exact hp, hc, hρ⟩
  · rintro (⟨p, hp, _⟩ | ⟨e, he, p, hp, hc, hρ⟩)
    · rw [hno] at hp; cases hp
    · exact ⟨e, he, p, by rw [← hsp1]; exact hp, hc, hρ⟩

end Formalization.SkaModel.RunSpec

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Lazy

/-! ## 3. For the consumers: the walk hands back an OLD register, the head puts ops in front of the target -/

/-- **A register that no block of the view defines**: no block of the state defines a register that stands for
it, no entry of the view names it, and no register of the need of a recorded request stands for it.  (The
twin of `viewE_defs_lt` of `RunVwSix.lean` for a register below `re-gen`.) -/
theorem viewE_defs_noDef {ents : List (LazyEnt LS)} {s : GenSf TM} {r : Nat}
    (hB : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ d ∈ b.par ++ blockDefs b, unproxy s.g.cond d ≠ r)
    (hR : ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
      unproxy s.g.cond z ≠ r)
    (hE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned) {k : Nat} {b : Blob}
    (hb : viewE ents s k = some b) : r ∉ blockDefs b := by
  intro hr
  by_cases hk : k = 0
  · rw [hk, viewE_zero] at hb; cases hb
  · rw [viewE_ne ents s hk] at hb
    cases hraw : HoonMap.get s.g.blocks k with
    | none => rw [hraw] at hb; cases hb
    | some b0 =>
      rw [hraw] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      simp only [blockDefs, List.mem_append, List.filterMap_append, fillOps_dst] at hr
      rcases hr with h | (h | h) | h
      · obtain ⟨x, hx, e⟩ := List.mem_map.1 h
        exact hB k b0 hraw x (List.mem_append_left _ hx) e
      · obtain ⟨e, he, _, _, hx⟩ := mem_entOwnL.1 h
        exact hE e he hx
      · obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 h
        obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
        have hren : aliasDst (renPole (unproxy s.g.cond) p0) = (aliasDst p0).map (unproxy s.g.cond) := by
          cases p0 <;> rfl
        rw [hren] at hd
        cases hd0 : aliasDst p0 with
        | none => rw [hd0] at hd; cases hd
        | some d =>
          rw [hd0] at hd
          have e : unproxy s.g.cond d = r := Option.some.inj hd
          rcases List.mem_append.1 hp0 with h1 | h1
          · refine hB k b0 hraw d (List.mem_append_right _ ?_) e
            simp only [blockDefs, List.mem_append]
            exact Or.inr (List.mem_filterMap.2 ⟨p0, h1, hd0⟩)
          · rw [reqOps_eq] at h1
            rcases List.mem_append.1 h1 with h1 | h1
            · obtain ⟨c, e0, y, _, _, _, rfl⟩ := mem_vwCels.1 h1
              cases hd0
            · obtain ⟨c, e0, y, z, hc, _, hy, hz, rfl⟩ := mem_vwFills.1 h1
              have ez : z = d := Option.some.inj hd0
              rw [← ez] at e
              exact hR c e0 hc y hy z hz e
      · obtain ⟨e, he, _, hx⟩ := mem_entSoftL.1 h
        exact hE e he hx

/-- **`hsrD` of the consumer `VwG.ofFront` for a register `r` of the goal's side that nothing writes** (the
walk of `+collapse-lazy-atom` hands back `[r]` toward `[r]`): an entry in flight names no register of the
side, so no block of the view defines `r`. -/
theorem hsrD_noDef {s : GenSf TM} {ents : List (LazyEnt LS)} {gs : List Nat} {r : Nat} (hrg : r ∈ gs)
    (hB : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ d ∈ b.par ++ blockDefs b, unproxy s.g.cond d ≠ r)
    (hR : ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1,
      unproxy s.g.cond z ≠ r)
    (hE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned) :
    ∀ F, FlightOK s F → (∀ e ∈ F, ∀ ρ ∈ flattenNeed e.sure.ned, ρ < s.g.re ∧ ρ ∉ sideRegs ents gs) →
      ∀ r' ∈ [r], ∀ c, (HoonMap.get s.soft c).isSome = true → ¬ DefB (viewE (ents ++ F) s) c r' := by
  intro F _ hFr r' hr' c _ hd
  rw [List.mem_singleton.1 hr'] at hd
  obtain ⟨z, bz, _, hz, hd⟩ := hd
  exact viewE_defs_noDef hB hR (fun e he => (List.mem_append.1 he).elim (hE e)
    (fun h hm => (hFr e h r hm).2 (mem_sideRegs.2 (Or.inl hrg)))) hz hd

/-- **`FrontK` of a walk** (`WkS` of `RunSoftWalk.lean`) toward the one register `r`: no op that the walk puts
in front of a block and no record that it files defines `r`, and the source of every record is `r`. -/
theorem FrontK.ofWkS {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} {r : Nat} (hwk : WkS N P Q s s' L K R)
    (hNr : ∀ x, ∀ p ∈ K x, aliasDst p ≠ some r) (hRr : ∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1)
    (fs : FrontSrc (· = r) s s') : FrontK [r] s s' := by
  refine ⟨fun x b K' hb hb' d hd hm => ?_, fun c e R' he he' y hy ρ hρ hm => ?_,
    fun c e R' he he' y hy => List.mem_singleton.2 (fs c e R' he he' y hy)⟩
  · have h1 := hwk.prep.blocks x
    rw [hb] at h1
    have h1' : HoonMap.get s'.g.blocks x = some ⟨b.par, K x ++ b.body, b.fin⟩ := h1
    rw [hb'] at h1'
    have e : K' ++ b.body = K x ++ b.body := congrArg Blob.body (Option.some.inj h1')
    have e' : K' = K x := List.append_cancel_right e
    obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
    rw [e'] at hp
    exact hNr x p hp (by rw [hpd, List.mem_singleton.1 hm])
  · have h1 := hwk.soft c
    rw [he, he'] at h1
    simp only [Option.map_some, Option.some.injEq] at h1
    have e0 : R' ++ e.req = R c ++ e.req := congrArg SoftCall.req h1
    have e' : R' = R c := List.append_cancel_right e0
    rw [e'] at hy
    exact hRr c y hy (by rw [← List.mem_singleton.1 hm]; exact hρ)

/-- **The ops of the looks of a sure need** (`+sure-require-look`) as the ops of one front (`OpsV` of
`RunVwSplit.lean`), against the registers of the need handed back. -/
theorem sureRequireLook_opsV {sur : Sure LS} {g g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h : sureRequireLook sur g = some ((ned', lop), g')) (hnd : (flattenNeed sur.ned).Nodup)
    (hlt : ∀ x ∈ flattenNeed sur.ned, x < g.re) :
    OpsV g.re (flattenNeed sur.ned) (flattenNeed ned') lop := by
  obtain ⟨hrd, hcov, _, _⟩ := sureRequireLook_rd h
  obtain ⟨_, _, _, hn, hp, _⟩ := sureRequireLook_sem sur g g' ned' lop h hnd hlt
  exact ⟨hrd, hcov, fun p hp' z hz => (hp p hp' z hz).imp id (fun h => h.1),
    fun ρ hρ => (hn ρ hρ).imp id (fun h => h.1)⟩

/-- **The ops of `+lax-whole` behind its `mov`** (the head `%lax` of `+collapse-lazy-atom`, Hoon line 6035: the
register `r` of the need is handed back itself, so the `mov` is dropped) as the ops of one front: the guard and
the parts are filled, nothing is read, `r` is handed back. -/
theorem laxTail_opsV (N g r : Nat) (h t : Need) :
    OpsV N (flattenNeed (Need.lax g r h t)) [r] (laxWholeOps r g r h t).tail := by
  have eK : (laxWholeOps r g r h t).tail =
      (g :: (flattenNeed h ++ flattenNeed t)).map fun x => Pole.imm (A 0) x := rfl
  have eD : ((laxWholeOps r g r h t).tail).filterMap aliasDst = g :: (flattenNeed h ++ flattenNeed t) := by
    rw [eK]; exact opDsts_imms (fun _ => A 0) _
  refine ⟨RdOps.of_noReads fun op hop => ?_, fun ρ hρ => ?_, fun p hp z hz => ?_, fun ρ hρ => ?_⟩
  · rw [eK] at hop
    obtain ⟨x, _, rfl⟩ := List.mem_map.1 hop
    exact rdImm _ _
  · rw [eD]
    simp only [flattenNeed, List.mem_cons] at hρ
    rcases hρ with e | e | hρ
    · exact Or.inr (List.mem_cons.2 (Or.inl e))
    · exact Or.inl (List.mem_singleton.2 e)
    · exact Or.inr (List.mem_cons_of_mem _ hρ)
  · rcases regs_laxWhole r g r h t p (List.mem_of_mem_tail hp) z hz with e | h'
    · exact Or.inl (by rw [e]; simp [flattenNeed])
    · exact Or.inl h'
  · exact Or.inl (by rw [List.mem_singleton.1 hρ]; simp [flattenNeed])

/-! ## 4. The two consumers at a target that is kept (run six, 2026-12-24)

`VwG.ofFront` and `VwG.ofFront2` take the clause "the bond of a record whose source is a sure register of the
side does not reach the target" as a binder over all flights (`hsrcG`), and `VwG.ofFront2` pays the new half of
the source clause by "nothing jumps to the target".  At `+collapse-lazy-atom` the target is the goal's OLD
target, which may be jumped to, and the clause is the side's own (SRC-NS) before the step.  So here are the two
consumers with those binders read off the side before: no binder is added, three go away. -/

/-- **The second consumer at a kept target** (`VwG.ofFront2` without `hsrcG`, `hnj`, `hso`, `hsp`): the step
keeps the calls, the labels, the proxies and the jumps, so (SRC-NS) and the clause of the entries' bonds behind
are those before; a sure register handed back is new (no source is) or a sure register of the side before. -/
theorem VwG.ofFront2K {s s' : GenSf TM} {Ea Eb : List (LazyEnt LS)} {o : Nat} {ga gb : List Nat}
    (hF : FrontE Ea Eb o ga gb s s')
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hargs : ∀ k b, HoonMap.get s.g.blocks k = some b →
      ∀ j ∈ getJmps (renFin (unproxy s.g.cond) b.fin), ∀ r, some r ∈ j.args → r < s.g.re)
    (hsrcOld : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 < s.g.re) :
    VwG s s' Ea o ga Eb o gb := by
  have hargsV : ∀ F y b j r, viewE (Ea ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      r < s.g.re := by
    intro F y b j r hb hj hr
    by_cases hy : y = 0
    · rw [hy, viewE_zero] at hb; cases hb
    · rw [viewE_ne _ _ hy] at hb
      cases hraw : HoonMap.get s.g.blocks y with
      | none => rw [hraw] at hb; cases hb
      | some b0 =>
        rw [hraw] at hb
        have eb := Option.some.inj hb
        subst eb
        exact hargs y b0 hraw j hj r hr
  refine ⟨fun F _ _ => LiveRel.ofFront2 hF hnl,
    fun F X _ _ _ _ hND hNS => argOfFront2 hF hnl (hargsV F) hND hNS, fun F X hFo _ _ _ h0 => ?_⟩
  have key := defsOfFront2 (F := F) hF hnl
  have hg0 : ∀ c, GFrom (viewE (Eb ++ F) s') c o → GFrom (viewE (Ea ++ F) s) c o := fun c hg =>
    gFrom_congr (fun k bk hk => by
      obtain ⟨b0, h1, h2, _⟩ := key k bk hk
      exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  refine ⟨⟨srcOfFront2 hF hnl hsrcOld
      (fun c e y hc hy hga hg => h0.2.1 c e hc y hy hg (List.mem_append_left _ hga)) h0.1.1,
    srcApOfFront2 hF h0.1.2⟩, ?_, ?_⟩
  · intro c e hc q hq hg hm
    rw [hF.soft] at hc
    rw [hF.cond] at hm
    rcases List.mem_append.1 hm with h | h
    · rcases hF.sure _ h with h1 | h1
      · have := hsrcOld c e q hc hq; omega
      · exact h0.2.1 c e hc q hq (hg0 c hg) (List.mem_append_left _ h1)
    · exact h0.2.1 c e hc q hq (hg0 c hg) (List.mem_append_right _ h)
  · intro e he p hp hg
    rw [hF.sofp] at hp
    exact h0.2.2 e ((hF.softE e (by rw [hp]; rfl)).1 he) p hp (hg0 _ hg)

/-- **The consumer of a gate at a kept target** (`VwG.ofFront` with its three binders of the source clause
read off the side before).  `hsrcG` is (SRC-NS) before.  `hsrD` may use (REQ-NP) of the state before (the
conjunct of (SRC-AP)).  The new half behind: an old record keeps its source and its bond reaches the target
behind only if it did before; a new record is at the call of a soft label of an entry of the side (`hnew`), whose
bond does not reach the target (the clause of the entries' bonds before). -/
theorem VwG.ofFrontK {s s' : GenSf TM} {ents : List (LazyEnt LS)} {o : Nat} {gs sr : List Nat}
    (hF : FrontV (· ∈ sr)
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hA : FrontAt
      (fun x ρ => (x = o ∧ ρ ∈ gs) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (fun c ρ => ∃ e ∈ ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ p.o = c ∧ ρ ∈ flattenNeed e.sure.ned)
      s s')
    (hsn : ∀ c, HoonMap.get s.soft c = none → HoonMap.get s'.soft c = none)
    (hu : ∀ k b, HoonMap.get s.g.blocks k = some b →
      (∀ x ∈ b.par, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      (∀ p ∈ b.body ++ reqOps s.soft k, ∀ x ∈ Opt.poleRegs p, unproxy s'.g.cond x = unproxy s.g.cond x) ∧
      ∀ x ∈ Opt.finRegs b.fin, unproxy s'.g.cond x = unproxy s.g.cond x)
    (hnpK : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, unproxy s'.g.cond d = d)
    (hnpR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, unproxy s'.g.cond ρ = ρ)
    (hnl : ∀ k b, HoonMap.get s.g.blocks k = some b → HoonMap.get s.sofp k = none)
    (hnd : ∀ x b K, HoonMap.get s.g.blocks x = some b →
      HoonMap.get s'.g.blocks x = some ⟨b.par, K ++ b.body, b.fin⟩ →
      ∀ d ∈ K.filterMap aliasDst, d ∉ sr)
    (hndR : ∀ c e R, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } →
      ∀ y ∈ R, ∀ ρ ∈ flattenNeed y.2.1, ρ ∉ sr)
    (hhome : ∀ F, FlightOK s F → FlightApart s ⟨Sure.bunt, ents⟩ F →
      ∀ e ∈ F, softHome s' e.o = softHome s e.o)
    (hargs : ∀ k b, HoonMap.get s.g.blocks k = some b →
      ∀ j ∈ getJmps (renFin (unproxy s.g.cond) b.fin), ∀ r, some r ∈ j.args → r < s.g.re)
    (hsr : ∀ r ∈ sr, s.g.re ≤ r ∨ r ∈ gs)
    (hsrcU : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req →
      unproxy s'.g.cond y.1 = unproxy s.g.cond y.1)
    (hsrcOld : ∀ c e y, HoonMap.get s.soft c = some e → y ∈ e.req → unproxy s.g.cond y.1 < s.g.re)
    (hsrD : ∀ F, FlightOK s F →
      (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < s.g.re ∧ r ∉ sideRegs ents gs) → ReqNP s →
      ∀ r ∈ sr, ∀ c, (HoonMap.get s.soft c).isSome = true → ¬ DefB (viewE (ents ++ F) s) c r)
    (hmede : ∀ F, FlightOK s F → ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      unproxy s'.g.cond y.1 ∉ sr → ¬ DefB (viewE F s') c (unproxy s'.g.cond y.1))
    (hnew : ∀ c e R y, HoonMap.get s.soft c = some e →
      HoonMap.get s'.soft c = some { e with req := R ++ e.req } → y ∈ R →
      ∃ e' ∈ ents, ∃ p, HoonMap.get s.sofp e'.o = some p ∧ p.o = c)
    (hRq : ReqNP s → ReqNP s') :
    VwG s s' ents o gs [] o sr := by
  have hargsV : ∀ F y b j r, viewE (ents ++ F) s y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      r < s.g.re := by
    intro F y b j r hb hj hr
    by_cases hy : y = 0
    · rw [hy, viewE_zero] at hb; cases hb
    · rw [viewE_ne _ _ hy] at hb
      cases hraw : HoonMap.get s.g.blocks y with
      | none => rw [hraw] at hb; cases hb
      | some b0 =>
        rw [hraw] at hb
        have eb := Option.some.inj hb
        subst eb
        exact hargs y b0 hraw j hj r hr
  refine ⟨fun F hFo hFa => LiveRel.ofFront hF hsn hu hnpK hnpR (hhome F hFo hFa),
    fun F X hFo hFa hFr hX hND hNS =>
      argOfFront hF hA hsn hu hnpK hnpR (hhome F hFo hFa) hnl (hargsV F) hsr hND hNS,
    fun F X hFo hFa hFr hX h0 => ?_⟩
  have key := defsOfFront hF hA hsn hu hnpK hnpR (hhome F hFo hFa) hnl hnd hndR
  have hg0 : ∀ c, GFrom (viewE F s') c o → GFrom (viewE (ents ++ F) s) c o := fun c hg =>
    gFrom_congr (fun k bk hk => by
      obtain ⟨b0, h1, h2, _⟩ := key k bk hk
      exact ⟨b0, h1, fun j hj => ⟨j, h2 j hj, rfl⟩⟩) hg
  refine ⟨⟨srcOfFront hF hA hsn hu hnpK hnpR (hhome F hFo hFa) hnl hnd hndR hsrcU hsrcOld
      (fun c e y hc hy hgs _ hg => h0.2.1 c e hc y hy hg (List.mem_append_left _ hgs))
      (hsrD F hFo hFr h0.1.2.2) (hmede F hFo) h0.1.1,
    srcApOfFront hF hA hsn hnpK (hhome F hFo hFa) hsr hsrcU hFr h0.1.2 hRq⟩, ?_, EntFar.nil _ _ _⟩
  intro c c' hc' q hq hg hm
  cases hs : HoonMap.get s.soft c with
  | none => rw [hsn c hs] at hc'; cases hc'
  | some e =>
    obtain ⟨R, hR, _, _⟩ := hF.req c e hs
    rw [hR] at hc'
    cases hc'
    have hq' : q ∈ R ++ e.req := hq
    rcases List.mem_append.1 hq' with hq1 | hq1
    · obtain ⟨e', he', p, hp, hpc⟩ := hnew c e R q hs hR hq1
      exact h0.2.2 e' he' p hp (by rw [hpc]; exact hg0 c hg)
    · rw [hsrcU c e q hs hq1] at hm
      rcases List.mem_append.1 hm with h | h
      · rcases hsr _ h with h1 | h1
        · have := hsrcOld c e q hs hq1; omega
        · exact h0.2.1 c e hs q hq1 (hg0 c hg) (List.mem_append_left _ h1)
      · exact h0.2.1 c e hs q hq1 (hg0 c hg) (List.mem_append_right _ h)

/-- **The view of the walk of `+collapse-lazy-atom`** over `[[%this r] lok]` at the block `o` and the entries,
toward the one register `r`, which nothing of the state writes (`r` may be an OLD register: the goal's sure
register at the heads `%this` and `%lax`): the side `[r]` at `o` with the entries before, `[r]` at `o` with no
entry behind.  `VwG.ofFrontK` on `collapseWalkS_fw`, `FrontK.ofWkS`, `hsrD_noDef` with (REQ-NP). -/
theorem collapseWalk_vw {N r o : Nat} {lok : LS} {ents : List (LazyEnt LS)} {s s' : GenSf TM}
    {P : Regs → Prop} {K : Nat → List Pole} {R : Nat → List Rec} (hok : StOK s)
    (h : walkLazyS (collapseGateS r o) o ⟨⟨Need.this r, lok⟩, ents⟩ s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g (about (A 0) o ⟨⟨Need.this r, lok⟩, ents⟩ whole))
    (hkeys : KeysOK ⟨⟨Need.this r, lok⟩, ents⟩) (hno : HoonMap.get s.sofp o = none)
    (hwk : WkS N P (fun x => x ≠ o) s s' (about (A 0) o ⟨⟨Need.this r, lok⟩, ents⟩ whole) K R)
    (hNr : ∀ x, ∀ p ∈ K x, aliasDst p ≠ some r) (hRr : ∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1)
    (hnd : NoDef s r) (hE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned) :
    VwG s s' ents o [r] [] o [r] := by
  obtain ⟨fw0, fs⟩ := collapseWalkS_fw N r o lok ents s s' h hJ hw hkeys hno
    (fun x p hp => (hok.soft.lab x p hp).2)
  have fw : FrontW (· ∈ [r])
      (fun x ρ => (x = o ∧ ρ ∈ [r]) ∨ ∃ e ∈ ents, e.o = x ∧ ρ ∈ flattenNeed e.sure.ned)
      (FrDs s.sofp ents) s s' := fw0.monoS (fun ρ hρ => List.mem_singleton.2 hρ)
  have fk : FrontK [r] s s' := FrontK.ofWkS hwk hNr hRr fs
  have hLo : ∀ q ∈ about (A 0) o (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole,
      q.o = o ∨ ∃ e ∈ ents, e.o = q.o := by
    intro q hq
    rw [about_eq] at hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Or.inl rfl
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact Or.inr ⟨e, he, rfl⟩
  have hsp : ∀ l, HoonMap.get s'.sofp l = HoonMap.get s.sofp l ∨
      (HoonMap.get s'.sofp l = none ∧ ∃ q ∈ ents, q.o = l) := by
    intro l
    rw [hwk.sofp l]
    by_cases hl : l ∈ (about (A 0) o (⟨⟨Need.this r, lok⟩, ents⟩ : Lazy LS) whole).map (·.o)
    · rw [if_pos hl]
      obtain ⟨q, hq, hqo⟩ := List.mem_map.1 hl
      rcases hLo q hq with h1 | ⟨e, he, h1⟩
      · left; rw [← hqo, h1, hno]
      · exact Or.inr ⟨rfl, e, he, h1.trans hqo⟩
    · rw [if_neg hl]; exact Or.inl rfl
  refine VwG.ofFrontK fw.toV fw.toAt fw.hsn (fw.hu hok) fw.hnpK fw.hnpR
    (fun k b hb => by
      cases hp : HoonMap.get s.sofp k with
      | none => rfl
      | some p => rw [(hok.soft.lab k p hp).2] at hb; cases hb)
    fk.nd fk.ndR (fw.hhome hsp) (hargs_ok hok) (fun _ h => Or.inr h)
    (fun c e y hc hy => fw.old (hok.soft.req c e hc y hy).1)
    (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)
    (fun F hFo hFr hRq => hsrD_noDef (List.mem_singleton.2 rfl) (fun o b hb => hnd.blk_raw hb)
      (fun c e hc q hq z hz e0 => hnd.req c e hc q hq (by
        rw [unproxy_fix (hRq c e hc q hq z hz)] at e0
        rw [← e0]; exact hz)) hE F hFo hFr)
    (fun F _ c e R y hc hc' hy hns => absurd (fk.src c e R hc hc' y hy) hns)
    (fun c e R' y he he' hy => ?_) (fw.reqNP hok)
  have h1 := hwk.soft c
  rw [he, he'] at h1
  simp only [Option.map_some, Option.some.injEq] at h1
  have e0 : R' ++ e.req = R c ++ e.req := congrArg SoftCall.req h1
  have e' : R' = R c := List.append_cancel_right e0
  rw [e'] at hy
  obtain ⟨q, hq, p, hp, hpc, _⟩ := hwk.rsb c y hy
  rcases hLo q hq with h2 | ⟨e2, he2, h2⟩
  · rw [h2, hno] at hp; cases hp
  · exact ⟨e2, he2, p, by rw [h2]; exact hp, hpc⟩

/-! ## 5. The two moves of a head of `+collapse-lazy-atom` -/

/-- **The ops of a head in front of the target, as a view move** (`OpsV.frontSure` of `RunVwSplit.lean` through
`VwG.ofFront2K`): the entries stay, the sure registers `ned` become `nw`. -/
theorem VwG.frontSureK {s : GenSf TM} {gb : Gen TM} {o : Nat} {E : List (LazyEnt LS)} {ned nw : List Nat}
    {K : List Pole} (hok : StOK s) (P : Prep (at1 o K) s.g gb) (V : OpsV s.g.re ned nw K)
    (hnc : ∀ r ∈ ned, HoonMap.get s.g.cond r = none) :
    VwG s ⟨gb, s.soft, s.sofp⟩ E o ned E o nw :=
  VwG.ofFront2K (OpsV.frontSure hok P V hnc)
    (fun k b hb => by
      cases hp : HoonMap.get s.sofp k with
      | none => rfl
      | some p =>
        have := (hok.soft.lab k p hp).2
        rw [hb] at this; cases this)
    (StOK.vargs hok)
    (fun c e y hc hy => unproxy_lt hok (hok.soft.req c e hc y hy).1)

/-- **The `bom` block of a head that crashes** (Hoon lines 6040 to 6046): a new block that reads nothing and
jumps nowhere (`VwG.emitFin` of `RunVwRide.lean`); the side behind is at the new block. -/
theorem VwG.emitBom {s1 s0 : GenSf TM} {E : List (LazyEnt LS)} {t : Nat} {gs sr : List Nat}
    (hbl : s0.g.blocks = s1.g.blocks) (hc : s0.g.cond = s1.g.cond) (hso : s0.soft = s1.soft)
    (hsp : s0.sofp = s1.sofp) (hbo : s0.g.bo = s1.g.bo) (hok0 : StOK s0) (h0 : s0.g.bo ≠ 0)
    (hE : ∀ e ∈ E, e.o < s1.g.bo) :
    VwG s1 (emitS s0 ⟨[], [], Termin.bom Option.none⟩) E t gs E s0.g.bo sr :=
  VwG.emitFin hbl hc hso hsp hbo hok0 h0 (fun j hj => by simp [getJmps] at hj)
    (fun i r hr _ _ => by
      rcases readAt_iff.1 hr with ⟨op', hop, _⟩ | ⟨-, h⟩
      · simp [renBlob] at hop
      · simp [renBlob, renFin, finRegs] at h)
    rfl hE

end Formalization.SkaModel.Total

#print axioms Formalization.SkaModel.Total.viewE_defs_noDef
#print axioms Formalization.SkaModel.Total.FrontK.ofWkS
#print axioms Formalization.SkaModel.Total.sureRequireLook_opsV
#print axioms Formalization.SkaModel.Total.laxTail_opsV
#print axioms Formalization.SkaModel.Total.collapseGate_frontV
#print axioms Formalization.SkaModel.RunSpec.collapseGate_fw
#print axioms Formalization.SkaModel.RunSpec.collapseGateS_soft_fw
#print axioms Formalization.SkaModel.RunSpec.collapseGateS_fw
#print axioms Formalization.SkaModel.RunSpec.collapseWalkS_fw
#print axioms Formalization.SkaModel.Total.VwG.ofFront2K
#print axioms Formalization.SkaModel.Total.VwG.ofFrontK
#print axioms Formalization.SkaModel.Total.collapseWalk_vw
#print axioms Formalization.SkaModel.Total.VwG.frontSureK
#print axioms Formalization.SkaModel.Total.VwG.emitBom
