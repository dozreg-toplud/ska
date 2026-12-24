import lemmas.RunS.RunNormLook
import lemmas.RunS.RunSoftWalk
import lemmas.RunS.RunRecW
import lemmas.RunS.RunShapeLook
import lemmas.RunS.RunFitsLook
import lemmas.RunS.RunReqFits
import lemmas.RunS.RunLerfGate
import lemmas.RunS.RunFamUse
import lemmas.RunS.RunFamGate
import lemmas.RunS.RunFamNames

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The law of `+kern` with entries at soft labels (track RN1, 2026-12-15)

`+kern` (Hoon line 5106) at an entry at a soft label: `+soft-look` asserts that no look is inside the node,
`+sure-require-look` turns the looks into registers, `+soft-ask` records the need at the call of the label with
a proxy of the register `r` as its source, and `+soft-end` retires the label.

1. `softAsk_some`, `softLookA_some`: the steps of the gate.
2. `kern_gate_soft`: the gate at a soft label: a walk that leaves one record (`WkS`).
3. `kern_gateS`: the gate at any entry.  `walkS_wk`: the walk.
4. `kern_lawS`: **the law of `+kern`** for a need whose entries may be at soft labels.

3b (run 38), the pass of (HOME): `+kern` and `+kerf` as steps of the families.
* `kernGate_use`: (USES) of the gate at a block (`UseG`, `RunUse.lean`): the ops name `r`, registers of the
  entry's need and new registers; a new proxy stands for `r`.
* `FamHome.ask`: **a gate that asks at a soft label**, as a step of the state: `re-gen` grows, a new proxy of
  `r`, one record at the call whose need is of registers of the family of that call or NEW (a look into a
  `%none` leaf gives a register and no op: the finding of the thirty-seventh run), the label retired.  The gate
  of `+collapse-lazy-atom` at a soft label has the same shape.
* `kernGateS_soft`: the gate of `+kern` at a soft label has that shape.
* `FamHome.atKernGateS`, `FamHome.atKernWalkS`: (FAM-HOME) and the frame of the families across the gate and
  across the walk over the entries, at blocks and at soft labels.
* `kern_famS`, `kerf_famS`: **`+kern` and `+kerf` as steps `FamP`** toward the need of the one register; the
  field `KerfPostS.fam`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {gul : Noun}

/-! ## 1. The steps of the gate -/

theorem softAsk_some {l src : Nat} {ned : Need} {x : Nat} {s s5 : GenSf TM} {u : Unit}
    (h : softAsk l src ned x s = some (u, s5)) (hd : s.g.drop = false) :
    ∃ p node pre c, HoonMap.get s.sofp l = some p ∧ softRel p.node p.pre x = some (node, pre) ∧
      HoonMap.get s.soft p.o = some c ∧
      s5 = { s with soft := HoonMap.put s.soft p.o { c with req := (src, ned, node, pre) :: c.req } } := by
  unfold softAsk at h
  rw [if_neg (by rw [hd]; exact Bool.false_ne_true)] at h
  cases hp : HoonMap.get s.sofp l with
  | none => rw [hp] at h; exact absurd h (by simp)
  | some p =>
    rw [hp] at h
    simp only [Option.bind_some] at h
    cases hr : softRel p.node p.pre x with
    | none => rw [hr] at h; exact absurd h (by simp)
    | some np =>
      obtain ⟨node, pre⟩ := np
      rw [hr] at h
      simp only [Option.bind_some] at h
      cases hc : HoonMap.get s.soft p.o with
      | none => rw [hc] at h; exact absurd h (by simp)
      | some c =>
        rw [hc] at h
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        exact ⟨p, node, pre, c, rfl, hr, hc, h.2.symm⟩

theorem softLookA_some {p : SoftPart} {lok : LS} {s s2 : GenSf TM} {u : Unit}
    (h : softLookA (some p) lok s = some (u, s2)) : softLook p lok = some true ∧ s2 = s := by
  unfold softLookA at h
  simp only at h
  cases hl : softLook p lok with
  | none =>
    rw [hl] at h
    have h2 : (Option.none : Option (Unit × GenSf TM)) = some (u, s2) := h
    cases h2
  | some b =>
    rw [hl] at h
    cases b with
    | false =>
      have h2 : (Option.none : Option (Unit × GenSf TM)) = some (u, s2) := h
      cases h2
    | true =>
      have h2 : some ((), s) = some (u, s2) := h
      cases h2; exact ⟨rfl, rfl⟩

theorem softEnd_some {l : Nat} {s s' : GenSf TM} {u : Unit} (h : softEnd l s = some (u, s')) :
    s' = { s with sofp := HoonMap.del s.sofp l } := by
  have h2 : some ((), ({ s with sofp := HoonMap.del s.sofp l } : GenSf TM)) = some (u, s') := h
  cases h2; rfl

theorem proxy_some {r o src : Nat} {g g2 : Gen TM} (h : proxy r o g = some (src, g2)) (hd : g.drop = false) :
    ∃ tag, HoonMap.get g.tags o = some tag ∧ src = g.re ∧
      g2 = { g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } := by
  have h' : (if g.drop = true then some (g.re, ({ g with re := g.re + 1 } : Gen TM)) else
      (HoonMap.get g.tags o).map fun tag =>
        (g.re, ({ g with re := g.re + 1, cond := HoonMap.put g.cond g.re (r, tag) } : Gen TM))) =
      some (src, g2) := h
  rw [if_neg (by rw [hd]; simp)] at h'
  cases htag : HoonMap.get g.tags o with
  | none => rw [htag] at h'; cases h'
  | some tag =>
    rw [htag] at h'
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
    exact ⟨tag, rfl, h'.1.symm, h'.2.symm⟩

/-! ## 2. The gate at a soft label -/

theorem takePend_at {s : GenSf TM} {q : Req} {p : SoftPart} (hp : HoonMap.get s.sofp q.o = some p) :
    takePend s q = if noLax q.sur.ned then some ⟨q.v, q.sur.ned, HoonSet.toList q.sur.lok, p.node, p.pre⟩
      else Option.none := by
  unfold takePend; rw [hp]; rfl

theorem atBond_at {s : GenSf TM} {q : Req} {p : SoftPart} (hp : HoonMap.get s.sofp q.o = some p) (o : Nat) :
    atBond s o q = (p.o == o) := by
  unfold atBond; rw [hp]

/-- **The gate of `+kern` at an entry at a soft label**: no op, one record at the call of the label (none when
the need asks for nothing), a proxy of `r` with the tag of the block of the bond, and the label retired.  The
record takes apart a noun with the cut of the noun of the request at the label. -/
theorem kern_gate_soft (r o : Nat) (v : Noun) (oL : Nat) (sur : Sure LS) (s s' : GenSf TM) (p : SoftPart)
    (h : kernGateS r o oL sur s = some ((), s')) (hp : HoonMap.get s.sofp oL = some p)
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre r s.g [⟨oL, sur, v, whole⟩])
    (hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) :
    (∃ R, WkS r (fun a => read r a = some v) (fun x => x ≠ o) s s' [⟨oL, sur, v, whole⟩] (fun _ => []) R) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none) := by
  unfold kernGateS at h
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
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hg' : ({ g1 with cond := s.g.cond } : Gen TM) = g1 := by rw [← hc1]
  have hsem : ∀ x, HoonMap.get s.sofp x = Option.none →
      OpsSem r (fun a => read r a = some v) [] (([⟨oL, sur, v, whole⟩] : List Req).filter (·.o == x)) := by
    intro x hx
    have hxo : x ≠ oL := fun e => by rw [e, hp] at hx; cases hx
    exact @opsSem_other _ _ r (fun a => read r a = some v) ⟨oL, sur, v, whole⟩ x hxo
  have hsofp : ∀ l, HoonMap.get (HoonMap.del s.sofp oL) l =
      if l ∈ ([⟨oL, sur, v, whole⟩] : List Req).map (·.o) then Option.none else HoonMap.get s.sofp l := by
    intro l
    rw [HoonMap.get_del]
    by_cases hl : l = oL
    · subst hl; simp
    · simp [hl]
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    obtain rfl := softEnd_some h
    subst hne
    have hl0 := sureRequireLook_none sur s.g g1 lop h3'
    subst hl0
    refine ⟨⟨fun _ => [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ x hx => (by cases hx),
      fun _ p hp => (by cases hp), fun _ _ _ x hx => (by cases hx),
      fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩, fun _ x hx => (by cases hx),
      fun _ _ _ => List.nodup_nil, fun _ x hx => (by cases hx), fun _ _ _ _ x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      ⟨fun _ _ => opsCel_nil, fun k e (h : HoonMap.get g1.cond k = some e) => Or.inl (hc1 ▸ h)⟩, OnceK.nil s.g⟩,
      Nat.lt_of_lt_of_le hJ.1 hre1, ?_⟩
    · show Prep (fun _ => []) s.g { g1 with cond := s.g.cond }
      rw [hg', hg1]; exact Prep.re s.g _ hre1
    · intro k _; show HoonMap.get g1.cond k = _; rw [hc1]
    · intro k e hk
      have hk' : HoonMap.get g1.cond k = some e := hk
      rw [hc1] at hk'; exact Or.inl hk'
    · intro _ p hp; cases hp
    · intro _ _; rfl
    · exact hsem
    · exact hsofp
    · intro x; show HoonMap.get s.soft x = _
      cases HoonMap.get s.soft x <;> rfl
    · intro _ _; rfl
    · intro _ x hx; cases hx
    · intro x e he a' hPa
      show TakenR _ _ _ (pend s [⟨oL, sur, v, whole⟩] x) (some [])
      rw [pend_one]
      have hcut := sureRequireLook_cut (List.range r) e.sur e.b.less sur s.g g1 Need.none h3'
        (fun y hy => Nat.lt_trans (List.mem_range.1 hy) hJ.1) p hlook v
      by_cases hb : atBond s x ⟨oL, sur, v, whole⟩ = true
      · rw [if_pos hb, takePend_at (q := ⟨oL, sur, v, whole⟩) hp, if_pos (by rw [← hcut.2]; rfl)]
        exact TakenR.one_nil hcut.1
      · rw [if_neg hb]; exact TakenR.refl _ _ _ (some [])
    · show HoonMap.get g1.cond r = Option.none
      rw [hc1]; exact hJ.2
  · rw [if_neg hne] at h
    by_cases hl1 : lop ≠ []
    · rw [if_pos hl1] at h
      have h2 : (Option.none : Option (Unit × GenSf TM)) = some ((), s') := h
      cases h2
    have hl0 : lop = [] := Classical.not_not.1 hl1
    subst hl0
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
    refine ⟨⟨fun x => if x = p.o then [(g1.re, ned', node', pre')] else [], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, (fun o0 x hx y hy => by
        have hx' : x ∈ (if o0 = p.o then [(g1.re, ned', node', pre')] else []) := hx
        by_cases ho : o0 = p.o
        · rw [if_pos ho] at hx'
          rw [List.mem_singleton.1 hx'] at hy
          rcases hreg' y hy with h' | h'
          · exact Or.inr ⟨_, List.mem_singleton_self _, h'⟩
          · exact Or.inl h'.1
        · rw [if_neg ho] at hx'; cases hx'), fun _ p hp => (by cases hp), (fun o0 cn hL x hx => by
        have hx' : x ∈ (if o0 = p.o then [(g1.re, ned', node', pre')] else []) := hx
        by_cases ho : o0 = p.o
        · rw [if_pos ho] at hx'
          rw [List.mem_singleton.1 hx']
          exact look_rec_shape cn sur s.g g1 ned' h3' p hlook hrel
            (hL _ (List.mem_singleton.2 rfl) p hp ho.symm)
        · rw [if_neg ho] at hx'; cases hx'), (fun hN o0 => by
        by_cases ho : o0 = p.o
        · simp only [if_pos ho]
          refine ⟨List.pairwise_singleton _ _, fun m hm x hx => ?_⟩
          rw [List.mem_singleton.1 hx]
          have hpm := hm _ (List.mem_singleton.2 rfl) p hp ho.symm
          rcases softRel_one hrel with ⟨_, e, _⟩ | ⟨_, e, _⟩
          · exact Or.inl e
          · show NApart node' m
            rw [e]; exact hpm
        · simp only [if_neg ho]
          exact ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩), (fun o0 x hx => by
        have hx' : x ∈ (if o0 = p.o then [(g1.re, ned', node', pre')] else []) := hx
        by_cases ho : o0 = p.o
        · rw [if_pos ho] at hx'
          rw [List.mem_singleton.1 hx']
          refine ⟨_, List.mem_singleton.2 rfl, p, hp, ho.symm, ?_⟩
          rcases softRel_one hrel with ⟨_, e, _⟩ | ⟨_, e, _⟩
          · exact Or.inl e
          · exact Or.inr (Or.inl e)
        · rw [if_neg ho] at hx'; cases hx'), (fun _ _ o0 => by
        by_cases ho : o0 = p.o
        · simp only [if_pos ho]
          simpa using hndn
        · simp only [if_neg ho]
          exact List.nodup_nil), (fun o0 x hx => by
        have hx' : x ∈ (if o0 = p.o then [(g1.re, ned', node', pre')] else []) := hx
        by_cases ho : o0 = p.o
        · rw [if_pos ho] at hx'; simp at hx'; subst hx'; exact softRel_pre_ne hrel
        · rw [if_neg ho] at hx'; cases hx'), (fun o0 axs hnew hL x hx => by
        have hx' : x ∈ (if o0 = p.o then [(g1.re, ned', node', pre')] else []) := hx
        by_cases ho : o0 = p.o
        · rw [if_pos ho] at hx'
          rw [List.mem_singleton.1 hx']
          exact look_rec_fits axs sur s.g g1 ned' [] h3' p hrel hnew
            (hL _ (List.mem_singleton.2 rfl) p hp ho.symm)
        · rw [if_neg ho] at hx'; cases hx'), (fun o0 hL x hx => by
        have hx' : x ∈ (if o0 = p.o then [(g1.re, ned', node', pre')] else []) := hx
        by_cases ho : o0 = p.o
        · rw [if_pos ho] at hx'
          rw [List.mem_singleton.1 hx']
          have hq := hL _ (List.mem_singleton.2 rfl) p hp ho.symm
          exact sureRequireLook_norm h3' hq.1 hq.2
        · rw [if_neg ho] at hx'; cases hx'),
      ⟨fun _ _ => opsCel_nil, fun k e (hk : HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = some e) => by
        rw [HoonMap.get_put] at hk
        split at hk
        · cases hk
          refine Or.inr ?_
          show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) r = none
          rw [HoonMap.get_put, if_neg (by have := hJ.1; omega), hc1]
          exact hJ.2
        · exact Or.inl (hc1 ▸ hk)⟩, OnceK.nil s.g⟩, ?_, ?_⟩
    · show Prep (fun _ => []) s.g { g1 with re := g1.re + 1, cond := s.g.cond }
      have e : ({ g1 with re := g1.re + 1, cond := s.g.cond } : Gen TM) = { s.g with re := g1.re + 1 } := by
        rw [hg1]
      rw [e]; exact Prep.re s.g _ (by omega)
    · intro k hk
      show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = _
      rw [HoonMap.get_put, if_neg (by omega), hc1]
    · intro k e hk
      have hk' : HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) k = some e := hk
      rw [HoonMap.get_put] at hk'
      by_cases hkk : k = g1.re
      · rw [if_pos hkk] at hk'
        cases hk'
        refine Or.inr ⟨by omega, by show k < g1.re + 1; omega, by show r < g1.re + 1; omega,
          ⟨oL, sur, v, whole⟩, List.mem_singleton.2 rfl, Or.inr ⟨p, hp, ?_⟩⟩
        rw [← ht1]; exact htag
      · rw [if_neg hkk, hc1] at hk'
        exact Or.inl hk'
    · intro _ p hp; cases hp
    · intro _ _; rfl
    · exact hsem
    · exact hsofp
    · intro x
      show HoonMap.get (HoonMap.put s.soft p.o { c with req := (g1.re, ned', node', pre') :: c.req }) x = _
      rw [HoonMap.get_put]
      by_cases hx : x = p.o
      · subst hx; rw [if_pos rfl, if_pos rfl, hc']; rfl
      · rw [if_neg hx, if_neg hx]
        cases HoonMap.get s.soft x <;> rfl
    · intro x hx
      have := hx ⟨oL, sur, v, whole⟩ (List.mem_singleton.2 rfl) p hp
      rw [if_neg (fun e => this e.symm)]
    · intro x y hy
      by_cases hx : x = p.o
      · rw [if_pos hx] at hy
        rw [List.mem_singleton] at hy
        subst hy
        exact ⟨by show g1.re < g1.re + 1; omega, fun y hy => by
          have := hregn y hy; show y < g1.re + 1; omega⟩
      · rw [if_neg hx] at hy; cases hy
    · intro x e he a' hPa
      show TakenR _ _ _ (pend s [⟨oL, sur, v, whole⟩] x)
        ((if x = p.o then [(g1.re, ned', node', pre')] else []).reverse.mapM
          (takeRec (unproxy (HoonMap.put g1.cond g1.re (r, tag))) a'))
      rw [pend_one, atBond_at (q := ⟨oL, sur, v, whole⟩) hp]
      have hcut := sureRequireLook_cut (List.range r) e.sur e.b.less sur s.g g1 ned' h3'
        (fun y hy => Nat.lt_trans (List.mem_range.1 hy) hJ.1) p hlook v
      by_cases hx : x = p.o
      · subst hx
        rw [if_pos rfl, if_pos (by simp), takePend_at (q := ⟨oL, sur, v, whole⟩) hp]
        show TakenR _ _ _ _ ([(g1.re, ned', node', pre')].mapM _)
        rw [mapM_one]
        have hu : unproxy (HoonMap.put g1.cond g1.re (r, tag)) g1.re = r := by
          simp [unproxy, HoonMap.get_put]
        have hrd : read r a' = some v := hPa
        show TakenR _ _ _ ((if noLax sur.ned then some _ else Option.none).map _)
          ((if noLax ned' then (read (unproxy (HoonMap.put g1.cond g1.re (r, tag)) g1.re) a').map _
            else Option.none).map _)
        rw [hu, hrd, hcut.2]
        by_cases hnl : noLax sur.ned = true
        · rw [if_pos hnl, if_pos hnl]
          refine TakenR.one ?_
          have e2 : cutOne e.sur e.b.less ⟨v, ned', [], node', pre'⟩ =
              cutOne e.sur e.b.less ⟨v, ned', [], p.node, p.pre⟩ := by
            show softCut e.sur e.b.less ned' v node' pre' = softCut e.sur e.b.less ned' v p.node p.pre
            exact softCut_rel _ _ _ _ hrel
          rw [e2]; exact hcut.1
        · rw [if_neg hnl, if_neg hnl]; trivial
      · rw [if_neg hx, if_neg (by simpa using fun e => hx e.symm)]
        exact TakenR.refl _ _ _ (some [])
    · show r < g1.re + 1; omega
    · show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) r = Option.none
      rw [HoonMap.get_put, if_neg (by omega), hc1]; exact hJ.2

/-! ## 3. The gate at any entry, and the walk -/

/-- **The gate of `+kern` at one entry**, at a block or at a soft label. -/
theorem kern_gateS (r o : Nat) (v : Noun) (oL : Nat) (sur : Sure LS) (s s' : GenSf TM)
    (h : kernGateS r o oL sur s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre r s.g [⟨oL, sur, v, whole⟩])
    (hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) :
    (∃ K R, WkS r (fun a => read r a = some v) (fun x => x ≠ o) s s' [⟨oL, sur, v, whole⟩] K R) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none) := by
  cases hp : HoonMap.get s.sofp oL with
  | some p =>
    obtain ⟨⟨R, w⟩, hJ'⟩ := kern_gate_soft r o v oL sur s s' p h hp hJ hw hcal
    exact ⟨⟨_, R, w⟩, hJ'⟩
  | none =>
    obtain ⟨h1, h2, hk⟩ := twin_kernGate (D := fun x => x = oL) r o oL sur rfl s () s' h
      (fun x hx => by rw [hx]; exact hp)
    obtain ⟨⟨fe, K, hΦ, wk⟩, hJ'⟩ := kern_gate r o v oL sur s.g s'.g hk hJ hw
    have hΦ' : fe = whole := hΦ
    subst hΦ'
    have es : s' = ⟨s'.g, s.soft, s.sofp⟩ := by
      cases s'; simp only at h1 h2; subst h1; subst h2; rfl
    refine ⟨⟨K, fun _ => [], ?_⟩, hJ'⟩
    rw [es]
    exact WkS.of_wk wk (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hp)

theorem WalkPre.nextS {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s1 : GenSf TM} {L1 L2 : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (h : WalkPre N s.g (L1 ++ L2)) (w : WkS N P Q s s1 L1 K R) :
    WalkPre N s1.g L2 := by
  refine ⟨by rw [w.drop]; exact h.drop, Nat.le_trans h.re w.re_le, (nodup_regsOf_append h.nodup).2.1,
    fun r hr => h.lt r (mem_regsOf_right hr), ?_, ?_⟩
  · intro k e hk
    rcases w.cond_new k e hk with h' | h'
    · exact Nat.lt_of_lt_of_le (h.ck k e h') w.re_le
    · exact h'.2.1
  · intro r hr
    rw [w.cond_old r (Nat.lt_of_lt_of_le (h.lt r (mem_regsOf_right hr)) h.re)]
    exact h.nc r (mem_regsOf_right hr)

/-- A soft call of the state after a walk is one of the state before, with the records of the walk. -/
theorem WkS.soft_some {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) {o : Nat} {e : SoftCall}
    (he : HoonMap.get s'.soft o = some e) :
    ∃ e0, HoonMap.get s.soft o = some e0 ∧ e = { e0 with req := R o ++ e0.req } := by
  rw [w.soft] at he
  cases hs : HoonMap.get s.soft o with
  | none => rw [hs] at he; cases he
  | some e0 =>
    rw [hs] at he
    simp only [Option.map_some, Option.some.injEq] at he
    exact ⟨e0, rfl, he.symm⟩

/-- The `roll` of `+walk-lazy` over the entries, with the gate of `+kern`. -/
theorem walkEntsS_wk (r o : Nat) (v : Noun) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (kernGateS r o) es s = some ((), s') → (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre r s.g (es.map fun e => ⟨e.o, e.sure, v, whole⟩) →
    (∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) →
    (es.map (·.o)).Nodup →
    (∃ K R, WkS r (fun a => read r a = some v) (fun x => x ≠ o) s s'
      (es.map fun e => ⟨e.o, e.sure, v, whole⟩) K R) ∧ (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none)
  | [], s, s', h, hJ, _, _, _ => by
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨⟨_, _, WkS.zero _ _ _ s⟩, hJ⟩
  | e :: rest, s, s', h, hJ, hw, hcal, hnd => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bind_some h
    have hw' : WalkPre r s.g ([(⟨e.o, e.sure, v, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
    obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS r o v e.o e.sure s s1 h1 hJ hw'.left hcal
    have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
      intro x e1 he1 y hy
      obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
      exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨⟨K2, R2, w2⟩, hJ2⟩ := walkEntsS_wk r o v rest s1 s' h2 hJ1 (hw'.nextS w1) hcal1 hnd.2
    refine ⟨⟨_, _, w1.append w2 hw'.apart (fun q hq _ hm => ?_) hw'.below_right⟩, hJ2⟩
    obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
    rw [List.map_singleton, List.mem_singleton] at hm
    have hm' : e'.o = e.o := hm
    exact hnd.1 (hm' ▸ List.mem_map_of_mem he')

/-- **`+walk-lazy` with the gate of `+kern`**, for a need with no two entries at one block. -/
theorem walkS_wk (r o : Nat) (v : Noun) (l : Lazy LS) (s s' : GenSf TM)
    (h : walkLazyS (kernGateS r o) o l s = some ((), s')) (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre r s.g (about v o l whole))
    (hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re)
    (hkeys : KeysOK l) (hno : HoonMap.get s.sofp o = none) :
    (∃ K R, WkS r (fun a => read r a = some v) (fun x => x ≠ o) s s' (about v o l whole) K R) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none) := by
  unfold walkLazyS at h
  obtain ⟨u, s1, h1, h2⟩ := bind_some h
  have hw' : WalkPre r s.g ([(⟨o, l.sure, v, whole⟩ : Req)] ++ l.ents.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
  obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS r o v o l.sure s s1 h1 hJ hw'.left hcal
  have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
    intro x e1 he1 y hy
    obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
    exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
  have hk' : ((l.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk'
  obtain ⟨⟨K2, R2, w2⟩, hJ2⟩ := walkEntsS_wk r o v l.ents s1 s' h2 hJ1 (hw'.nextS w1) hcal1 hk'
  refine ⟨⟨_, _, w1.append w2 hw'.apart (fun q hq hs hm => ?_) hw'.below_right⟩, hJ2⟩
  rw [List.map_singleton, List.mem_singleton] at hm
  have hm' : q.o = o := hm
  rw [hm', hno] at hs; cases hs

/-! ### The view facts of the walk of `+kern` with entries at soft labels (track W, run three, 2026-12-23)

`FrontW` (`RunFrontV.lean`) of the gate at one entry and of the walk: at a block the ops of `kernGate`
(`kernGate_fw`, `RunKern.lean`); at a soft label no op and at most one record at the call of the label, whose
source is a new proxy of `r` and whose need covers the need of the entry (no look is turned into an op there). -/

/-- **`FrontW` of the gate of `+kern` at an entry at a soft label** that has no block. -/
theorem kernGateS_soft_fw (r o oL : Nat) (v : Noun) (sur : Sure LS) (s s' : GenSf TM) (p : SoftPart)
    (h : kernGateS r o oL sur s = some ((), s')) (hp : HoonMap.get s.sofp oL = some p)
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre r s.g [⟨oL, sur, v, whole⟩])
    (hlab : HoonMap.get s.g.blocks oL = none) :
    Total.FrontW (· = r) (Total.FrC oL sur) (Total.FrD s.sofp oL sur) s s' ∧ Total.FrontSrc (· = r) s s' := by
  unfold kernGateS at h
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

/-- **`FrontW` of the gate of `+kern` at one entry**, at a block or at a soft label that has no block. -/
theorem kernGateS_fw (r o : Nat) (v : Noun) (oL : Nat) (sur : Sure LS) (s s' : GenSf TM)
    (h : kernGateS r o oL sur s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre r s.g [⟨oL, sur, v, whole⟩])
    (hlab : ∀ p, HoonMap.get s.sofp oL = some p → HoonMap.get s.g.blocks oL = none) :
    Total.FrontW (· = r) (Total.FrC oL sur) (Total.FrD s.sofp oL sur) s s' ∧ Total.FrontSrc (· = r) s s' := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  rcases hp : HoonMap.get s.sofp oL with _ | p
  · obtain ⟨h1, h2, hk⟩ := twin_kernGate (D := fun x => x = oL) r o oL sur rfl s () s' h
      (fun x hx => by rw [hx]; exact hp)
    have es : s' = ⟨s'.g, s.soft, s.sofp⟩ := by
      cases s'; simp only at h1 h2; subst h1; subst h2; rfl
    obtain ⟨fw, _⟩ := kernGate_fw (libS := Formalization.SkaModel.Comp.libRow) r o v s.soft s.sofp hk hJ hw
    rw [es]
    exact ⟨fw.congr (fun x ρ => Iff.rfl)
      (fun c ρ => ⟨fun ⟨p, hp', _⟩ => (by rw [hp] at hp'; cases hp'), False.elim⟩),
      Total.FrontSrc.same _ rfl⟩
  · exact kernGateS_soft_fw r o oL v sur s s' p h hp hJ hw (hlab p hp)

/-- The invariant of the walk of `+kern` for the view facts: what the gate asks at each entry still to walk. -/
def KernFwI (r : Nat) (es : List (LazyEnt LS)) (s : GenSf TM) : Prop :=
  (r < s.g.re ∧ HoonMap.get s.g.cond r = none) ∧
  WalkPre r s.g (es.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) ∧
  (∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) ∧
  ∀ x p, HoonMap.get s.sofp x = some p → HoonMap.get s.g.blocks x = none

/-- One step of the walk of `+kern`: the invariant, `FrontW` of the entry, and the soft labels (only the label of
the entry may be retired). -/
theorem kernGateS_stepFw (r o : Nat) (e : LazyEnt LS) (rest : List (LazyEnt LS)) (s s1 : GenSf TM)
    (hI : KernFwI r (e :: rest) s) (h1 : kernGateS r o e.o e.sure s = some ((), s1)) :
    KernFwI r rest s1 ∧ Total.FrontW (· = r) (Total.FrC e.o e.sure) (Total.FrD s.sofp e.o e.sure) s s1 ∧
      Total.FrontSrc (· = r) s s1 ∧
      (∀ x, x ≠ e.o → HoonMap.get s1.sofp x = HoonMap.get s.sofp x) ∧
      ∀ x p, HoonMap.get s1.sofp x = some p → HoonMap.get s.sofp x = some p := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨hJ0, hw0, hcal0, hlab0⟩ := hI
  have hw1 : WalkPre r s.g ([(⟨e.o, e.sure, A 0, whole⟩ : Req)] ++
      rest.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) := hw0
  obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS (libS := Formalization.SkaModel.Comp.libRow) r o (A 0) e.o e.sure s s1
    h1 hJ0 hw1.left hcal0
  obtain ⟨fw1, fs1⟩ := kernGateS_fw r o (A 0) e.o e.sure s s1 h1 hJ0 hw1.left (fun p hp => hlab0 _ p hp)
  have hold : ∀ x p, HoonMap.get s1.sofp x = some p → HoonMap.get s.sofp x = some p := fun x p hp => by
    rw [w1.sofp] at hp
    split at hp
    · cases hp
    · exact hp
  refine ⟨⟨hJ1, hw1.nextS w1, fun x e1 he1 y hy => ?_, fun x p hp => fw1.fv.new x (hlab0 x p (hold x p hp))⟩,
    fw1, fs1, fun x hx => ?_, hold⟩
  · obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
    exact Nat.lt_of_lt_of_le (hcal0 x e0 he0 y hy) w1.re_le
  · rw [w1.sofp, if_neg (by simpa using hx)]

/-- **`FrontW` of `+walk-lazy` with the gate of `+kern`**, entries at blocks or at soft labels, no two at one:
the sources are the register `r`; the requests are the sure part at `o` and the entries at their blocks, and
at a call the entries at its soft labels. -/
theorem kernWalkS_fw (r o : Nat) (l : Lazy LS) (s s' : GenSf TM)
    (h : walkLazyS (kernGateS r o) o l s = some ((), s')) (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre r s.g (about (A 0) o l whole))
    (hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re)
    (hkeys : KeysOK l) (hno : HoonMap.get s.sofp o = none)
    (hlab : ∀ x p, HoonMap.get s.sofp x = some p → HoonMap.get s.g.blocks x = none) :
    Total.FrontW (· = r) (Total.FrCL o l) (Total.FrDs s.sofp l.ents) s s' ∧ Total.FrontSrc (· = r) s s' := by
  unfold walkLazyS at h
  obtain ⟨u, s1, h1, h2⟩ := bind_some h
  have hw1 : WalkPre r s.g ((⟨o, [], l.sure⟩ :: l.ents).map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) := hw
  obtain ⟨hI1, fw1, fs1, hsp1, hold1⟩ := kernGateS_stepFw r o ⟨o, [], l.sure⟩ l.ents s s1 ⟨hJ, hw1, hcal, hlab⟩ h1
  have hk' : (l.ents.map (·.o)).Nodup := by
    have hk0 : ((l.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
    rw [List.map_map] at hk0; exact hk0
  obtain ⟨_, fw2, fs2⟩ := Total.walkEntsS_fw (S := (· = r)) (T := (· = r)) (KernFwI r)
    (fun e rest s s1 hI h1 =>
      let ⟨a, b, c, d, _⟩ := kernGateS_stepFw r o e rest s s1 hI h1
      ⟨a, b, c, d⟩) l.ents s1 s' h2 hI1 hk'
  refine ⟨(fw1.append fw2).congr (fun x ρ => Iff.rfl) (fun c ρ => ?_), Total.FrontSrc.append fw1 fw2 fs1 fs2⟩
  constructor
  · rintro ⟨e, he, p, hp, hc, hρ⟩
    have hne : e.o ≠ o := fun e' => by rw [e', hno] at hp; cases hp
    exact Or.inr ⟨e, he, p, by rw [hsp1 e.o hne]; exact hp, hc, hρ⟩
  · rintro (⟨p, hp, _⟩ | ⟨e, he, p, hp, hc, hρ⟩)
    · rw [hno] at hp; cases hp
    · exact ⟨e, he, p, hold1 _ p hp, hc, hρ⟩

/-! ## 4. The law -/

/-- `StOK` of the state that a walk with records leaves. -/
theorem WkS.ok {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hok : StOK s) (hK0 : NoPl s K) :
    StOK s' := by
  have h := StOK_prep hok w.prep w.regs hK0
  have hsp : ∀ l p, HoonMap.get s'.sofp l = some p → HoonMap.get s.sofp l = some p := by
    intro l p hl
    rw [w.sofp] at hl
    split at hl
    · cases hl
    · exact hl
  refine ⟨h.nodrop, h.lab, ?_, h.defs, ?_, h.uses, ?_, h.tagl,
    h.dom.mono (Nat.le_refl _) (fun x b' hb' => Or.inl ⟨b', hb', rfl, id⟩)
      (fun o c' hc' => by obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'; exact ⟨e0, he0, rfl, rfl, rfl, rfl, rfl, rfl⟩)
      (fun o ho => by rw [w.soft, ho]; rfl) (fun l sp hl => ⟨l, sp, hsp l sp hl, rfl⟩) (hok.dom.nodes.sub hsp)
      (h.dom.shape.mono (s' := s') (fun o c' hc' => by
          obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'; exact ⟨e0, he0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
        (fun o c hc x _ b hx => ⟨b, hx, rfl, rfl⟩) (fun o c hc x _ hx => hx)
        (hq := fun o c _ b' hb' p hp' => Or.inr ⟨b', hb', hp'⟩) (hl := fun o c _ b hb => hb)
        (fun o c hc r hr hn => by
          cases hk : HoonMap.get s'.g.cond r with
          | none => rfl
          | some e =>
            rcases w.cond_new r e hk with h' | ⟨h', _⟩
            · have hn' : HoonMap.get s.g.cond r = Option.none := hn
              rw [hn'] at h'; cases h'
            · have : r < s.g.re := by
                rcases hr with hr | ⟨hk0, rfl⟩
                · exact hok.ned_lt o c hc r hr
                · exact (hok.soft.regs o c hc).2 hk0
              omega) (fun o c _ b hb => hb)
        (he := fun o c _ _ ep _ _ b hx hn => ⟨⟨[], hx⟩, hn⟩)),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, h.zero⟩
  · obtain ⟨rank, h1, h2⟩ := h.acyc
    refine ⟨rank, h1, fun o e he hk => ?_⟩
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h2 o e0 he0 hk
  · intro k e hk
    rcases w.cond_new k e hk with h' | ⟨_, b, c, _⟩
    · exact ⟨Nat.lt_of_lt_of_le (hok.cond k e h').1 w.re_le, Nat.lt_of_lt_of_le (hok.cond k e h').2 w.re_le⟩
    · exact ⟨b, c⟩
  · intro l p hl
    have := hok.sofp l p (hsp l p hl)
    rw [w.soft]
    cases hs : HoonMap.get s.soft p.o with
    | none => rw [hs] at this; cases this
    | some _ => rfl
  · intro o e he
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.key o e0 he0
  · intro o e he hk
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.out o e0 he0 hk
  · intro o e he
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.regs o e0 he0
  · intro o e he x hx
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    rcases List.mem_append.1 hx with hx | hx
    · exact w.rreg o x hx
    · exact h.soft.req o e0 he0 x hx
  · intro l p hl
    exact h.soft.lab l p (hsp l p hl)
  · intro o e he hk2 ep body ha
    obtain ⟨e0, he0, rfl⟩ := w.soft_some he
    exact h.soft.epi o e0 he0 hk2 ep body ha

/-- The open code of the state that a walk with records leaves. -/
theorem WkS.unpM {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hok : StOK s) (o : Nat) :
    HoonMap.get (unpM s'.g) o = (HoonMap.get (unpM s.g) o).map fun b =>
      ⟨b.par, (K o).map (renPole (unproxy s'.g.cond)) ++ b.body, b.fin⟩ := by
  have hu : ∀ x, x < s.g.re → unproxy s'.g.cond x = unproxy s.g.cond x := fun x hx => unproxy_congr (w.cond_old x hx)
  rw [get_unpM, get_unpM]
  have hb := w.prep.blocks o
  have hb' : HoonMap.get s'.g.blocks o =
      (HoonMap.get s.g.blocks o).map fun b => ⟨b.par, K o ++ b.body, b.fin⟩ := hb
  rw [hb']
  cases hg : HoonMap.get s.g.blocks o with
  | none => rfl
  | some b =>
    have e := renBlob_congr _ _ b (fun x hx => hu x (hok.defs o b hg x (by simp [hx])))
      (fun p hp x hx => hu x (hok.uses o b hg x (by
        simp only [List.mem_append, List.mem_flatMap]; exact Or.inl ⟨p, hp, hx⟩)))
      (fun x hx => hu x (hok.uses o b hg x (by simp [hx])))
    simp only [renBlob, Blob.mk.injEq] at e
    simp only [Option.map_some, renBlob, List.map_append, Option.some.injEq, Blob.mk.injEq]
    exact ⟨e.1, by rw [e.2.1], e.2.2⟩

/-- **(REC-W) is kept by a walk that records** (`+kern`, `+collapse-lazy-atom`; fortieth run): the walk puts no
op in front of the block of a bond (`WkS.nil`, `hnb`); the registers of its records at a call are distinct
(`WkS.rdis`), and each is new or a register of a request of the walk (`WkS.rnew`), which nothing of the state
before wrote ((ONCE), `hN`). -/
theorem WkS.recW {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (W : WkS N P Q s s' L K R) (hok : StOK s)
    (hnb : ∀ q ∈ L, HoonMap.get s.soft q.o = none) (hnd : (regsOf L).Nodup)
    (hlt : ∀ r ∈ regsOf L, r < s.g.re) (hN : ∀ r ∈ regsOf L, NoDef s r) (hW : RecW s) : RecW s' := by
  refine hW.stepN (fun o c' hc' => ?_)
  obtain ⟨c, hc, rfl⟩ := W.soft_some hc'
  refine ⟨c, R o, hc, rfl, W.rdis hnd hlt o, fun q hq r hr => ?_, fun b' hb' => ?_⟩
  · rcases W.rnew o q hq r hr with h | ⟨q0, hq0, hr0⟩
    · exact NoDef.of_ge hok h
    · exact hN r (List.mem_flatMap.2 ⟨q0, hq0, hr0⟩)
  · have hK : K o = [] := W.nil o (List.filter_eq_nil_iff.2 fun q hq hqo => by
      have e : q.o = o := by simpa using hqo
      have := hnb q hq
      rw [e, hc] at this; cases this)
    rw [W.unpM hok o, hK] at hb'
    cases hb0 : HoonMap.get (Raw.unpM s.g) o with
    | none => rw [hb0] at hb'; cases hb'
    | some b =>
      rw [hb0] at hb'
      cases hb'
      exact ⟨b, [], rfl, rfl, fun d hd => by cases hd⟩

/-- A walk with records opens no call and keeps `last` and `plain` of every call (thirtieth run, (OWN));
since the fortieth run its frame carries (REC-W), for requests at distinct registers of the state that nothing
wrote ((ONCE)). -/
theorem WkS.ownAll {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hsh : ∀ q ∈ L, ShQ s q)
    (hN : NodesOK s.sofp) (hok : StOK s) (hnb : ∀ q ∈ L, HoonMap.get s.soft q.o = none)
    (hnd : (regsOf L).Nodup) (hlt : ∀ r ∈ regsOf L, r < s.g.re) (hNd : ∀ r ∈ regsOf L, NoDef s r)
    (hnm : ∀ q ∈ L, NormT q.sur.ned) : OwnAll s s' := by
  refine ⟨fun x c' hc' => ?_, fun h => h.walk w.sofp w.soft hN (fun o => ⟨(w.rnd hN o).1, fun m hm =>
    (w.rnd hN o).2 m (fun q hq p hp ho => hm q.o (List.mem_map.2 ⟨q, hq, rfl⟩) p hp ho)⟩),
    BK.mk (fun al _ hB => w.bondPos hB al hok hnb) (w.recW hok hnb hnd hlt hNd)⟩
  obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'
  refine ⟨x, e0, he0, rfl, rfl, rfl, fun q hq => ?_, rfl, rfl⟩
  rcases List.mem_append.1 hq with hq | hq
  · have hR := w.rsh x e0.ned (fun q0 hq0 p hp ho => (hsh q0 hq0).sh p hp e0 (by rw [ho]; exact he0)) q hq
    exact Or.inr ⟨⟨hR.1, hR.2, w.rpre x q hq, fun axs hax =>
      w.rfit x axs (axs_new hok he0 hax) (fun q0 hq0 p hp ho =>
        (hsh q0 hq0).fits hok (regsOf_nodup_mem hnd q0 hq0) hp (c := e0) (by rw [ho]; exact he0) hax) q hq⟩,
      w.rnorm x (fun q0 hq0 p hp ho =>
        ⟨((hsh q0 hq0).sh p hp e0 (by rw [ho]; exact he0)).2, hnm q0 hq0⟩) q hq⟩
  · exact Or.inl hq

/-- (DEFS) of a walk with records: an op put in front defines a new register or a register of a request, and so
does a record; no soft call changes its `pro`. -/
theorem WkS.defs {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hok : StOK s) :
    Defs s s' (fun x => x ∈ regsOf L) := by
  refine Defs.ofU (Defs.prepB (fun o => (K o).map (renPole (unproxy s'.g.cond))) (w.unpM hok)
    (fun o p hp d hd => ?_)) (fun o c' hc' hk => ?_) (fun o c' hc' q hq x hx => ?_)
  · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    have e : Opt.aliasDst (renPole (unproxy s'.g.cond) p0) = (Opt.aliasDst p0).map (unproxy s'.g.cond) := by
      cases p0 <;> rfl
    rw [e] at hd
    cases hd0 : Opt.aliasDst p0 with
    | none => rw [hd0] at hd; cases hd
    | some d0 =>
      rw [hd0] at hd
      simp only [Option.map_some, Option.some.injEq] at hd
      obtain ⟨a, b⟩ := w.dfs o p0 hp0 d0 hd0
      have : unproxy s'.g.cond d0 = d0 := by unfold unproxy; rw [a]
      rw [← hd, this]; exact b
  · rw [w.soft] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c =>
      rw [hc] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      exact Or.inr (Or.inr ⟨o, c, hc, hk, rfl⟩)
  · rw [w.soft] at hc'
    cases hc : HoonMap.get s.soft o with
    | none => rw [hc] at hc'; cases hc'
    | some c =>
      rw [hc] at hc'
      simp only [Option.map_some, Option.some.injEq] at hc'
      subst hc'
      rcases List.mem_append.1 hq with hq | hq
      · rcases w.rnew o q hq x hx with h | ⟨q0, hq0, h⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl (List.mem_flatMap.2 ⟨q0, hq0, h⟩))
      · exact Or.inr (Or.inr ⟨o, c, hc, q, hq, hx⟩)

/-- A request of the riders at a block is the sure part of a rider there, or the request of an entry. -/
theorem riders_mem {t : Nat} {rs : List Rider} {q : Req} (h : q ∈ riders t rs) : q.o = t ∨ q ∈ ridersE rs := by
  simp only [riders, List.mem_flatMap] at h
  obtain ⟨r, hr, hq⟩ := h
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact Or.inl rfl
  · exact Or.inr (List.mem_flatMap.2 ⟨r, hr, hq⟩)

/-- A walk with records meets the clause of SPEC-CASES 7.4 (b) for the registers of its requests. -/
theorem WkS.reqOld {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) : ReqOld s s' (regsOf L) := by
  intro o _ c' hc'
  rw [w.soft] at hc'
  cases hs : HoonMap.get s.soft o with
  | none => rw [hs] at hc'; cases hc'
  | some c =>
    rw [hs] at hc'
    simp only [Option.map_some, Option.some.injEq] at hc'
    subst hc'
    refine ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => ?_⟩
    rcases List.mem_append.1 hx with hx | hx
    · exact Or.inr (fun r hr => (w.rnew o x hx r hr).imp id (fun ⟨q, hq, hrq⟩ => List.mem_flatMap.2 ⟨q, hq, hrq⟩))
    · exact Or.inl hx

/-! ## 3b. The pass of (HOME): `+kern` and `+kerf` as steps of the families (run 38)

### The gate at a block -/

/-- **(USES) of the gate of `+kern` at a block**: a step at the block of the entry; the ops name `r`, registers of
the entry's need and new registers, and a new proxy stands for `r`. -/
theorem kernGate_use {r o oL : Nat} {sur : Sure LS} {g g' : Gen TM}
    (h : kernGate r o oL sur g = some ((), g')) (hok : GOK g) (hr : r < g.re)
    (hrc : HoonMap.get g.cond r = none) (ho : oL < g.bo)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < g.re ∧ HoonMap.get g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup) :
    StepU g g' (· = oL) (fun tag => HoonMap.get g.tags oL = some tag) ∧
      UseG g g' oL (fun y => y = r ∨ y ∈ flattenNeed sur.ned) := by
  unfold kernGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hd := hok.nodrop
  obtain ⟨hg1, hre1, hndn, hreg', hlreg, _, _⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd
    (fun y hy => (hsreg y hy).1)
  have s1 : StepU g g1 (· = oL) (fun tag => HoonMap.get g.tags oL = some tag) := by
    rw [hg1]; exact (step_reN g hd _ hre1 _ _).toU
  have ok1 : GOK g1 := s1.ok hok
  have hU1 : unpM g1 = unpM g := by rw [hg1]; rfl
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have ht1 : g1.tags = g.tags := by rw [hg1]
  have hb1 : g1.bo = g.bo := by rw [hg1]
  have hreg1 : ∀ y, y ∈ flattenNeed sur.ned ∨ (g.re ≤ y ∧ y < g1.re) →
      y < g1.re ∧ HoonMap.get g1.cond y = none := by
    intro y hy
    rcases hy with hy | hy
    · exact ⟨by have := (hsreg y hy).1; omega, by rw [hc1]; exact (hsreg y hy).2⟩
    · exact ⟨hy.2, by rw [hc1]; exact hok.cond_none hy.1⟩
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    obtain ⟨_, hgg⟩ := pureC_some h
    subst hgg
    have U0 := UseG.refl hok oL (fun y => y = r ∨ y ∈ flattenNeed sur.ned)
    exact ⟨s1, ⟨fun y b' hy hb' z hz => U0.new y b' hy (by rw [← hU1]; exact hb') z hz,
      fun k e hk => Or.inl (by rw [← hc1]; exact hk),
      fun y b' hy hb' z hz => U0.par y b' hy (by rw [← hU1]; exact hb') z hz⟩⟩
  · rw [if_neg hne] at h
    obtain ⟨u, ga, ha, h⟩ := bindC_some h
    obtain ⟨src, g2, h2, h⟩ := bindC_some h
    obtain ⟨ops, g3, h3, h4⟩ := bindC_some h
    -- the ops of the looks
    obtain ⟨sA, hcA, hreA, hboA, huA⟩ := stepU_addOps (Tg := fun tag => HoonMap.get g.tags oL = some tag) ha ok1
      (fun p hp y hy => (hreg1 y (hlreg p hp y hy)).1)
    have okA : GOK ga := sA.ok ok1
    have UA : UseG g ga oL (fun y => y = r ∨ y ∈ flattenNeed sur.ned) :=
      useG_leaf (g2 := g1) hok okA (by rw [hc1]; exact hg1) ha (fun b hb => huA b (by rw [hU1]; exact hb)) hcA
        (fun k e hk => Or.inl (by rw [← hc1]; exact hk))
        (fun p hp y hy => by
          rw [unproxy_fix (hreg1 y (hlreg p hp y hy)).2]
          exact (hlreg p hp y hy).elim (fun h' => Or.inr (Or.inr h')) (fun h' => Or.inl h'.1))
    have hdA : ga.drop = false := okA.nodrop
    have hcA' : ga.cond = g.cond := hcA.trans hc1
    have htA : HoonMap.get ga.tags oL = HoonMap.get g.tags oL := by
      rw [sA.tags oL (by rw [hb1]; exact ho), ht1]
    -- the source: `r`, or a new proxy of it
    have hsrc : g2 = { ga with re := g2.re, cond := g2.cond } ∧ ga.re ≤ g2.re ∧ src < g2.re ∧
        (∀ k, k < ga.re → HoonMap.get g2.cond k = HoonMap.get ga.cond k) ∧
        (∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get ga.cond k = some e ∨
          (ga.re ≤ k ∧ k < g2.re ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2)) ∧
        unproxy g2.cond src = r := by
      by_cases hoo : oL = o
      · rw [if_pos hoo] at h2
        have h2' : some (r, ga) = some (src, g2) := h2
        cases h2'
        refine ⟨rfl, Nat.le_refl _, by rw [hreA]; omega, fun k _ => rfl, fun k e hk => Or.inl hk, ?_⟩
        unfold unproxy; rw [hcA', hrc]
      · rw [if_neg hoo] at h2
        obtain ⟨tag, htag, rfl, rfl⟩ := proxy_some h2 hdA
        refine ⟨rfl, Nat.le_succ _, Nat.lt_succ_self _, fun k hk => ?_, fun k e hk => ?_, ?_⟩
        · show HoonMap.get (HoonMap.put ga.cond ga.re (r, tag)) k = _
          rw [HoonMap.get_put, if_neg (by omega)]
        · have hk' : HoonMap.get (HoonMap.put ga.cond ga.re (r, tag)) k = some e := hk
          rw [HoonMap.get_put] at hk'
          by_cases hkk : k = ga.re
          · rw [if_pos hkk] at hk'
            cases hk'
            exact Or.inr ⟨by omega, by show k < ga.re + 1; omega, rfl, by rw [← htA]; exact htag⟩
          · rw [if_neg hkk] at hk'
            exact Or.inl hk'
        · show unproxy (HoonMap.put ga.cond ga.re (r, tag)) ga.re = r
          simp [unproxy, HoonMap.get_put]
    obtain ⟨hg2, hre2, hsl, hco, hcn, hur⟩ := hsrc
    -- `+kern-need`
    obtain ⟨hg3, hre3, hregK⟩ := kernNeed_regs h3
    have e3 : g3.cond = g2.cond := by rw [hg3]
    have hrest : g3 = { ga with re := g3.re, cond := g3.cond } := by
      rw [e3]
      conv => lhs; rw [hg3, hg2]
    have hre23 : ga.re ≤ g3.re := Nat.le_trans hre2 hre3
    have hco3 : ∀ k, k < ga.re → HoonMap.get g3.cond k = HoonMap.get ga.cond k := fun k hk => by
      rw [e3]; exact hco k hk
    have hcn3 : ∀ k e, HoonMap.get g3.cond k = some e → HoonMap.get ga.cond k = some e ∨
        (ga.re ≤ k ∧ k < g3.re ∧ e.1 < g3.re ∧ HoonMap.get g.tags oL = some e.2 ∧ e.1 = r) := fun k e hk => by
      rw [e3] at hk
      rcases hcn k e hk with h' | ⟨a, b, c, d⟩
      · exact Or.inl h'
      · exact Or.inr ⟨a, by omega, by rw [c]; omega, d, c⟩
    -- a register of the ops, as the open code reads it
    have hnone3 : ∀ y, g2.re ≤ y → HoonMap.get g3.cond y = none := by
      intro y hy
      cases e : HoonMap.get g3.cond y with
      | none => rfl
      | some v =>
        exfalso
        rw [e3] at e
        rcases hcn y v e with h' | ⟨_, b, _⟩
        · rw [okA.cond_none (by omega)] at h'; cases h'
        · omega
    have hold3 : ∀ y, y < g1.re → HoonMap.get g1.cond y = none → HoonMap.get g3.cond y = none := by
      intro y hy hn
      rw [hco3 y (by rw [hreA]; exact hy), hcA]; exact hn
    have hKreg : ∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p,
        x < g3.re ∧ (ga.re ≤ unproxy g3.cond x ∨ unproxy g3.cond x = r ∨ unproxy g3.cond x ∈ flattenNeed ned') := by
      intro p hp x hx
      rcases hregK p hp x hx with rfl | hx' | hx'
      · exact ⟨by omega, Or.inr (Or.inl (by rw [e3]; exact hur))⟩
      · have h5 := hreg1 x (hreg' x hx')
        refine ⟨by rw [hreA] at hre23; omega, Or.inr (Or.inr ?_)⟩
        rw [unproxy_fix (hold3 x h5.1 h5.2)]; exact hx'
      · refine ⟨hx'.2, Or.inl ?_⟩
        rw [unproxy_fix (hnone3 x hx'.1)]; omega
    obtain ⟨sB, hcB, hreB, huB⟩ := leaf_opsU (Tg := fun tag => HoonMap.get g.tags oL = some tag) okA
      (by rw [hboA, hb1]; exact ho) hrest hre23 hco3
      (fun k e hk => (hcn3 k e hk).imp id (fun h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩)) h4
      (fun p hp x hx => (hKreg p hp x hx).1)
      (fun k e hk => (hcn3 k e hk).imp id (fun h' => by
        rw [h'.2.2.2.2]; exact hold3 r (by omega) (by rw [hc1]; exact hrc)))
    have ok' : GOK g' := sB.ok okA
    have UB : UseG ga g' oL (fun y => y = r ∨ y ∈ flattenNeed ned') :=
      useG_leaf (g2 := g3) okA ok' hrest h4 huB hcB
        (fun k e hk => (hcn3 k e hk).imp id (fun h' => ⟨h'.1, Or.inr (Or.inl h'.2.2.2.2)⟩))
        (fun p hp x hx => (hKreg p hp x hx).2)
    refine ⟨(s1.trans sA (fun _ _ h => h)).trans sB (fun _ _ h => h),
      UseG.trans hok UA (s1.trans sA (fun _ _ h => h)) UB sB (Or.inl rfl) (fun y hy => ?_)⟩
    rcases hy with h' | h'
    · exact Or.inr (Or.inl h')
    · exact (hreg' y h').elim (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inl h2.1)

/-! ### A gate that asks at a soft label -/

/-- **(FAM-HOME) across a gate that asks at a soft label** (the gates of `+kern` and `+collapse-lazy-atom`):
`re-gen` grows to `n`, and either nothing else happens but the label retired, or `n` becomes a proxy of `r` and
the call of the label gets the record `(n, ned', ..)`.  `r` is in no family; a register of `ned'` is of the family
of that call, or new (at or above `re-gen` of the state before). -/
theorem FamHome.ask {s s' : GenSf TM} {r n oL : Nat} {ned' : Need} {sp : SoftPart} (h : FamHome s)
    (hok : StOK s) (hn : s.g.re ≤ n) (hr : NoFam s r) (hrlt : r < s.g.re) (hrc : HoonMap.get s.g.cond r = none)
    (hned : ∀ x ∈ flattenNeed ned',
      (∀ c, HoonMap.get s.soft sp.o = some c → Fam s sp.o c x) ∨ (s.g.re ≤ x ∧ x < n))
    (hs' : s' = ⟨{ s.g with re := n }, s.soft, HoonMap.del s.sofp oL⟩ ∨
      ∃ tag node pre c, HoonMap.get s.soft sp.o = some c ∧
        s' = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) },
          HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }, HoonMap.del s.sofp oL⟩) :
    FamHome s' ∧ FamFr s s' := by
  rcases hs' with rfl | ⟨tag, node, pre, c, hc, rfl⟩
  · exact h.frame hok rfl (fun _ _ _ => rfl) (fun y b' hb' x hx => Or.inr ⟨b', hb', hx⟩)
      (fun y b' hb' x hx => Or.inr ⟨b', hb', hx⟩) (fun k e hk => Or.inl hk) (fun _ _ => rfl)
      (fun y b' hb' x hx => Or.inr ⟨b', hb', hx⟩)
  · have hd := hok.nodrop
    -- the proxy
    have s1 : Step s.g { s.g with re := n } (fun _ => False) (fun _ => True) := step_reN s.g hd n hn _ _
    have ok1 : GOK ({ s.g with re := n } : Gen TM) := s1.ok hok.gok
    have s2 : Step ({ s.g with re := n } : Gen TM)
        ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM) (fun _ => False)
        (fun _ => True) :=
      step_proxy ({ s.g with re := n } : Gen TM) ok1 r (show r < n by omega) tag (fun _ => False) (fun _ => True)
        trivial hrc
    have st := s1.trans s2 (fun _ _ h => h)
    obtain ⟨sm, hsm⟩ : ∃ sm : GenSf TM,
        sm = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) }, s.soft, s.sofp⟩ := ⟨_, rfl⟩
    have okm : StOK sm := by rw [hsm]; exact st.okS s rfl hok (fun _ _ hx => hx.elim)
    have hbo : sm.g.bo = s.g.bo := by rw [hsm]
    have hU : ∀ y, HoonMap.get (unpM sm.g) y = HoonMap.get (unpM s.g) y := by
      intro y
      by_cases hy : y < s.g.bo
      · rw [hsm]; exact st.frameU hok.gok y hy (fun hx => hx)
      · rw [hok.unpM_none (Nat.le_of_not_lt hy), okm.unpM_none (by rw [hbo]; exact Nat.le_of_not_lt hy)]
    have hgetc : ∀ k, HoonMap.get sm.g.cond k = if k = n then some (r, tag) else HoonMap.get s.g.cond k := by
      intro k
      rw [hsm]
      show HoonMap.get (HoonMap.put s.g.cond n (r, tag)) k = _
      rw [HoonMap.get_put]
    have hun : ∀ x, x < s.g.re → unproxy sm.g.cond x = unproxy s.g.cond x := fun x hx =>
      unproxy_congr (by rw [hgetc, if_neg (by omega)])
    have hsoft : sm.soft = s.soft := by rw [hsm]
    obtain ⟨hm, fm⟩ := h.frame (sb := sm) hok hsoft (fun o _ _ => hU o)
      (fun y b' hb' x hx => Or.inr ⟨b', by rw [← hU]; exact hb', hx⟩)
      (fun y b' hb' x hx => Or.inr ⟨b', by rw [← hU]; exact hb', hx⟩)
      (fun k e hk => by
        rw [hgetc] at hk
        by_cases hkn : k = n
        · rw [if_pos hkn] at hk; cases hk
          exact Or.inr ⟨NoFam.of_ge hok (by omega), hr⟩
        · rw [if_neg hkn] at hk; exact Or.inl hk)
      hun (fun y b' hb' x hx => Or.inr ⟨b', by rw [← hU]; exact hb', hx⟩)
    -- the record
    have hcm : HoonMap.get sm.soft sp.o = some c := by rw [hsoft]; exact hc
    have hsrcU : unproxy sm.g.cond n = r := by
      unfold unproxy; rw [hgetc, if_pos rfl]
    have hU' : ∀ x, s.g.re ≤ x → x < n → Unused sm x := by
      intro x h1 h2
      have U0 := Unused.of_ge hok h1
      refine ⟨fun y b hb => U0.blk y b (by rw [← hU]; exact hb), ?_, fun k e hk => ?_, fun y e' he' => ?_,
        fun y b hb => U0.par y b (by rw [← hU]; exact hb)⟩
      · rw [hgetc, if_neg (by omega)]; exact U0.nprox
      · rw [hgetc] at hk
        by_cases hkn : k = n
        · rw [if_pos hkn] at hk; cases hk
          show r ≠ x; omega
        · rw [if_neg hkn] at hk; exact U0.ndef k e hk
      · have he0 : HoonMap.get s.soft y = some e' := by rw [← hsoft]; exact he'
        obtain ⟨a, b, c0⟩ := U0.call y e' he0
        refine ⟨a, b, fun q hq => ⟨?_, (c0 q hq).2⟩⟩
        rw [hun q.1 (hok.soft.req y e' he0 q hq).1]; exact (c0 q hq).1
    obtain ⟨h', gr, kp⟩ := hm.recordN
      (sb := ⟨sm.g, HoonMap.put sm.soft sp.o { c with req := (n, ned', node, pre) :: c.req },
        HoonMap.del s.sofp oL⟩)
      okm rfl (q := (n, ned', node, pre)) hcm
      (by show HoonMap.get (HoonMap.put sm.soft sp.o _) sp.o = _; rw [HoonMap.get_put, if_pos rfl])
      (fun o ho => by show HoonMap.get (HoonMap.put sm.soft sp.o _) o = _; rw [HoonMap.get_put, if_neg ho])
      (by show NoFam sm (unproxy sm.g.cond n); rw [hsrcU]; exact fm.noFam hr hrlt)
      (fun x _ U => by
        show unproxy sm.g.cond n ≠ x
        rw [hsrcU]
        exact U.ndef n (r, tag) (by rw [hgetc, if_pos rfl]))
      (fun x hx => (hned x hx).elim
        (fun h1 => by
          obtain ⟨c', hc', hf⟩ := fm.grow sp.o c x hc (h1 c hc)
          rw [hcm] at hc'; cases hc'
          exact Or.inl hf)
        (fun h2 => Or.inr (hU' x h2.1 h2.2)))
    have fr : FamFr s (⟨sm.g, HoonMap.put sm.soft sp.o { c with req := (n, ned', node, pre) :: c.req },
        HoonMap.del s.sofp oL⟩ : GenSf TM) := by
      refine ⟨fun o c' x hc' hf hx => ?_, fun o c0 x hc0 hf => ?_⟩
      · rcases kp o c' x hc' hf with ⟨e, he, hfe⟩ | ⟨ho, hxq, _⟩
        · exact fm.old o e x he hfe hx
        · rcases hned x hxq with h1 | h1
          · rw [ho]; exact ⟨c, hc, h1 c hc⟩
          · omega
      · obtain ⟨e, he, hfe⟩ := fm.grow o c0 x hc0 hf
        exact gr o e x he hfe
    subst hsm
    exact ⟨h', fr⟩

/-- **The gate of `+kern` at a soft label asks**: `re-gen` grows to some `n`; the need of the looks is of
registers of the entry's need or of registers from the old `re-gen` to `n`; and either only the label is retired
(the need asks for nothing), or `n` becomes a proxy of `r` with the tag of the block of the bond and the call of
the label gets the record of that need. -/
theorem kernGateS_soft {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} {sp : SoftPart}
    (h : kernGateS r o oL sur s = some ((), s')) (hp : HoonMap.get s.sofp oL = some sp) (hok : StOK s)
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re) :
    ∃ n ned', s.g.re ≤ n ∧ (∀ x ∈ flattenNeed ned', x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < n)) ∧
      (s' = ⟨{ s.g with re := n }, s.soft, HoonMap.del s.sofp oL⟩ ∨
        ∃ tag node pre c, HoonMap.get s.soft sp.o = some c ∧
          s' = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) },
            HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req },
            HoonMap.del s.sofp oL⟩) := by
  unfold kernGateS at h
  obtain ⟨sof, s1, h0, h⟩ := bind_some h
  have h0' : some (HoonMap.get s.sofp oL, s) = some (sof, s1) := h0
  rw [hp] at h0'
  cases h0'
  obtain ⟨u, s2, hl, h⟩ := bind_some h
  obtain ⟨_, hs2⟩ := softLookA_some hl
  rw [hs2] at h
  obtain ⟨⟨ned', lop⟩, s3, h3, h⟩ := bind_some h
  obtain ⟨g1, h3', rfl⟩ := liftS_some h3
  dsimp only at h
  obtain ⟨hg1, hre1, _, hreg', _⟩ := sureRequireLook_sem sur s.g g1 ned' lop h3' hnd hlt
  have hd1 : g1.drop = false := by rw [hg1]; exact hok.nodrop
  refine ⟨g1.re, ned', hre1, hreg', ?_⟩
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    obtain rfl := softEnd_some h
    left
    show (⟨g1, s.soft, HoonMap.del s.sofp oL⟩ : GenSf TM) = _
    rw [hg1]
  · rw [if_neg hne] at h
    by_cases hl1 : lop ≠ []
    · rw [if_pos hl1] at h
      have h2 : (Option.none : Option (Unit × GenSf TM)) = some ((), s') := h
      cases h2
    have hl0 : lop = [] := Classical.not_not.1 hl1
    subst hl0
    rw [if_neg (fun hh => hh rfl)] at h
    obtain ⟨src, s4, h4, h⟩ := bind_some h
    obtain ⟨g2, h4', rfl⟩ := liftS_some h4
    obtain ⟨tag, _, rfl, rfl⟩ := proxy_some h4' hd1
    obtain ⟨u2, s5, h5, h⟩ := bind_some h
    obtain ⟨p', node', pre', c, hp', _, hc, rfl⟩ := softAsk_some h5 hd1
    have hp'' : HoonMap.get s.sofp oL = some p' := hp'
    rw [hp] at hp''
    cases hp''
    have hc' : HoonMap.get s.soft sp.o = some c := hc
    obtain rfl := softEnd_some h
    right
    refine ⟨tag, node', pre', c, hc', ?_⟩
    show (⟨{ g1 with re := g1.re + 1, cond := HoonMap.put g1.cond g1.re (r, tag) },
      HoonMap.put s.soft sp.o { c with req := (g1.re, ned', node', pre') :: c.req },
      HoonMap.del s.sofp oL⟩ : GenSf TM) = _
    have hc1 : g1.cond = s.g.cond := by rw [hg1]
    rw [hc1]
    conv => lhs; rw [hg1]

/-! ### The gate at any entry, and the walk -/

/-- **(FAM-HOME) across the gate of `+kern`** at an entry at a block (a home block of no open call, its need of
registers in no family) or at a soft label (its need of registers of the family of the call of the label). -/
theorem FamHome.atKernGateS {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} (h : FamHome s) (hok : StOK s)
    (hg : kernGateS r o oL sur s = some ((), s')) (hr : NoFam s r) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup)
    (hB : HoonMap.get s.sofp oL = none → oL < s.g.bo ∧
      (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c oL) ∧ ∀ y ∈ flattenNeed sur.ned, NoFam s y)
    (hS : ∀ sp, HoonMap.get s.sofp oL = some sp → ∀ y ∈ flattenNeed sur.ned,
      ∃ c, HoonMap.get s.soft sp.o = some c ∧ Fam s sp.o c y) :
    FamHome s' ∧ FamFr s s' := by
  cases hp : HoonMap.get s.sofp oL with
  | none =>
    obtain ⟨e1, e2, hg0⟩ := twin_kernGate (D := fun x => x = oL) r o oL sur rfl s () s' hg
      (fun x hx => by rw [hx]; exact hp)
    obtain ⟨hlt, hno, hsn⟩ := hB hp
    obtain ⟨st, U⟩ := kernGate_use hg0 hok.gok hrlt hrc hlt hsreg hnd
    obtain ⟨fa, fb⟩ := h.use hok st U hno (fun y hy => hy.elim (fun e => by rw [e]; exact hr) (hsn y))
    have es : (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) = s' := by
      cases s' with
      | mk g1 a b =>
        have e1' : a = s.soft := e1
        have e2' : b = s.sofp := e2
        subst e1' e2'; rfl
    rw [es] at fa fb
    exact ⟨fa, fb⟩
  | some sp =>
    obtain ⟨n, ned', hn, hreg', hs'⟩ := kernGateS_soft hg hp hok hnd (fun x hx => (hsreg x hx).1)
    exact h.ask hok hn hr hrlt hrc (fun x hx => (hreg' x hx).imp (fun h1 c hc => by
      obtain ⟨c0, hc0, hf⟩ := hS sp hp x h1
      rw [hc] at hc0; cases hc0; exact hf) id) hs'

/-- What the walk of `+kern` over the entries asks of them for (FAM-HOME): every entry is at a label that
belongs to no call and is the block of no bond; an entry at a block is at a block of the state and its need is
of registers in no family ((GOAL-FREE)); the need of an entry at a soft label is of registers of the family of
the call of the label ((PEND-FAM)). -/
structure KernFamPre (s : GenSf TM) (ents : List (LazyEnt LS)) : Prop where
  own : ∀ e ∈ ents, Own s e.o
  nb : ∀ e ∈ ents, HoonMap.get s.soft e.o = none
  blk : ∀ e ∈ ents, HoonMap.get s.sofp e.o = none → e.o < s.g.bo ∧ ∀ y ∈ flattenNeed e.sure.ned, NoFam s y
  lab : ∀ e ∈ ents, ∀ sp, HoonMap.get s.sofp e.o = some sp → ∀ y ∈ flattenNeed e.sure.ned,
    ∃ c, HoonMap.get s.soft sp.o = some c ∧ Fam s sp.o c y

/-- **(FAM-HOME) across the walk of `+kern`** over entries at blocks and at soft labels. -/
theorem FamHome.atKernWalkS (r o : Nat) (v : Noun) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    FamHome s → StOK s → walkEntsS (kernGateS r o) es s = some ((), s') →
    (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre r s.g (es.map fun e => ⟨e.o, e.sure, v, whole⟩) →
    (∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) →
    (es.map (·.o)).Nodup → NoFam s r → KernFamPre s es → FamHome s' ∧ FamFr s s'
  | [], s, s', h, _, hw, _, _, _, _, _, _ => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact ⟨h, FamFr.refl s⟩
  | e :: rest, s, s', h, hok, hwk, hJ, hw, hcal, hnd, hr, pre => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre r s.g ([(⟨e.o, e.sure, v, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS r o v e.o e.sure s s1 h1 hJ hw'.left hcal
    have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
      intro x e1 he1 y hy
      obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
      exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
    rw [List.map_cons, List.nodup_cons] at hnd
    have hone : ∀ q ∈ [(⟨e.o, e.sure, v, whole⟩ : Req)], q.o = e.o := fun q hq => by
      rw [List.mem_singleton.1 hq]
    -- the state behind the gate is well formed
    have ok1 : StOK s1 := w1.ok hok
      ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).1))⟩,
        noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact pre.nb e hme)⟩
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < r ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, v, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, v, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨hw.lt y hm, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    -- the gate
    obtain ⟨hf1, f1⟩ := h.atKernGateS hok h1 hr hJ.1 hJ.2
      (fun y hy => ⟨Nat.lt_trans (hsreg e hme y hy).1 hJ.1, (hsreg e hme y hy).2⟩) hndp
      (fun hp => ⟨(pre.blk e hme hp).1, Own.noHome (pre.own e hme) (pre.nb e hme), (pre.blk e hme hp).2⟩)
      (pre.lab e hme)
    -- the rest of the entries behind the gate
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, if_neg (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    have hnf : ∀ e' ∈ rest, ∀ y ∈ flattenNeed e'.sure.ned, NoFam s y → NoFam s1 y := fun e' he' y hy n =>
      f1.noFam n (Nat.lt_trans (hsreg e' (List.mem_cons_of_mem _ he') y hy).1 hJ.1)
    have pre1 : KernFamPre s1 rest :=
      ⟨fun e' he' x c1 hc1 => by
          obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
          exact pre.own e' (List.mem_cons_of_mem _ he') x c0 hc0,
        fun e' he' => by
          rw [w1.soft, pre.nb e' (List.mem_cons_of_mem _ he')]; rfl,
        fun e' he' hp => by
          have hp0 : HoonMap.get s.sofp e'.o = none := by rw [← hsp e' he']; exact hp
          obtain ⟨b1, b2⟩ := pre.blk e' (List.mem_cons_of_mem _ he') hp0
          exact ⟨by rw [w1.bo]; exact b1, fun y hy => hnf e' he' y hy (b2 y hy)⟩,
        fun e' he' sp hp y hy => by
          have hp0 : HoonMap.get s.sofp e'.o = some sp := by rw [← hsp e' he']; exact hp
          obtain ⟨c, hc, hf⟩ := pre.lab e' (List.mem_cons_of_mem _ he') sp hp0 y hy
          exact f1.grow sp.o c y hc hf⟩
    obtain ⟨hf2, f2⟩ := FamHome.atKernWalkS r o v rest s1 s' hf1 ok1 h2 hJ1 (hw'.nextS w1) hcal1 hnd.2
      (f1.noFam hr hJ.1) pre1
    exact ⟨hf2, f1.trans f2 w1.re_le⟩

/-! ### `+kern` and `+kerf` as steps of the families -/

/-- **`+kern` as a step of the families** toward the need of the one new register: the head gate at the block
`o` with the sure part ((GOAL-FREE): its registers are in no family), then the walk over the entries; the new
register is in no family behind it. -/
theorem kern_famS {s s' : GenSf TM} {o : Nat} {laz : Lazy LS} {r : Nat}
    (hk : kernS o laz s = some (r, s')) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hkeys : KeysOK laz)
    (hOo : Own s o) : FamP s s' laz (ofSure ⟨Need.this r, HoonSet.empty⟩) := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  rintro ⟨hH, hGF, hPF⟩
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
  have hk' : walkLazyS (kernGateS s.g.re o) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ = some ((), s') ∧
      r = s.g.re := by
    unfold kernS at hk
    obtain ⟨r', s1, e1, hk⟩ := bind_some hk
    obtain ⟨g1, e1', hs1⟩ := liftS_some e1
    have e1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r', g1) := e1'
    cases e1''
    rw [hs1] at hk
    obtain ⟨sx, s2, eg, hk⟩ := bind_some hk
    have eg' : some ((⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM),
        (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (sx, s2) := eg
    cases eg'
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk
    obtain ⟨u, s3, hw, hp⟩ := bind_some hk
    have hp' : some (s.g.re, s3) = some (r, s') := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs : regsOf (about (A 0) o laz whole) = lazyRegs laz := regsOf_about _ _ laz whole
  -- the state with the new register has the same families
  have hH0 : FamHome (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    (hH.frame (sb := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hok rfl (fun _ _ _ => rfl) (fun y b' hb' x hx => Or.inr ⟨b', hb', hx⟩)
      (fun y b' hb' x hx => Or.inr ⟨b', hb', hx⟩) (fun k e hk => Or.inl hk) (fun r _ => rfl)
      (fun y b' hb' x hx => Or.inr ⟨b', hb', hx⟩)).1
  have f0 : FamFr s (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    FamFr.same rfl (fun _ _ _ => rfl)
  have hr0 : NoFam (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) s.g.re :=
    NoFam.of_ge hok (Nat.le_refl _)
  have hJ : s.g.re < s.g.re + 1 ∧ HoonMap.get s.g.cond s.g.re = none :=
    ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
  have hwp : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM) (about (A 0) o laz whole) :=
    ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re + 1 :=
    fun x e he y hy => Nat.lt_succ_of_lt ((hok.soft.regs x e he).1 y hy)
  -- the head gate, then the entries
  unfold walkLazyS at hw
  obtain ⟨u, s1, h1, h2⟩ := bind_some hw
  have hw' : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM)
      ([(⟨o, laz.sure, A 0, whole⟩ : Req)] ++ laz.ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hwp
  obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS s.g.re o (A 0) o laz.sure _ s1 h1 hJ hw'.left hcal
  have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
    intro x e1 he1 y hy
    obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
    exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
  have hk2 : ((laz.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk2
  have hone : ∀ q ∈ [(⟨o, laz.sure, A 0, whole⟩ : Req)], q.o = o := fun q hq => by
    rw [List.mem_singleton.1 hq]
  have ok1 : StOK s1 := w1.ok hok1
    ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).1))⟩,
      noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact hso)⟩
  have hsure : ∀ y ∈ flattenNeed laz.sure.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none := fun y hy =>
    ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩
  have hent : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  have hereg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y < s.g.re := fun e he y hy =>
    hG.regs y (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hy⟩))
  have hndp : (flattenNeed laz.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
  obtain ⟨hf1, f1⟩ := hH0.atKernGateS hok1 h1 hr0 hJ.1 hJ.2
    (fun y hy => ⟨Nat.lt_succ_of_lt (hsure y hy).1, (hsure y hy).2⟩) hndp
    (fun _ => ⟨hG.th_lt hok, Own.noHome hOo hso, fun y hy => hGF y (Or.inl hy)⟩)
    (fun sp hp => by
      have hp' : HoonMap.get s.sofp o = some sp := hp
      rw [hno] at hp'; cases hp')
  -- the entries behind the head gate
  have hsp : ∀ e ∈ laz.ents, HoonMap.get s1.sofp e.o = none ∨ HoonMap.get s1.sofp e.o = HoonMap.get s.sofp e.o :=
    fun e he => by
      rw [w1.sofp]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsp0 : ∀ e ∈ laz.ents, HoonMap.get s1.sofp e.o = none → HoonMap.get s.sofp e.o = none := fun e he hp => by
    have h := w1.sofp e.o
    rw [hp] at h
    split at h
    · rename_i hm
      rw [List.map_singleton, List.mem_singleton] at hm
      have hm' : e.o = o := hm
      rw [hm']; exact hno
    · exact h.symm
  have hsp1 : ∀ e ∈ laz.ents, ∀ sp, HoonMap.get s1.sofp e.o = some sp → HoonMap.get s.sofp e.o = some sp :=
    fun e he sp hp => by
      have h := w1.sofp e.o
      rw [hp] at h
      split at h
      · cases h
      · exact h.symm
  have pre1 : KernFamPre s1 laz.ents :=
    ⟨fun e he x c1 hc1 => by
        obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
        exact hG.own.ent _ (hent e he) x c0 hc0,
      fun e he => by
        rw [w1.soft]
        have h : HoonMap.get s.soft e.o = none := EntAt.soft_none hok (hG.ent _ (hent e he))
        show (HoonMap.get s.soft e.o).map _ = none
        rw [h]; rfl,
      fun e he hp => by
        have hp0 := hsp0 e he hp
        have hb : e.o < s.g.bo := by
          rcases hG.ent _ (hent e he) with ⟨hb, _⟩ | hl
          · exact unpM_lt hok hb
          · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
            rw [hp0] at hl'; cases hl'
        exact ⟨by rw [w1.bo]; exact hb, fun y hy =>
          f1.noFam (hGF y (Or.inr ⟨e, he, hp0, hy⟩)) (Nat.lt_succ_of_lt (hereg e he y hy))⟩,
      fun e he sp hp y hy => by
        obtain ⟨c, hc, hf⟩ := hPF e he sp (hsp1 e he sp hp) y hy
        exact f1.grow sp.o c y hc hf⟩
  obtain ⟨hf2, f2⟩ := FamHome.atKernWalkS s.g.re o (A 0) laz.ents s1 s' hf1 ok1 h2 hJ1 (hw'.nextS w1) hcal1 hk2
    (f1.noFam hr0 hJ.1) pre1
  have hr2 : NoFam s' s.g.re := f2.noFam (f1.noFam hr0 hJ.1) hJ1.1
  refine ⟨⟨hf2, fun x hx => ?_, fun e he => by cases he⟩,
    f0.trans (f1.trans f2 w1.re_le) (Nat.le_succ _)⟩
  rcases hx with hx | ⟨e, he, _⟩
  · have hx' : x ∈ [s.g.re] := hx
    rw [List.mem_singleton.1 hx']; exact hr2
  · cases he

/-- **`+kerf` as a step of the families**: the hop block names no register and is the block of no bond; then
`+kern` at it. -/
theorem kerf_famS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) : FamP s s' laz (ofSure ⟨Need.this r, HoonSet.empty⟩) := by
  have hk : kernS s.g.bo laz (hopS s th) = some (r, s') ∧ o = s.g.bo := by
    unfold kerfS at h
    obtain ⟨o', s1, he, h⟩ := bind_some h
    rw [emit_eq s _ hok.nodrop] at he
    cases he
    obtain ⟨r', s2, hk, h⟩ := bind_some h
    have h' : some ((s.g.bo, r'), s2) = some ((o, r), s') := h
    cases h'
    exact ⟨hk, rfl⟩
  obtain ⟨hk, rfl⟩ := hk
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩,
      hG.celHop hok⟩
  have hkf := kern_famS hk hok1 hG1 hkeys ((Own.of_ge hok (Nat.le_refl _)).same rfl)
  intro hF
  obtain ⟨hH, hGF, hPF⟩ := hF
  obtain ⟨hHh, fh⟩ := hH.emit hok ⟨[], [], Termin.hop th⟩ (fun x hx => by
    simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args] at hx)
  have hent : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  have hF1 : FamG (hopS s th) laz := FamG.flight fh hHh ⟨hGF, hPF⟩
    (fun x hx => ⟨hx, by
      rcases hx with hx | ⟨e, he, _, hy⟩
      · exact hG.regs x (mem_lazyRegs.2 (Or.inl hx))
      · exact hG.regs x (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hy⟩))⟩)
    (fun e he p hp => hp)
  obtain ⟨g2, f2⟩ := hkf hF1
  exact ⟨g2, fh.trans f2 (Nat.le_refl _)⟩

/-! ## 3c. `+kern` and `+kerf` keep a register that occurs nowhere (run 38)

The registers that `+need-ord-alloc-regs` makes for the need of a call are made BEFORE `+kerf` runs toward the
goal; nothing names them until the block of the call.  This is that fact for `+kerf`, with no premise on the
families: a register below `re-gen` that occurs nowhere in the state (`Unused`) and is none of the goal's need
occurs nowhere behind `+kerf`. -/

/-- A step at a block keeps a register that occurs nowhere and is not of `P`. -/
theorem Unused.use {s : GenSf TM} {g' : Gen TM} {o : Nat} {P : Nat → Prop} {Tg : List Nat → Prop}
    (hok : StOK s) (st : StepU s.g g' (· = o) Tg) (hu : UseG s.g g' o P) {x : Nat} (hx : x < s.g.re)
    (hP : ¬ P x) (h : Unused s x) : Unused ⟨g', s.soft, s.sofp⟩ x := by
  refine ⟨fun y b' hb' hm => ?_, ?_, fun k e hk he => ?_, fun y e' he' =>
    ⟨(h.call y e' he').1, (h.call y e' he').2.1, fun q hq => ⟨?_, ((h.call y e' he').2.2 q hq).2⟩⟩,
    fun y b' hb' hm => ?_⟩
  rotate_right
  · have hb'' : HoonMap.get (unpM g') y = some b' := hb'
    by_cases hy : y = o ∨ s.g.bo ≤ y
    · rcases hu.par y b' hy hb'' x hm with h1 | h1 | ⟨b, hb, hxb⟩
      · omega
      · exact hP h1
      · exact h.par o b hb hxb
    · have hy' := not_or.1 hy
      rw [st.frameU hok.gok y (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact h.par y b' hb'' hm
  · have hb'' : HoonMap.get (unpM g') y = some b' := hb'
    by_cases hy : y = o ∨ s.g.bo ≤ y
    · rcases hu.new y b' hy hb'' x hm with h1 | h1 | ⟨b, hb, hxb⟩
      · omega
      · exact hP h1
      · exact h.blk o b hb hxb
    · have hy' := not_or.1 hy
      rw [st.frameU hok.gok y (Nat.lt_of_not_le hy'.2) hy'.1] at hb''
      exact h.blk y b' hb'' hm
  · show HoonMap.get g'.cond x = none
    rw [st.cond_old x hx]; exact h.nprox
  · have hk' : HoonMap.get g'.cond k = some e := hk
    rcases hu.cond k e hk' with h1 | ⟨_, h2 | h2⟩
    · exact h.ndef k e h1 he
    · omega
    · exact hP (he ▸ h2)
  · have he'' : HoonMap.get s.soft y = some e' := he'
    show unproxy g'.cond q.1 ≠ x
    rw [unproxy_congr (st.cond_old q.1 (hok.soft.req y e' he'' q hq).1)]
    exact ((h.call y e' he'').2.2 q hq).1

/-- The gate of `+kern` at a soft label keeps a register that occurs nowhere and is neither `r` nor of the
recorded need. -/
theorem Unused.ask {s s' : GenSf TM} {r n oL : Nat} {ned' : Need} {sp : SoftPart} (hok : StOK s)
    (hn : s.g.re ≤ n) (hrlt : r < s.g.re) (hrc : HoonMap.get s.g.cond r = none)
    (hs' : s' = ⟨{ s.g with re := n }, s.soft, HoonMap.del s.sofp oL⟩ ∨
      ∃ tag node pre c, HoonMap.get s.soft sp.o = some c ∧
        s' = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) },
          HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }, HoonMap.del s.sofp oL⟩)
    {x : Nat} (hx : x < s.g.re) (hxr : x ≠ r) (hxn : x ∉ flattenNeed ned') (h : Unused s x) : Unused s' x := by
  rcases hs' with rfl | ⟨tag, node, pre, c, hc, rfl⟩
  · exact ⟨fun y b hb => h.blk y b hb, h.nprox, fun k e hk => h.ndef k e hk, fun y e' he' => h.call y e' he',
      fun y b hb => h.par y b hb⟩
  · have hd := hok.nodrop
    -- the proxy
    have s1 : Step s.g { s.g with re := n } (fun _ => False) (fun _ => True) := step_reN s.g hd n hn _ _
    have ok1 : GOK ({ s.g with re := n } : Gen TM) := s1.ok hok.gok
    have s2 : Step ({ s.g with re := n } : Gen TM)
        ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM) (fun _ => False)
        (fun _ => True) :=
      step_proxy ({ s.g with re := n } : Gen TM) ok1 r (show r < n by omega) tag (fun _ => False) (fun _ => True)
        trivial hrc
    have st := s1.trans s2 (fun _ _ h => h)
    have okm : StOK (⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) }, s.soft, s.sofp⟩ :
        GenSf TM) := st.okS s rfl hok (fun _ _ hx => hx.elim)
    have hU : ∀ y, HoonMap.get (unpM ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM)) y =
        HoonMap.get (unpM s.g) y := by
      intro y
      by_cases hy : y < s.g.bo
      · exact st.frameU hok.gok y hy (fun hx => hx)
      · rw [hok.unpM_none (Nat.le_of_not_lt hy)]
        exact okm.unpM_none (Nat.le_of_not_lt hy)
    have hun : ∀ z, z < s.g.re → unproxy (HoonMap.put s.g.cond n (r, tag)) z = unproxy s.g.cond z := fun z hz =>
      unproxy_congr (by rw [HoonMap.get_put, if_neg (by omega)])
    refine ⟨fun y b hb hm => h.blk y b (by rw [← hU]; exact hb) hm, ?_, fun k e hk he => ?_, fun y e' he' => ?_,
      fun y b hb hm => h.par y b (by rw [← hU]; exact hb) hm⟩
    · show HoonMap.get (HoonMap.put s.g.cond n (r, tag)) x = none
      rw [HoonMap.get_put, if_neg (by omega)]; exact h.nprox
    · have hk' : HoonMap.get (HoonMap.put s.g.cond n (r, tag)) k = some e := hk
      rw [HoonMap.get_put] at hk'
      by_cases hkn : k = n
      · rw [if_pos hkn] at hk'; cases hk'
        exact hxr he.symm
      · rw [if_neg hkn] at hk'; exact h.ndef k e hk' he
    · have he'' : HoonMap.get (HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }) y =
          some e' := he'
      rw [HoonMap.get_put] at he''
      by_cases hy : y = sp.o
      · rw [if_pos hy] at he''
        cases he''
        obtain ⟨a, b, c0⟩ := h.call sp.o c hc
        refine ⟨a, b, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨?_, hxn⟩
          show unproxy (HoonMap.put s.g.cond n (r, tag)) n ≠ x
          have e : unproxy (HoonMap.put s.g.cond n (r, tag)) n = r := by
            unfold unproxy; rw [HoonMap.get_put, if_pos rfl]
          rw [e]; exact fun e' => hxr e'.symm
        · refine ⟨?_, (c0 q hq).2⟩
          show unproxy (HoonMap.put s.g.cond n (r, tag)) q.1 ≠ x
          rw [hun q.1 (hok.soft.req sp.o c hc q hq).1]; exact (c0 q hq).1
      · rw [if_neg hy] at he''
        obtain ⟨a, b, c0⟩ := h.call y e' he''
        refine ⟨a, b, fun q hq => ⟨?_, (c0 q hq).2⟩⟩
        show unproxy (HoonMap.put s.g.cond n (r, tag)) q.1 ≠ x
        rw [hun q.1 (hok.soft.req y e' he'' q hq).1]; exact (c0 q hq).1

/-- The gate of `+kern` at any entry keeps a register that occurs nowhere and is neither `r` nor of the entry's
need. -/
theorem Unused.atKernGateS {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} (hok : StOK s)
    (hg : kernGateS r o oL sur s = some ((), s')) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup) (hB : HoonMap.get s.sofp oL = none → oL < s.g.bo)
    {x : Nat} (hx : x < s.g.re) (hxr : x ≠ r) (hxs : x ∉ flattenNeed sur.ned) (h : Unused s x) :
    Unused s' x := by
  cases hp : HoonMap.get s.sofp oL with
  | none =>
    obtain ⟨e1, e2, hg0⟩ := twin_kernGate (D := fun z => z = oL) r o oL sur rfl s () s' hg
      (fun z hz => by rw [hz]; exact hp)
    obtain ⟨st, U⟩ := kernGate_use hg0 hok.gok hrlt hrc (hB hp) hsreg hnd
    have fa := Unused.use hok st U hx (fun hP => hP.elim hxr hxs) h
    have es : (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) = s' := by
      cases s' with
      | mk g1 a b =>
        have e1' : a = s.soft := e1
        have e2' : b = s.sofp := e2
        subst e1' e2'; rfl
    rw [es] at fa
    exact fa
  | some sp =>
    obtain ⟨n, ned', hn, hreg', hs'⟩ := kernGateS_soft hg hp hok hnd (fun z hz => (hsreg z hz).1)
    exact Unused.ask hok hn hrlt hrc hs' hx hxr (fun hm => (hreg' x hm).elim hxs (fun h2 => by omega)) h

/-- What the walk of `+kern` over the entries asks of them, for the registers that occur nowhere. -/
structure KernPre0 (s : GenSf TM) (ents : List (LazyEnt LS)) : Prop where
  own : ∀ e ∈ ents, Own s e.o
  nb : ∀ e ∈ ents, HoonMap.get s.soft e.o = none
  blk : ∀ e ∈ ents, HoonMap.get s.sofp e.o = none → e.o < s.g.bo

/-- The walk of `+kern` over the entries keeps a register that occurs nowhere and is neither `r` nor of the need
of an entry. -/
theorem Unused.atKernWalkS (r o : Nat) (v : Noun) {x : Nat} (hxr : x ≠ r) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    StOK s → walkEntsS (kernGateS r o) es s = some ((), s') →
    (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre r s.g (es.map fun e => ⟨e.o, e.sure, v, whole⟩) →
    (∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) →
    (es.map (·.o)).Nodup → KernPre0 s es → x < s.g.re → (∀ e ∈ es, x ∉ flattenNeed e.sure.ned) →
    Unused s x → Unused s' x
  | [], s, s', _, hw, _, _, _, _, _, _, _, hu => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact hu
  | e :: rest, s, s', hok, hwk, hJ, hw, hcal, hnd, pre, hx, hxe, hu => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre r s.g ([(⟨e.o, e.sure, v, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS r o v e.o e.sure s s1 h1 hJ hw'.left hcal
    have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
      intro x e1 he1 y hy
      obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
      exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
    rw [List.map_cons, List.nodup_cons] at hnd
    have hone : ∀ q ∈ [(⟨e.o, e.sure, v, whole⟩ : Req)], q.o = e.o := fun q hq => by
      rw [List.mem_singleton.1 hq]
    -- the state behind the gate is well formed
    have ok1 : StOK s1 := w1.ok hok
      ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).1))⟩,
        noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact pre.nb e hme)⟩
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < r ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, v, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, v, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨hw.lt y hm, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    have u1 := Unused.atKernGateS hok h1 hJ.1 hJ.2
      (fun y hy => ⟨Nat.lt_trans (hsreg e hme y hy).1 hJ.1, (hsreg e hme y hy).2⟩) hndp (pre.blk e hme) hx hxr
      (hxe e hme) hu
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, if_neg (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    have pre1 : KernPre0 s1 rest :=
      ⟨fun e' he' x c1 hc1 => by
          obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
          exact pre.own e' (List.mem_cons_of_mem _ he') x c0 hc0,
        fun e' he' => by
          rw [w1.soft, pre.nb e' (List.mem_cons_of_mem _ he')]; rfl,
        fun e' he' hp => by
          rw [w1.bo]
          exact pre.blk e' (List.mem_cons_of_mem _ he') (by rw [← hsp e' he']; exact hp)⟩
    exact Unused.atKernWalkS r o v hxr rest s1 s' ok1 h2 hJ1 (hw'.nextS w1) hcal1 hnd.2 pre1
      (Nat.lt_of_lt_of_le hx w1.re_le) (fun e' he' => hxe e' (List.mem_cons_of_mem _ he')) u1

/-- **`+kern` keeps a register that occurs nowhere** and is none of the goal's need. -/
theorem kern_unusedS {s s' : GenSf TM} {o : Nat} {laz : Lazy LS} {r : Nat}
    (hk : kernS o laz s = some (r, s')) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hkeys : KeysOK laz)
    (hOo : Own s o) {x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz) (hu : Unused s x) : Unused s' x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
  have hk' : walkLazyS (kernGateS s.g.re o) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ = some ((), s') ∧
      r = s.g.re := by
    unfold kernS at hk
    obtain ⟨r', s1, e1, hk⟩ := bind_some hk
    obtain ⟨g1, e1', hs1⟩ := liftS_some e1
    have e1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r', g1) := e1'
    cases e1''
    rw [hs1] at hk
    obtain ⟨sx, s2, eg, hk⟩ := bind_some hk
    have eg' : some ((⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM),
        (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (sx, s2) := eg
    cases eg'
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk
    obtain ⟨u, s3, hw, hp⟩ := bind_some hk
    have hp' : some (s.g.re, s3) = some (r, s') := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs : regsOf (about (A 0) o laz whole) = lazyRegs laz := regsOf_about _ _ laz whole
  have hJ : s.g.re < s.g.re + 1 ∧ HoonMap.get s.g.cond s.g.re = none :=
    ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
  have hwp : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM) (about (A 0) o laz whole) :=
    ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re + 1 :=
    fun x e he y hy => Nat.lt_succ_of_lt ((hok.soft.regs x e he).1 y hy)
  -- the head gate, then the entries
  unfold walkLazyS at hw
  obtain ⟨u, s1, h1, h2⟩ := bind_some hw
  have hw' : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM)
      ([(⟨o, laz.sure, A 0, whole⟩ : Req)] ++ laz.ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hwp
  obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS s.g.re o (A 0) o laz.sure _ s1 h1 hJ hw'.left hcal
  have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
    intro x e1 he1 y hy
    obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
    exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
  have hk2 : ((laz.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk2
  have hone : ∀ q ∈ [(⟨o, laz.sure, A 0, whole⟩ : Req)], q.o = o := fun q hq => by
    rw [List.mem_singleton.1 hq]
  have ok1 : StOK s1 := w1.ok hok1
    ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).1))⟩,
      noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact hso)⟩
  have hsure : ∀ y ∈ flattenNeed laz.sure.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none := fun y hy =>
    ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩
  have hent : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  have hereg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y < s.g.re := fun e he y hy =>
    hG.regs y (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hy⟩))
  have hndp : (flattenNeed laz.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
  have u1 := Unused.atKernGateS hok1 h1 hJ.1 hJ.2
    (fun y hy => ⟨Nat.lt_succ_of_lt (hsure y hy).1, (hsure y hy).2⟩) hndp (fun _ => hG.th_lt hok)
    (Nat.lt_succ_of_lt hx) (Nat.ne_of_lt hx) (fun hm => hxl (mem_lazyRegs.2 (Or.inl hm)))
    (Unused.reSet.1 hu)
  have hsp0 : ∀ e ∈ laz.ents, HoonMap.get s1.sofp e.o = none → HoonMap.get s.sofp e.o = none := fun e he hp => by
    have h := w1.sofp e.o
    rw [hp] at h
    split at h
    · rename_i hm
      rw [List.map_singleton, List.mem_singleton] at hm
      have hm' : e.o = o := hm
      rw [hm']; exact hno
    · exact h.symm
  have pre1 : KernPre0 s1 laz.ents :=
    ⟨fun e he x c1 hc1 => by
        obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
        exact hG.own.ent _ (hent e he) x c0 hc0,
      fun e he => by
        rw [w1.soft]
        have h : HoonMap.get s.soft e.o = none := EntAt.soft_none hok (hG.ent _ (hent e he))
        show (HoonMap.get s.soft e.o).map _ = none
        rw [h]; rfl,
      fun e he hp => by
        have hp0 := hsp0 e he hp
        rw [w1.bo]
        rcases hG.ent _ (hent e he) with ⟨hb, _⟩ | hl
        · exact unpM_lt hok hb
        · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
          rw [hp0] at hl'; cases hl'⟩
  exact Unused.atKernWalkS s.g.re o (A 0) (Nat.ne_of_lt hx) laz.ents s1 s' ok1 h2 hJ1 (hw'.nextS w1) hcal1 hk2
    pre1 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) w1.re_le)
    (fun e he hm => hxl (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hm⟩))) u1

/-- **`+kerf` keeps a register that occurs nowhere** and is none of the goal's need: the registers made for the
need of a call before `+kerf` occur nowhere in the state in which the block of the call is emitted. -/
theorem kerf_unusedS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) {x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz)
    (hu : Unused s x) : Unused s' x := by
  have hk : kernS s.g.bo laz (hopS s th) = some (r, s') ∧ o = s.g.bo := by
    unfold kerfS at h
    obtain ⟨o', s1, he, h⟩ := bind_some h
    rw [emit_eq s _ hok.nodrop] at he
    cases he
    obtain ⟨r', s2, hk, h⟩ := bind_some h
    have h' : some ((s.g.bo, r'), s2) = some ((o, r), s') := h
    cases h'
    exact ⟨hk, rfl⟩
  obtain ⟨hk, rfl⟩ := hk
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩,
      hG.celHop hok⟩
  have hu1 : Unused (hopS s th) x :=
    ⟨fun y b hb hm => by
        have hb' : HoonMap.get (unpM (hopS s th).g) y = some b := hb
        rw [U1] at hb'
        split at hb'
        · cases hb'
          simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args] at hm
        · exact hu.blk y b hb' hm,
      hu.nprox, fun k e hk => hu.ndef k e hk, fun y e' he' => hu.call y e' he',
      fun y b hb hm => by
        have hb' : HoonMap.get (unpM (hopS s th).g) y = some b := hb
        rw [U1] at hb'
        split at hb'
        · cases hb'
          simp [renBlob] at hm
        · exact hu.par y b hb' hm⟩
  exact kern_unusedS hk hok1 hG1 hkeys ((Own.of_ge hok (Nat.le_refl _)).same rfl) hx hxl hu1

/-- **What `+kern` at the block `o` leaves**, from the state `s` to `s'` with the register `r`, the entries of the
need at blocks or at soft labels. -/
structure KernPostS (s s' : GenSf TM) (o : Nat) (laz : Lazy LS) (r : Nat) : Prop where
  ok : StOK s'
  r_eq : r = s.g.re
  re_lt : s.g.re < s'.g.re
  bo : s'.g.bo = s.g.bo
  tags : s'.g.tags = s.g.tags
  /-- a block other than `o` that holds no entry of the need has the same open code -/
  frame : ∀ x, x ≠ o → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) → HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every block has ops in front, and nothing else is new -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩
  absent : ∀ x, HoonMap.get (unpM s.g) x = none → HoonMap.get (unpM s'.g) x = none
  /-- `r` is no proxy; a new proxy has the tag of the block of an entry of the need, other than `o`, or the tag of
  the block of the bond of an entry at a soft label -/
  ncond : HoonMap.get s'.g.cond r = none
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re < k ∧ ∃ q ∈ entries (A 0) laz whole, (q.o ≠ o ∧ HoonMap.get s.g.tags q.o = some e.2) ∨
      ∃ p, HoonMap.get s.sofp q.o = some p ∧ HoonMap.get s.g.tags p.o = some e.2)
  cond_old : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  /-- the soft labels of the entries are retired, the others stay -/
  sofp : ∀ l, HoonMap.get s'.sofp l =
    if l ∈ (entries (A 0) laz whole).map (·.o) then none else HoonMap.get s.sofp l
  /-- no soft call is opened or closed; a call that no entry of the need is a label of is the same -/
  soft_keys : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none
  soft_some : ∀ x e, HoonMap.get s.soft x = some e → (HoonMap.get s'.soft x).isSome = true
  soft_old : ∀ x, (∀ q ∈ entries (A 0) laz whole, ∀ p, HoonMap.get s.sofp q.o = some p → p.o ≠ x) →
    HoonMap.get s'.soft x = HoonMap.get s.soft x
  /-- the clause of SPEC-CASES 7.4 (b) -/
  req_old : ReqOld s s' (lazyRegs laz)
  /-- (JUMPS), since 2026-12-17: `+kern` makes no jump -/
  jumps : ∀ t, NoJmp s t → NoJmp s' t
  /-- (DEFS), since 2026-12-17: what `+kern` writes is new or a register of the need; nothing writes `r` -/
  defs : Defs s s' (fun x => x ∈ lazyRegs laz)
  nodef : NoDef s' r
  /-- (OWN), since 2026-12-20: `+kern` opens no call and keeps `last` and `plain` of every call -/
  ownA : OwnAll s s'
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s → BlkShape s'
  /-- (CEL-KEEP), since 2026-12-23 (run 46): the ops of `+kern` are guarded among themselves -/
  celKeep : CelKeep s s'
  parKeep : ParKeep s s'
  /-- (READ), (COVER), (DEFS-AT) of the walk, for the view (track W, run three, 2026-12-23): `FrontW` of
  `RunFrontV.lean`, in the consumer's text -/
  fw : Total.FrontW (· ∈ [r]) (Total.FrCL o laz) (Total.FrDs s.sofp laz.ents) s s'
  /-- beside `fw`, for the consumer's `hnd`, `hndR`, `hmede`: no front and no need of a new record defines `r`,
  and the source of every new record is `r` (`FrontK` of `RunFrontV.lean`) -/
  fk : Total.FrontK [r] s s'

/-- (EPI-DOM): `+kern` keeps the edges.  It puts ops in front of blocks, and every call keeps its kind and its
`out` (`ReqOld`). -/
theorem KernPostS.ej {s s' : GenSf TM} {o : Nat} {laz : Lazy LS} {r : Nat} (KP : KernPostS s s' o laz r)
    (hok : StOK s) (T : Nat → Prop) : EJ s.g.bo s s' T :=
  EJ.keepS hok.elt T KP.keep KP.absent
    (fun x c' hc' => by
      have hx : x < s.g.bo := by
        cases hs : HoonMap.get s.soft x with
        | none => rw [KP.soft_keys x hs] at hc'; cases hc'
        | some c0 => exact hok.key_lt hs
      obtain ⟨c, hc, _, _, hk, _, _, ho, _⟩ := KP.req_old x hx c' hc'
      exact ⟨c, hc, hk, ho⟩)
    KP.soft_some

set_option maxHeartbeats 1600000 in
/-- **The law of `+kern`** (Hoon line 5106), whatever soft calls are open, at a block `o` without parameters
that is no block of a bond, for a need whose entries are at blocks or at soft labels, no two at one, whose
registers are in the state, none twice, none a proxy: the run of the new code from `o` with the request that `r`
holds `v` is the run of the old code from `o` with the requests of the need about `v`, when no other request is at
a soft label of an entry of the need. -/
theorem kern_lawS (s : GenSf TM) (o : Nat) (laz : Lazy LS) (r : Nat) (s' : GenSf TM)
    (hk : kernS o laz s = some (r, s')) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hkeys : KeysOK laz)
    (hOo : Own s o) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q) (hnorm : NormA laz) (hnormB : NormB laz) :
    KernPostS s s' o laz r ∧
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s' (jmp0 o) (about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) =
        RunS (gul := gul) w s (jmp0 o) (about v o laz whole ++ riders o rs) := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
  -- an entry is at no block of a bond
  have hnb : ∀ q ∈ entries (A 0) laz whole, HoonMap.get s.soft q.o = none := by
    intro q hq
    rcases hG.ent q hq with ⟨_, h⟩ | h
    · exact h
    · cases hs : HoonMap.get s.soft q.o with
      | none => rfl
      | some e =>
        have hb := hok.soft.key q.o e hs
        cases hp : HoonMap.get s.sofp q.o with
        | none => rw [hp] at h; cases h
        | some p => rw [(hok.soft.lab q.o p hp).2] at hb; cases hb
  -- `+kern`: the register, then the walk
  have hk' : walkLazyS (kernGateS s.g.re o) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ = some ((), s') ∧
      r = s.g.re := by
    unfold kernS at hk
    obtain ⟨r', s1, e1, hk⟩ := bind_some hk
    obtain ⟨g1, e1', hs1⟩ := liftS_some e1
    have e1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r', g1) := e1'
    cases e1''
    rw [hs1] at hk
    obtain ⟨sx, s2, eg, hk⟩ := bind_some hk
    have eg' : some ((⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM),
        (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (sx, s2) := eg
    cases eg'
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk
    obtain ⟨u, s3, hw, hp⟩ := bind_some hk
    have hp' : some (s.g.re, s3) = some (r, s') := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs : ∀ v, regsOf (about v o laz whole) = lazyRegs laz := fun v => regsOf_about v _ laz whole
  -- the view facts of the walk (track W, run three)
  have hfwk : Total.FrontW (· ∈ [s.g.re]) (Total.FrCL o laz) (Total.FrDs s.sofp laz.ents) s s' ∧
      Total.FrontK [s.g.re] s s' := by
    obtain ⟨h1, hs1⟩ := kernWalkS_fw s.g.re o laz _ s' hw
      ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
      ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
      (fun x e he y hy => Nat.lt_succ_of_lt ((hok.soft.regs x e he).1 y hy)) hkeys hno
      (fun x p hp => (hok.soft.lab x p hp).2)
    have h0 : Total.FrontW (· = s.g.re) (fun _ _ => False) (fun _ _ => False) s
        ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ := Total.FrontW.same _ rfl rfl rfl (Nat.le_succ _)
    have hne : ∀ ρ, ρ ∈ lazyRegs laz → ρ ∉ [s.g.re] := fun ρ hρ hm => by
      have := hG.regs ρ hρ
      rw [List.mem_singleton.1 hm] at this
      omega
    exact ⟨((h0.append h1).monoS (fun ρ hρ => List.mem_singleton.2 hρ)).congr
      (fun x ρ => ⟨Or.inr, fun h' => h'.elim False.elim id⟩)
      (fun c ρ => ⟨Or.inr, fun h' => h'.elim False.elim id⟩),
      (Total.FrontK.ofAt (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) h1.fa
        (hs1.mono fun x hx => List.mem_singleton.2 hx)
        (fun r hr => by rw [List.mem_singleton.1 hr]; exact Nat.lt_succ_self _)
        (fun x ρ hc => hne ρ (frCL_regs hc))
        (fun c ρ ⟨e, he, _, _, _, hρ⟩ => hne ρ (frCL_regs (o := o) (x := e.o) (Or.inr ⟨e, he, rfl, hρ⟩)))).base
        rfl rfl⟩
  obtain ⟨hfw, hfk⟩ := hfwk
  have walk : ∀ v, (∃ K0 R, WkS s.g.re (fun a => read s.g.re a = some v) (fun x => x ≠ o)
      ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ s' (about v o laz whole) K0 R) ∧
        HoonMap.get s'.g.cond s.g.re = none := by
    intro v
    obtain ⟨hK, _, hc⟩ := walkS_wk s.g.re o v laz _ s' hw
      ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
      ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
      (fun x e he y hy => Nat.lt_succ_of_lt ((hok.soft.regs x e he).1 y hy)) hkeys hno
    exact ⟨hK, hc⟩
  have aboutAt : ∀ (v : Noun) (x : Nat), x ≠ o →
      (about v o laz whole).filter (·.o == x) = (entries v laz whole).filter (·.o == x) := by
    intro v x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  have hsoftX : ∀ {v : Noun} {K0 : Nat → List Pole} {R : Nat → List Rec},
      WkS s.g.re (fun a => read s.g.re a = some v) (fun x => x ≠ o)
        ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ s' (about v o laz whole) K0 R →
      ∀ x, HoonMap.get s'.soft x = (HoonMap.get s.soft x).map fun e => { e with req := R x ++ e.req } :=
    fun hwk x => hwk.soft x
  -- the state
  have hpost : KernPostS s s' o laz s.g.re := by
    obtain ⟨⟨K0, R, hwk⟩, hnc⟩ := walk (A 0)
    have hunp := hwk.unpM hok1
    have hre : s.g.re + 1 ≤ s'.g.re := hwk.re_le
    refine ⟨hwk.ok hok1 ⟨fun o' c hc => ⟨hwk.nil _ (by
        have hne : c.plain ≠ o := fun e => (hOo o' c hc).2.1 e.symm
        rw [aboutAt _ _ hne]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; exact (hG.own.ent q' hq'' o' c hc).2.1)), hwk.nil _ (by
        have hne : c.last ≠ o := fun e => (hOo o' c hc).1 e.symm
        rw [aboutAt _ _ hne]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; exact (hG.own.ent q' hq'' o' c hc).1))⟩,
        noPl2_of_nil hwk.nil (about_nb hG.th_soft (fun q hq => EntAt.soft_none hok (hG.ent q hq)) _ _)⟩, rfl, by omega, hwk.bo, hwk.tags, ?_, ?_, ?_, hnc, ?_,
      fun k hk => hwk.cond_old k (Nat.lt_succ_of_lt hk), ?_, ?_, ?_, ?_,
      (by have h := hwk.reqOld; rw [hregs] at h; exact h.base (Nat.le_refl _) (Nat.le_succ _) rfl),
      fun t hj => hwk.noJmp (hj.same rfl rfl),
      (by have h := hwk.defs hok1; rw [hregs] at h; exact h.base (Nat.le_succ _) rfl rfl rfl),
      (by
        have h := hwk.defs hok1; rw [hregs] at h
        exact h s.g.re (Nat.lt_succ_self _) (fun hx => by have := hG.regs _ hx; omega)
          ((NoDef.of_ge hok (Nat.le_refl _)).same rfl rfl rfl)),
      OwnAll.trans (OwnAll.sameF (s := s) rfl (BFr.of_all (fun _ => rfl))) (hwk.ownAll (fun q hq p hp => by
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · have hp' : HoonMap.get s.sofp o = some p := hp
          rw [hno] at hp'; cases hp'
        · exact hsh q hq p hp) hok.dom.nodes hok1 (fun q hq => by
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · exact hso
        · exact hnb q hq) (by rw [hregs]; exact hG.nodup)
        (fun x hx => by rw [hregs] at hx; exact Nat.lt_succ_of_lt (hG.regs x hx))
        (fun x hx => by rw [hregs] at hx; exact (hG.once x hx).same rfl rfl rfl)
        (normT_about hnorm hnormB)), fun hS => (BlkShape.same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) hS rfl).wkS hok1 hwk rfl rfl rfl
          (celLab_about (fun q hq => (hG.cel.entC q hq).same rfl) (A 0) (hG.cel.thC.same rfl) whole)
            ((defFresh_about hG.defFresh (A 0) _ whole).same rfl),
        (CelKeep.same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) rfl).trans (hwk.celKeep rfl)
          (Nat.le_refl _),
        (ParKeep.same (s' := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) rfl).trans (hwk.parKeep rfl)
          (Nat.le_refl _), hfw, hfk⟩
    · intro x hx hq
      rw [hunp x, hwk.nil x (by rw [aboutAt _ x hx]; exact filter_o_nil hq)]
      show (HoonMap.get (unpM s.g) x).map _ = _
      cases HoonMap.get (unpM s.g) x <;> rfl
    · intro x b hb
      refine ⟨(K0 x).map (renPole (unproxy s'.g.cond)), ?_⟩
      rw [hunp x]
      show (HoonMap.get (unpM s.g) x).map _ = _
      rw [hb]; rfl
    · intro x hb
      rw [hunp x]
      show (HoonMap.get (unpM s.g) x).map _ = _
      rw [hb]; rfl
    · intro k e hk
      rcases hwk.cond_new k e hk with h' | ⟨a, _, _, q, hq, hQ⟩
      · exact Or.inl h'
      · have a' : s.g.re + 1 ≤ k := a
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · rcases hQ with ⟨hQ, _⟩ | ⟨p, hp, _⟩
          · exact (hQ rfl).elim
          · have hp' : HoonMap.get s.sofp o = some p := hp
            rw [hno] at hp'; cases hp'
        · exact Or.inr ⟨by omega, q, hq, hQ⟩
    · intro l
      rw [hwk.sofp l]
      show (if l ∈ (about (A 0) o laz whole).map (·.o) then none else HoonMap.get s.sofp l) = _
      rw [about_eq, List.map_cons]
      by_cases hl : l ∈ (entries (A 0) laz whole).map (·.o)
      · rw [if_pos (List.mem_cons_of_mem _ hl), if_pos hl]
      · rw [if_neg hl]
        by_cases hlo : l = o
        · rw [if_pos (by rw [hlo]; exact List.mem_cons_self), hlo, hno]
        · rw [if_neg (by
            intro hm
            rcases List.mem_cons.1 hm with h1 | h1
            · exact hlo h1
            · exact hl h1)]
    · intro x hx
      rw [hsoftX hwk x, hx]; rfl
    · intro x e he
      rw [hsoftX hwk x, he]; rfl
    · intro x hx
      rw [hsoftX hwk x, hwk.rnil x (by
        intro q hq p hp
        rw [about_eq] at hq
        rcases List.mem_cons.1 hq with rfl | hq
        · have hp' : HoonMap.get s.sofp o = some p := hp
          rw [hno] at hp'; cases hp'
        · exact hx q hq p hp)]
      cases HoonMap.get s.soft x <;> rfl
  refine ⟨hpost, ?_⟩
  -- the run
  intro σ w v f rs hW hN hRA hLA
  obtain ⟨⟨K0, R, hwk⟩, _⟩ := walk v
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy s'.g.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact hwk.unpM hok1 x
  have hsemK : ∀ x, HoonMap.get s.sofp x = none → OpsSem s.g.re (fun a => read s.g.re a = some v) (K x)
      ((about v o laz whole).filter (·.o == x)) := by
    intro x hx; rw [hKdef]; exact hwk.sem x hx
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
  -- the registers of the need, and those of the riders and the other frames
  have inLaz : ∀ q ∈ about v o laz whole, ∀ x ∈ flattenNeed q.sur.ned, x ∈ lazyRegs laz := by
    intro q hq x hx
    rw [← hregs v]
    simp only [regsOf, List.mem_flatMap]
    exact ⟨q, hq, hx⟩
  have outR : ∀ t, ∀ e ∈ riders t rs, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := by
    intro t e he x hx
    obtain ⟨r, hr, hin⟩ := riders_regs he
    exact ⟨(hN r.1 (List.mem_map.2 ⟨r, hr, rfl⟩)).1 x (hin x hx), fun hl => hRl r hr x hl (hin x hx)⟩
  have outF : ∀ e ∈ w.frames, ∀ x ∈ flattenNeed e.sur.ned, x < s.g.re ∧ x ∉ lazyRegs laz := fun e he x hx =>
    ⟨((hW.frames e he).2 x hx).1, ((hW.frames e he).2 x hx).2 laz (by simp)⟩
  have outM : ∀ (x : Nat), ∀ e ∈ (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed e.sur.ned, y < s.g.re ∧ y ∉ lazyRegs laz := by
    intro x e he y hy
    rcases List.mem_append.1 he with he | he
    · exact outR o e (List.mem_filter.1 he).1 y hy
    · exact outF e (List.mem_filter.1 he).1 y hy
  -- the requests at each block
  have habout : about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f =
      [⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v, f⟩] := rfl
  have fqx : ∀ x, ((about v o laz whole ++ riders o rs) ++ w.frames).filter (·.o == x) =
      (about v o laz whole).filter (·.o == x) ++ ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x
    rw [List.filter_append, List.filter_append, List.append_assoc]
  have fq'x : ∀ x, x ≠ o →
      ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames).filter (·.o == x) =
        (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    rw [habout, List.cons_append, List.nil_append, List.cons_append, filter_cons_ne (Ne.symm hx),
      List.filter_append]
  have fq'o : ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames).filter
      (·.o == o) = ⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v, f⟩ ::
        ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) := by
    rw [habout, List.cons_append, List.nil_append, List.cons_append,
      filter_cons_eq (⟨o, ⟨Need.this s.g.re, HoonSet.empty⟩, v, f⟩ : Req), List.filter_append]
  have hswap : ∀ (x : Nat) (a : Regs), fills a (((about v o laz whole ++ riders o rs) ++ w.frames).filter (·.o == x)) =
      fills a (((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) ++
        (about v o laz whole).filter (·.o == x)) := by
    intro x a
    rw [fqx x]
    refine fills_swap _ _ a ?_
    intro q hq e he y hy hy'
    exact (outM x e he y hy').2 (inLaz q (List.mem_filter.1 hq).1 y hy)
  have hkeepP : ∀ (x : Nat) (a y : Regs),
      fills a ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) = some y →
      HoonMap.get y s.g.re = HoonMap.get a s.g.re := by
    intro x a y hy
    exact fills_get _ a y hy s.g.re (fun q hq hin => Nat.lt_irrefl _ (outM x q hq _ hin).1)
  have hStable : Stable s.g.re (fun a : Regs => read s.g.re a = some v) := by
    intro a a' ha hab
    show read s.g.re a' = some v
    rw [read_congr (hab s.g.re (Nat.le_refl _))]; exact ha
  -- the soft labels of the other requests stay
  have hothers : ∀ q' ∈ riders o rs ++ w.frames, HoonMap.get s'.sofp q'.o = HoonMap.get s.sofp q'.o := by
    intro q' hq'
    rw [hwk.sofp q'.o]
    by_cases hm : q'.o ∈ (about v o laz whole).map (·.o)
    · rw [if_pos hm]
      symm
      obtain ⟨q, hq, hqo⟩ := List.mem_map.1 hm
      rw [about_eq] at hq
      rcases List.mem_cons.1 hq with rfl | hq
      · rw [← hqo]; exact hno
      · cases hs : HoonMap.get s.sofp q'.o with
        | none => rfl
        | some p0 =>
          exfalso
          obtain ⟨q0, hq0, ho0, _⟩ := entries_o hq
          have hap := hLA q0 hq0 (by rw [ho0, hqo, hs]; rfl) q'
          rcases List.mem_append.1 hq' with h1 | h1
          · rcases riders_mem h1 with h2 | h2
            · rw [h2, hno] at hs; cases hs
            · exact hap (List.mem_append.2 (Or.inl h2)) (by rw [ho0, hqo])
          · exact hap (List.mem_append.2 (Or.inr h1)) (by rw [ho0, hqo])
    · rw [if_neg hm]
  refine RunS_prepX (s' := s') hok hStable K hunp o ⟨bt, hbt, hpar⟩ hso w _ _ ?_ ?_ ?_ ?_
  · intro x hx
    rw [hsoftX hwk x, hx]; rfl
  · intro x e he
    have hxo : x ≠ o := fun h => by rw [h, hso] at he; cases he
    refine ⟨?_, fun J hJ => ?_⟩
    · rw [hKdef, hwk.nil x (by
        rw [aboutAt _ x hxo]
        exact filter_o_nil (fun q hq hqx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hq
          rw [← hqx, ← ho, hnb q' hq'] at he; cases he))]
      rfl
    · refine softX_resp_rec (R := R x) hStable w.O gul hok (Nat.le_refl _) he
        (by rw [hsoftX hwk x, he]; rfl) (fun k hk => hwk.cond_old k (Nat.lt_succ_of_lt hk)) ?_
        (fun a a' ha e => by show read s.g.re a' = some v; rw [read_congr e]; exact ha)
        (fun y hy hm => by
          rcases hwk.rnew x y hy _ hm with h | ⟨q, hq, h⟩
          · exact Nat.lt_irrefl _ h
          · exact Nat.lt_irrefl _ (hG.regs _ (inLaz q hq _ h))) ?_ J hJ
      · intro a' hPa
        have h1 := hwk.taken x e he a' hPa
        have h1' : TakenR (List.range s.g.re) e.sur e.b.less (pend s (about v o laz whole) x)
            ((R x).reverse.mapM (takeRec (unproxy s'.g.cond) a')) := h1
        have e0 : pend s' (about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f) x = some [] := by
          rw [habout, pend_one]
          have hno' : HoonMap.get s'.sofp o = none := by
            rw [hwk.sofp o]; split
            · rfl
            · exact hno
          rw [if_neg (by simp [atBond, hno'])]
        have eL : pend s ((about v o laz whole ++ riders o rs) ++ w.frames) x =
            (pend s (about v o laz whole) x).bind fun a =>
              (pend s (riders o rs ++ w.frames) x).map fun b => a ++ b := by
          rw [List.append_assoc, pend_append]
        have eR : pend s' ((about v o (ofSure ⟨Need.this s.g.re, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames) x =
            pend s (riders o rs ++ w.frames) x := by
          rw [List.append_assoc, pend_append, e0, pend_congr hothers x]
          cases pend s (riders o rs ++ w.frames) x <;> rfl
        rw [eL, eR]
        exact TakenR.append h1' (TakenR.refl _ _ _ _)
      · intro q hq hm
        have hq' := List.mem_filter.1 hq
        rcases List.mem_append.1 hq'.1 with h1 | h1
        · rcases List.mem_append.1 h1 with h1 | h1
          · rw [habout, List.mem_singleton] at h1
            subst h1
            have hno' : HoonMap.get s'.sofp o = none := by
              rw [hwk.sofp o]; split
              · rfl
              · exact hno
            have h2 := hq'.2
            simp only [hno'] at h2
            cases h2
          · exact Nat.lt_irrefl _ (outR o q h1 _ hm).1
        · exact Nat.lt_irrefl _ (outF q h1 _ hm).1
  · intro x hxo hbx st tr a a' hA hp
    rw [fq'x x hxo]
    refine entryRel_of_sem (hsemK x (hok.not_label hbx)) w.O gul st tr _ _ _ a a' (FRel.fills _ hA) ?_ (hswap x a)
    intro y hy
    show read s.g.re y = some v
    rw [read_congr (hkeepP x a' y hy)]; exact hp
  · rw [fq'o]
    refine entryRel_of_sem (hsemK o hno) w.O gul w.st w.trace _
      ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) _ w.store w.store ?_ ?_ (hswap o w.store)
    · rw [fills_cons, fillReq_this]
      exact FRel.fills _ (Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _))
    · intro y hy
      rw [fills_cons, fillReq_this] at hy
      show read s.g.re y = some v
      rw [read_congr (hkeepP o _ y hy)]
      exact read_put _ _ _

/-! ## 4b. (QUIET) across `+kern` and `+kerf` (run 38, second part; the proofs follow `kern_unusedS` and
`kerf_unusedS`, with (QUIET) in place of "occurs nowhere") -/

/-- The gate of `+kern` at a soft label keeps a register that is quiet at a block and is neither `r` nor of the
recorded need. -/
theorem Quiet.ask {s s' : GenSf TM} {r n oL : Nat} {ned' : Need} {sp : SoftPart} (hok : StOK s)
    (hn : s.g.re ≤ n) (hrlt : r < s.g.re) (hrc : HoonMap.get s.g.cond r = none)
    (hs' : s' = ⟨{ s.g with re := n }, s.soft, HoonMap.del s.sofp oL⟩ ∨
      ∃ tag node pre c, HoonMap.get s.soft sp.o = some c ∧
        s' = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) },
          HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }, HoonMap.del s.sofp oL⟩)
    {ep x : Nat} (hx : x < s.g.re) (hxr : x ≠ r) (hxn : x ∉ flattenNeed ned') (h : Quiet s ep x) : Quiet s' ep x := by
  rcases hs' with rfl | ⟨tag, node, pre, c, hc, rfl⟩
  · exact ⟨fun y b hb => h.blk y b hb, fun b hb => h.epi b hb, h.nprox, fun k e hk => h.ndef k e hk, fun y e' he' => h.call y e' he'⟩
  · have hd := hok.nodrop
    -- the proxy
    have s1 : Step s.g { s.g with re := n } (fun _ => False) (fun _ => True) := step_reN s.g hd n hn _ _
    have ok1 : GOK ({ s.g with re := n } : Gen TM) := s1.ok hok.gok
    have s2 : Step ({ s.g with re := n } : Gen TM)
        ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM) (fun _ => False)
        (fun _ => True) :=
      step_proxy ({ s.g with re := n } : Gen TM) ok1 r (show r < n by omega) tag (fun _ => False) (fun _ => True)
        trivial hrc
    have st := s1.trans s2 (fun _ _ h => h)
    have okm : StOK (⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) }, s.soft, s.sofp⟩ :
        GenSf TM) := st.okS s rfl hok (fun _ _ hx => hx.elim)
    have hU : ∀ y, HoonMap.get (unpM ({ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) } : Gen TM)) y =
        HoonMap.get (unpM s.g) y := by
      intro y
      by_cases hy : y < s.g.bo
      · exact st.frameU hok.gok y hy (fun hx => hx)
      · rw [hok.unpM_none (Nat.le_of_not_lt hy)]
        exact okm.unpM_none (Nat.le_of_not_lt hy)
    have hun : ∀ z, z < s.g.re → unproxy (HoonMap.put s.g.cond n (r, tag)) z = unproxy s.g.cond z := fun z hz =>
      unproxy_congr (by rw [HoonMap.get_put, if_neg (by omega)])
    refine ⟨fun y b hb hy hm => h.blk y b (by rw [← hU]; exact hb) hy hm,
      fun b hb hm => h.epi b (by rw [← hU]; exact hb) hm, ?_, fun k e hk he => ?_, fun y e' he' => ?_⟩
    · show HoonMap.get (HoonMap.put s.g.cond n (r, tag)) x = none
      rw [HoonMap.get_put, if_neg (by omega)]; exact h.nprox
    · have hk' : HoonMap.get (HoonMap.put s.g.cond n (r, tag)) k = some e := hk
      rw [HoonMap.get_put] at hk'
      by_cases hkn : k = n
      · rw [if_pos hkn] at hk'; cases hk'
        exact hxr he.symm
      · rw [if_neg hkn] at hk'; exact h.ndef k e hk' he
    · have he'' : HoonMap.get (HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req }) y =
          some e' := he'
      rw [HoonMap.get_put] at he''
      by_cases hy : y = sp.o
      · rw [if_pos hy] at he''
        cases he''
        obtain ⟨a, b, c0⟩ := h.call sp.o c hc
        refine ⟨a, b, fun q hq => ?_⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · refine ⟨?_, hxn⟩
          show unproxy (HoonMap.put s.g.cond n (r, tag)) n ≠ x
          have e : unproxy (HoonMap.put s.g.cond n (r, tag)) n = r := by
            unfold unproxy; rw [HoonMap.get_put, if_pos rfl]
          rw [e]; exact fun e' => hxr e'.symm
        · refine ⟨?_, (c0 q hq).2⟩
          show unproxy (HoonMap.put s.g.cond n (r, tag)) q.1 ≠ x
          rw [hun q.1 (hok.soft.req sp.o c hc q hq).1]; exact (c0 q hq).1
      · rw [if_neg hy] at he''
        obtain ⟨a, b, c0⟩ := h.call y e' he''
        refine ⟨a, b, fun q hq => ⟨?_, (c0 q hq).2⟩⟩
        show unproxy (HoonMap.put s.g.cond n (r, tag)) q.1 ≠ x
        rw [hun q.1 (hok.soft.req y e' he'' q hq).1]; exact (c0 q hq).1

/-- The gate of `+kern` at any entry keeps a register that is quiet at a block, no block of the entry, and is neither `r` nor of the entry's
need. -/
theorem Quiet.atKernGateS {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} (hok : StOK s)
    (hg : kernGateS r o oL sur s = some ((), s')) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup) (hB : HoonMap.get s.sofp oL = none → oL < s.g.bo)
    {ep x : Nat} (hep : ep < s.g.bo) (hne : HoonMap.get s.sofp oL = none → oL ≠ ep) (hx : x < s.g.re) (hxr : x ≠ r)
    (hxs : x ∉ flattenNeed sur.ned) (h : Quiet s ep x) : Quiet s' ep x := by
  cases hp : HoonMap.get s.sofp oL with
  | none =>
    obtain ⟨e1, e2, hg0⟩ := twin_kernGate (D := fun z => z = oL) r o oL sur rfl s () s' hg
      (fun z hz => by rw [hz]; exact hp)
    obtain ⟨st, U⟩ := kernGate_use hg0 hok.gok hrlt hrc (hB hp) hsreg hnd
    have fa := Quiet.use hok st U hx (fun hP => hP.elim hxr hxs) (hne hp) hep h
    have es : (⟨s'.g, s.soft, s.sofp⟩ : GenSf TM) = s' := by
      cases s' with
      | mk g1 a b =>
        have e1' : a = s.soft := e1
        have e2' : b = s.sofp := e2
        subst e1' e2'; rfl
    rw [es] at fa
    exact fa
  | some sp =>
    obtain ⟨n, ned', hn, hreg', hs'⟩ := kernGateS_soft hg hp hok hnd (fun z hz => (hsreg z hz).1)
    exact Quiet.ask hok hn hrlt hrc hs' hx hxr (fun hm => (hreg' x hm).elim hxs (fun h2 => by omega)) h

/-- The walk of `+kern` over the entries keeps a register that is quiet at a block, no block of an entry, and is neither `r` nor of the need
of an entry. -/
theorem Quiet.atKernWalkS (r o : Nat) (v : Noun) {ep x : Nat} (hxr : x ≠ r) :
    ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    StOK s → walkEntsS (kernGateS r o) es s = some ((), s') →
    (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre r s.g (es.map fun e => ⟨e.o, e.sure, v, whole⟩) →
    (∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re) →
    (es.map (·.o)).Nodup → KernPre0 s es → x < s.g.re → (∀ e ∈ es, x ∉ flattenNeed e.sure.ned) →
    ep < s.g.bo → (∀ e ∈ es, e.o ≠ ep) → Quiet s ep x → Quiet s' ep x
  | [], s, s', _, hw, _, _, _, _, _, _, _, _, _, hu => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact hu
  | e :: rest, s, s', hok, hwk, hJ, hw, hcal, hnd, pre, hx, hxe, hep, hne, hu => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre r s.g ([(⟨e.o, e.sure, v, whole⟩ : Req)] ++ rest.map fun e => ⟨e.o, e.sure, v, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS r o v e.o e.sure s s1 h1 hJ hw'.left hcal
    have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
      intro x e1 he1 y hy
      obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
      exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
    rw [List.map_cons, List.nodup_cons] at hnd
    have hone : ∀ q ∈ [(⟨e.o, e.sure, v, whole⟩ : Req)], q.o = e.o := fun q hq => by
      rw [List.mem_singleton.1 hq]
    -- the state behind the gate is well formed
    have ok1 : StOK s1 := w1.ok hok
      ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).1))⟩,
        noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact pre.nb e hme)⟩
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < r ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, v, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, v, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨hw.lt y hm, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    have u1 := Quiet.atKernGateS hok h1 hJ.1 hJ.2
      (fun y hy => ⟨Nat.lt_trans (hsreg e hme y hy).1 hJ.1, (hsreg e hme y hy).2⟩) hndp (pre.blk e hme) hep (fun _ => hne e hme) hx hxr
      (hxe e hme) hu
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, if_neg (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    have pre1 : KernPre0 s1 rest :=
      ⟨fun e' he' x c1 hc1 => by
          obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
          exact pre.own e' (List.mem_cons_of_mem _ he') x c0 hc0,
        fun e' he' => by
          rw [w1.soft, pre.nb e' (List.mem_cons_of_mem _ he')]; rfl,
        fun e' he' hp => by
          rw [w1.bo]
          exact pre.blk e' (List.mem_cons_of_mem _ he') (by rw [← hsp e' he']; exact hp)⟩
    exact Quiet.atKernWalkS r o v hxr rest s1 s' ok1 h2 hJ1 (hw'.nextS w1) hcal1 hnd.2 pre1
      (Nat.lt_of_lt_of_le hx w1.re_le) (fun e' he' => hxe e' (List.mem_cons_of_mem _ he')) (by rw [w1.bo]; exact hep)
      (fun e' he' => hne e' (List.mem_cons_of_mem _ he')) u1

/-- **`+kern` keeps a register that is quiet at a block** other than `o`, no block of an entry, and is none of the goal's need. -/
theorem kern_quietS {s s' : GenSf TM} {o : Nat} {laz : Lazy LS} {r : Nat}
    (hk : kernS o laz s = some (r, s')) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hkeys : KeysOK laz)
    (hOo : Own s o) {ep x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz) (hep : ep < s.g.bo) (hoe : o ≠ ep)
    (hne : ∀ e ∈ laz.ents, e.o ≠ ep) (hu : Quiet s ep x) : Quiet s' ep x := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
  have hk' : walkLazyS (kernGateS s.g.re o) o laz ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ = some ((), s') ∧
      r = s.g.re := by
    unfold kernS at hk
    obtain ⟨r', s1, e1, hk⟩ := bind_some hk
    obtain ⟨g1, e1', hs1⟩ := liftS_some e1
    have e1'' : some (s.g.re, ({ s.g with re := s.g.re + 1 } : Gen TM)) = some (r', g1) := e1'
    cases e1''
    rw [hs1] at hk
    obtain ⟨sx, s2, eg, hk⟩ := bind_some hk
    have eg' : some ((⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM),
        (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM)) = some (sx, s2) := eg
    cases eg'
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk
    obtain ⟨u, s3, hw, hp⟩ := bind_some hk
    have hp' : some (s.g.re, s3) = some (r, s') := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hregs : regsOf (about (A 0) o laz whole) = lazyRegs laz := regsOf_about _ _ laz whole
  have hJ : s.g.re < s.g.re + 1 ∧ HoonMap.get s.g.cond s.g.re = none :=
    ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩
  have hwp : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM) (about (A 0) o laz whole) :=
    ⟨hok.nodrop, Nat.le_succ _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
      fun x e h => Nat.lt_succ_of_lt (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
  have hcal : ∀ x e, HoonMap.get s.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s.g.re + 1 :=
    fun x e he y hy => Nat.lt_succ_of_lt ((hok.soft.regs x e he).1 y hy)
  -- the head gate, then the entries
  unfold walkLazyS at hw
  obtain ⟨u, s1, h1, h2⟩ := bind_some hw
  have hw' : WalkPre s.g.re ({ s.g with re := s.g.re + 1 } : Gen TM)
      ([(⟨o, laz.sure, A 0, whole⟩ : Req)] ++ laz.ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hwp
  obtain ⟨⟨K1, R1, w1⟩, hJ1⟩ := kern_gateS s.g.re o (A 0) o laz.sure _ s1 h1 hJ hw'.left hcal
  have hcal1 : ∀ x e, HoonMap.get s1.soft x = some e → ∀ y ∈ flattenNeed e.ned, y < s1.g.re := by
    intro x e1 he1 y hy
    obtain ⟨e0, he0, rfl⟩ := w1.soft_some he1
    exact Nat.lt_of_lt_of_le (hcal x e0 he0 y hy) w1.re_le
  have hk2 : ((laz.ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk2
  have hone : ∀ q ∈ [(⟨o, laz.sure, A 0, whole⟩ : Req)], q.o = o := fun q hq => by
    rw [List.mem_singleton.1 hq]
  have ok1 : StOK s1 := w1.ok hok1
    ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
        rw [hone q hq]; exact (hOo o' c hc).1))⟩,
      noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact hso)⟩
  have hsure : ∀ y ∈ flattenNeed laz.sure.ned, y < s.g.re ∧ HoonMap.get s.g.cond y = none := fun y hy =>
    ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩
  have hent : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := fun e he =>
    List.mem_map.2 ⟨e, he, rfl⟩
  have hereg : ∀ e ∈ laz.ents, ∀ y ∈ flattenNeed e.sure.ned, y < s.g.re := fun e he y hy =>
    hG.regs y (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hy⟩))
  have hndp : (flattenNeed laz.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
  have u1 := Quiet.atKernGateS hok1 h1 hJ.1 hJ.2
    (fun y hy => ⟨Nat.lt_succ_of_lt (hsure y hy).1, (hsure y hy).2⟩) hndp (fun _ => hG.th_lt hok)
    hep (fun _ => hoe) (Nat.lt_succ_of_lt hx) (Nat.ne_of_lt hx) (fun hm => hxl (mem_lazyRegs.2 (Or.inl hm)))
    (Quiet.reSet.1 hu)
  have hsp0 : ∀ e ∈ laz.ents, HoonMap.get s1.sofp e.o = none → HoonMap.get s.sofp e.o = none := fun e he hp => by
    have h := w1.sofp e.o
    rw [hp] at h
    split at h
    · rename_i hm
      rw [List.map_singleton, List.mem_singleton] at hm
      have hm' : e.o = o := hm
      rw [hm']; exact hno
    · exact h.symm
  have pre1 : KernPre0 s1 laz.ents :=
    ⟨fun e he x c1 hc1 => by
        obtain ⟨c0, hc0, rfl⟩ := w1.soft_some hc1
        exact hG.own.ent _ (hent e he) x c0 hc0,
      fun e he => by
        rw [w1.soft]
        have h : HoonMap.get s.soft e.o = none := EntAt.soft_none hok (hG.ent _ (hent e he))
        show (HoonMap.get s.soft e.o).map _ = none
        rw [h]; rfl,
      fun e he hp => by
        have hp0 := hsp0 e he hp
        rw [w1.bo]
        rcases hG.ent _ (hent e he) with ⟨hb, _⟩ | hl
        · exact unpM_lt hok hb
        · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
          rw [hp0] at hl'; cases hl'⟩
  exact Quiet.atKernWalkS s.g.re o (A 0) (Nat.ne_of_lt hx) laz.ents s1 s' ok1 h2 hJ1 (hw'.nextS w1) hcal1 hk2
    pre1 (Nat.lt_of_lt_of_le (Nat.lt_succ_of_lt hx) w1.re_le)
    (fun e he hm => hxl (mem_lazyRegs.2 (Or.inr ⟨_, hent e he, hm⟩))) (by rw [w1.bo]; exact hep) hne u1

/-- **`+kerf` keeps a register that is quiet at a block**, no block of an entry of the goal's need, and is none
of the goal's need. -/
theorem kerf_quietS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) {ep x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz)
    (hep : ep < s.g.bo) (hne : ∀ e ∈ laz.ents, e.o ≠ ep) (hu : Quiet s ep x) : Quiet s' ep x := by
  have hk : kernS s.g.bo laz (hopS s th) = some (r, s') ∧ o = s.g.bo := by
    unfold kerfS at h
    obtain ⟨o', s1, he, h⟩ := bind_some h
    rw [emit_eq s _ hok.nodrop] at he
    cases he
    obtain ⟨r', s2, hk, h⟩ := bind_some h
    have h' : some ((s.g.bo, r'), s2) = some ((o, r), s') := h
    cases h'
    exact ⟨hk, rfl⟩
  obtain ⟨hk, rfl⟩ := hk
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩,
      hG.celHop hok⟩
  have hu1 : Quiet (hopS s th) ep x := hu.emit hok hep _ (by
    simp [bregs, renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args])
  exact kern_quietS hk hok1 hG1 hkeys ((Own.of_ge hok (Nat.le_refl _)).same rfl) hx hxl (Nat.lt_succ_of_lt hep)
    (Nat.ne_of_gt hep) hne hu1

/-- **The leaf of the gate of `+kern` at a block, for (QUIET)** (`kernGate_use`): the ops name `r`, registers of
the entry's need and new registers. -/
theorem kernGate_quiet (r o : Nat) : GateQLeaf (kernGate r o) (fun x => x = r) := by
  intro oL sur s g' h hok ⟨hob, hnh, hreg, hnd⟩ hR
  obtain ⟨st, U⟩ := kernGate_use h hok.gok (hR r rfl).1 (hR r rfl).2 hob hreg hnd
  have hbare : Bare s oL := by
    refine ⟨?_, fun o c hc => ⟨fun e => hnh o c hc (Or.inr (Or.inl e.symm)),
      fun e => hnh o c hc (Or.inr (Or.inr (Or.inr e.symm)))⟩⟩
    cases hc : HoonMap.get s.soft oL with
    | none => rfl
    | some c => exact absurd (Or.inl rfl) (hnh oL c hc)
  exact ⟨st.okS s rfl hok (fun y _ (hy : y = oL) => by rw [hy]; exact hbare),
    st.re_le, st.bo_le, st.cond_old, fun ep x hx hp hep he hq =>
      Quiet.use hok st U hx (fun hP => hp (hP.elim Or.inr Or.inl)) (fun e => he e.symm) hep hq⟩

/-- **`+kern` at blocks keeps a register that is quiet at a block** other than `o`, no block of an entry, and is
none of the goal's need (the need has no entry at a soft label). -/
theorem kern_quiet {s : GenSf TM} {o : Nat} {laz : Lazy LS} {r : Nat} {gb : Gen TM}
    (hk : kern o laz s.g = some (r, gb)) (hok : StOK s) (hG : GoalN s laz (jmp0 o)) (hns : NoSoftEnt s laz)
    (hOo : Own s o) {ep x : Nat} (hx : x < s.g.re) (hxl : x ∉ lazyRegs laz) (hep : ep < s.g.bo) (hoe : o ≠ ep)
    (hne : ∀ e ∈ laz.ents, e.o ≠ ep) (hu : Quiet s ep x) : Quiet ⟨gb, s.soft, s.sofp⟩ ep x := by
  have hk' : walkLazy (kernGate s.g.re o) o laz { s.g with re := s.g.re + 1 } = some ((), gb) ∧ r = s.g.re := by
    unfold kern at hk
    obtain ⟨r', g1, e1, hk⟩ := bindC_some hk
    have e1' : some (s.g.re, { s.g with re := s.g.re + 1 }) = some (r', g1) := e1
    cases e1'
    have hk2 : (if ({ s.g with re := s.g.re + 1 } : Gen TM).drop = true then (pure s.g.re : CM TM Nat) else
        (walkLazy (kernGate s.g.re o) o laz >>= fun _ => pure s.g.re)) { s.g with re := s.g.re + 1 } =
          some (r, gb) := hk
    rw [if_neg (by show ¬ s.g.drop = true; rw [hok.nodrop]; simp)] at hk2
    obtain ⟨u, g2, hw, hp⟩ := bindC_some hk2
    have hp' : some (s.g.re, g2) = some (r, gb) := hp
    cases hp'
    exact ⟨hw, rfl⟩
  obtain ⟨hw, rfl⟩ := hk'
  have hok1 : StOK (⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have W := WalkQ.lazy (s := ⟨{ s.g with re := s.g.re + 1 }, s.soft, s.sofp⟩) (kernGate_quiet s.g.re o) hok1 hw
    (fun y hy => by
      have hy' : y = s.g.re := hy
      subst hy'
      exact ⟨Nat.lt_succ_self _, cond_none_of_ge hok (Nat.le_refl _)⟩)
    ⟨hG.th_lt hok, Own.noHome hOo hG.th_soft,
      fun y hy => ⟨Nat.lt_succ_of_lt (hG.regs y (mem_lazyRegs.2 (Or.inl hy))),
        hG.ncond y (mem_lazyRegs.2 (Or.inl hy))⟩,
      lazyRegs_nodup_sure hG.nodup⟩
    (fun e he' => by
      have h0 := hG.entPre0 hok he' (hns e he')
      exact ⟨h0.1, h0.2.1, fun y hy => ⟨Nat.lt_succ_of_lt (h0.2.2.1 y hy).1, (h0.2.2.1 y hy).2⟩, h0.2.2.2⟩)
  exact W.quiet ep x (Nat.lt_succ_of_lt hx)
    (fun h => h.elim hxl (fun e => absurd (show x = s.g.re from e) (Nat.ne_of_lt hx))) hep
    (fun h => h.elim (fun e => hoe e.symm) (fun ⟨e, he', e2⟩ => hne e he' e2)) (Quiet.reSet.1 hu)

/-- **(NAMES) of `+kerf` at blocks** (the need has no entry at a soft label). -/
theorem kerf_names {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : liftS (kerf ⟨laz, th⟩) s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hns : NoSoftEnt s laz) :
    Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) := by
  obtain ⟨gb, hk, rfl, rfl⟩ := kerf_open h hok
  intro x ep hx hr hep he hq
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩,
      hG.celHop hok⟩
  have q0 : Quiet (hopS s th) ep x := hq.emit hok hep _ (by
    simp [renBlob, renFin, Opt.finRegs, Opt.jmpRegs, renJmp, hG.th_args])
  exact kern_quiet hk hok1 hG1 hns ((Own.of_ge hok (Nat.le_refl _)).same rfl) hx hr (Nat.lt_succ_of_lt hep)
    (Nat.ne_of_gt hep) (fun e he' e2 => he ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he', rfl⟩, e2⟩) q0

/-- **(NAMES) of `+kerf` reading `sofp.gen`** (`kerf_quietS`). -/
theorem kerf_namesS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s) (hG : GoalN s laz th) (hkeys : KeysOK laz) :
    Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o) :=
  fun x ep hx hr hep he hq => kerf_quietS h hok hG hkeys hx hr hep
    (fun e he' e2 => he ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he', rfl⟩, e2⟩) hq

/-! ## 5. `+kerf` -/

/-- **What `+kerf` leaves** (Hoon line 5088), from the state `s` to `s'` with the block `o` and the register `r`,
for the `next` of the need `laz` and the target `th`, the entries of the need at blocks or at soft labels. -/
structure KerfPostS (s s' : GenSf TM) (laz : Lazy LS) (th : Jmp) (o r : Nat) (gul : Noun := A 0) : Prop where
  ok : StOK s'
  o_eq : o = s.g.bo
  r_eq : r = s.g.re
  bo : s'.g.bo = s.g.bo + 1
  re_lt : s.g.re < s'.g.re
  tags : s'.g.tags = s.g.tags
  /-- an old block that holds no entry of the need has the same open code -/
  frame : ∀ x, x < s.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ x) →
    HoonMap.get (unpM s'.g) x = HoonMap.get (unpM s.g) x
  /-- every old block has ops in front, and nothing else is new -/
  keep : ∀ x b, HoonMap.get (unpM s.g) x = some b →
    ∃ K, HoonMap.get (unpM s'.g) x = some ⟨b.par, K ++ b.body, b.fin⟩
  /-- `o` is a block without parameters -/
  blk : ∃ b, HoonMap.get (unpM s'.g) o = some b ∧ b.par = []
  /-- `r` is no proxy; a new proxy has the tag of the block of an entry of the need, or the tag of the block of
  the bond of an entry at a soft label -/
  ncond : HoonMap.get s'.g.cond r = none
  cond : ∀ k e, HoonMap.get s'.g.cond k = some e → HoonMap.get s.g.cond k = some e ∨
    (s.g.re < k ∧ ∃ q ∈ entries (A 0) laz whole, HoonMap.get s.g.tags q.o = some e.2 ∨
      ∃ p, HoonMap.get s.sofp q.o = some p ∧ HoonMap.get s.g.tags p.o = some e.2)
  cond_old : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k
  /-- the soft labels of the entries are retired, the others stay -/
  sofp : ∀ l, HoonMap.get s'.sofp l =
    if l ∈ (entries (A 0) laz whole).map (·.o) then none else HoonMap.get s.sofp l
  /-- no soft call is opened or closed; a call that no entry of the need is a label of is the same -/
  soft_keys : ∀ x, HoonMap.get s.soft x = none → HoonMap.get s'.soft x = none
  soft_some : ∀ x e, HoonMap.get s.soft x = some e → (HoonMap.get s'.soft x).isSome = true
  soft_old : ∀ x, (∀ q ∈ entries (A 0) laz whole, ∀ p, HoonMap.get s.sofp q.o = some p → p.o ≠ x) →
    HoonMap.get s'.soft x = HoonMap.get s.soft x
  /-- the clause of SPEC-CASES 7.4 (b) -/
  req_old : ReqOld s s' (lazyRegs laz)
  /-- the run from `o` with the request that `r` holds `v` is the run of the old code from `th` with the requests
  of the need about `v` -/
  run : ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
    NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) → LabApart s laz (ridersE rs ++ w.frames) →
    RunS (gul := gul) w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, v, f) :: rs)) =
      RunS (gul := gul) w s th (riders th.there ((laz, v, whole) :: rs))
  /-- (JUMPS), since 2026-12-17: the new block hops to the target, `+kern` makes no jump -/
  jumps : Jmps s s' (fun t => t = th.there)
  /-- (EPI-DOM), since 2026-12-21 (run 34): the frame of the edges; the one new block hops to the target -/
  edges : EJ s.g.bo s s' (fun t => t = th.there)
  /-- (DEFS), since 2026-12-17 -/
  defs : Defs s s' (fun x => x ∈ lazyRegs laz)
  nodef : NoDef s' r
  /-- (TH-NOJMP), since 2026-12-20: the new block is no jump target -/
  nojmp : NoJmp s o → NoJmp s' o
  /-- (OWN), since 2026-12-20: `+kerf` opens no call and keeps `last` and `plain` of every call; the new block
  belongs to no call -/
  ownA : OwnAll s s'
  own_o : Own s' o
  /-- the pass of (HOME), since 2026-12-22 (run 38): `+kerf` as a step of the families -/
  fam : FamP s s' laz (ofSure ⟨Need.this r, HoonSet.empty⟩)
  /-- (NAMES), since 2026-12-22 (run 38, second part) -/
  names : Names s s' (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)
  /-- (BLK-SHAPE), since 2026-12-23 (run 43) -/
  shape : BlkShape s → BlkShape s'
  /-- (CEL-KEEP), (CEL-G), since 2026-12-23 (run 46): an old guarded block stays one; the new block is guarded -/
  celKeep : CelKeep s s'
  parKeep : ParKeep s s'
  cel_o : CelLab s' o
  /-- (READ), (COVER), (DEFS-AT) of the walk of `+kern`, from the state after the hop block, for the view (track W,
  run three, 2026-12-23): `FrontW` of `RunFrontV.lean`, in the consumer's text -/
  fw : Total.FrontW (· ∈ [r]) (Total.FrCL o laz) (Total.FrDs s.sofp laz.ents) (hopS s th) s'
  /-- beside `fw`: `FrontK` of `RunFrontV.lean` -/
  fk : Total.FrontK [r] (hopS s th) s'

/-- **The law of `+kerf` reading `soft.gen`** (Hoon line 5088), whatever soft calls are open, for a `next` that
is a goal of the state, the entries of its need at blocks or at soft labels, no two at one. -/
theorem kerf_lawS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q)
    (hnorm : NormA laz) (hnormB : NormB laz) :
    KerfPostS (gul := gul) s s' laz th o r := by
  have hfam := kerf_famS h hok hG hkeys
  have hk : kernS s.g.bo laz (hopS s th) = some (r, s') ∧ o = s.g.bo := by
    unfold kerfS at h
    obtain ⟨o', s1, he, h⟩ := bind_some h
    rw [emit_eq s _ hok.nodrop] at he
    cases he
    obtain ⟨r', s2, hk, h⟩ := bind_some h
    have h' : some ((s.g.bo, r'), s2) = some ((o, r), s') := h
    cases h'
    exact ⟨hk, rfl⟩
  obtain ⟨hk, rfl⟩ := hk
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have ht : th.there < s.g.bo := unpM_lt hok (by rw [hbt]; rfl)
  have hok1 : StOK (hopS s th) :=
    StOK_emit hok _ (by simp [finTargets]; exact ht) (by simp [Opt.blockDefs])
      (by simp [Opt.finRegs, Opt.jmpRegs, hG.th_args]) (by simp [finTargets]; exact hG.th_soft)
  have U1 : ∀ x, HoonMap.get (unpM (hopS s th).g) x =
      if x = s.g.bo then some (renBlob (unproxy s.g.cond) ⟨[], [], Termin.hop th⟩)
      else HoonMap.get (unpM s.g) x := get_unpM_emitS s _
  have old1 : ∀ x, (HoonMap.get (unpM s.g) x).isSome = true →
      HoonMap.get (unpM (hopS s th).g) x = HoonMap.get (unpM s.g) x := fun x hx => by
    rw [U1, if_neg (Nat.ne_of_lt (unpM_lt hok hx))]
  have hG1 : GoalN (hopS s th) laz (jmp0 s.g.bo) :=
    ⟨rfl, ⟨_, by show HoonMap.get (unpM (hopS s th).g) s.g.bo = _; rw [U1, if_pos rfl], rfl⟩,
      hok.soft_none (Nat.le_refl _),
      fun q hq => (hG.ent q hq).imp (fun h => ⟨by rw [old1 _ h.1]; exact h.1, h.2⟩) (fun h => h),
      hG.regs, hG.nodup, hG.ncond, hG.once.emit _ (by simp [Opt.blockDefs]),
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩,
      hG.celHop hok⟩
  obtain ⟨KP, KR⟩ := kern_lawS (gul := gul) (hopS s th) s.g.bo laz r s' hk hok1 hG1 hkeys
    ((Own.of_ge hok (Nat.le_refl _)).same rfl) (fun q hq => hsh q hq) hnorm hnormB
  refine ⟨KP.ok, rfl, KP.r_eq, KP.bo, KP.re_lt, KP.tags, ?_, ?_, ?_, KP.ncond, ?_, KP.cond_old, KP.sofp, KP.soft_keys,
    KP.soft_some, KP.soft_old, KP.req_old.base (Nat.le_succ _) (Nat.le_refl _) rfl, ?_,
    fun t _ hn hj => KP.jumps t (hj.emit _ (by simp [finTargets]; exact hn)),
    (EJ.emit hok (T := fun t => t = th.there) ⟨[], [], Termin.hop th⟩ (fun t ht => by
      simp [finTargets] at ht; exact Or.inr ht)).trans (KP.ej hok1 (fun _ => False)) (Nat.le_succ _)
      (fun _ hf => hf.elim),
    (Defs.emit hok (R := fun x => x ∈ lazyRegs laz) ⟨[], [], Termin.hop th⟩ (by simp [Opt.blockDefs])).trans
      KP.defs (Nat.le_refl _) (fun _ _ h => h), KP.nodef,
    fun hj => KP.jumps _ (hj.emit _ (fun hm => by
      have e : s.g.bo = th.there := List.mem_singleton.1 hm
      omega)), OwnAll.trans (OwnAll.sameF (s := s) (s' := hopS s th) rfl (BFr.emit hok _)) KP.ownA,
    (Own.of_ge hok (Nat.le_refl _)).all (OwnAll.trans (OwnAll.sameF (s := s) (s' := hopS s th) rfl (BFr.emit hok _)) KP.ownA),
    hfam, kerf_namesS h hok hG hkeys, fun hS => KP.shape (hS.emitHop hok.toLab [] hG.th_args ht (par_nil_of_unp hG.th_blk) hG.cel.thC),
    (CelKeep.emitS s _).trans KP.celKeep (Nat.le_succ _),
    (ParKeep.emitS s _).trans KP.parKeep (Nat.le_succ _),
    KP.celKeep s.g.bo (Nat.lt_succ_self _) (CelLab.emitS_new s opsCel_nil), KP.fw, KP.fk⟩
  · intro x hx hno
    rw [KP.frame x (Nat.ne_of_lt hx) hno, U1, if_neg (Nat.ne_of_lt hx)]
  · intro x b hb
    have hx : x < s.g.bo := unpM_lt hok (by rw [hb]; rfl)
    exact KP.keep x b (by rw [U1, if_neg (Nat.ne_of_lt hx)]; exact hb)
  · obtain ⟨K, hK⟩ := KP.keep s.g.bo _ (by rw [U1, if_pos rfl])
    exact ⟨_, hK, rfl⟩
  · intro k e hke
    rcases KP.cond k e hke with h' | ⟨hlt, q, hq, hQ⟩
    · exact Or.inl h'
    · exact Or.inr ⟨hlt, q, hq, hQ.imp (fun h => h.2) (fun h => h)⟩
  · intro σ w v f rs hW hN hRA hLA
    have bF : ∀ q ∈ w.frames, q.o < s.g.bo := fun q hq => (hW.frames q hq).1
    have hRA' : RidersApart ((laz, v, whole) :: rs) :=
      (ridersApart_iff ((laz, v, whole) :: rs)).2 ((ridersApart_iff ((laz, A 0, whole) :: rs)).1 hRA)
    have hE : ∀ q ∈ ridersE ((laz, v, whole) :: rs), q.o < s.g.bo := by
      intro q hq
      rw [ridersE_cons] at hq
      rcases List.mem_append.1 hq with h | h
      · obtain ⟨q', hq', ho, _⟩ := entries_o h
        rw [← ho]; exact EntAt.lt hok (hG.ent q' hq')
      · exact hN.ridersE_lt hok q h
    have hW1 : WOld w (hopS s th) (laz :: rs.map (·.1)) :=
      ⟨hW.store, fun q hq => ⟨by have := (hW.frames q hq).1; show q.o < s.g.bo + 1; omega, (hW.frames q hq).2⟩, by wold_good⟩
    have hN1 : NeedsOK (hopS s th) (rs.map (·.1)) := fun l hl =>
      ⟨(hN l hl).1, fun q hq => Nat.lt_succ_of_lt ((hN l hl).2 q hq)⟩
    rw [← hop_law hok th hG.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF, riders_cons, riders_cons]
    exact KR w v f rs hW1 hN1 hRA hLA

#print axioms FamHome.ask
#print axioms FamHome.atKernWalkS
#print axioms kern_famS
#print axioms kerf_famS
#print axioms kerf_lawS
#print axioms kerf_unusedS
#print axioms kerf_quietS
#print axioms kerf_names
#print axioms kernWalkS_fw

end Formalization.SkaModel.RunSpec
