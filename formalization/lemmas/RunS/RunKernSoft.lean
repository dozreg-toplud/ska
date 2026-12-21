import lemmas.RunS.RunSoftWalk
import lemmas.RunS.RunShapeLook

/-! # The law of `+kern` with entries at soft labels (track RN1, 2026-12-15)

`+kern` (Hoon line 5106) at an entry at a soft label: `+soft-look` asserts that no look is inside the node,
`+sure-require-look` turns the looks into registers, `+soft-ask` records the need at the call of the label with
a proxy of the register `r` as its source, and `+soft-end` retires the label.

1. `softAsk_some`, `softLookA_some`: the steps of the gate.
2. `kern_gate_soft`: the gate at a soft label: a walk that leaves one record (`WkS`).
3. `kern_gateS`: the gate at any entry.  `walkS_wk`: the walk.
4. `kern_lawS`: **the law of `+kern`** for a need whose entries may be at soft labels.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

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
  obtain ⟨hg1, hre1, _, hreg', _⟩ := sureRequireLook_sem sur s.g g1 ned' lop h3' hnd
    (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hg' : ({ g1 with cond := s.g.cond } : Gen TM) = g1 := by rw [← hc1]
  have hsem : ∀ x, HoonMap.get s.sofp x = Option.none →
      OpsSem r (fun a => read r a = some v) [] (([⟨oL, sur, v, whole⟩] : List Req).filter (·.o == x)) := by
    intro x hx
    have hxo : x ≠ oL := fun e => by rw [e, hp] at hx; cases hx
    exact @opsSem_other r (fun a => read r a = some v) ⟨oL, sur, v, whole⟩ x hxo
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
      fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩, fun _ x hx => (by cases hx)⟩,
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
        · rw [if_neg ho] at hx'; cases hx')⟩, ?_, ?_⟩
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

/-- A walk with records opens no call and keeps `last` and `plain` of every call (thirtieth run, (OWN)). -/
theorem WkS.ownAll {N : Nat} {P : Regs → Prop} {Q : Nat → Prop} {s s' : GenSf TM} {L : List Req}
    {K : Nat → List Pole} {R : Nat → List Rec} (w : WkS N P Q s s' L K R) (hsh : ∀ q ∈ L, ShQ s q)
    (hN : NodesOK s.sofp) (hok : StOK s) (hnb : ∀ q ∈ L, HoonMap.get s.soft q.o = none) :
    OwnAll s s' := by
  refine ⟨fun x c' hc' => ?_, fun h => h.walk w.sofp w.soft hN (fun o => ⟨(w.rnd hN o).1, fun m hm =>
    (w.rnd hN o).2 m (fun q hq p hp ho => hm q.o (List.mem_map.2 ⟨q, hq, rfl⟩) p hp ho)⟩),
    fun al _ hB => w.bondPos hB al hok hnb⟩
  obtain ⟨e0, he0, rfl⟩ := w.soft_some hc'
  refine ⟨x, e0, he0, rfl, rfl, rfl, fun q hq => ?_, rfl, rfl⟩
  rcases List.mem_append.1 hq with hq | hq
  · exact Or.inr (w.rsh x e0.ned (fun q0 hq0 p hp ho => (hsh q0 hq0).sh p hp e0 (by rw [ho]; exact he0)) q hq)
  · exact Or.inl hq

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
    refine ⟨⟨_, _, w1.append w2 hw'.apart (fun q hq _ hm => ?_)⟩, hJ2⟩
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
  refine ⟨⟨_, _, w1.append w2 hw'.apart (fun q hq hs hm => ?_)⟩, hJ2⟩
  rw [List.map_singleton, List.mem_singleton] at hm
  have hm' : q.o = o := hm
  rw [hm', hno] at hs; cases hs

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
        (hq := fun o c _ b' hb' p hp' => Or.inr ⟨b', hb', hp'⟩)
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
              omega) (fun o c _ _ b hb => hb)),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    (hOo : Own s o) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q) :
    KernPostS s s' o laz r ∧
    ∀ {σ : Type} (w : World σ) (v : Noun) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS w s' (jmp0 o) (about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) =
        RunS w s (jmp0 o) (about v o laz whole ++ riders o rs) := by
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
    refine ⟨hwk.ok hok1 ⟨fun o' c hc hk => hwk.nil _ (by
        have hne : c.plain ≠ o := fun e => (hOo o' c hc).2.1 e.symm
        rw [aboutAt _ _ hne]
        exact filter_o_nil (fun q hq' => by
          obtain ⟨q', hq'', ho, _⟩ := entries_o hq'
          rw [← ho]; exact (hG.own.ent q' hq'' o' c hc).2.1)),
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
        · exact hnb q hq))⟩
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
    · refine softX_resp_rec (R := R x) hStable w.O (A 0) hok (Nat.le_refl _) he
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
    refine entryRel_of_sem (hsemK x (hok.not_label hbx)) w.O (A 0) st tr _ _ _ a a' (FRel.fills _ hA) ?_ (hswap x a)
    intro y hy
    show read s.g.re y = some v
    rw [read_congr (hkeepP x a' y hy)]; exact hp
  · rw [fq'o]
    refine entryRel_of_sem (hsemK o hno) w.O (A 0) w.st w.trace _
      ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) _ w.store w.store ?_ ?_ (hswap o w.store)
    · rw [fills_cons, fillReq_this]
      exact FRel.fills _ (Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _))
    · intro y hy
      rw [fills_cons, fillReq_this] at hy
      show read s.g.re y = some v
      rw [read_congr (hkeepP o _ y hy)]
      exact read_put _ _ _

/-! ## 5. `+kerf` -/

/-- **What `+kerf` leaves** (Hoon line 5088), from the state `s` to `s'` with the block `o` and the register `r`,
for the `next` of the need `laz` and the target `th`, the entries of the need at blocks or at soft labels. -/
structure KerfPostS (s s' : GenSf TM) (laz : Lazy LS) (th : Jmp) (o r : Nat) : Prop where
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
    RunS w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, v, f) :: rs)) =
      RunS w s th (riders th.there ((laz, v, whole) :: rs))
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

/-- **The law of `+kerf` reading `soft.gen`** (Hoon line 5088), whatever soft calls are open, for a `next` that
is a goal of the state, the entries of its need at blocks or at soft labels, no two at one. -/
theorem kerf_lawS {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {o r : Nat}
    (h : kerfS ⟨laz, th⟩ s = some ((o, r), s')) (hok : StOK s)
    (hG : GoalN s laz th) (hkeys : KeysOK laz) (hsh : ∀ q ∈ entries (A 0) laz whole, ShQ s q) :
    KerfPostS s s' laz th o r := by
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
      ⟨fun _ => (Own.of_ge hok (Nat.le_refl _)).same rfl, fun q hq => (hG.own.ent q hq).same rfl⟩⟩
  obtain ⟨KP, KR⟩ := kern_lawS (hopS s th) s.g.bo laz r s' hk hok1 hG1 hkeys
    ((Own.of_ge hok (Nat.le_refl _)).same rfl) (fun q hq => hsh q hq)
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
    (Own.of_ge hok (Nat.le_refl _)).all (OwnAll.trans (OwnAll.sameF (s := s) (s' := hopS s th) rfl (BFr.emit hok _)) KP.ownA)⟩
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
      ⟨hW.store, fun q hq => ⟨by have := (hW.frames q hq).1; show q.o < s.g.bo + 1; omega, (hW.frames q hq).2⟩⟩
    have hN1 : NeedsOK (hopS s th) (rs.map (·.1)) := fun l hl =>
      ⟨(hN l hl).1, fun q hq => Nat.lt_succ_of_lt ((hN l hl).2 q hq)⟩
    rw [← hop_law hok th hG.th_args ⟨bt, hbt, hpar⟩ w _ hRA' hE bF, riders_cons, riders_cons]
    exact KR w v f rs hW1 hN1 hRA hLA

end Formalization.SkaModel.RunSpec
