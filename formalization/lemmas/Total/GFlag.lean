import lemmas.Total.GExt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The flag path of `+soft-emit` on block graphs: the join block and the split of the epilogue (track TOT, run
twenty-four, task 1)

Uses of `gInv_ext` (`GExt.lean`) where ONE old block `c` changes and every new block has the same home `hm`:

* `gExt_one`: the facts of `GExt` from those of the changed block and of the new blocks; the old blocks that are
  not `c` are as they were.
* `joinExt`: the block `p` (`plain` of a deferred `%mean`) hops to `out`; behind the step it hops, with an empty
  argument, to a new block `J` with one fresh parameter, which hops to `out`.
* `splitExt`: the block `ep` (the epilogue) ends with an op `hm` that defines nothing; behind the step it tests a
  register `f` that was available at it and goes to one of two new blocks: `epa` holds `hm`, `epb` holds an op
  `hd` that defines nothing and reads registers that were available at `ep`; both end as `ep` ended.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

open Classical in
/-- The home of a label: `hm` for the new ones, itself for the old ones. -/
noncomputable def homeOf (N : Nat → Prop) (hm x : Nat) : Nat := if N x then hm else x

theorem homeOf_new {N : Nat → Prop} {hm x : Nat} (h : N x) : homeOf N hm x = hm := by
  unfold homeOf; exact if_pos h

theorem homeOf_old {N : Nat → Prop} {hm x : Nat} (h : ¬ N x) : homeOf N hm x = x := by
  unfold homeOf; exact if_neg h

/-- **`GExt` when one old block changes and the new blocks have one home.** -/
theorem gExt_one {G G' : BG} {N : Nat → Prop} {c hm : Nat} {A2 : Nat → Nat → Prop} {Mv : Nat → Prop}
    {bc bc' : Blob}
    (ent : ¬ N 0) (fresh : ∀ x, N x → G x = none)
    (closed : ∀ x b j, G x = some b → j ∈ getJmps b.fin → ¬ N j.there)
    (hmN : ¬ N hm) (hc : G c = some bc) (hc' : G' c = some bc')
    (hsame : ∀ x, ¬ N x → x ≠ c → G' x = G x)
    (cpar : bc.par = bc'.par)
    (cedge : ∀ j ∈ getJmps bc'.fin,
      (N j.there → hm = c ∨ ∃ j0 ∈ getJmps bc.fin, j0.there = hm) ∧
      (¬ N j.there → ∃ j0 ∈ getJmps bc.fin, j0.there = j.there))
    (cOO : ∀ j ∈ getJmps bc'.fin, ¬ N j.there → ∀ r ∈ blockDefs bc, r ∈ blockDefs bc')
    (nedge : ∀ x b j, N x → G' x = some b → j ∈ getJmps b.fin →
      N j.there ∨ ∃ b0 j0, G hm = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = j.there)
    (cRead : ∀ i r, ReadAt bc' i r →
      r ∈ (bc'.body.take i).filterMap aliasDst ∨ (avOf G 0 c r ∧ GDefd G' r) ∨
        ∃ i0, ReadAt bc i0 r ∧
          ∀ d ∈ (bc.body.take i0).filterMap aliasDst, d ∈ (bc'.body.take i).filterMap aliasDst)
    (cDef : ∀ (i : Nat) (op : Pole) (r : Nat), bc'.body[i]? = some op → aliasDst op = some r →
      bc.body[i]? = some op ∨ (¬ GDefd G r ∧ ¬ GRead G r))
    (cJ : ∀ j r, j ∈ getJmps bc'.fin → some r ∈ j.args → j ∈ getJmps bc.fin)
    (cON : ∀ j r, j ∈ getJmps bc'.fin → N j.there → GFrom G 0 c → A2 j.there r →
      avOf G 0 c r ∨ r ∈ blockDefs bc')
    (eNN : ∀ x b j r, N x → G' x = some b → j ∈ getJmps b.fin → N j.there → A2 j.there r →
      A2 x r ∨ r ∈ blockDefs b)
    (eNO : ∀ x b j r, N x → G' x = some b → j ∈ getJmps b.fin → ¬ N j.there → GFrom G 0 hm →
      avOf G 0 j.there r → A2 x r ∨ r ∈ blockDefs b)
    (nR : ∀ x b i r, N x → G' x = some b → GFrom G 0 hm → ReadAt b i r → GDefd G' r →
      r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst ∨ A2 x r)
    (nRd : ∀ x b i r, N x → G' x = some b → GFrom G 0 hm → ReadAt b i r → GDefd G' r)
    (cKeep : ∀ r ∈ blockDefs bc, GDefd G' r)
    (mvDefd : ∀ r, Mv r → GDefd G r)
    (nDef : ∀ x b r, N x → G' x = some b → r ∈ blockDefs b → Mv r ∨ (¬ GDefd G r ∧ ¬ GRead G r))
    (mvGone : ∀ r x k, Mv r → ¬ N x → GFrom G 0 x → GFrom G 0 hm → GDefSite G r (x, k) →
      GDefSite G' r (x, k) → False)
    (nUniq : ∀ r s s', N s.1 → N s'.1 → GDefSite G' r s → GDefSite G' r s' → s = s')
    (cFr : ∀ r k s', ¬ GDefd G r → GDefSite G' r (c, k) → GDefSite G' r s' → s' = (c, k))
    (nPar : ∀ z bz r, N z → G' z = some bz → r ∈ bz.par →
      ∀ y b j, G y = some b → j ∈ getJmps b.fin → some r ∉ j.args)
    (nArg : ∀ y b j r z bz, N y → G' y = some b → j ∈ getJmps b.fin → some r ∈ j.args →
      GFrom G' j.there z → GFrom G (homeOf N hm j.there) (homeOf N hm z) → G' z = some bz → r ∉ bz.par) :
    GExt G G' N (homeOf N hm) A2 Mv := by
  have hcN : ¬ N c := fun h => by rw [fresh c h] at hc; cases hc
  have oldN : ∀ x b, G x = some b → ¬ N x := fun x b hb h => by rw [fresh x h] at hb; cases hb
  refine
    { ent := ent, fresh := fresh, closed := closed, πold := fun x hx => homeOf_old hx,
      πnew := fun x hx => by rw [homeOf_new hx]; exact hmN,
      edge := ?_, oldPar := ?_, oldRead := ?_, oldDef := ?_, oldJ := ?_, eOO := ?_, eON := ?_,
      eNN := eNN, eNO := ?_, nR := ?_, nRd := ?_, defsKeep := ?_, mvDefd := mvDefd, nDef := nDef,
      mvGone := ?_, nUniq := nUniq, frOld := ?_, nPar := nPar, nArg := nArg }
  · -- edge
    intro x b j hb hj
    by_cases hxN : N x
    · rw [homeOf_new hxN]
      rcases nedge x b j hxN hb hj with c1 | ⟨b0, j0, hb0, hj0, e0⟩
      · exact Or.inl (homeOf_new c1)
      · have hjN : ¬ N j.there := by rw [← e0]; exact closed hm b0 j0 hb0 hj0
        exact Or.inr ⟨b0, j0, hb0, hj0, by rw [homeOf_old hjN]; exact e0⟩
    · rw [homeOf_old hxN]
      by_cases hxc : x = c
      · rw [hxc, hc'] at hb
        cases hb
        rw [hxc]
        by_cases hjN : N j.there
        · rw [homeOf_new hjN]
          rcases (cedge j hj).1 hjN with c1 | ⟨j0, hj0, e0⟩
          · exact Or.inl c1
          · exact Or.inr ⟨bc, j0, hc, hj0, e0⟩
        · rw [homeOf_old hjN]
          obtain ⟨j0, hj0, e0⟩ := (cedge j hj).2 hjN
          exact Or.inr ⟨bc, j0, hc, hj0, e0⟩
      · rw [hsame x hxN hxc] at hb
        exact Or.inr ⟨b, j, hb, hj, (homeOf_old (closed x b j hb hj)).symm⟩
  · -- oldPar
    intro x b' hx hb'
    by_cases hxc : x = c
    · rw [hxc, hc'] at hb'
      cases hb'
      rw [hxc]
      exact ⟨bc, hc, cpar⟩
    · exact ⟨b', by rw [← hsame x hx hxc]; exact hb', rfl⟩
  · -- oldRead
    intro x b' i r hx hb' hr
    by_cases hxc : x = c
    · rw [hxc, hc'] at hb'
      cases hb'
      rw [hxc]
      rcases cRead i r hr with c1 | c1 | ⟨i0, h1, h2⟩
      · exact Or.inl c1
      · exact Or.inr (Or.inl c1)
      · exact Or.inr (Or.inr ⟨bc, i0, hc, h1, h2⟩)
    · exact Or.inr (Or.inr ⟨b', i, by rw [← hsame x hx hxc]; exact hb', hr, fun d hd => hd⟩)
  · -- oldDef
    intro x b' i op r hx hb' hop hdst
    by_cases hxc : x = c
    · rw [hxc, hc'] at hb'
      cases hb'
      rw [hxc]
      exact (cDef i op r hop hdst).imp (fun h => ⟨bc, hc, h⟩) id
    · exact Or.inl ⟨b', by rw [← hsame x hx hxc]; exact hb', hop⟩
  · -- oldJ
    intro x b' j r hx hb' hj hr
    by_cases hxc : x = c
    · rw [hxc, hc'] at hb'
      cases hb'
      rw [hxc]
      exact ⟨bc, hc, cJ j r hj hr⟩
    · exact ⟨b', by rw [← hsame x hx hxc]; exact hb', hj⟩
  · -- eOO
    intro x b' j hx hb' hj hjN
    by_cases hxc : x = c
    · rw [hxc, hc'] at hb'
      cases hb'
      rw [hxc]
      obtain ⟨j0, hj0, e0⟩ := (cedge j hj).2 hjN
      exact ⟨bc, j0, hc, hj0, e0, cOO j hj hjN⟩
    · exact ⟨b', j, by rw [← hsame x hx hxc]; exact hb', hj, rfl, fun r hr => hr⟩
  · -- eON
    intro x b' j r hx hb' hj hjN hxG h2
    by_cases hxc : x = c
    · rw [hxc, hc'] at hb'
      cases hb'
      rw [hxc] at hxG ⊢
      exact cON j r hj hjN hxG h2
    · rw [hsame x hx hxc] at hb'
      exact absurd hjN (closed x b' j hb' hj)
  · -- eNO
    intro x b j r hxN hb hj hjN hxG hav
    rw [homeOf_new hxN] at hxG
    exact eNO x b j r hxN hb hj hjN hxG hav
  · -- nR
    intro x b i r hxN hb hxG hr hd
    rw [homeOf_new hxN] at hxG
    exact nR x b i r hxN hb hxG hr hd
  · -- nRd
    intro x b i r hxN hb hxG hr
    rw [homeOf_new hxN] at hxG
    exact nRd x b i r hxN hb hxG hr
  · -- defsKeep
    rintro r ⟨k, b, hb, hrb⟩
    by_cases hkc : k = c
    · rw [hkc, hc] at hb
      cases hb
      exact cKeep r hrb
    · exact ⟨k, b, by rw [hsame k (oldN k b hb) hkc]; exact hb, hrb⟩
  · -- mvGone
    intro r x k x' hmv hx hx' hxG hx'G hs hs'
    rw [homeOf_new hx'] at hx'G
    exact mvGone r x k hmv hx hxG hx'G hs hs'
  · -- frOld
    intro r s s' hs hnd hd hd'
    obtain ⟨x, k⟩ := s
    by_cases hxc : x = c
    · rw [hxc] at hd ⊢
      exact cFr r k s' hnd hd hd'
    · have hx : ¬ N x := hs
      cases k with
      | none =>
        obtain ⟨b, hb, hr⟩ := hd
        rw [hsame x hx hxc] at hb
        exact absurd ⟨x, b, hb, List.mem_append_left _ hr⟩ hnd
      | some i =>
        obtain ⟨b, op, hb, hop, hdst⟩ := hd
        rw [hsame x hx hxc] at hb
        exact absurd ⟨x, b, hb, dst_mem hop hdst⟩ hnd

/-! ## The join block -/

/-- A hop with one empty argument reads nothing more than the hop without. -/
theorem readAt_hopNone {par : List Nat} {body : List Pole} {t t' i r : Nat}
    (h : ReadAt ⟨par, body, Termin.hop ⟨[none], t⟩⟩ i r) : ReadAt ⟨par, body, Termin.hop ⟨[], t'⟩⟩ i r := by
  rcases h with h | ⟨_, h⟩
  · exact Or.inl h
  · have h' : r ∈ ([none] : List (Option Nat)).filterMap id := h
    simp at h'

/-- **The join block behind `plain`.** -/
theorem joinExt {G G' : BG} {p J out rum : Nat} {pb : List Pole}
    (hG : GInv (fun _ => False) G 0)
    (hp : G p = some ⟨[], pb, Termin.hop ⟨[], out⟩⟩) (hJ : G J = none) (hJ0 : J ≠ 0)
    (hcl : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there ≠ J)
    (hrd : ¬ GDefd G rum) (hrr : ¬ GRead G rum)
    (hp' : G' p = some ⟨[], pb, Termin.hop ⟨[none], J⟩⟩)
    (hJ' : G' J = some ⟨[rum], [], Termin.hop ⟨[], out⟩⟩)
    (hold : ∀ x, x ≠ p → x ≠ J → G' x = G x) :
    GExt G G' (· = J) (homeOf (· = J) p) (fun _ r => avOf G 0 p r ∨ r ∈ pb.filterMap aliasDst)
      (fun _ => False) := by
  have hA := av_of_first hG.gFirst
  have hpJ : p ≠ J := fun h => by rw [h, hJ] at hp; cases hp
  have hoJ : out ≠ J := hcl p _ ⟨[], out⟩ hp (hop_mem_jmps _)
  have newB : ∀ x b, x = J → G' x = some b → b = ⟨[rum], [], Termin.hop ⟨[], out⟩⟩ := by
    intro x b hx hb
    rw [hx, hJ'] at hb
    cases hb
    rfl
  refine gExt_one (c := p) (bc := ⟨[], pb, Termin.hop ⟨[], out⟩⟩) (bc' := ⟨[], pb, Termin.hop ⟨[none], J⟩⟩)
    (fun h => hJ0 h.symm) (fun x hx => by rw [hx]; exact hJ) (fun x b j hb hj h => hcl x b j hb hj h)
    hpJ hp hp' (fun x hx hxc => hold x hxc hx) rfl ?_ ?_ ?_ ?_ (fun i op r hop _ => Or.inl hop) ?_ ?_ ?_ ?_ ?_ ?_
    ?_ (fun r h => h.elim) ?_ (fun r x k h => h.elim) ?_ ?_ ?_ ?_
  · -- cedge
    intro j hj
    have ej := hop_jmp hj
    subst ej
    exact ⟨fun _ => Or.inl rfl, fun h => absurd rfl h⟩
  · -- cOO
    intro j hj hjN
    have ej := hop_jmp hj
    subst ej
    exact absurd rfl hjN
  · -- nedge
    intro x b j hx hb hj
    have eb := newB x b hx hb
    subst eb
    have ej := hop_jmp hj
    subst ej
    exact Or.inr ⟨_, ⟨[], out⟩, hp, hop_mem_jmps _, rfl⟩
  · -- cRead
    intro i r hr
    exact Or.inr (Or.inr ⟨i, readAt_hopNone hr, fun d hd => hd⟩)
  · -- cJ
    intro j r hj hr
    have ej := hop_jmp hj
    subst ej
    simp at hr
  · -- cON
    intro j r hj hjN hxG h2
    exact h2.imp id (fun h => List.mem_append_right _ h)
  · -- eNN
    intro x b j r hx hb hj hjN h2
    have eb := newB x b hx hb
    subst eb
    have ej := hop_jmp hj
    subst ej
    exact absurd hjN hoJ
  · -- eNO
    intro x b j r hx hb hj hjN hpG hav
    have eb := newB x b hx hb
    subst eb
    have ej := hop_jmp hj
    subst ej
    rcases hA.edge p _ ⟨[], out⟩ hpG hp (hop_mem_jmps _) r hav with c | c
    · exact Or.inl (Or.inl c)
    · have c : r ∈ ([] : List Nat) ++ pb.filterMap aliasDst := c
      exact Or.inl (Or.inr (by simpa using c))
  · -- nR
    intro x b i r hx hb _ hr _
    have eb := newB x b hx hb
    subst eb
    rcases hr with h | ⟨_, h⟩
    · simp at h
    · have h' : r ∈ ([] : List (Option Nat)).filterMap id := h
      simp at h'
  · -- nRd
    intro x b i r hx hb _ hr
    have eb := newB x b hx hb
    subst eb
    rcases hr with h | ⟨_, h⟩
    · simp at h
    · have h' : r ∈ ([] : List (Option Nat)).filterMap id := h
      simp at h'
  · -- cKeep
    intro r hr
    exact ⟨p, _, hp', hr⟩
  · -- nDef
    intro x b r hx hb hr
    have eb := newB x b hx hb
    subst eb
    have hr : r ∈ [rum] ++ ([] : List Pole).filterMap aliasDst := hr
    simp at hr
    rw [hr]
    exact Or.inr ⟨hrd, hrr⟩
  · -- nUniq
    intro r s s' hs hs' hd hd'
    obtain ⟨x, k⟩ := s
    obtain ⟨x', k'⟩ := s'
    have hs : x = J := hs
    have hs' : x' = J := hs'
    rw [hs] at hd ⊢
    rw [hs'] at hd' ⊢
    have noOp : ∀ {i : Nat}, GDefSite G' r (J, some i) → False := by
      intro i hsi
      obtain ⟨b, op, hb, hop, _⟩ := hsi
      rw [hJ'] at hb
      cases hb
      simp at hop
    cases k with
    | some i => exact (noOp hd).elim
    | none =>
      cases k' with
      | some i => exact (noOp hd').elim
      | none => rfl
  · -- cFr
    intro r k s' hnd hd hd'
    exfalso
    cases k with
    | none =>
      obtain ⟨b, hb, hr⟩ := hd
      rw [hp'] at hb
      cases hb
      cases hr
    | some i =>
      obtain ⟨b, op, hb, hop, hdst⟩ := hd
      rw [hp'] at hb
      cases hb
      exact hnd ⟨p, _, hp, dst_mem (b := ⟨[], pb, Termin.hop ⟨[], out⟩⟩) hop hdst⟩
  · -- nPar
    intro z bz r hz hbz hr y b j hb hj hpass
    have eb := newB z bz hz hbz
    subst eb
    have hr : r ∈ [rum] := hr
    rw [List.mem_singleton.1 hr] at hpass
    exact hrr ⟨y, b, b.body.length, hb, Or.inr ⟨rfl, finRegs_of_arg hj hpass⟩⟩
  · -- nArg
    intro y b j r z bz hy hb hj hr _ _ _
    have eb := newB y b hy hb
    subst eb
    have ej := hop_jmp hj
    subst ej
    simp at hr

/-! ## The split of the epilogue -/

theorem brz_jmps {f a b : Nat} {j : Jmp} (h : j ∈ getJmps (Termin.brz f ⟨[], a⟩ ⟨[], b⟩)) :
    j = ⟨[], a⟩ ∨ j = ⟨[], b⟩ := by
  simpa [getJmps] using h

theorem brz_regs {f a b r : Nat} (h : r ∈ finRegs (Termin.brz f ⟨[], a⟩ ⟨[], b⟩)) : r = f := by
  simpa [finRegs, jmpRegs] using h

theorem defs_snoc_none {eb : List Pole} {hm : Pole} (hma : aliasDst hm = none) :
    (eb ++ [hm]).filterMap aliasDst = eb.filterMap aliasDst := by
  rw [List.filterMap_append]
  simp [hma]

/-- **The split of the epilogue.** -/
theorem splitExt {G G' : BG} {ep epa epb f : Nat} {eb : List Pole} {hm hd : Pole} {fin : Termin}
    (hG : GInv (fun _ => False) G 0)
    (hep : G ep = some ⟨[], eb ++ [hm], fin⟩) (hma : aliasDst hm = none) (hda : aliasDst hd = none)
    (hdr : ∀ r ∈ aliasReads hd, avOf G 0 ep r ∧ GDefd G r)
    (hf : avOf G 0 ep f) (hfd : GDefd G f)
    (ha : G epa = none) (hb : G epb = none) (ha0 : epa ≠ 0) (hb0 : epb ≠ 0)
    (hcl : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there ≠ epa ∧ j.there ≠ epb)
    (hep' : G' ep = some ⟨[], eb, Termin.brz f ⟨[], epa⟩ ⟨[], epb⟩⟩)
    (ha' : G' epa = some ⟨[], [hm], fin⟩) (hb' : G' epb = some ⟨[], [hd], fin⟩)
    (hold : ∀ x, x ≠ ep → x ≠ epa → x ≠ epb → G' x = G x) :
    GExt G G' (fun x => x = epa ∨ x = epb) (homeOf (fun x => x = epa ∨ x = epb) ep)
      (fun _ r => avOf G 0 ep r ∨ r ∈ eb.filterMap aliasDst) (fun _ => False) := by
  have hA := av_of_first hG.gFirst
  have hepN : ¬ (ep = epa ∨ ep = epb) := by
    rintro (h | h)
    · rw [h, ha] at hep; cases hep
    · rw [h, hb] at hep; cases hep
  have keep : ∀ r, GDefd G r → GDefd G' r := by
    rintro r ⟨k, b, hkb, hrb⟩
    by_cases hk : k = ep
    · rw [hk, hep] at hkb
      cases hkb
      have hrb : r ∈ ([] : List Nat) ++ (eb ++ [hm]).filterMap aliasDst := hrb
      rw [defs_snoc_none hma] at hrb
      exact ⟨ep, _, hep', hrb⟩
    · refine ⟨k, b, ?_, hrb⟩
      rw [hold k hk (fun h => by rw [h, ha] at hkb; cases hkb) (fun h => by rw [h, hb] at hkb; cases hkb)]
      exact hkb
  -- a new block: its ops are one op that defines nothing, its end is the old end
  have newB : ∀ x b, (x = epa ∨ x = epb) → G' x = some b →
      ∃ op, b = ⟨[], [op], fin⟩ ∧ aliasDst op = none ∧
        (∀ r ∈ aliasReads op, GFrom G 0 ep → (avOf G 0 ep r ∨ r ∈ eb.filterMap aliasDst) ∧ GDefd G r) := by
    intro x b hx hxb
    rcases hx with hx | hx
    · rw [hx, ha'] at hxb
      cases hxb
      refine ⟨hm, rfl, hma, fun r hr hepG => ?_⟩
      have hR : ReadAt ⟨[], eb ++ [hm], fin⟩ eb.length r :=
        readAt_body (b := ⟨[], eb ++ [hm], fin⟩) (i := eb.length) (op := hm) (by simp) hr
      have hdG : GDefd G r := (hG.reads ep _ eb.length r hepG hep hR).resolve_right id
      refine ⟨?_, hdG⟩
      rcases hA.read ep _ eb.length r hepG hep hR hdG with c | c | c
      · cases c
      · have c : r ∈ ((eb ++ [hm]).take eb.length).filterMap aliasDst := c
        rw [List.take_left'] at c
        · exact Or.inr c
        · rfl
      · exact Or.inl c
    · rw [hx, hb'] at hxb
      cases hxb
      exact ⟨hd, rfl, hda, fun r hr _ => ⟨Or.inl (hdr r hr).1, (hdr r hr).2⟩⟩
  have finA : ∀ r, r ∈ finRegs fin → GFrom G 0 ep →
      (avOf G 0 ep r ∨ r ∈ eb.filterMap aliasDst) ∧ GDefd G r := by
    intro r hr hepG
    have hR : ReadAt ⟨[], eb ++ [hm], fin⟩ (eb ++ [hm]).length r := Or.inr ⟨rfl, hr⟩
    have hdG : GDefd G r := (hG.reads ep _ _ r hepG hep hR).resolve_right id
    refine ⟨?_, hdG⟩
    rcases hA.read ep _ _ r hepG hep hR hdG with c | c | c
    · cases c
    · have c : r ∈ ((eb ++ [hm]).take (eb ++ [hm]).length).filterMap aliasDst := c
      rw [List.take_length, defs_snoc_none hma] at c
      exact Or.inr c
    · exact Or.inl c
  have newRead : ∀ x b i r, (x = epa ∨ x = epb) → G' x = some b → GFrom G 0 ep → ReadAt b i r →
      (avOf G 0 ep r ∨ r ∈ eb.filterMap aliasDst) ∧ GDefd G r := by
    intro x b i r hx hxb hepG hr
    obtain ⟨op, eb', _, hrd⟩ := newB x b hx hxb
    subst eb'
    rcases readAt_inv hr with ⟨op', hop', hro⟩ | ⟨_, hfin⟩
    · have hop' : [op][i]? = some op' := hop'
      cases i with
      | zero =>
        have : op = op' := by simpa using hop'
        subst this
        exact hrd r hro hepG
      | succ n => simp at hop'
    · exact finA r hfin hepG
  have noSite : ∀ r x k, (x = epa ∨ x = epb) → GDefSite G' r (x, k) → False := by
    intro r x k hx hs
    cases k with
    | none =>
      obtain ⟨b, hxb, hr⟩ := hs
      obtain ⟨op, eb', _, _⟩ := newB x b hx hxb
      subst eb'
      cases hr
    | some i =>
      obtain ⟨b, op', hxb, hop', hdst⟩ := hs
      obtain ⟨op, eb', hno, _⟩ := newB x b hx hxb
      subst eb'
      have hop' : [op][i]? = some op' := hop'
      cases i with
      | zero =>
        have : op = op' := by simpa using hop'
        subst this
        rw [hno] at hdst
        cases hdst
      | succ n => simp at hop'
  refine gExt_one (c := ep) (bc := ⟨[], eb ++ [hm], fin⟩)
    (bc' := ⟨[], eb, Termin.brz f ⟨[], epa⟩ ⟨[], epb⟩⟩)
    (fun h => h.elim (fun h => ha0 h.symm) (fun h => hb0 h.symm))
    (fun x hx => by rcases hx with hx | hx <;> rw [hx] <;> assumption)
    (fun x b j hxb hj h => h.elim (hcl x b j hxb hj).1 (hcl x b j hxb hj).2)
    hepN hep hep' (fun x hx hxc => hold x hxc (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))) rfl
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun r h => h.elim) ?_ (fun r x k h => h.elim)
    (fun r s s' hs _ hd _ => (noSite r s.1 s.2 hs hd).elim) ?_ ?_ ?_
  · -- cedge
    intro j hj
    rcases brz_jmps hj with e | e <;> subst e
    · exact ⟨fun _ => Or.inl rfl, fun h => absurd (Or.inl rfl) h⟩
    · exact ⟨fun _ => Or.inl rfl, fun h => absurd (Or.inr rfl) h⟩
  · -- cOO
    intro j hj hjN
    rcases brz_jmps hj with e | e <;> subst e
    · exact absurd (Or.inl rfl) hjN
    · exact absurd (Or.inr rfl) hjN
  · -- nedge
    intro x b j hx hxb hj
    obtain ⟨op, eb', _, _⟩ := newB x b hx hxb
    subst eb'
    exact Or.inr ⟨_, j, hep, hj, rfl⟩
  · -- cRead
    intro i r hr
    rcases readAt_inv hr with ⟨op, hop, hro⟩ | ⟨_, hfin⟩
    · have hop : eb[i]? = some op := hop
      have hi : i < eb.length := by
        rcases Nat.lt_or_ge i eb.length with c | c
        · exact c
        · rw [List.getElem?_eq_none c] at hop; cases hop
      refine Or.inr (Or.inr ⟨i, readAt_body (b := ⟨[], eb ++ [hm], fin⟩) (i := i) (op := op) (by
        show (eb ++ [hm])[i]? = some op
        rw [List.getElem?_append_left hi]; exact hop) hro, fun d hd => ?_⟩)
      have hd : d ∈ ((eb ++ [hm]).take i).filterMap aliasDst := hd
      rw [List.take_append_of_le_length (Nat.le_of_lt hi)] at hd
      exact hd
    · rw [brz_regs hfin]
      exact Or.inr (Or.inl ⟨hf, keep f hfd⟩)
  · -- cDef
    intro i op r hop hdst
    have hop : eb[i]? = some op := hop
    have hi : i < eb.length := by
      rcases Nat.lt_or_ge i eb.length with c | c
      · exact c
      · rw [List.getElem?_eq_none c] at hop; cases hop
    exact Or.inl (by
      show (eb ++ [hm])[i]? = some op
      rw [List.getElem?_append_left hi]; exact hop)
  · -- cJ
    intro j r hj hr
    rcases brz_jmps hj with e | e <;> subst e <;> simp at hr
  · -- cON
    intro j r hj hjN hxG h2
    exact h2.imp id (fun h => List.mem_append_right _ h)
  · -- eNN
    intro x b j r hx hxb hj hjN h2
    obtain ⟨op, eb', _, _⟩ := newB x b hx hxb
    subst eb'
    exact (hjN.elim (hcl ep _ j hep hj).1 (hcl ep _ j hep hj).2).elim
  · -- eNO
    intro x b j r hx hxb hj hjN hepG hav
    obtain ⟨op, eb', _, _⟩ := newB x b hx hxb
    subst eb'
    rcases hA.edge ep _ j hepG hep hj r hav with c | c
    · exact Or.inl (Or.inl c)
    · have c : r ∈ ([] : List Nat) ++ (eb ++ [hm]).filterMap aliasDst := c
      rw [defs_snoc_none hma] at c
      exact Or.inl (Or.inr c)
  · -- nR
    intro x b i r hx hxb hepG hr _
    exact Or.inr (Or.inr (newRead x b i r hx hxb hepG hr).1)
  · -- nRd
    intro x b i r hx hxb hepG hr
    exact keep r (newRead x b i r hx hxb hepG hr).2
  · -- cKeep
    intro r hr
    exact keep r ⟨ep, _, hep, hr⟩
  · -- nDef
    intro x b r hx hxb hr
    obtain ⟨op, eb', hno, _⟩ := newB x b hx hxb
    subst eb'
    have hr : r ∈ ([] : List Nat) ++ [op].filterMap aliasDst := hr
    simp [hno] at hr
  · -- cFr
    intro r k s' hnd hd hd'
    exfalso
    cases k with
    | none =>
      obtain ⟨b, hxb, hr⟩ := hd
      rw [hep'] at hxb
      cases hxb
      cases hr
    | some i =>
      obtain ⟨b, op, hxb, hop, hdst⟩ := hd
      rw [hep'] at hxb
      cases hxb
      have hop : eb[i]? = some op := hop
      have hi : i < eb.length := by
        rcases Nat.lt_or_ge i eb.length with c | c
        · exact c
        · rw [List.getElem?_eq_none c] at hop; cases hop
      exact hnd ⟨ep, _, hep, dst_mem (b := ⟨[], eb ++ [hm], fin⟩) (i := i) (op := op) (by
        show (eb ++ [hm])[i]? = some op
        rw [List.getElem?_append_left hi]; exact hop) hdst⟩
  · -- nPar
    intro z bz r hz hbz hr
    obtain ⟨op, eb', _, _⟩ := newB z bz hz hbz
    subst eb'
    cases hr
  · -- nArg
    intro y b j r z bz hy hyb hj hr _ hz hbz
    obtain ⟨op, eb', _, _⟩ := newB y b hy hyb
    subst eb'
    have hjN : ¬ (j.there = epa ∨ j.there = epb) := fun h => h.elim (hcl ep _ j hep hj).1 (hcl ep _ j hep hj).2
    rw [homeOf_old hjN] at hz
    by_cases hzN : z = epa ∨ z = epb
    · obtain ⟨op2, eb2, _, _⟩ := newB z bz hzN hbz
      subst eb2
      exact fun h => by cases h
    · rw [homeOf_old hzN] at hz
      by_cases hze : z = ep
      · rw [hze, hep'] at hbz
        cases hbz
        exact fun h => by cases h
      · rw [hold z hze (fun h => hzN (Or.inl h)) (fun h => hzN (Or.inr h))] at hbz
        exact hG.down ep _ j hep hj r hr z bz hz hbz

#print axioms gExt_one
#print axioms joinExt
#print axioms splitExt

end Formalization.SkaModel.Total
