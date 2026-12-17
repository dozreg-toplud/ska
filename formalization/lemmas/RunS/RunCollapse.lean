import lemmas.RunS.RunKernSoft

/-! # The gate of `+collapse-lazy-atom` at an entry at a block (track RN1, 2026-12-17, Fable 5.2)

`+collapse-lazy-atom` (Hoon line 6012) hands back a register `r` that may be OLD (the register of the sure part
of the goal's need), where `+kern` hands back a new one.  So the law of its gate cannot take the bound of the
walk to be `r` itself, as `kern_gate` does: the bound is `N`, at or below `re-gen`, and `r` is any register
below `re-gen` that is no proxy.  The predicate on the store of the code is still "`r` holds the atom"; that it
is kept along the run is (ONCE) of the goal (finding F-M, SPEC-CASES 8.12, 8.13).

1. `KDoV`, `opsSem_of_kdoV`: ops that fill a need from the noun `v` in `r` and leave `r` as it is.
2. `gate_core`: what a walk leaves for one entry, from the steps that the gates of `+kern` and of
   `+collapse-lazy-atom` share: `+sure-require-look`, the ops of the looks, the source, the ops `K`.
3. `collapse_gate`: **the gate of `+collapse-lazy-atom` at an entry at a block whose need does not name `r`**,
   for an atom: a move from `r` where the entry wants the noun whole, `+lax-whole` for a `%lax` need, a crash
   where it wants parts.

4. `lookPath_keep`, `lookFold_keep`, `collapse_gate_head`: **the gate at the head `[[%this r] lok]`**, whose
   need names `r`: nothing, or `+crash-need` on `r` when a look goes below the top.

Not here: the gate at a soft label (the gate of `+kern` word for word), the walk and the law (COLLAPSE). -/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}

/-! ## 1. Ops that fill a need from the noun in `r` and leave `r` -/

/-- The ops `K` fill the need `ned` from the noun `v` in the register `r`, and leave `v` in `r`: where the need
cannot be filled from `v` they crash with the trace, and otherwise they give the store that filling gives, up to
registers at or above `B`.  (`KDo` of `RunKern.lean` at one noun, with "`r` is left".) -/
def KDoV (B : Nat) (r : Nat) (K : List Pole) (ned : Need) (v : Noun) : Prop :=
  ∀ (σ : Type) (O : Oracle σ) (scry : Noun) (st : σ) (tr : Trace) (m : Regs), read r m = some v →
    match fillNeed whole ned v m with
    | none => ∃ m3, runOps O scry st m tr K = some (Tone.two tr, m3, tr, st)
    | some m2 => ∃ m3, runOps O scry st m tr K = some (Tone.zero (A 0), m3, tr, st) ∧ Agree B m2 m3 ∧
        read r m3 = some v

/-- `opsSem_of_kdo` for `KDoV`: the ops, and then the ops of the looks into `%lax` parts, do what the request
does on a store where `r` holds the noun of the request, and leave it there. -/
theorem opsSem_of_kdoV {N B r : Nat} {K lop : List Pole} {ned' : Need} {q : Req} (hK : KDoV B r K ned' q.v)
    (hNB : N ≤ B) (hlr : ∀ p ∈ lop, ∀ x ∈ Opt.poleRegs p, x < B ∧ x ≠ r)
    (hfit : ∀ m m', (fillNeed whole ned' q.v m').isSome = (fillReq m q).isSome)
    (hsem : ∀ m m', Agree N m m' → FRel N (fillReq m q) ((fillNeed whole ned' q.v m').bind (lopS lop))) :
    OpsSem N (fun a => read r a = some q.v) (K ++ lop) [q] := by
  intro σ O scry st tr m m' hA hp
  rw [fills_one, runOps_append]
  have hf := hsem m m' hA
  have hi := hfit m m'
  have hk := hK σ O scry st tr m' hp
  cases e1 : fillReq m q with
  | none =>
    rw [e1] at hi
    have e2 : fillNeed whole ned' q.v m' = none := by
      cases e : fillNeed whole ned' q.v m' with
      | none => rfl
      | some _ => rw [e] at hi; cases hi
    rw [e2] at hk
    obtain ⟨m3, h3⟩ := hk
    exact ⟨m3, by rw [h3]; rfl⟩
  | some m2 =>
    rw [e1] at hf
    cases e2 : fillNeed whole ned' q.v m' with
    | none => rw [e2] at hf; exact hf.elim
    | some m2' =>
      rw [e2] at hf hk
      obtain ⟨m4', e4', hA4'⟩ := hf.some_left
      obtain ⟨m3, h3, hA3, hr3⟩ := hk
      have hl := lopS_agree lop m2' m3 hA3 (fun p hp x hx => (hlr p hp x hx).1)
      have e4'' : lopS lop m2' = some m4' := e4'
      rw [e4''] at hl
      obtain ⟨m4, e4, hA4⟩ := hl.some_left
      rw [h3]
      refine ⟨m4, runOps_lopS O scry st tr lop m3 m4 e4, Agree.trans hA4' (hA4.le hNB), ?_⟩
      show read r m4 = some q.v
      rw [read_congr (lopS_get lop m3 m4 e4 r (fun p hp hx => (hlr p hp r hx).2 rfl))]
      exact hr3

/-! ## 2. The steps that the gates share -/

set_option maxHeartbeats 1600000 in
/-- **What a walk leaves for one entry at a block**, from the steps of its gate: `+sure-require-look` gives the
need `ned'` and the ops `lop` of the looks, which go in front of the block; the source is `r` or a new proxy of
it (`g2`); the ops `K` go in front of the block (`hP4`); they name registers below `re-gen`, define registers of
`ned'`, and, read through the proxies, fill `ned'` from the noun in `r` and leave `r`.  The bound of the walk
is any `N` at or below `re-gen`; `r` is below `re-gen`, no proxy, and no op of the looks names it. -/
theorem gate_core {N r o oL : Nat} {v : Noun} {sur : Sure LS} {g g1 ga g2 g' : Gen TM} {ned' : Need}
    {lop K : List Pole}
    (h1 : sureRequireLook sur g = some ((ned', lop), g1))
    (hJ : r < g.re ∧ HoonMap.get g.cond r = none)
    (hw : WalkPre N g [⟨oL, sur, v, whole⟩])
    (hlr : ∀ p ∈ lop, r ∉ Opt.poleRegs p)
    (ha : addOps oL lop g1 = some ((), ga))
    (hg2 : g2 = { ga with re := g2.re, cond := g2.cond }) (hre2 : ga.re ≤ g2.re)
    (hco : ∀ k, k < ga.re → HoonMap.get g2.cond k = HoonMap.get g.cond k)
    (hcn : ∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
      (k = ga.re ∧ g2.re = ga.re + 1 ∧ oL ≠ o ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2))
    (hP4 : Prep (fun x => if x = oL then K else []) g2 g')
    (hregK : ∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y < g2.re)
    (hdfK : ∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned')
    (hsemK : KDoV g2.re r (K.map (renPole (unproxy g2.cond))) ned' v) :
    (∃ K', Wk N (fun a => read r a = some v) (fun x => x ≠ o) g g' [⟨oL, sur, v, whole⟩] K') ∧
      HoonMap.get g'.cond r = none := by
  obtain ⟨hrk, hcrk⟩ := hJ
  have hNre := hw.re
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨oL, sur, v, whole⟩ : Req)] := fun x hx => by simp [regsOf, hx]
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, hfit, X, _, hsem⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd
    (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
  have hsem' : ∀ (x : Nat) (m m' : Regs), Agree N m m' →
      FRel N (fillReq m ⟨x, sur, v, whole⟩) ((fillNeed whole ned' v m').bind (lopS lop)) := fun x m m' hA => by
    have := hsem N hw.re x whole v m m' hA
    rwa [turnF_whole] at this
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some e' => have := hw.ck x e' e; omega
  have hreg1 : ∀ x, x ∈ flattenNeed sur.ned ∨ (g.re ≤ x ∧ x < g1.re) →
      x < g1.re ∧ HoonMap.get g.cond x = none := by
    intro x hx
    rcases hx with h' | h'
    · have := hw.lt x (hin x h')
      exact ⟨by omega, hw.nc x (hin x h')⟩
    · exact ⟨h'.2, hnone x h'.1⟩
  have hPa := prep_addOps g1 ga oL lop hd1 ha
  have hda : ga.drop = false := by rw [hPa.rest]; exact hd1
  have hca : ga.cond = g.cond := by rw [hPa.rest]; exact hc1
  have hrea : g1.re ≤ ga.re := hPa.re_le
  have hfix : ∀ x, x < ga.re → HoonMap.get g.cond x = none → unproxy g2.cond x = x := by
    intro x hx hn
    unfold unproxy; rw [hco x hx, hn]
  have hc4 : g'.cond = g2.cond := by rw [hP4.rest]
  have hre4 : g2.re ≤ g'.re := hP4.re_le
  have heq3 : ({ g2 with cond := g.cond } : Gen TM) = { ga with re := g2.re } := by
    rw [hg2]
    show ({ ga with re := g2.re, cond := g.cond } : Gen TM) = _
    rw [← hca]
  have hPre0 : Prep (fun _ => []) g g1 := by
    rw [hg1]; exact Prep.re g _ hre1
  have hPre : Prep (fun _ => []) ga { g2 with cond := g.cond } := by
    rw [heq3]; exact Prep.re ga _ hre2
  have hlfix : lop.map (renPole (unproxy g2.cond)) = lop := by
    refine (List.map_congr_left (g := id) fun p hp => ?_).trans (List.map_id _)
    refine renPole_id _ p fun x hx => ?_
    have := hreg1 x (hlreg p hp x hx)
    exact hfix x (by omega) this.2
  refine ⟨⟨at1 oL (K ++ lop),
    (((hPre0.trans hPa).trans hPre).trans (hP4.recond g.cond)).of_eq (fun x => by
      simp only [at1]; split <;> simp), ?_, ?_, ?_, ?_, ?_, ?_⟩,
    by rw [hc4, hco r (by omega)]; exact hcrk⟩
  rotate_left 5
  · intro x p hp d hd
    have hp' : p ∈ K ++ lop := by
      unfold at1 at hp
      split at hp
      · exact hp
      · cases hp
    have hdd : d ∈ flattenNeed sur.ned ∨ (g.re ≤ d ∧ d < g1.re) := by
      rcases List.mem_append.1 hp' with hp' | hp'
      · exact hreg' d (hdfK p hp' d hd)
      · exact hlreg p hp' d (aliasDst_mem hd)
    refine ⟨?_, hdd.elim (fun h => Or.inr (hin d h)) (fun h => Or.inl h.1)⟩
    rw [hc4]
    cases e : HoonMap.get g2.cond d with
    | none => rfl
    | some e' =>
      exfalso
      rcases hcn d e' e with h' | h'
      · rcases hdd with h1 | h1
        · rw [hw.nc d (hin d h1)] at h'; cases h'
        · rw [hnone d h1.1] at h'; cases h'
      · rcases hdd with h1 | h1
        · have := hw.lt d (hin d h1); omega
        · omega
  · intro k hk
    rw [hc4, hco k (by omega)]
  · intro k e hk
    rw [hc4] at hk
    rcases hcn k e hk with h' | ⟨a, b, c, d, t⟩
    · exact Or.inl h'
    · exact Or.inr ⟨by omega, by omega, by rw [d]; omega, ⟨oL, sur, v, whole⟩, by simp, c, t⟩
  · intro x p hp y hy
    have hp' : p ∈ K ++ lop := by
      unfold at1 at hp
      split at hp
      · exact hp
      · cases hp
    rcases List.mem_append.1 hp' with hp' | hp'
    · exact Nat.lt_of_lt_of_le (hregK p hp' y hy) hre4
    · have := (hreg1 y (hlreg p hp' y hy)).1
      omega
  · intro x hx
    by_cases hxo : x = oL
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, v, whole⟩ : Req) []] at hx
      cases hx
    · simp [at1, hxo]
  · intro x
    by_cases hxo : x = oL
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, v, whole⟩ : Req) []]
      have e : at1 x (K ++ lop) x = K ++ lop := by simp [at1]
      rw [e, hc4, List.map_append, hlfix]
      exact opsSem_of_kdoV (q := ⟨x, sur, v, whole⟩) hsemK (by omega)
        (fun p hp y hy => by
          have := hreg1 y (hlreg p hp y hy)
          exact ⟨by omega, fun e => hlr p hp (e ▸ hy)⟩)
        (fun m m' => hfit x whole whole v m m') (fun m m' hA => hsem' x m m' hA)
    · have e' : at1 oL (K ++ lop) x = [] := by simp [at1, hxo]
      rw [e']
      exact opsSem_other (q := ⟨oL, sur, v, whole⟩) hxo

/-! ## 3. The gate of `+collapse-lazy-atom` at an entry at a block -/

set_option maxHeartbeats 3200000 in
/-- **The gate of `+collapse-lazy-atom` at an entry at a block whose need does not name `r`** (Hoon lines 6055
to 6078), for an atom `n` and any bound `N` of the walk: what a walk leaves for the request of the entry about
`n`, on stores where `r` holds `n`.  `r` is below `re-gen` and no proxy, before and after. -/
theorem collapse_gate (N r o n : Nat) (oL : Nat) (sur : Sure LS) (g g' : Gen TM)
    (h : collapseGate r o oL sur g = some ((), g'))
    (hJ : r < g.re ∧ HoonMap.get g.cond r = none)
    (hw : WalkPre N g [⟨oL, sur, A n, whole⟩])
    (hr : r ∉ flattenNeed sur.ned) :
    (∃ K, Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g' [⟨oL, sur, A n, whole⟩] K) ∧
      (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
  have hrk := hJ.1
  have hcrk := hJ.2
  unfold collapseGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hNre := hw.re
  have hnd : (flattenNeed sur.ned).Nodup := by simpa [regsOf] using hw.nodup
  have hin : ∀ x ∈ flattenNeed sur.ned, x ∈ regsOf [(⟨oL, sur, A n, whole⟩ : Req)] := fun x hx => by
    simp [regsOf, hx]
  obtain ⟨hg1, hre1, hnd', hreg', hlreg, hfit, X, _, hsem⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd
    (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
  have hsem' : ∀ (x : Nat) (m m' : Regs), Agree N m m' →
      FRel N (fillReq m ⟨x, sur, A n, whole⟩) ((fillNeed whole ned' (A n) m').bind (lopS lop)) :=
    fun x m m' hA => by
      have := hsem N hw.re x whole (A n) m m' hA
      rwa [turnF_whole] at this
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have ht1 : g1.tags = g.tags := by rw [hg1]
  have hnone : ∀ x, g.re ≤ x → HoonMap.get g.cond x = none := by
    intro x hx
    cases e : HoonMap.get g.cond x with
    | none => rfl
    | some e' => have := hw.ck x e' e; omega
  have hned : ∀ x ∈ flattenNeed ned', x < g1.re ∧ HoonMap.get g.cond x = none := by
    intro x hx
    rcases hreg' x hx with h' | h'
    · have := hw.lt x (hin x h')
      exact ⟨by omega, hw.nc x (hin x h')⟩
    · exact ⟨h'.2, hnone x h'.1⟩
  have hrn : r ∉ flattenNeed ned' := fun hx => by
    rcases hreg' r hx with h' | h'
    · exact hr h'
    · omega
  have hlr : ∀ p ∈ lop, r ∉ Opt.poleRegs p := fun p hp hx => by
    rcases hlreg p hp r hx with h' | h'
    · exact hr h'
    · omega
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    have hgg : g1 = g' := by
      have h' : some ((), g1) = some ((), g') := h
      cases h'; rfl
    subst hgg
    subst hne
    have hl := sureRequireLook_none sur g g1 lop h1
    subst hl
    have hg' : ({ g1 with cond := g.cond } : Gen TM) = g1 := by rw [← hc1]
    refine ⟨⟨fun _ => [], by rw [hg', hg1]; exact Prep.re g _ hre1, fun _ _ => by rw [hc1],
      fun _ _ h => Or.inl (by rw [hc1] at h; exact h), fun _ p hp => (by cases hp), fun _ _ => rfl, ?_,
      fun _ p hp => (by cases hp)⟩,
      Nat.lt_of_lt_of_le hrk hre1, by rw [hc1]; exact hcrk⟩
    intro x
    by_cases hxo : x = oL
    · subst hxo
      rw [filter_cons_eq (⟨x, sur, A n, whole⟩ : Req) []]
      exact opsSem_noop (q := ⟨x, sur, A n, whole⟩) (fun m m' hA => by
        have := hsem' x m m' hA
        rwa [bind_lopS_nil] at this)
    · exact opsSem_other (q := ⟨oL, sur, A n, whole⟩) hxo
  · rw [if_neg hne] at h
    obtain ⟨ua, ga, ha, h⟩ := bindC_some h
    have hPa := prep_addOps g1 ga oL lop hd1 ha
    have hda : ga.drop = false := by rw [hPa.rest]; exact hd1
    have hca : ga.cond = g.cond := by rw [hPa.rest]; exact hc1
    have hta : ga.tags = g.tags := by rw [hPa.rest]; exact ht1
    have hrea : g1.re ≤ ga.re := hPa.re_le
    -- from the source and the ops to the law
    have fin : ∀ (K : List Pole) (src : Nat) (g2 : Gen TM),
        (if oL = o then pure r else proxy r oL : CM TM Nat) ga = some (src, g2) →
        addOps oL K g2 = some ((), g') →
        (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y = src ∨ y ∈ flattenNeed ned') →
        (∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned') →
        (∀ u : Nat → Nat, u src = r → (∀ x ∈ flattenNeed ned', u x = x) →
          KDoV g2.re r (K.map (renPole u)) ned' (A n)) →
        (∃ K', Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g' [⟨oL, sur, A n, whole⟩] K') ∧
          (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
      intro K src g2 h2 h4 hrK hdK hsK
      have hsrc : g2 = { ga with re := g2.re, cond := g2.cond } ∧ ga.re ≤ g2.re ∧ src < g2.re ∧
          (∀ k, k < ga.re → HoonMap.get g2.cond k = HoonMap.get g.cond k) ∧
          (∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get g.cond k = some e ∨
            (k = ga.re ∧ g2.re = ga.re + 1 ∧ oL ≠ o ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2)) ∧
          unproxy g2.cond src = r := by
        by_cases ho : oL = o
        · rw [if_pos ho] at h2
          have h2' : some (r, ga) = some (src, g2) := h2
          cases h2'
          refine ⟨rfl, Nat.le_refl _, by omega, fun k _ => by rw [hca],
            fun k e hk => Or.inl (by rw [hca] at hk; exact hk), ?_⟩
          unfold unproxy; rw [hca, hcrk]
        · rw [if_neg ho] at h2
          obtain ⟨tag, htag, rfl, rfl⟩ := proxy_some h2 hda
          refine ⟨rfl, Nat.le_succ _, Nat.lt_succ_self _, fun k hk => ?_, fun k e hk => ?_, ?_⟩
          · show HoonMap.get (HoonMap.put ga.cond ga.re (r, tag)) k = _
            rw [HoonMap.get_put, if_neg (by omega), hca]
          · have hk' : HoonMap.get (HoonMap.put ga.cond ga.re (r, tag)) k = some e := hk
            rw [HoonMap.get_put] at hk'
            by_cases hkk : k = ga.re
            · rw [if_pos hkk] at hk'
              cases hk'
              exact Or.inr ⟨hkk, rfl, ho, rfl, by rw [← hta]; exact htag⟩
            · rw [if_neg hkk, hca] at hk'
              exact Or.inl hk'
          · show unproxy (HoonMap.put ga.cond ga.re (r, tag)) ga.re = r
            simp [unproxy, HoonMap.get_put]
      obtain ⟨hg2, hre2, hsl, hco, hcn, hur⟩ := hsrc
      have hd2 : g2.drop = false := by rw [hg2]; exact hda
      have hre4 : g2.re ≤ g'.re := (prep_addOps g2 g' oL K hd2 h4).re_le
      obtain ⟨w, hc'⟩ := gate_core (o := o) h1 hJ hw hlr ha hg2 hre2 hco hcn (prep_addOps g2 g' oL K hd2 h4)
        (fun p hp y hy => by
          rcases hrK p hp y hy with rfl | hy'
          · exact hsl
          · have := (hned y hy').1; omega)
        hdK
        (hsK (unproxy g2.cond) hur (fun x hx => by
          unfold unproxy
          rw [hco x (by have := (hned x hx).1; omega), (hned x hx).2]))
      exact ⟨w, by omega, hc'⟩
    cases ned' with
    | none => exact absurd rfl hne
    | this r' =>
      dsimp only at h
      have hrr : r ≠ r' := fun e => hrn (by simp [flattenNeed, e])
      rw [if_neg hrr] at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine fin [Pole.mov src r'] src g2 h2 h4 ?_ ?_ ?_
      · intro p hp y hy
        rw [List.mem_singleton.1 hp] at hy
        simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (by simp [flattenNeed])
      · intro p hp d hd
        rw [List.mem_singleton.1 hp] at hd
        have e : d = r' := by simpa [Opt.aliasDst] using hd.symm
        rw [e]; simp [flattenNeed]
      · intro u hus hux σ O scry st tr m hv
        have e : [Pole.mov src r'].map (renPole u) = [Pole.mov r r'] := by
          simp only [List.map, renPole]
          rw [hus, hux r' (by simp [flattenNeed])]
        rw [e, fillNeed_this]
        exact ⟨_, runOps_mov_last O scry st tr r r' m (A n) (get_of_read hv), Agree.refl _ _, by
          rw [read_put_ne _ _ _ _ hrr]; exact hv⟩
    | lax g0 r' hh t =>
      dsimp only at h
      have hrr : r ≠ r' := fun e => hrn (by simp [flattenNeed, e])
      rw [if_neg hrr] at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      have hnd2 : (g0 :: r' :: (flattenNeed hh ++ flattenNeed t)).Nodup := hnd'
      rw [List.nodup_cons] at hnd2
      refine fin (laxWholeOps src g0 r' hh t) src g2 h2 h4 ?_ ?_ ?_
      · intro p hp y hy
        exact regs_laxWhole src g0 r' hh t p hp y hy
      · intro p hp d hd
        exact laxWholeOps_dfs hp hd
      · intro u hus hux σ O scry st tr m hv
        have e : (laxWholeOps src g0 r' hh t).map (renPole u) = laxWholeOps r g0 r' hh t := by
          unfold laxWholeOps
          simp only [List.map_cons, List.map_map, renPole]
          rw [hus, hux g0 (by simp [flattenNeed]), hux r' (by simp [flattenNeed])]
          congr 2
          refine List.map_congr_left fun x hx => ?_
          show Pole.imm (A 0) (u x) = Pole.imm (A 0) x
          rw [hux x (by simp only [flattenNeed, List.mem_cons]; exact Or.inr (Or.inr hx))]
        have ef := fillNeed_lax_whole whole g0 r' hh t (A n) m rfl
        rw [e, ef]
        refine ⟨_, runOps_lopS O scry st tr _ m _
          (lopS_laxWhole r g0 r' hh t m (A n) hv (fun e => hnd2.1 (by simp [e]))), Agree.refl _ _, ?_⟩
        exact (read_congr (fillNeed_get whole _ (A n) m _ ef r hrn)).trans hv
    | pair p q =>
      dsimp only at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine fin (Pole.cel src :: ((flattenNeed (Need.pair p q)).filter (· != src)).map fun x => Pole.imm (A 0) x)
        src g2 h2 h4 ?_ ?_ ?_
      · intro p0 hp y hy
        simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
        rcases hp with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          exact Or.inl hy
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          exact Or.inr (hy ▸ hx)
      · intro p0 hp d hd
        simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
        rcases hp with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
        · simp [Opt.aliasDst] at hd
        · have e : d = x := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hx
      · intro u hus hux σ O scry st tr m hv
        rw [List.map_cons]
        show ∃ m3, runOps O scry st m tr (Pole.cel (u src) :: _) = some (Tone.two tr, m3, tr, st)
        rw [hus]
        exact ⟨m, runOps_cel_atom O scry st tr r _ m n hv⟩
    | both r' hh t =>
      dsimp only at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine fin (Pole.cel src :: ((flattenNeed (Need.both r' hh t)).filter (· != src)).map fun x => Pole.imm (A 0) x)
        src g2 h2 h4 ?_ ?_ ?_
      · intro p0 hp y hy
        simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
        rcases hp with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          exact Or.inl hy
        · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
          exact Or.inr (hy ▸ hx)
      · intro p0 hp d hd
        simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
        rcases hp with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
        · simp [Opt.aliasDst] at hd
        · have e : d = x := by simpa [Opt.aliasDst] using hd.symm
          rw [e]; exact hx
      · intro u hus hux σ O scry st tr m hv
        rw [List.map_cons]
        show ∃ m3, runOps O scry st m tr (Pole.cel (u src) :: _) = some (Tone.two tr, m3, tr, st)
        rw [hus]
        exact ⟨m, runOps_cel_atom O scry st tr r _ m n hv⟩

/-! ## 4. The gate at the head `[[%this r] lok]` -/

/-- A look into a need with no `%lax` adds no op and leaves a need with no `%lax`; a look at an axis of 2 or
more keeps the own register of the need. -/
theorem lookPath_keep : ∀ (axe : Nat), 1 ≤ axe → ∀ (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need)
    (lop' : List Pole), noLax n = true → lookPath n axe lop g = some ((n', lop'), g') →
    lop' = lop ∧ noLax n' = true ∧ (2 ≤ axe → (split3 n').1 = (split3 n).1) := by
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro hax n lop g g' n' lop' hn h
    by_cases h1 : axe ≤ 1
    · have e1 : axe = 1 := by omega
      subst e1
      rw [lookPath.eq_def] at h
      simp only [Nat.le_refl, dite_true] at h
      cases n with
      | none =>
        simp only [re, bind, StateT.bind, pure, StateT.pure, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨rfl, rfl, fun h2 => by omega⟩
      | this r => cases h; exact ⟨rfl, hn, fun h2 => by omega⟩
      | pair p q => cases h; exact ⟨rfl, hn, fun h2 => by omega⟩
      | both r p q => cases h; exact ⟨rfl, hn, fun h2 => by omega⟩
      | lax g0 r p q => simp [noLax] at hn
    · have h2 : 2 ≤ axe := by omega
      have hm := mas_pos axe h2
      have hml := mas_lt axe h2
      have hnl : n.isLax = false := by
        cases n <;> first | rfl | (simp [noLax] at hn)
      have hsp := noLax_split3 n hnl
      rw [hn] at hsp
      have hsp' : noLax (split3 n).2.1 = true ∧ noLax (split3 n).2.2 = true := by
        simpa using hsp.symm
      have hw3 : ∀ a b : Need, (split3 (wrapN (split3 n).1 (Need.pair a b))).1 = (split3 n).1 := by
        intro a b
        cases (split3 n).1 <;> rfl
      rw [lookPath_step n hnl axe h1] at h
      by_cases hc : cap axe = 2
      · simp only [hc, if_true] at h
        obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
        have h'' : some ((wrapN (split3 n).1 (consNeed x (split3 n).2.2), lop1), g1) = some ((n', lop'), g') := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h''
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
        have hne := (lookPath_fits (mas axe) hm _ lop g g1 x lop1 hx).1
        have hcons : consNeed x (split3 n).2.2 = Need.pair x (split3 n).2.2 := by simp [consNeed, hne]
        obtain ⟨i1, i2, _⟩ := ih (mas axe) hml hm _ lop g g1 x lop1 hsp'.1 hx
        rw [hcons, noLax_wrapN, i2, hsp'.2]
        exact ⟨i1, rfl, fun _ => hw3 _ _⟩
      · simp only [hc, if_false] at h
        obtain ⟨⟨x, lop1⟩, g1, hx, h⟩ := bindC_some h
        have h'' : some ((wrapN (split3 n).1 (consNeed (split3 n).2.1 x), lop1), g1) = some ((n', lop'), g') := h
        simp only [Option.some.injEq, Prod.mk.injEq] at h''
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h''
        have hne := (lookPath_fits (mas axe) hm _ lop g g1 x lop1 hx).1
        have hcons : consNeed (split3 n).2.1 x = Need.pair (split3 n).2.1 x := by simp [consNeed, hne]
        obtain ⟨i1, i2, _⟩ := ih (mas axe) hml hm _ lop g g1 x lop1 hsp'.2 hx
        rw [hcons, noLax_wrapN, i2, hsp'.1]
        exact ⟨i1, rfl, fun _ => hw3 _ _⟩

/-- The fold of `+sure-require-look` on a need with no `%lax`: no op, no `%lax`, the same own register. -/
theorem lookFold_keep : ∀ (l : List Nat) (n : Need) (lop : List Pole) (g g' : Gen TM) (n' : Need) (lop' : List Pole),
    lookFold l (n, lop) g = some ((n', lop'), g') → noLax n = true →
    lop' = lop ∧ noLax n' = true ∧ (split3 n').1 = (split3 n).1
  | [], n, lop, g, g', n', lop', h, hn => by cases h; exact ⟨rfl, hn, rfl⟩
  | a :: l, n, lop, g, g', n', lop', h, hn => by
    simp only [lookFold] at h
    obtain ⟨⟨n1, lop1⟩, g1, hs, h⟩ := bindC_some h
    have step : lop1 = lop ∧ noLax n1 = true ∧ (split3 n1).1 = (split3 n).1 := by
      unfold lookStep at hs
      by_cases ha1 : a = 1
      · subst ha1
        simp only [if_true, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at hs
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hs
        exact ⟨rfl, hn, rfl⟩
      · by_cases ha0 : a = 0
        · simp [ha0] at hs
        · simp only [ha1, ha0, if_false] at hs
          obtain ⟨i1, i2, i3⟩ := lookPath_keep a (by omega) n lop g g1 n1 lop1 hn hs
          exact ⟨i1, i2, i3 (by omega)⟩
    obtain ⟨j1, j2, j3⟩ := lookFold_keep l n1 lop1 g1 g' n' lop' h step.2.1
    exact ⟨j1.trans step.1, j2, j3.trans step.2.2⟩

set_option maxHeartbeats 3200000 in
/-- **The gate of `+collapse-lazy-atom` at the head** (Hoon line 6048: the walk is over `[[%this r] lok]` and
the entries, at the block handed back), for an atom `n`: `+sure-require-look` runs again on `[%this r]` with
the looks of the goal; with no look below the top the gate adds nothing, and with one it is `+crash-need` on
`r`, which crashes on an atom as the request does. -/
theorem collapse_gate_head (N r o n : Nat) (lok : LS) (g g' : Gen TM)
    (h : collapseGate r o o ⟨Need.this r, lok⟩ g = some ((), g'))
    (hJ : r < g.re ∧ HoonMap.get g.cond r = none)
    (hw : WalkPre N g [⟨o, ⟨Need.this r, lok⟩, A n, whole⟩]) :
    (∃ K, Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g' [⟨o, ⟨Need.this r, lok⟩, A n, whole⟩] K) ∧
      (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
  have hrk := hJ.1
  have hcrk := hJ.2
  unfold collapseGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hnd : (flattenNeed (⟨Need.this r, lok⟩ : Sure LS).ned).Nodup := by simp [flattenNeed]
  obtain ⟨hg1, hre1, hnd', hreg', _, _, _, _, _⟩ := sureRequireLook_sem ⟨Need.this r, lok⟩ g g1 ned' lop h1 hnd
    (fun x hx => by
      have e : x = r := by simpa [flattenNeed] using hx
      rw [e]; exact hrk)
  have h1' := h1
  rw [sureRequireLook_eq] at h1'
  obtain ⟨k1, k2, k3⟩ := lookFold_keep _ _ _ g g1 ned' lop h1' rfl
  subst k1
  have k3' : (split3 ned').1 = some r := k3
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = g.cond := by rw [hg1]
  have hne : ned' ≠ Need.none := fun e => by rw [e] at k3'; cases k3'
  rw [if_neg hne] at h
  obtain ⟨ua, ga, ha, h⟩ := bindC_some h
  have hPa := prep_addOps g1 ga o [] hd1 ha
  have hda : ga.drop = false := by rw [hPa.rest]; exact hd1
  have hca : ga.cond = g.cond := by rw [hPa.rest]; exact hc1
  have hrea : g1.re ≤ ga.re := hPa.re_le
  have hur : unproxy ga.cond r = r := by unfold unproxy; rw [hca, hcrk]
  have fin : ∀ (K : List Pole), Prep (fun x => if x = o then K else []) ga g' →
      (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y < ga.re) →
      (∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned') →
      KDoV ga.re r (K.map (renPole (unproxy ga.cond))) ned' (A n) →
      (∃ K', Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g'
        [⟨o, ⟨Need.this r, lok⟩, A n, whole⟩] K') ∧ (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
    intro K hP hrK hdK hsK
    obtain ⟨w, hc'⟩ := gate_core (o := o) (g2 := ga) h1 hJ hw (fun p hp => by cases hp) ha rfl (Nat.le_refl _)
      (fun k _ => by rw [hca]) (fun k e hk => Or.inl (by rw [hca] at hk; exact hk)) hP hrK hdK hsK
    exact ⟨w, by have := hP.re_le; omega, hc'⟩
  cases ned' with
  | none => exact absurd rfl hne
  | pair p q => cases k3'
  | lax g0 r' hh t => simp [noLax] at k2
  | this r' =>
    have err : r' = r := by
      have e : some r' = some r := k3'
      exact Option.some.inj e
    subst err
    dsimp only at h
    rw [if_pos rfl] at h
    have hgg : ga = g' := by
      have h' : some ((), ga) = some ((), g') := h
      cases h'; rfl
    subst hgg
    refine fin [] ((Prep.re ga ga.re (Nat.le_refl _)).of_eq (fun x => by split <;> rfl))
      (fun p hp => by cases hp) (fun p hp => by cases hp) ?_
    intro σ O scry st tr m hv
    rw [fillNeed_this]
    refine ⟨m, rfl, fun x _ => ?_, hv⟩
    rw [HoonMap.get_put]
    by_cases e : x = r'
    · rw [if_pos e, e]; exact get_of_read hv
    · rw [if_neg e]
  | both r' hh t =>
    have err : r' = r := by
      have e : some r' = some r := k3'
      exact Option.some.inj e
    subst err
    dsimp only at h
    obtain ⟨src, g2, h2, h4⟩ := bindC_some h
    rw [if_pos rfl] at h2
    have h2' : some (r', ga) = some (src, g2) := h2
    cases h2'
    refine fin (Pole.cel r' :: ((flattenNeed (Need.both r' hh t)).filter (· != r')).map fun x => Pole.imm (A 0) x)
      (prep_addOps ga g' o _ hda h4) ?_ ?_ ?_
    · intro p0 hp y hy
      simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
      rcases hp with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy]; omega
      · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hy
        rw [hy]
        rcases hreg' x hx with h' | h'
        · have e : x = r' := by simpa [flattenNeed] using h'
          rw [e]; omega
        · omega
    · intro p0 hp d hd
      simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
      rcases hp with rfl | ⟨x, ⟨hx, _⟩, rfl⟩
      · simp [Opt.aliasDst] at hd
      · have e : d = x := by simpa [Opt.aliasDst] using hd.symm
        rw [e]; exact hx
    · intro σ O scry st tr m hv
      rw [List.map_cons]
      show ∃ m3, runOps O scry st m tr (Pole.cel (unproxy ga.cond r') :: _) = some (Tone.two tr, m3, tr, st)
      rw [hur]
      exact ⟨m, runOps_cel_atom O scry st tr r' _ m n hv⟩

end Formalization.SkaModel.RunSpec
