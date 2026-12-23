import lemmas.RunS.RunKernSoft
import lemmas.RunS.RunHold
import lemmas.RunS.RunCallN

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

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
variable {gul : Noun}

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
    (hsemK : KDoV g2.re r (K.map (renPole (unproxy g2.cond))) ned' v)
    (hKc : OpsCel K) (hKn : (opDsts K).Nodup) :
    Wk N (fun a => read r a = some v) (fun x => x ≠ o) g g' [⟨oL, sur, v, whole⟩] (at1 oL (K ++ lop)) ∧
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
  refine ⟨⟨
    (((hPre0.trans hPa).trans hPre).trans (hP4.recond g.cond)).of_eq (fun x => by
      simp only [at1]; split <;> simp), ?_, ?_, ?_, ?_, ?_, ?_,
    ⟨fun x _ => by
      simp only [at1]
      split
      · exact hKc.append (OpsCel.of_noSplit (sureRequireLook_noSplit h1))
      · exact opsCel_nil, fun k e hk => by
      rw [hc4] at hk
      rcases hcn k e hk with h' | ⟨_, _, _, e1, _⟩
      · exact Or.inl h'
      · exact Or.inr (by rw [e1, hc4, hco r (by omega)]; exact hcrk)⟩,
    -- (ONCE), track W: the ops `K` define registers of `ned'`, the ops of the looks none of those
    OnceK.single (o := oL) (fun x hx => by simp [at1, hx]) (fun _ => by
      have hlo := sureRequireLook_once h1 hnd (fun x hx => Nat.lt_of_lt_of_le (hw.lt x (hin x hx)) hw.re)
      have e : at1 oL (K ++ lop) oL = K ++ lop := by simp [at1]
      rw [e, opDsts_append, List.nodup_append]
      refine ⟨hKn, hlo.1, fun a ha b hb e => ?_⟩
      obtain ⟨p, hp, hd⟩ := List.mem_filterMap.1 ha
      exact (hlo.2 b hb).2 (e ▸ hdfK p hp a hd))⟩,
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
      fun _ p hp => (by cases hp), ⟨fun _ _ => opsCel_nil, fun _ _ h => Or.inl (by rw [hc1] at h; exact h)⟩,
      OnceK.nil g⟩,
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
        addOps oL K g2 = some ((), g') → OpsCel K → (opDsts K).Nodup →
        (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y = src ∨ y ∈ flattenNeed ned') →
        (∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned') →
        (∀ u : Nat → Nat, u src = r → (∀ x ∈ flattenNeed ned', u x = x) →
          KDoV g2.re r (K.map (renPole u)) ned' (A n)) →
        (∃ K', Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g' [⟨oL, sur, A n, whole⟩] K') ∧
          (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
      intro K src g2 h2 h4 hKc hKn hrK hdK hsK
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
          rw [hco x (by have := (hned x hx).1; omega), (hned x hx).2])) hKc hKn
      exact ⟨⟨_, w⟩, by omega, hc'⟩
    cases ned' with
    | none => exact absurd rfl hne
    | this r' =>
      dsimp only at h
      have hrr : r ≠ r' := fun e => hrn (by simp [flattenNeed, e])
      rw [if_neg hrr] at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine fin [Pole.mov src r'] src g2 h2 h4 (OpsCel.of_noSplit (by simp [splitOf])) (nodup_one r') ?_ ?_ ?_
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
      refine fin (laxWholeOps src g0 r' hh t) src g2 h2 h4 (OpsCel.of_noSplit (laxWholeOps_noSplit _ _ _ _ _))
        (by rw [opDsts_laxWhole]; exact nodup_laxDst hnd') ?_ ?_ ?_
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
        src g2 h2 h4 (OpsCel.of_noSplit (crashOps_noSplit (p0 := Pole.cel _) rfl _ (fun _ => A 0)))
        (by rw [opDsts_crash rfl]; exact List.Pairwise.sublist (List.filter_sublist ..) hnd') ?_ ?_ ?_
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
        src g2 h2 h4 (OpsCel.of_noSplit (crashOps_noSplit (p0 := Pole.cel _) rfl _ (fun _ => A 0)))
        (by rw [opDsts_crash rfl]; exact List.Pairwise.sublist (List.filter_sublist ..) hnd') ?_ ?_ ?_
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
    (∃ K, Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g' [⟨o, ⟨Need.this r, lok⟩, A n, whole⟩] K ∧
        (∀ x, ∀ p ∈ K x, Opt.aliasDst p ≠ some r) ∧
        ((∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A n, whole⟩).isSome = true) → ∀ x, K x = [])) ∧
      (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
  have hrk := hJ.1
  have hcrk := hJ.2
  unfold collapseGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  have hnd : (flattenNeed (⟨Need.this r, lok⟩ : Sure LS).ned).Nodup := by simp [flattenNeed]
  obtain ⟨hg1, hre1, hnd', hreg', _, hfit, _, _, _⟩ := sureRequireLook_sem ⟨Need.this r, lok⟩ g g1 ned' lop h1 hnd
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
  have fin : ∀ (K : List Pole), Prep (fun x => if x = o then K else []) ga g' → OpsCel K → (opDsts K).Nodup →
      (∀ p ∈ K, ∀ y ∈ Opt.poleRegs p, y < ga.re) →
      (∀ p ∈ K, ∀ d, Opt.aliasDst p = some d → d ∈ flattenNeed ned') →
      KDoV ga.re r (K.map (renPole (unproxy ga.cond))) ned' (A n) →
      (∀ p ∈ K, Opt.aliasDst p ≠ some r) →
      ((∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A n, whole⟩).isSome = true) → K = []) →
      (∃ K', Wk N (fun a => read r a = some (A n)) (fun x => x ≠ o) g g'
        [⟨o, ⟨Need.this r, lok⟩, A n, whole⟩] K' ∧ (∀ x, ∀ p ∈ K' x, Opt.aliasDst p ≠ some r) ∧
        ((∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A n, whole⟩).isSome = true) → ∀ x, K' x = [])) ∧
      (r < g'.re ∧ HoonMap.get g'.cond r = none) := by
    intro K hP hKc hKn hrK hdK hsK hnr hnil
    obtain ⟨w, hc'⟩ := gate_core (o := o) (g2 := ga) h1 hJ hw (fun p hp => by cases hp) ha rfl (Nat.le_refl _)
      (fun k _ => by rw [hca]) (fun k e hk => Or.inl (by rw [hca] at hk; exact hk)) hP hrK hdK hsK hKc hKn
    refine ⟨⟨_, w, fun x p hp => ?_, fun hall x => ?_⟩, by have := hP.re_le; omega, hc'⟩
    · unfold at1 at hp
      split at hp
      · rw [List.append_nil] at hp; exact hnr p hp
      · cases hp
    · unfold at1
      split
      · rw [hnil hall]; rfl
      · rfl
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
    refine fin [] ((Prep.re ga ga.re (Nat.le_refl _)).of_eq (fun x => by split <;> rfl)) opsCel_nil List.nodup_nil
      (fun p hp => by cases hp) (fun p hp => by cases hp) ?_ (fun p hp => by cases hp) (fun _ => rfl)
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
      (prep_addOps ga g' o _ hda h4) (OpsCel.of_noSplit (crashOps_noSplit (p0 := Pole.cel _) rfl _ (fun _ => A 0)))
      (by rw [opDsts_crash rfl]; exact List.Pairwise.sublist (List.filter_sublist ..) hnd') ?_ ?_ ?_ ?_ ?_
    rotate_left 3
    · intro p0 hp
      simp only [List.mem_cons, List.mem_map, List.mem_filter] at hp
      rcases hp with rfl | ⟨x, ⟨_, hx⟩, rfl⟩
      · simp [Opt.aliasDst]
      · intro e
        have e' : x = r' := by simpa [Opt.aliasDst] using e
        simp [e'] at hx
    · intro hall
      have := hfit o whole whole (A n) HoonMap.empty HoonMap.empty
      rw [hall HoonMap.empty] at this
      simp [fillNeed] at this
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

/-! ## 5. The gate at a soft label -/

set_option maxHeartbeats 1600000 in
/-- **The gate of `+collapse-lazy-atom` at an entry at a soft label** (Hoon lines 6058 to 6065, the text of the
gate of `+kern`, lines 5121 to 5126): no op, one record at the call of the label (none when the need asks for
nothing), a proxy of `r` with the tag of the block of the bond, and the label retired.  `kern_gate_soft` with the
bound `N` of the walk free and `r` any register below `re-gen` that is no proxy and that the need does not name;
no record names `r`. -/
theorem collapse_gate_soft (N r o : Nat) (v : Noun) (oL : Nat) (sur : Sure LS) (s s' : GenSf TM) (p : SoftPart)
    (h : collapseGateS r o oL sur s = some ((), s')) (hp : HoonMap.get s.sofp oL = some p)
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g [⟨oL, sur, v, whole⟩])
    (hr : r ∉ flattenNeed sur.ned) :
    (∃ R, WkS N (fun a => read r a = some v) (fun x => x ≠ o) s s' [⟨oL, sur, v, whole⟩] (fun _ => []) R ∧
        ∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none) := by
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
  have hd1 : g1.drop = false := by rw [hg1]; exact hw.drop
  have hc1 : g1.cond = s.g.cond := by rw [hg1]
  have ht1 : g1.tags = s.g.tags := by rw [hg1]
  have hg' : ({ g1 with cond := s.g.cond } : Gen TM) = g1 := by rw [← hc1]
  have hsem : ∀ x, HoonMap.get s.sofp x = Option.none →
      OpsSem N (fun a => read r a = some v) [] (([⟨oL, sur, v, whole⟩] : List Req).filter (·.o == x)) := by
    intro x hx
    have hxo : x ≠ oL := fun e => by rw [e, hp] at hx; cases hx
    exact @opsSem_other _ _ N (fun a => read r a = some v) ⟨oL, sur, v, whole⟩ x hxo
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
    refine ⟨⟨fun _ => [], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ x hx => (by cases hx),
      fun _ p hp => (by cases hp), fun _ _ _ x hx => (by cases hx),
      fun _ _ => ⟨List.Pairwise.nil, fun _ _ x hx => (by cases hx)⟩, fun _ x hx => (by cases hx),
      fun _ _ _ => List.nodup_nil, fun _ x hx => (by cases hx), fun _ _ _ _ x hx => (by cases hx), fun _ _ x hx => (by cases hx),
      ⟨fun _ _ => opsCel_nil, fun k e (h : HoonMap.get g1.cond k = some e) => Or.inl (hc1 ▸ h)⟩, OnceK.nil s.g⟩,
      fun _ y hy => (by cases hy)⟩,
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
      have hcut := sureRequireLook_cut (List.range N) e.sur e.b.less sur s.g g1 Need.none h3'
        (fun y hy => Nat.lt_of_lt_of_le (List.mem_range.1 hy) hw.re) p hlook v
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
    refine ⟨⟨fun x => if x = p.o then [(g1.re, ned', node', pre')] else [], ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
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
        · exact Or.inl (hc1 ▸ hk)⟩, OnceK.nil s.g⟩, ?_⟩, ?_, ?_⟩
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
      have hcut := sureRequireLook_cut (List.range N) e.sur e.b.less sur s.g g1 ned' h3'
        (fun y hy => Nat.lt_of_lt_of_le (List.mem_range.1 hy) hw.re) p hlook v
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
    · intro x y hy
      have hy : y ∈ (if x = p.o then [(g1.re, ned', node', pre')] else []) := hy
      by_cases hx : x = p.o
      · rw [if_pos hx] at hy
        rw [List.mem_singleton] at hy
        subst hy
        intro hm
        rcases hreg' r hm with h' | h'
        · exact hr h'
        · have := h'.1; have := hJ.1; omega
      · rw [if_neg hx] at hy; cases hy
    · show r < g1.re + 1; omega
    · show HoonMap.get (HoonMap.put g1.cond g1.re (r, tag)) r = Option.none
      rw [HoonMap.get_put, if_neg (by omega), hc1]; exact hJ.2

/-! ## 6. The gate at any entry, and the walk -/

/-- The gate of `+collapse-lazy-atom` reading `sofp.gen` is the gate at a block that is no soft label. -/
theorem twin_collapseGate {D : Nat → Prop} (r o oLaz : Nat) (sur : Sure LS) (hD : D oLaz) :
    Twin D (collapseGateS r o oLaz sur) (collapseGate r o oLaz sur) := by
  unfold collapseGateS collapseGate
  refine Twin.sofp oLaz hD ?_
  simp only [softLookA, Option.isSome_none, Bool.false_and, Bool.false_eq_true, if_false, pure_bind]
  refine Twin.bind (Twin.lift _) (fun p => ?_)
  obtain ⟨ned, lop⟩ := p
  simp only
  by_cases hn : ned = Need.none
  · rw [if_pos hn, if_pos hn]; exact Twin.pure ()
  · rw [if_neg hn, if_neg hn]
    refine Twin.bind (Twin.lift _) (fun _ => ?_)
    cases ned with
    | none => exact absurd rfl hn
    | this r' =>
      simp only
      by_cases hr : r = r'
      · rw [if_pos hr, if_pos hr]; exact Twin.pure ()
      · rw [if_neg hr, if_neg hr]; exact Twin.lift _
    | lax g r' h t =>
      simp only
      by_cases hr : r = r'
      · rw [if_pos hr, if_pos hr]; exact Twin.pure ()
      · rw [if_neg hr, if_neg hr]; exact Twin.lift _
    | pair p q => exact Twin.bind (Twin.lift _) (fun src => twin_crashNeed _ hD _ _ _)
    | both r' h t => exact Twin.bind (Twin.lift _) (fun src => twin_crashNeed _ hD _ _ _)

/-- **The gate of `+collapse-lazy-atom` at one entry whose need does not name `r`**, at a block or at a soft
label, for an atom: a walk with records; no op defines `r` and no record names it. -/
theorem collapse_gateS (N r o n : Nat) (oL : Nat) (sur : Sure LS) (s s' : GenSf TM)
    (h : collapseGateS r o oL sur s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g [⟨oL, sur, A n, whole⟩])
    (hr : r ∉ flattenNeed sur.ned) :
    (∃ K R, WkS N (fun a => read r a = some (A n)) (fun x => x ≠ o) s s' [⟨oL, sur, A n, whole⟩] K R ∧
        (∀ x, ∀ p ∈ K x, Opt.aliasDst p ≠ some r) ∧ ∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none) := by
  cases hp : HoonMap.get s.sofp oL with
  | some p =>
    obtain ⟨⟨R, w, hR⟩, hJ'⟩ := collapse_gate_soft N r o (A n) oL sur s s' p h hp hJ hw hr
    exact ⟨⟨_, R, w, fun _ p hp => (by cases hp), hR⟩, hJ'⟩
  | none =>
    obtain ⟨h1, h2, hk⟩ := twin_collapseGate (D := fun x => x = oL) r o oL sur rfl s () s' h
      (fun x hx => by rw [hx]; exact hp)
    obtain ⟨⟨K, wk⟩, hJ'⟩ := collapse_gate N r o n oL sur s.g s'.g hk hJ hw hr
    have es : s' = ⟨s'.g, s.soft, s.sofp⟩ := by
      cases s'; simp only at h1 h2; subst h1; subst h2; rfl
    refine ⟨⟨K, fun _ => [], ?_, fun x p hp e => ?_, fun _ y hy => (by cases hy)⟩, hJ'⟩
    · rw [es]
      exact WkS.of_wk wk (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hp)
    · obtain ⟨_, hd⟩ := wk.dfs x p hp r e
      rcases hd with hd | hd
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hJ.1 hd)
      · exact hr (by simpa [regsOf] using hd)

/-- The `roll` of `+walk-lazy` over the entries, with the gate of `+collapse-lazy-atom`. -/
theorem collapse_walkEnts (N r o n : Nat) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    walkEntsS (collapseGateS r o) es s = some ((), s') → (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, A n, whole⟩) →
    (∀ e ∈ es, r ∉ flattenNeed e.sure.ned) →
    (es.map (·.o)).Nodup →
    (∃ K R, WkS N (fun a => read r a = some (A n)) (fun x => x ≠ o) s s'
        (es.map fun e => ⟨e.o, e.sure, A n, whole⟩) K R ∧
        (∀ x, ∀ p ∈ K x, Opt.aliasDst p ≠ some r) ∧ ∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none)
  | [], s, s', h, hJ, _, _, _ => by
    have h' : some ((), s) = some ((), s') := h
    cases h'
    exact ⟨⟨_, _, WkS.zero _ _ _ s, fun _ p hp => (by cases hp), fun _ y hy => (by cases hy)⟩, hJ⟩
  | e :: rest, s, s', h, hJ, hw, hr, hnd => by
    simp only [walkEntsS] at h
    obtain ⟨u1, s1, h1, h2⟩ := bind_some h
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, A n, whole⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, A n, whole⟩) := hw
    obtain ⟨⟨K1, R1, w1, a1, b1⟩, hJ1⟩ := collapse_gateS N r o n e.o e.sure s s1 h1 hJ hw'.left
      (hr e List.mem_cons_self)
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨⟨K2, R2, w2, a2, b2⟩, hJ2⟩ := collapse_walkEnts N r o n rest s1 s' h2 hJ1 (hw'.nextS w1)
      (fun e' he' => hr e' (List.mem_cons_of_mem _ he')) hnd.2
    refine ⟨⟨_, _, w1.append w2 hw'.apart (fun q hq _ hm => ?_) hw'.below_right, fun x p hp => ?_, fun x y hy => ?_⟩, hJ2⟩
    · obtain ⟨e', he', rfl⟩ := List.mem_map.1 hq
      rw [List.map_singleton, List.mem_singleton] at hm
      have hm' : e'.o = e.o := hm
      exact hnd.1 (hm' ▸ List.mem_map_of_mem he')
    · rcases List.mem_append.1 hp with hp | hp
      · exact a2 x p hp
      · exact a1 x p hp
    · rcases List.mem_append.1 hy with hy | hy
      · exact b2 x y hy
      · exact b1 x y hy

/-- **`+walk-lazy` with the gate of `+collapse-lazy-atom`** over `[[%this r] lok]` at the block `o` and the
entries, no two at one block, for an atom: a walk with records, no op of which defines `r` and no record of
which names it; at `o` it puts nothing when the looks ask for no part of an atom. -/
theorem collapse_walk (N r o n : Nat) (lok : LS) (ents : List (LazyEnt LS)) (s s' : GenSf TM)
    (h : walkLazyS (collapseGateS r o) o ⟨⟨Need.this r, lok⟩, ents⟩ s = some ((), s'))
    (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none)
    (hw : WalkPre N s.g (about (A n) o ⟨⟨Need.this r, lok⟩, ents⟩ whole))
    (hkeys : KeysOK ⟨⟨Need.this r, lok⟩, ents⟩) (hno : HoonMap.get s.sofp o = none) :
    (∃ K R, WkS N (fun a => read r a = some (A n)) (fun x => x ≠ o) s s'
        (about (A n) o ⟨⟨Need.this r, lok⟩, ents⟩ whole) K R ∧
        (∀ x, ∀ p ∈ K x, Opt.aliasDst p ≠ some r) ∧ (∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1) ∧
        ((∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A n, whole⟩).isSome = true) →
          (∀ e ∈ ents, e.o ≠ o) → K o = [])) ∧
      (r < s'.g.re ∧ HoonMap.get s'.g.cond r = none) := by
  unfold walkLazyS at h
  obtain ⟨u, s1, h1, h2⟩ := bind_some h
  have hw' : WalkPre N s.g ([(⟨o, ⟨Need.this r, lok⟩, A n, whole⟩ : Req)] ++
      ents.map fun e => ⟨e.o, e.sure, A n, whole⟩) := hw
  obtain ⟨e1, e2, hk⟩ := twin_collapseGate (D := fun x => x = o) r o o ⟨Need.this r, lok⟩ rfl s () s1 h1
    (fun x hx => by rw [hx]; exact hno)
  obtain ⟨⟨K1, wk, a1, n1⟩, hJ1⟩ := collapse_gate_head N r o n lok s.g s1.g hk hJ hw'.left
  have es : s1 = ⟨s1.g, s.soft, s.sofp⟩ := by
    cases s1; simp only at e1 e2; subst e1; subst e2; rfl
  have w1 : WkS N (fun a => read r a = some (A n)) (fun x => x ≠ o) s s1
      [⟨o, ⟨Need.this r, lok⟩, A n, whole⟩] K1 (fun _ => []) := by
    rw [es]
    exact WkS.of_wk wk (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hno)
  have hk' : ((ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk'
  have hrE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned := fun e he =>
    hw'.apart _ (List.mem_singleton.2 rfl) ⟨e.o, e.sure, A n, whole⟩ (List.mem_map_of_mem he) r
      (by simp [flattenNeed])
  obtain ⟨⟨K2, R2, w2, a2, b2⟩, hJ2⟩ := collapse_walkEnts N r o n ents s1 s' h2 hJ1 (hw'.nextS w1) hrE hk'
  refine ⟨⟨_, _, w1.append w2 hw'.apart (fun q hq hs hm => ?_) hw'.below_right, fun x p hp => ?_, fun x y hy => ?_,
    fun hall hne => ?_⟩, hJ2⟩
  · rw [List.map_singleton, List.mem_singleton] at hm
    have hm' : q.o = o := hm
    rw [hm', hno] at hs; cases hs
  · rcases List.mem_append.1 hp with hp | hp
    · exact a2 x p hp
    · exact a1 x p hp
  · rcases List.mem_append.1 hy with hy | hy
    · exact b2 x y hy
    · cases hy
  · show K2 o ++ K1 o = []
    rw [n1 hall o, w2.nil o (filter_o_nil (fun q hq hqo => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
      exact hne e he hqo))]
    rfl

/-! ## 6b. The pass of (HOME): the gate and the walk as steps of the families (run 38) -/

set_option maxHeartbeats 1600000 in
/-- **(USES) and the shape of a gate at a block**, from its steps: `+sure-require-look`, then nothing more, or
the ops of the looks in front of the block and nothing more, or after them the source (`r`, or a new proxy of it
in a block other than `o`) and ops that name the source, registers of the need of the looks and new registers.
The step is at the block of the entry; in the open code the block gets ops in front that name `r`, registers of
the entry's need and new registers; with the source `r` no proxy is made.  The body of `kernGate_use` with the
tail of the gate left open. -/
theorem gate_use_core {r o oL : Nat} {sur : Sure LS} {g g1 g' : Gen TM} {ned' : Need} {lop : List Pole}
    (h1 : sureRequireLook sur g = some ((ned', lop), g1)) (hok : GOK g) (hr : r < g.re)
    (hrc : HoonMap.get g.cond r = none) (ho : oL < g.bo)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < g.re ∧ HoonMap.get g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup)
    (hT : g' = g1 ∨ ∃ ga, addOps oL lop g1 = some ((), ga) ∧ (g' = ga ∨ ∃ src g2 ops g3,
      (if oL = o then pure r else proxy r oL : CM TM Nat) ga = some (src, g2) ∧
      g3 = { g2 with re := g3.re } ∧ g2.re ≤ g3.re ∧
      (∀ p ∈ ops, ∀ x ∈ Opt.poleRegs p, x = src ∨ x ∈ flattenNeed ned' ∨ (g2.re ≤ x ∧ x < g3.re)) ∧
      MovesCel (flattenNeed ned') ops ∧
      addOps oL ops g3 = some ((), g'))) :
    Step g g' (· = oL) (fun tag => HoonMap.get g.tags oL = some tag) ∧
      UseG g g' oL (fun y => y = r ∨ y ∈ flattenNeed sur.ned) ∧ g'.bo = g.bo ∧ (oL = o → g'.cond = g.cond) ∧
      ∃ K, (∀ b, HoonMap.get (unpM g) oL = some b →
          HoonMap.get (unpM g') oL = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
        ∀ p ∈ K, ∀ z ∈ Opt.poleRegs p, g.re ≤ z ∨ z = r ∨ z ∈ flattenNeed sur.ned := by
  have hd := hok.nodrop
  obtain ⟨hg1, hre1, _, hreg', hlreg, _, _⟩ := sureRequireLook_sem sur g g1 ned' lop h1 hnd
    (fun y hy => (hsreg y hy).1)
  have s1 : Step g g1 (· = oL) (fun tag => HoonMap.get g.tags oL = some tag) := by
    rw [hg1]; exact step_reN g hd _ hre1 _ _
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
  rcases hT with rfl | ⟨ga, ha, hT⟩
  · have U0 := UseG.refl hok oL (fun y => y = r ∨ y ∈ flattenNeed sur.ned)
    exact ⟨s1, ⟨fun y b' hy hb' z hz => U0.new y b' hy (by rw [← hU1]; exact hb') z hz,
      fun k e hk => Or.inl (by rw [← hc1]; exact hk),
      fun y b' hy hb' z hz => U0.par y b' hy (by rw [← hU1]; exact hb') z hz⟩, hb1, fun _ => hc1,
      [], fun b hb => by rw [hU1]; exact hb, fun p hp => by cases hp⟩
  -- the ops of the looks
  obtain ⟨sA, hcA, hreA, hboA, huA⟩ := step_addOps (Tg := fun tag => HoonMap.get g.tags oL = some tag) ha ok1
    (fun p hp y hy => (hreg1 y (hlreg p hp y hy)).1)
    (OpsCel.of_noSplit (sureRequireLook_noSplit h1))
    (fun d hd => by
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      exact (hreg1 d (hlreg p hp d (aliasDst_mem hpd))).2)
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
  have hKA : ∀ p ∈ lop.map (renPole (unproxy g1.cond)), ∀ z ∈ Opt.poleRegs p,
      g.re ≤ z ∨ z = r ∨ z ∈ flattenNeed sur.ned := by
    intro p hp z hz
    obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
    rw [poleRegs_renPole] at hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hz
    rw [unproxy_fix (hreg1 y (hlreg p0 hp0 y hy)).2]
    exact (hlreg p0 hp0 y hy).elim (fun h' => Or.inr (Or.inr h')) (fun h' => Or.inl h'.1)
  rcases hT with rfl | ⟨src, g2, ops, g3, h2, hg3, hre3, hregK, hMC, h4⟩
  · exact ⟨s1.trans sA (fun _ _ h => h), UA, hboA.trans hb1, fun _ => hcA', _,
      fun b hb => huA b (by rw [hU1]; exact hb), hKA⟩
  -- the source: `r`, or a new proxy of it
  have hsrc : g2 = { ga with re := g2.re, cond := g2.cond } ∧ ga.re ≤ g2.re ∧ src < g2.re ∧
      (∀ k, k < ga.re → HoonMap.get g2.cond k = HoonMap.get ga.cond k) ∧
      (∀ k e, HoonMap.get g2.cond k = some e → HoonMap.get ga.cond k = some e ∨
        (ga.re ≤ k ∧ k < g2.re ∧ e.1 = r ∧ HoonMap.get g.tags oL = some e.2)) ∧
      unproxy g2.cond src = r ∧ (oL = o → g2.cond = ga.cond) := by
    by_cases hoo : oL = o
    · rw [if_pos hoo] at h2
      have h2' : some (r, ga) = some (src, g2) := h2
      cases h2'
      refine ⟨rfl, Nat.le_refl _, by rw [hreA]; omega, fun k _ => rfl, fun k e hk => Or.inl hk, ?_, fun _ => rfl⟩
      unfold unproxy; rw [hcA', hrc]
    · rw [if_neg hoo] at h2
      obtain ⟨tag, htag, rfl, rfl⟩ := proxy_some h2 hdA
      refine ⟨rfl, Nat.le_succ _, Nat.lt_succ_self _, fun k hk => ?_, fun k e hk => ?_, ?_, fun h => absurd h hoo⟩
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
  obtain ⟨hg2, hre2, hsl, hco, hcn, hur, hsame⟩ := hsrc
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
  obtain ⟨sB, hcB, hreB, huB⟩ := leaf_ops (Tg := fun tag => HoonMap.get g.tags oL = some tag) okA
    (by rw [hboA, hb1]; exact ho) hrest hre23 hco3
    (fun k e hk => (hcn3 k e hk).imp id (fun h' => ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2.1⟩)) h4
    (fun p hp x hx => (hKreg p hp x hx).1)
    (fun k e hk => (hcn3 k e hk).imp id (fun h' => by
      rw [h'.2.2.2.2]; exact hold3 r (by omega) (by rw [hc1]; exact hrc)))
    (OpsCel.of_noSplit hMC.1)
    (fun d hd => by
      obtain ⟨p, hp, hpd⟩ := List.mem_filterMap.1 hd
      have hdn := hMC.2 p hp d hpd
      exact hold3 d (hreg1 d (hreg' d hdn)).1 (hreg1 d (hreg' d hdn)).2)
  have ok' : GOK g' := sB.ok okA
  have UB : UseG ga g' oL (fun y => y = r ∨ y ∈ flattenNeed ned') :=
    useG_leaf (g2 := g3) okA ok' hrest h4 huB hcB
      (fun k e hk => (hcn3 k e hk).imp id (fun h' => ⟨h'.1, Or.inr (Or.inl h'.2.2.2.2)⟩))
      (fun p hp x hx => (hKreg p hp x hx).2)
  have hd3 : g3.drop = false := by rw [hrest]; exact hdA
  have hbo' : g'.bo = g.bo := by
    obtain ⟨b0, _, e⟩ := addOps_inv h4 hd3
    have e1 : g'.bo = g3.bo := by rw [e]
    have e2 : g3.bo = ga.bo := by rw [hrest]
    rw [e1, e2, hboA, hb1]
  refine ⟨(s1.trans sA (fun _ _ h => h)).trans sB (fun _ _ h => h),
    UseG.trans hok UA (s1.trans sA (fun _ _ h => h)) UB sB (Or.inl rfl) (fun y hy => ?_), hbo',
    fun hoo => by rw [hcB, e3, hsame hoo, hcA'],
    ops.map (renPole (unproxy g3.cond)) ++ lop.map (renPole (unproxy g1.cond)), fun b hb => ?_,
    fun p hp z hz => ?_⟩
  · rcases hy with h' | h'
    · exact Or.inr (Or.inl h')
    · exact (hreg' y h').elim (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inl h2.1)
  · rw [List.append_assoc]
    exact huB _ (huA b (by rw [hU1]; exact hb))
  · rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨p0, hp0, rfl⟩ := List.mem_map.1 hp
      rw [poleRegs_renPole] at hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hz
      rcases (hKreg p0 hp0 x hx).2 with h' | h' | h'
      · exact Or.inl (by rw [hreA] at h'; omega)
      · exact Or.inr (Or.inl h')
      · exact (hreg' _ h').elim (fun h2 => Or.inr (Or.inr h2)) (fun h2 => Or.inl h2.1)
    · exact hKA p hp z hz

/-- **(USES) and the shape of the gate of `+collapse-lazy-atom` at a block**: a step at the block of the entry;
the ops name `r`, registers of the entry's need and new registers, and a new proxy stands for `r`. -/
theorem collapseGate_use {r o oL : Nat} {sur : Sure LS} {g g' : Gen TM}
    (h : collapseGate r o oL sur g = some ((), g')) (hok : GOK g) (hr : r < g.re)
    (hrc : HoonMap.get g.cond r = none) (ho : oL < g.bo)
    (hsreg : ∀ y ∈ flattenNeed sur.ned, y < g.re ∧ HoonMap.get g.cond y = none)
    (hnd : (flattenNeed sur.ned).Nodup) :
    Step g g' (· = oL) (fun tag => HoonMap.get g.tags oL = some tag) ∧
      UseG g g' oL (fun y => y = r ∨ y ∈ flattenNeed sur.ned) ∧ g'.bo = g.bo ∧ (oL = o → g'.cond = g.cond) ∧
      ∃ K, (∀ b, HoonMap.get (unpM g) oL = some b →
          HoonMap.get (unpM g') oL = some ⟨b.par, K ++ b.body, b.fin⟩) ∧
        ∀ p ∈ K, ∀ z ∈ Opt.poleRegs p, g.re ≤ z ∨ z = r ∨ z ∈ flattenNeed sur.ned := by
  unfold collapseGate at h
  obtain ⟨⟨ned', lop⟩, g1, h1, h⟩ := bindC_some h
  dsimp only at h
  refine gate_use_core (o := o) h1 hok hr hrc ho hsreg hnd ?_
  by_cases hne : ned' = Need.none
  · rw [if_pos hne] at h
    exact Or.inl (pureC_some h).2.symm
  rw [if_neg hne] at h
  obtain ⟨u, ga, ha, h⟩ := bindC_some h
  refine Or.inr ⟨ga, ha, ?_⟩
  cases ned' with
  | none => exact absurd rfl hne
  | this r' =>
    simp only at h
    by_cases hrr : r = r'
    · rw [if_pos hrr] at h
      exact Or.inl (pureC_some h).2.symm
    · rw [if_neg hrr] at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine Or.inr ⟨src, g2, _, g2, h2, rfl, Nat.le_refl _, fun p hp x hx => ?_,
        ⟨fun p hp => by rw [List.mem_singleton.1 hp]; rfl, fun p hp d hd => by
          rw [List.mem_singleton.1 hp] at hd
          simp only [Opt.aliasDst, Option.some.injEq] at hd
          subst hd
          simp [flattenNeed]⟩, h4⟩
      rw [List.mem_singleton] at hp
      subst hp
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (by simp [flattenNeed]))
  | lax g0 r' hh t =>
    simp only at h
    by_cases hrr : r = r'
    · rw [if_pos hrr] at h
      exact Or.inl (pureC_some h).2.symm
    · rw [if_neg hrr] at h
      obtain ⟨src, g2, h2, h4⟩ := bindC_some h
      refine Or.inr ⟨src, g2, _, g2, h2, rfl, Nat.le_refl _, fun p hp x hx => ?_,
        laxWholeOps_movesCel src g0 r' hh t, h4⟩
      exact (regs_laxWhole src g0 r' hh t p hp x hx).imp id Or.inl
  | pair p0 q0 =>
    simp only at h
    obtain ⟨src, g2, h2, h4⟩ := bindC_some h
    have h4' : addOps oL (Pole.cel src :: ((flattenNeed (Need.pair p0 q0)).filter (· != src)).map
        fun x => Pole.imm (A 0) x) g2 = some ((), g') := h4
    refine Or.inr ⟨src, g2, _, g2, h2, rfl, Nat.le_refl _, fun p hp x hx => ?_,
      MovesCel.cons rfl (fun d hd => by simp [Opt.aliasDst] at hd)
        ⟨fun p hp => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp; rfl, fun p hp d hd => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
          simp only [Opt.aliasDst, Option.some.injEq] at hd
          subst hd
          exact (List.mem_filter.1 hy).1⟩, h4'⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inl hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact Or.inr (Or.inl (List.mem_filter.1 hy).1)
  | both r' p0 q0 =>
    simp only at h
    obtain ⟨src, g2, h2, h4⟩ := bindC_some h
    have h4' : addOps oL (Pole.cel src :: ((flattenNeed (Need.both r' p0 q0)).filter (· != src)).map
        fun x => Pole.imm (A 0) x) g2 = some ((), g') := h4
    refine Or.inr ⟨src, g2, _, g2, h2, rfl, Nat.le_refl _, fun p hp x hx => ?_,
      MovesCel.cons rfl (fun d hd => by simp [Opt.aliasDst] at hd)
        ⟨fun p hp => by obtain ⟨y, _, rfl⟩ := List.mem_map.1 hp; rfl, fun p hp d hd => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
          simp only [Opt.aliasDst, Option.some.injEq] at hd
          subst hd
          exact (List.mem_filter.1 hy).1⟩, h4'⟩
    rcases List.mem_cons.1 hp with rfl | hp
    · simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      exact Or.inl hx
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
      simp only [Opt.poleRegs, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      exact Or.inr (Or.inl (List.mem_filter.1 hy).1)

/-- **The gate of `+collapse-lazy-atom` at a soft label asks** (the text of the gate of `+kern` there, Hoon
lines 6058 to 6065): `re-gen` grows to some `n`; the need of the looks is of registers of the entry's need or of
registers from the old `re-gen` to `n`; and either only the label is retired, or `n` becomes a proxy of `r` with
the tag of the block of the bond and the call of the label gets the record of that need. -/
theorem collapseGateS_soft {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} {sp : SoftPart}
    (h : collapseGateS r o oL sur s = some ((), s')) (hp : HoonMap.get s.sofp oL = some sp) (hok : StOK s)
    (hnd : (flattenNeed sur.ned).Nodup) (hlt : ∀ x ∈ flattenNeed sur.ned, x < s.g.re) :
    ∃ n ned', s.g.re ≤ n ∧ (∀ x ∈ flattenNeed ned', x ∈ flattenNeed sur.ned ∨ (s.g.re ≤ x ∧ x < n)) ∧
      (s' = ⟨{ s.g with re := n }, s.soft, HoonMap.del s.sofp oL⟩ ∨
        ∃ tag node pre c, HoonMap.get s.soft sp.o = some c ∧
          s' = ⟨{ s.g with re := n + 1, cond := HoonMap.put s.g.cond n (r, tag) },
            HoonMap.put s.soft sp.o { c with req := (n, ned', node, pre) :: c.req },
            HoonMap.del s.sofp oL⟩) := by
  unfold collapseGateS at h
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

/-- **(FAM-HOME) across the gate of `+collapse-lazy-atom`** at an entry at a block (a home block of no open call,
its need of registers in no family) or at a soft label (its need of registers of the family of the call of the
label). -/
theorem FamHome.atCollapseGateS {r o oL : Nat} {sur : Sure LS} {s s' : GenSf TM} (h : FamHome s) (hok : StOK s)
    (hg : collapseGateS r o oL sur s = some ((), s')) (hr : NoFam s r) (hrlt : r < s.g.re)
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
    obtain ⟨e1, e2, hg0⟩ := twin_collapseGate (D := fun x => x = oL) r o oL sur rfl s () s' hg
      (fun x hx => by rw [hx]; exact hp)
    obtain ⟨hlt, hno, hsn⟩ := hB hp
    obtain ⟨st, U, _⟩ := collapseGate_use hg0 hok.gok hrlt hrc hlt hsreg hnd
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
    obtain ⟨n, ned', hn, hreg', hs'⟩ := collapseGateS_soft hg hp hok hnd (fun x hx => (hsreg x hx).1)
    exact h.ask hok hn hr hrlt hrc (fun x hx => (hreg' x hx).imp (fun h1 c hc => by
      obtain ⟨c0, hc0, hf⟩ := hS sp hp x h1
      rw [hc] at hc0; cases hc0; exact hf) id) hs'

/-- **(FAM-HOME) across the gate of `+collapse-lazy-atom` at the head `[[%this r] lok]`**, at the block handed
back, which is the block of no bond but may be a home block of an open call (`plain`, an epilogue block): the
ops of the gate (`+crash-need` on `r` when the looks ask for a part) go in front of the block and name `r` and
new registers, which are in no family. -/
theorem FamHome.atCollapseHeadS {r o : Nat} {lok : LS} {s s' : GenSf TM} (h : FamHome s) (hok : StOK s)
    (hg : collapseGateS r o o ⟨Need.this r, lok⟩ s = some ((), s')) (hr : NoFam s r) (hrlt : r < s.g.re)
    (hrc : HoonMap.get s.g.cond r = none) (hno : HoonMap.get s.sofp o = none)
    (hob : ∃ b, HoonMap.get (unpM s.g) o = some b) (hso : HoonMap.get s.soft o = none) :
    FamHome s' ∧ FamFr s s' := by
  obtain ⟨b0, hb0⟩ := hob
  have ho : o < s.g.bo := hok.gok.unp_lt hb0
  obtain ⟨e1, e2, hg0⟩ := twin_collapseGate (D := fun x => x = o) r o o ⟨Need.this r, lok⟩ rfl s () s' hg
    (fun x hx => by rw [hx]; exact hno)
  obtain ⟨st, U, hbo, hcond, K, hK, hKr⟩ := collapseGate_use hg0 hok.gok hrlt hrc ho
    (fun y hy => by
      have e : y = r := by simpa [flattenNeed] using hy
      rw [e]; exact ⟨hrlt, hrc⟩) (by simp [flattenNeed])
  have ok' : GOK s'.g := st.ok hok.gok
  refine h.prep (sb := s') hok e1 (hcond rfl) (K := fun y => if y = o then K else []) (fun y => ?_)
    (fun y p hp x hx => ?_) (fun o' c hc => ?_)
  · by_cases hy : y = o
    · subst hy
      rw [hb0, hK b0 hb0, if_pos rfl]; rfl
    · rw [if_neg hy]
      by_cases hlt : y < s.g.bo
      · rw [st.frameU hok.gok y hlt hy]
        cases HoonMap.get (unpM s.g) y <;> rfl
      · have h1 : HoonMap.get (unpM s.g) y = none := by
          cases e : HoonMap.get (unpM s.g) y with
          | none => rfl
          | some b => exact absurd (hok.gok.unp_lt e) hlt
        have h2 : HoonMap.get (unpM s'.g) y = none := by
          cases e : HoonMap.get (unpM s'.g) y with
          | none => rfl
          | some b => exact absurd (by have := ok'.unp_lt e; omega) hlt
        rw [h1, h2]; rfl
  · have hp' : p ∈ (if y = o then K else []) := hp
    by_cases hy : y = o
    · rw [if_pos hy] at hp'
      rcases hKr p hp' x hx with h1 | h1 | h1
      · exact NoFam.of_ge hok h1
      · rw [h1]; exact hr
      · have e : x = r := by simpa [flattenNeed] using h1
        rw [e]; exact hr
    · rw [if_neg hy] at hp'; cases hp'
  · show (if o' = o then K else []) = []
    rw [if_neg (fun e => by rw [e, hso] at hc; cases hc)]

/-- **(FAM-HOME) across the walk of `+collapse-lazy-atom`** over entries at blocks and at soft labels. -/
theorem FamHome.atCollapseWalkS (N r o : Nat) : ∀ (es : List (LazyEnt LS)) (s s' : GenSf TM),
    FamHome s → StOK s → walkEntsS (collapseGateS r o) es s = some ((), s') →
    (r < s.g.re ∧ HoonMap.get s.g.cond r = none) →
    WalkPre N s.g (es.map fun e => ⟨e.o, e.sure, A 0, whole⟩) →
    (∀ e ∈ es, r ∉ flattenNeed e.sure.ned) →
    (es.map (·.o)).Nodup → NoFam s r → KernFamPre s es → FamHome s' ∧ FamFr s s'
  | [], s, s', h, _, hw, _, _, _, _, _, _ => by
    have h' : some ((), s) = some ((), s') := hw
    cases h'
    exact ⟨h, FamFr.refl s⟩
  | e :: rest, s, s', h, hok, hwk, hJ, hw, hrn, hnd, hr, pre => by
    simp only [walkEntsS] at hwk
    obtain ⟨u1, s1, h1, h2⟩ := bind_some hwk
    have hw' : WalkPre N s.g ([(⟨e.o, e.sure, A 0, whole⟩ : Req)] ++
        rest.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hw
    have hme : e ∈ e :: rest := List.mem_cons_self ..
    haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
    obtain ⟨⟨K1, R1, w1, _, _⟩, hJ1⟩ := collapse_gateS N r o 0 e.o e.sure s s1 h1 hJ hw'.left (hrn e hme)
    rw [List.map_cons, List.nodup_cons] at hnd
    have hone : ∀ q ∈ [(⟨e.o, e.sure, A 0, whole⟩ : Req)], q.o = e.o := fun q hq => by
      rw [List.mem_singleton.1 hq]
    -- the state behind the gate is well formed
    have ok1 : StOK s1 := w1.ok hok
      ⟨fun o' c hc => ⟨w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).2.1)), w1.nil _ (filter_o_nil (fun q hq => by
          rw [hone q hq]; exact (pre.own e hme o' c hc).1))⟩,
        noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact pre.nb e hme)⟩
    -- the registers of the entries
    have hsreg : ∀ e' ∈ e :: rest, ∀ y ∈ flattenNeed e'.sure.ned,
        y < s.g.re ∧ HoonMap.get s.g.cond y = none := by
      intro e' he' y hy
      have hm : y ∈ regsOf ((e :: rest).map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)) :=
        mem_regsOf.2 ⟨⟨e'.o, e'.sure, A 0, whole⟩, List.mem_map.2 ⟨e', he', rfl⟩, hy⟩
      exact ⟨Nat.lt_of_lt_of_le (hw.lt y hm) hw.re, hw.nc y hm⟩
    have hndp : (flattenNeed e.sure.ned).Nodup := by simpa [regsOf] using hw'.left.nodup
    -- the gate
    obtain ⟨hf1, f1⟩ := h.atCollapseGateS hok h1 hr hJ.1 hJ.2 (hsreg e hme) hndp
      (fun hp => ⟨(pre.blk e hme hp).1, Own.noHome (pre.own e hme) (pre.nb e hme), (pre.blk e hme hp).2⟩)
      (pre.lab e hme)
    -- the rest of the entries behind the gate
    have hsp : ∀ e' ∈ rest, HoonMap.get s1.sofp e'.o = HoonMap.get s.sofp e'.o := fun e' he' => by
      rw [w1.sofp, if_neg (fun hm => by
        rw [List.map_singleton, List.mem_singleton] at hm
        have hm' : e'.o = e.o := hm
        exact hnd.1 (hm' ▸ List.mem_map_of_mem he'))]
    have hnf : ∀ e' ∈ rest, ∀ y ∈ flattenNeed e'.sure.ned, NoFam s y → NoFam s1 y := fun e' he' y hy n =>
      f1.noFam n (hsreg e' (List.mem_cons_of_mem _ he') y hy).1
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
    obtain ⟨hf2, f2⟩ := FamHome.atCollapseWalkS N r o rest s1 s' hf1 ok1 h2 hJ1 (hw'.nextS w1)
      (fun e' he' => hrn e' (List.mem_cons_of_mem _ he')) hnd.2 (f1.noFam hr hJ.1) pre1
    exact ⟨hf2, f1.trans f2 w1.re_le⟩

/-- **The walk of `+collapse-lazy-atom` as a step of the families**: the gate at the head `[[%this r] lok]` at
the block `o` (which belongs to no call, or the looks ask for no part of an atom and the gate adds nothing),
then the entries; `r`, in no family before, is in none behind it. -/
theorem collapse_walk_fam {s s' : GenSf TM} {r o : Nat} {lok : LS} {ents : List (LazyEnt LS)}
    (hw : walkLazyS (collapseGateS r o) o ⟨⟨Need.this r, lok⟩, ents⟩ s = some ((), s'))
    (hok : StOK s) (hH : FamHome s) (hJ : r < s.g.re ∧ HoonMap.get s.g.cond r = none) (hr : NoFam s r)
    (hwp : WalkPre s.g.re s.g (about (A 0) o ⟨⟨Need.this r, lok⟩, ents⟩ whole))
    (hkeys : KeysOK ⟨⟨Need.this r, lok⟩, ents⟩)
    (hob : ∃ b, HoonMap.get (unpM s.g) o = some b) (hso : HoonMap.get s.soft o = none)
    (hO : Own s o ∨ ∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩).isSome = true)
    (pre : KernFamPre s ents) : FamHome s' ∧ FamFr s s' ∧ NoFam s' r := by
  haveI : Formalization.SkaModel.Comp.LibAt Formalization.SkaModel.Comp.libRow := ⟨⟩
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by obtain ⟨b, hb⟩ := hob; rw [hb]; rfl)
  unfold walkLazyS at hw
  obtain ⟨u, s1, h1, h2⟩ := bind_some hw
  have hw' : WalkPre s.g.re s.g ([(⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩ : Req)] ++
      ents.map fun e => ⟨e.o, e.sure, A 0, whole⟩) := hwp
  obtain ⟨e1, e2, hk⟩ := twin_collapseGate (D := fun x => x = o) r o o ⟨Need.this r, lok⟩ rfl s () s1 h1
    (fun x hx => by rw [hx]; exact hno)
  obtain ⟨⟨K1, wk, a1, n1⟩, hJ1⟩ := collapse_gate_head s.g.re r o 0 lok s.g s1.g hk hJ hw'.left
  have es : s1 = ⟨s1.g, s.soft, s.sofp⟩ := by
    cases s1; simp only at e1 e2; subst e1; subst e2; rfl
  have w1 : WkS s.g.re (fun a => read r a = some (A 0)) (fun x => x ≠ o) s s1
      [⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩] K1 (fun _ => []) := by
    rw [es]
    exact WkS.of_wk wk (fun q hq => by rw [List.mem_singleton] at hq; subst hq; exact hno)
  have hk' : ((ents.map fun e => (⟨e.o, e.sure, A 0, whole⟩ : Req)).map (·.o)).Nodup := hkeys
  rw [List.map_map] at hk'
  have hrE : ∀ e ∈ ents, r ∉ flattenNeed e.sure.ned := fun e he =>
    hw'.apart _ (List.mem_singleton.2 rfl) ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map_of_mem he) r
      (by simp [flattenNeed])
  have hone : ∀ q ∈ [(⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩ : Req)], q.o = o := fun q hq => by
    rw [List.mem_singleton.1 hq]
  have ok1 : StOK s1 := w1.ok hok
    ⟨fun o' c hc => hO.elim
        (fun hOo => ⟨w1.nil _ (filter_o_nil (fun q hq => by rw [hone q hq]; exact (hOo o' c hc).2.1)),
          w1.nil _ (filter_o_nil (fun q hq => by rw [hone q hq]; exact (hOo o' c hc).1))⟩)
        (fun hall => ⟨n1 hall _, n1 hall _⟩),
      noPl2_of_nil w1.nil (fun q hq => by rw [hone q hq]; exact hso)⟩
  obtain ⟨hf1, f1⟩ := hH.atCollapseHeadS hok h1 hr hJ.1 hJ.2 hno hob hso
  have hereg : ∀ e ∈ ents, ∀ y ∈ flattenNeed e.sure.ned, y < s.g.re := fun e he y hy =>
    hwp.lt y (by
      rw [regsOf_about]
      exact mem_lazyRegs.2 (Or.inr ⟨⟨e.o, e.sure, A 0, whole⟩, List.mem_map.2 ⟨e, he, rfl⟩, hy⟩))
  have e1' : s1.soft = s.soft := e1
  have e2' : s1.sofp = s.sofp := e2
  have pre1 : KernFamPre s1 ents :=
    ⟨fun e he x c hc => pre.own e he x c (by rw [← e1']; exact hc),
      fun e he => by rw [e1']; exact pre.nb e he,
      fun e he hp => by
        have hp0 : HoonMap.get s.sofp e.o = none := by rw [← e2']; exact hp
        obtain ⟨b1, b2⟩ := pre.blk e he hp0
        exact ⟨by rw [w1.bo]; exact b1, fun y hy => f1.noFam (b2 y hy) (hereg e he y hy)⟩,
      fun e he sp hp y hy => by
        have hp0 : HoonMap.get s.sofp e.o = some sp := by rw [← e2']; exact hp
        obtain ⟨c, hc, hf⟩ := pre.lab e he sp hp0 y hy
        exact f1.grow sp.o c y hc hf⟩
  obtain ⟨hf2, f2⟩ := FamHome.atCollapseWalkS s.g.re r o ents s1 s' hf1 ok1 h2 hJ1 (hw'.nextS w1) hrE hk'
    (f1.noFam hr hJ.1) pre1
  exact ⟨hf2, f1.trans f2 w1.re_le, f2.noFam (f1.noFam hr hJ.1) hJ1.1⟩

/-! ## 7. The law of the walk -/

theorem regs_put_put (m : Regs) (k : Nat) (a b : Option Noun) :
    HoonMap.put (HoonMap.put m k a) k b = HoonMap.put m k b := by
  apply TreapMap.ext
  intro x
  have e : ∀ (m : Regs) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
  rw [e, e]
  simp only [HoonMap.get_put]
  split <;> rfl

/-- **A request that puts `v` into `r`, in front of requests that do not name `r`, before requests that do the
same on a store whether `r` holds `v` or not**: the requests `L` first and then the others give the same store. -/
theorem fills_front_dup (a : Regs) (q0 : Req) (r : Nat) (v : Noun)
    (hq0 : ∀ m, fillReq m q0 = some (HoonMap.put m r (some v))) (rest L : List Req)
    (hrest : ∀ q ∈ rest, r ∉ flattenNeed q.sur.ned)
    (hap : ∀ q ∈ L, ∀ e ∈ rest, ∀ x ∈ flattenNeed q.sur.ned, x ∉ flattenNeed e.sur.ned)
    (hsh : ∀ m, fills (HoonMap.put m r (some v)) L = fills m L) :
    fills a (L ++ rest) = fills a ((q0 :: rest) ++ L) := by
  rw [fills_swap L rest a hap, List.cons_append, fills_cons, hq0]
  simp only [Option.bind_some]
  rw [fills_append, fills_append, fills_put r (some v) rest a hrest]
  cases fills a rest with
  | none => rfl
  | some m => exact (hsh m).symm

set_option maxHeartbeats 1600000 in
/-- The request `[[%this r] lok]` about an atom, the looks at the whole noun only. -/
theorem fillReq_this_ones (m : Regs) (o r : Nat) (lok : LS) (n : Nat) (hones : ∀ a ∈ HoonSet.toList lok, a = 1) :
    fillReq m ⟨o, ⟨Need.this r, lok⟩, A n, whole⟩ = some (HoonMap.put m r (some (A n))) := by
  have hfit : (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [hones a ha]
    rfl
  show (if (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) then
    fillNeed whole (Need.this r) (A n) m else none) = _
  rw [if_pos hfit, fillNeed_this]

/-- **The law of the walk of `+collapse-lazy-atom`** (Hoon lines 6048 to 6078), whatever soft calls are open, at a
block `o` without parameters that is no block of a bond, for the need `[[%this r] lok] ents` whose entries are at
blocks or at soft labels, no two at one, whose registers are in the state, none twice, none a proxy, none
written by the state ((ONCE)): the run of the new code from `o` with the request that `r` holds the atom `n` is
the run of the old code from `o` with the requests of the need about `n`, when no other request is at a soft
label of an entry of the need.  `r` is an OLD register here: that it holds the atom along the run is kept by
`StableX` and `NoDef s r`. -/
theorem collapse_walk_law (s : GenSf TM) (o r : Nat) (lok : LS) (ents : List (LazyEnt LS)) (laz : Lazy LS)
    (hl : laz = ⟨⟨Need.this r, lok⟩, ents⟩) (s' : GenSf TM)
    (hw : walkLazyS (collapseGateS r o) o laz s = some ((), s')) (hok : StOK s) (hG : GoalN s laz (jmp0 o))
    (hkeys : KeysOK laz) (hfill : ∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A 0, whole⟩).isSome = true) :
    StOK s' ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (f : Form) (rs : List Rider), WOld w s (laz :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
      LabApart s laz (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s' (jmp0 o) (about (A n) o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) =
        RunS (gul := gul) w s (jmp0 o) (about (A n) o laz whole ++ riders o rs) := by
  obtain ⟨bt, hbt, hpar⟩ := hG.th_blk
  have hbt : HoonMap.get (unpM s.g) o = some bt := hbt
  have hno : HoonMap.get s.sofp o = none := hok.not_label (by rw [hbt]; rfl)
  have hso : HoonMap.get s.soft o = none := hG.th_soft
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
  have hregs : ∀ v, regsOf (about v o laz whole) = lazyRegs laz := fun v => regsOf_about v _ laz whole
  have hrIn : r ∈ lazyRegs laz := by
    rw [hl]; exact mem_lazyRegs.2 (Or.inl (by simp [flattenNeed]))
  have hndf : NoDef s r := hG.once r hrIn
  have walk : ∀ n : Nat, ∃ K0 R, WkS s.g.re (fun a => read r a = some (A n)) (fun x => x ≠ o) s s'
      (about (A n) o laz whole) K0 R ∧ (∀ x, ∀ y ∈ R x, r ∉ flattenNeed y.2.1) ∧
      ((∀ m, (fillReq m ⟨o, ⟨Need.this r, lok⟩, A n, whole⟩).isSome = true) → (∀ e ∈ ents, e.o ≠ o) →
        K0 o = []) := by
    intro n
    have hW : WalkPre s.g.re s.g (about (A n) o laz whole) :=
      ⟨hok.nodrop, Nat.le_refl _, by rw [hregs]; exact hG.nodup, by rw [hregs]; exact hG.regs,
        fun x e h => (hok.cond x e h).1, by rw [hregs]; exact hG.ncond⟩
    have hJ := hG.regs r hrIn
    have hJ2 := hG.ncond r hrIn
    subst hl
    obtain ⟨⟨K0, R, hwk, _, hR, hK⟩, _⟩ := collapse_walk s.g.re r o n lok ents s s' hw ⟨hJ, hJ2⟩ hW hkeys hno
    exact ⟨K0, R, hwk, hR, hK⟩
  have aboutAt : ∀ (v : Noun) (x : Nat), x ≠ o →
      (about v o laz whole).filter (·.o == x) = (entries v laz whole).filter (·.o == x) := by
    intro v x hx
    rw [about_eq, filter_cons_ne (Ne.symm hx)]
  refine ⟨(by
    obtain ⟨K0, R, hwk, _, hK⟩ := walk 0
    refine hwk.ok hok ⟨fun o' c hc => ⟨?_, ?_⟩, noPl2_of_nil hwk.nil (about_nb hso hnb _ _)⟩
    · have hE : ∀ q ∈ entries (A 0) laz whole, q.o ≠ c.plain := fun q hq => (hG.own.ent q hq o' c hc).2.1
      by_cases hco : c.plain = o
      · rw [hco]
        exact hK hfill (fun e he heo =>
          hE ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, by rw [hl]; exact he, rfl⟩) (heo.trans hco.symm))
      · exact hwk.nil _ (by rw [aboutAt _ _ hco]; exact filter_o_nil hE)
    · have hE : ∀ q ∈ entries (A 0) laz whole, q.o ≠ c.last := fun q hq => (hG.own.ent q hq o' c hc).1
      by_cases hco : c.last = o
      · rw [hco]
        exact hK hfill (fun e he heo =>
          hE ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, by rw [hl]; exact he, rfl⟩) (heo.trans hco.symm))
      · exact hwk.nil _ (by rw [aboutAt _ _ hco]; exact filter_o_nil hE)), ?_⟩
  -- the run
  intro σ w n f rs hW hN hRA hLA
  obtain ⟨K0, R, hwk, hRr, _⟩ := walk n
  obtain ⟨v, hv⟩ : ∃ v : Noun, v = A n := ⟨_, rfl⟩
  rw [← hv] at hwk ⊢
  have hsoftX : ∀ x, HoonMap.get s'.soft x = (HoonMap.get s.soft x).map fun e => { e with req := R x ++ e.req } :=
    fun x => hwk.soft x
  obtain ⟨K, hKdef⟩ : ∃ K : Nat → List Pole, ∀ x, K x = (K0 x).map (renPole (unproxy s'.g.cond)) :=
    ⟨_, fun _ => rfl⟩
  have hunp : ∀ x, HoonMap.get (unpM s'.g) x =
      (HoonMap.get (unpM s.g) x).map fun b => ⟨b.par, K x ++ b.body, b.fin⟩ := by
    intro x; rw [hKdef]; exact hwk.unpM hok x
  have hsemK : ∀ x, HoonMap.get s.sofp x = none → OpsSem s.g.re (fun a => read r a = some v) (K x)
      ((about v o laz whole).filter (·.o == x)) := by
    intro x hx; rw [hKdef]; exact hwk.sem x hx
  obtain ⟨hRl, _⟩ := List.pairwise_cons.1 hRA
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
  have habout : about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f =
      [⟨o, ⟨Need.this r, HoonSet.empty⟩, v, f⟩] := rfl
  have fqx : ∀ x, ((about v o laz whole ++ riders o rs) ++ w.frames).filter (·.o == x) =
      (about v o laz whole).filter (·.o == x) ++ ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) := by
    intro x
    rw [List.filter_append, List.filter_append, List.append_assoc]
  have fq'x : ∀ x, x ≠ o →
      ((about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames).filter (·.o == x) =
        (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x) := by
    intro x hx
    rw [habout, List.cons_append, List.nil_append, List.cons_append, filter_cons_ne (Ne.symm hx),
      List.filter_append]
  have fq'o : ((about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames).filter
      (·.o == o) = ⟨o, ⟨Need.this r, HoonSet.empty⟩, v, f⟩ ::
        ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)) := by
    rw [habout, List.cons_append, List.nil_append, List.cons_append,
      filter_cons_eq (⟨o, ⟨Need.this r, HoonSet.empty⟩, v, f⟩ : Req), List.filter_append]
  have hapx : ∀ (x : Nat), ∀ q ∈ (about v o laz whole).filter (·.o == x),
      ∀ e ∈ (riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x),
      ∀ y ∈ flattenNeed q.sur.ned, y ∉ flattenNeed e.sur.ned := by
    intro x q hq e he y hy hy'
    exact (outM x e he y hy').2 (inLaz q (List.mem_filter.1 hq).1 y hy)
  have hswap : ∀ (x : Nat) (a : Regs), fills a (((about v o laz whole ++ riders o rs) ++ w.frames).filter (·.o == x)) =
      fills a (((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) ++
        (about v o laz whole).filter (·.o == x)) := by
    intro x a
    rw [fqx x]
    exact fills_swap _ _ a (hapx x)
  have hkeepP : ∀ (x : Nat) (a y : Regs),
      fills a ((riders o rs).filter (·.o == x) ++ w.frames.filter (·.o == x)) = some y →
      HoonMap.get y r = HoonMap.get a r := by
    intro x a y hy
    exact fills_get _ a y hy r (fun q hq hin => (outM x q hq _ hin).2 hrIn)
  have hSX : StableX s.g.re r (fun a : Regs => read r a = some v) := StableX.holds _ r v
  have hno' : HoonMap.get s'.sofp o = none := by
    rw [hwk.sofp o]; split
    · rfl
    · exact hno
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
  refine RunS_prepH (s' := s') hok hSX hndf.blk K hunp o ⟨bt, hbt, hpar⟩ hso w _ _ ?_ ?_ ?_ ?_
  · intro x hx
    rw [hsoftX x, hx]; rfl
  · intro x e he
    have hxo : x ≠ o := fun h => by rw [h, hso] at he; cases he
    refine ⟨?_, fun J hJ => ?_⟩
    · rw [hKdef, hwk.nil x (by
        rw [aboutAt _ x hxo]
        exact filter_o_nil (fun q hq hqx => by
          obtain ⟨q', hq', ho, _⟩ := entries_o hq
          rw [← hqx, ← ho, hnb q' hq'] at he; cases he))]
      rfl
    · refine softX_resp_recH (R := R x) hSX w.O gul hok (Nat.le_refl _) he
        (by rw [hsoftX x, he]; rfl) (fun k hk => hwk.cond_old k hk) ?_
        (fun a a' ha e => by show read r a' = some v; rw [read_congr e]; exact ha)
        (hRr x) (hndf.req x e he) (hndf.pro x e he) ?_ J hJ
      · intro a' hPa
        have h1 := hwk.taken x e he a' hPa
        have h1' : TakenR (List.range s.g.re) e.sur e.b.less (pend s (about v o laz whole) x)
            ((R x).reverse.mapM (takeRec (unproxy s'.g.cond) a')) := h1
        have e0 : pend s' (about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f) x = some [] := by
          rw [habout, pend_one]
          rw [if_neg (by simp [atBond, hno'])]
        have eL : pend s ((about v o laz whole ++ riders o rs) ++ w.frames) x =
            (pend s (about v o laz whole) x).bind fun a =>
              (pend s (riders o rs ++ w.frames) x).map fun b => a ++ b := by
          rw [List.append_assoc, pend_append]
        have eR : pend s' ((about v o (ofSure ⟨Need.this r, HoonSet.empty⟩) f ++ riders o rs) ++ w.frames) x =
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
            have h2 := hq'.2
            simp only [hno'] at h2
            cases h2
          · exact (outR o q h1 _ hm).2 hrIn
        · exact (outF q h1 _ hm).2 hrIn
  · intro x hxo hbx st tr a a' hA hp
    rw [fq'x x hxo]
    refine entryRel_of_sem (hsemK x (hok.not_label hbx)) w.O gul st tr _ _ _ a a' (FRel.fills _ hA) ?_ (hswap x a)
    intro y hy
    show read r y = some v
    rw [read_congr (hkeepP x a' y hy)]; exact hp
  · rw [fq'o]
    refine entryRel_of_sem (hsemK o hno) w.O gul w.st w.trace _
      (⟨o, ⟨Need.this r, HoonSet.empty⟩, v, f⟩ :: ((riders o rs).filter (·.o == o) ++ w.frames.filter (·.o == o)))
      _ w.store w.store (FRel.fills _ (Agree.refl _ _)) ?_ ?_
    · intro y hy
      rw [fills_cons, fillReq_this] at hy
      show read r y = some v
      rw [read_congr (hkeepP o _ y hy)]
      exact read_put _ _ _
    · rw [fqx o]
      refine fills_front_dup _ _ r v (fun m => fillReq_this m o r v f) _ _
        (fun q hq hin => (outM o q hq _ hin).2 hrIn) (hapx o) ?_
      intro m
      have e1 : (about v o laz whole).filter (·.o == o) =
          ⟨o, ⟨Need.this r, lok⟩, v, whole⟩ :: (entries v laz whole).filter (·.o == o) := by
        rw [about_eq, hl]
        exact filter_cons_eq (⟨o, ⟨Need.this r, lok⟩, v, whole⟩ : Req) _
      rw [e1, fills_cons, fills_cons]
      have e2 : fillReq (HoonMap.put m r (some v)) ⟨o, ⟨Need.this r, lok⟩, v, whole⟩ =
          fillReq m ⟨o, ⟨Need.this r, lok⟩, v, whole⟩ := by
        unfold fillReq
        split
        · show fillNeed whole (Need.this r) v _ = fillNeed whole (Need.this r) v _
          rw [fillNeed_this, fillNeed_this, regs_put_put]
        · rfl
      rw [e2]

/-! ## 8. The law for the head `[%this r]` with no look into the noun -/

/-- The fold of `+sure-require-look` over looks at the whole noun only: nothing. -/
theorem lookFold_ones : ∀ (l : List Nat) (n : Need × List Pole), (∀ a ∈ l, a = 1) →
    lookFold l n = (pure n : CM TM (Need × List Pole))
  | [], n, _ => rfl
  | a :: l, n, h => by
    have ha : a = 1 := h a List.mem_cons_self
    subst ha
    simp only [lookFold, lookStep, if_true, pure_bind]
    exact lookFold_ones l n (fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- `+add-ops` with no op changes nothing. -/
theorem addOps_nil (g g' : Gen TM) (o : Nat) (hd : g.drop = false) (h : addOps o [] g = some ((), g')) :
    g' = g := by
  unfold addOps at h
  rw [if_neg (by rw [hd]; simp)] at h
  cases hb : HoonMap.get g.blocks o with
  | none => rw [hb] at h; cases h
  | some b =>
    rw [hb] at h
    have e : HoonMap.put g.blocks o b = g.blocks := by
      apply TreapMap.ext
      intro x
      have e : ∀ (m : TM Blob) k, TreapMap.get m k = HoonMap.get m k := fun _ _ => rfl
      rw [e, e, HoonMap.get_put]
      split
      · rename_i hx
        first
          | (rw [hx]; exact hb.symm)
          | (rw [← hx]; exact hb.symm)
      · rfl
    have h' : some ((), ({ g with blocks := HoonMap.put g.blocks o b } : Gen TM)) = some ((), g') := h
    rw [e] at h'
    cases h'
    rfl

/-- **The law of `+collapse-lazy-atom`** (Hoon line 6012) **for a need whose sure part is `[%this r]` with no
look into the noun** (every looked-at axis is 1): the register handed back is `r`, the block is the target, and
the run of the new code from the target with the request that `r` holds the atom `n` is the run of the old code
toward the need about `n`.  Its statement is row `collapseR` of harness H28.  The other heads (`%lax`, `%none`,
`%pair`, `%both`) and a look into the noun are NOT covered here. -/
theorem collapse_law_this (s : GenSf TM) (th r0 : Nat) (lok : LS) (ents : List (LazyEnt LS)) (r o : Nat)
    (s' : GenSf TM)
    (h : collapseLazyAtomLS ⟨⟨⟨Need.this r0, lok⟩, ents⟩, jmp0 th⟩ s = some (some (r, o), s')) (hok : StOK s)
    (hG : GoalN s ⟨⟨Need.this r0, lok⟩, ents⟩ (jmp0 th)) (hkeys : KeysOK (⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS))
    (hones : ∀ a ∈ HoonSet.toList lok, a = 1) :
    r = r0 ∧ o = th ∧ StOK s' ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (f : Form) (rs : List Rider),
      WOld w s ((⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS) :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart (((⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS), A 0, whole) :: rs) →
      LabApart s ⟨⟨Need.this r0, lok⟩, ents⟩ (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, A n, f) :: rs)) =
        RunS (gul := gul) w s (jmp0 th) (riders th (((⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS), A n, whole) :: rs)) := by
  unfold collapseLazyAtomLS at h
  rw [if_neg (fun h => h rfl)] at h
  by_cases hne : noneEquivalentL (⟨⟨Need.this r0, lok⟩, ents⟩ : Lazy LS) = true
  · rw [if_pos hne] at h
    have h' : some ((none : Option (Nat × Nat)), s) = some (some (r, o), s') := h
    cases h'
  rw [if_neg hne] at h
  obtain ⟨⟨nedSure, lop⟩, s1, e1, h1⟩ := bind_some h
  clear h
  obtain ⟨g1, e1', hs1⟩ := liftS_some e1
  rw [sureRequireLook_eq, lookFold_ones _ _ (fun a ha => hones a ((mem_looks a _).1 ha))] at e1'
  have e1'' : some ((Need.this r0, ([] : List Pole)), s.g) = some ((nedSure, lop), g1) := e1'
  cases e1''
  have hs1' : s1 = s := hs1
  subst hs1'
  obtain ⟨u, s2, e2, h2⟩ := bind_some h1
  clear h1
  obtain ⟨g2, e2', hs2⟩ := liftS_some e2
  have hg2 := addOps_nil _ _ _ hok.nodrop e2'
  subst hg2
  have hs2' : s2 = s1 := hs2
  subst hs2'
  obtain ⟨⟨r', o'⟩, s3, e3, h3⟩ := bind_some h2
  clear h2
  obtain ⟨g3, e3', hs3⟩ := liftS_some e3
  have e3'' : some ((r0, th), s2.g) = some ((r', o'), g3) := e3'
  cases e3''
  have hs3' : s3 = s2 := hs3
  subst hs3'
  obtain ⟨sx, s4, eg, h4⟩ := bind_some h3
  clear h3
  have eg' : some (s3, s3) = some (sx, s4) := eg
  cases eg'
  rw [if_neg (by show ¬ s3.g.drop = true; rw [hok.nodrop]; simp)] at h4
  obtain ⟨u2, s5, hw, hp⟩ := bind_some h4
  have hp' : some (some (r0, th), s5) = some (some (r, o), s') := hp
  cases hp'
  have hlaw := collapse_walk_law (gul := gul) _ _ _ lok ents _ rfl _ hw hok hG hkeys
    (fun m => by rw [fillReq_this_ones m _ _ _ _ hones]; rfl)
  refine ⟨rfl, rfl, hlaw.1, ?_⟩
  intro σ w n f rs hW hN hRA hLA
  rw [riders_cons, riders_cons]
  exact hlaw.2 w n f rs hW hN hRA hLA

/-! ## 9. The law for the head `%none` with no look into the noun -/

set_option maxHeartbeats 1600000 in
/-- **The law of `+collapse-lazy-atom`** (Hoon line 6012) **for a need whose sure part is `%none` with no look
into the noun** (Hoon line 6037: a new register): the register handed back is `re-gen`, the block is the
target, and the run of the new code from the target with the request that the register holds the atom `n` is the
run of the old code toward the need about `n`.  Its statement is row `collapseR` of harness H28. -/
theorem collapse_law_none (s : GenSf TM) (th : Nat) (lok : LS) (ents : List (LazyEnt LS)) (r o : Nat)
    (s' : GenSf TM)
    (h : collapseLazyAtomLS ⟨⟨⟨Need.none, lok⟩, ents⟩, jmp0 th⟩ s = some (some (r, o), s')) (hok : StOK s)
    (hG : GoalN s ⟨⟨Need.none, lok⟩, ents⟩ (jmp0 th)) (hkeys : KeysOK (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS))
    (hones : ∀ a ∈ HoonSet.toList lok, a = 1) :
    r = s.g.re ∧ o = th ∧ StOK s' ∧
    ∀ {σ : Type} (w : World σ) (n : Nat) (f : Form) (rs : List Rider),
      WOld w s ((⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) :: rs.map (·.1)) →
      NeedsOK s (rs.map (·.1)) → RidersApart (((⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS), A 0, whole) :: rs) →
      LabApart s ⟨⟨Need.none, lok⟩, ents⟩ (ridersE rs ++ w.frames) →
      RunS (gul := gul) w s' (jmp0 o) (riders o ((ofSure ⟨Need.this r, HoonSet.empty⟩, A n, f) :: rs)) =
        RunS (gul := gul) w s (jmp0 th) (riders th (((⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS), A n, whole) :: rs)) := by
  unfold collapseLazyAtomLS at h
  rw [if_neg (fun h => h rfl)] at h
  by_cases hne : noneEquivalentL (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) = true
  · rw [if_pos hne] at h
    have h' : some ((none : Option (Nat × Nat)), s) = some (some (r, o), s') := h
    cases h'
  rw [if_neg hne] at h
  obtain ⟨⟨nedSure, lop⟩, s1, e1, h1⟩ := bind_some h
  clear h
  obtain ⟨g1, e1', hs1⟩ := liftS_some e1
  rw [sureRequireLook_eq, lookFold_ones _ _ (fun a ha => hones a ((mem_looks a _).1 ha))] at e1'
  have e1'' : some ((Need.none, ([] : List Pole)), s.g) = some ((nedSure, lop), g1) := e1'
  cases e1''
  have hs1' : s1 = s := hs1
  subst hs1'
  obtain ⟨u, s2, e2, h2⟩ := bind_some h1
  clear h1
  obtain ⟨g2, e2', hs2⟩ := liftS_some e2
  have hg2 := addOps_nil _ _ _ hok.nodrop e2'
  subst hg2
  have hs2' : s2 = s1 := hs2
  subst hs2'
  obtain ⟨⟨r', o'⟩, s3, e3, h3⟩ := bind_some h2
  clear h2
  obtain ⟨g3, e3', hs3⟩ := liftS_some e3
  have e3'' : some ((s2.g.re, th), ({ s2.g with re := s2.g.re + 1 } : Gen TM)) = some ((r', o'), g3) := e3'
  cases e3''
  obtain ⟨sx, s4, eg, h4⟩ := bind_some h3
  clear h3
  have eg' : some (s3, s3) = some (sx, s4) := eg
  cases eg'
  have hd3 : s3.g.drop = false := by rw [hs3]; exact hok.nodrop
  rw [if_neg (by show ¬ s3.g.drop = true; rw [hd3]; simp)] at h4
  obtain ⟨u2, s5, hw, hp⟩ := bind_some h4
  have hp' : some (some (s2.g.re, th), s5) = some (some (r, o), s') := hp
  have hro : r = s2.g.re ∧ th = o ∧ s' = s5 := by cases hp'; exact ⟨rfl, rfl, rfl⟩
  obtain ⟨hr, ho, hs'⟩ := hro
  subst hr
  subst ho
  subst hs'
  subst hs3
  have e1 : lazyRegs (⟨⟨Need.this s2.g.re, lok⟩, ents⟩ : Lazy LS) =
      s2.g.re :: lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := rfl
  have hok3 : StOK (⟨{ s2.g with re := s2.g.re + 1 }, s2.soft, s2.sofp⟩ : GenSf TM) :=
    StOK_prep hok (Prep.re s2.g _ (Nat.le_succ _)) (fun _ p hp => by cases hp) (NoPl.nil _)
  have hG3 : GoalN (⟨{ s2.g with re := s2.g.re + 1 }, s2.soft, s2.sofp⟩ : GenSf TM)
      ⟨⟨Need.this s2.g.re, lok⟩, ents⟩ (jmp0 th) := by
    refine ⟨rfl, hG.th_blk, hG.th_soft, hG.ent, ?_, ?_, ?_, ?_,
      ⟨fun h => Bool.noConfusion (show true = false from h), fun q hq => hG.own.ent q hq⟩,
      ⟨hG.cel.thC, hG.cel.entC, hG.cel.entP⟩⟩
    · intro x hx
      rw [e1] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hG.regs x hx)
    · rw [e1]
      exact List.nodup_cons.2 ⟨fun hx => Nat.lt_irrefl _ (hG.regs _ hx), hG.nodup⟩
    · intro x hx
      rw [e1] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact cond_none_of_ge hok (Nat.le_refl _)
      · exact hG.ncond x hx
    · intro x hx
      rw [e1] at hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact (NoDef.of_ge hok (Nat.le_refl _)).same rfl rfl rfl
      · exact (hG.once x hx).same rfl rfl rfl
  have hlaw := collapse_walk_law (gul := gul) _ _ _ lok ents _ rfl _ hw hok3 hG3 hkeys
    (fun m => by rw [fillReq_this_ones m _ _ _ _ hones]; rfl)
  refine ⟨rfl, rfl, hlaw.1, ?_⟩
  intro σ w n f rs hW hN hRA hLA
  obtain ⟨hRl, hRt⟩ := List.pairwise_cons.1 hRA
  have hW3 : WOld w (⟨{ s2.g with re := s2.g.re + 1 }, s2.soft, s2.sofp⟩ : GenSf TM)
      ((⟨⟨Need.this s2.g.re, lok⟩, ents⟩ : Lazy LS) :: rs.map (·.1)) := by
    refine ⟨fun k x hk => Nat.lt_succ_of_lt (hW.store k x hk), fun q hq => ⟨(hW.frames q hq).1, fun x hx =>
      ⟨Nat.lt_succ_of_lt ((hW.frames q hq).2 x hx).1, fun l hl => ?_⟩⟩, by wold_good⟩
    rcases List.mem_cons.1 hl with rfl | hl
    · rw [e1]
      intro hm
      rcases List.mem_cons.1 hm with e | hm
      · exact absurd e (Nat.ne_of_lt ((hW.frames q hq).2 x hx).1)
      · exact ((hW.frames q hq).2 x hx).2 _ List.mem_cons_self hm
    · exact ((hW.frames q hq).2 x hx).2 l (List.mem_cons_of_mem _ hl)
  have hN3 : NeedsOK (⟨{ s2.g with re := s2.g.re + 1 }, s2.soft, s2.sofp⟩ : GenSf TM) (rs.map (·.1)) :=
    fun l hl => ⟨fun x hx => Nat.lt_succ_of_lt ((hN l hl).1 x hx), (hN l hl).2⟩
  have hRA3 : RidersApart (((⟨⟨Need.this s2.g.re, lok⟩, ents⟩ : Lazy LS), A 0, whole) :: rs) := by
    refine List.pairwise_cons.2 ⟨fun b hb x hx => ?_, hRt⟩
    have hx' : x ∈ s2.g.re :: lazyRegs (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) := hx
    rcases List.mem_cons.1 hx' with rfl | hx'
    · intro hm
      exact Nat.lt_irrefl _ ((hN b.1 (List.mem_map.2 ⟨b, hb, rfl⟩)).1 _ hm)
    · exact hRl b hb x hx'
  have run := hlaw.2 w n f rs hW3 hN3 hRA3 hLA
  rw [riders_cons, riders_cons]
  refine run.trans ?_
  have hfit : (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) = true := by
    rw [List.all_eq_true]
    intro a ha
    rw [hones a ha]
    rfl
  have hqr : ∀ m : Regs, fillReq m ⟨th, ⟨Need.this s2.g.re, lok⟩, A n, whole⟩ =
      some (HoonMap.put m s2.g.re (some (A n))) := by
    intro m
    show (if (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) then
      fillNeed whole (Need.this s2.g.re) (A n) m else none) = _
    rw [if_pos hfit, fillNeed_this]
  have hqn : ∀ m : Regs, fillReq m ⟨th, ⟨Need.none, lok⟩, A n, whole⟩ = some m := by
    intro m
    show (if (HoonSet.toList lok).all (fun a => (slot? a (A n)).isSome) then
      fillNeed whole Need.none (A n) m else none) = _
    rw [if_pos hfit]
    rfl
  have hreg : ∀ e ∈ (entries (A n) (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs) ++ w.frames,
      ∀ x ∈ flattenNeed e.sur.ned, x < s2.g.re := by
    intro e he x hx
    rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · obtain ⟨q', hq', _, hsur⟩ := entries_o he
        exact hG.regs x (mem_lazyRegs.2 (Or.inr ⟨q', hq', by rw [hsur]; exact hx⟩))
      · obtain ⟨r1, hr1, hin⟩ := riders_regs he
        exact (hN r1.1 (List.mem_map.2 ⟨r1, hr1, rfl⟩)).1 x (hin x hx)
    · exact ((hW.frames e he).2 x hx).1
  have d1 := RunS_drop_freshN (gul := gul) hok th hG.th_blk hG.th_soft w ⟨th, ⟨Need.this s2.g.re, lok⟩, A n, whole⟩ rfl
    (entries (A n) (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs)
    (fun m => ⟨_, hqr m, Agree.put_right (Agree.refl _ _) _ _ (Nat.le_refl _)⟩) hreg
  have d2 := RunS_drop_freshN (gul := gul) hok th hG.th_blk hG.th_soft w ⟨th, ⟨Need.none, lok⟩, A n, whole⟩ rfl
    (entries (A n) (⟨⟨Need.none, lok⟩, ents⟩ : Lazy LS) whole ++ riders th rs)
    (fun m => ⟨m, hqn m, Agree.refl _ _⟩) hreg
  exact d1.trans d2.symm

end Formalization.SkaModel.RunSpec
