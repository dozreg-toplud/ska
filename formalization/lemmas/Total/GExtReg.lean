import lemmas.Total.GFlag
import lemmas.Total.GFreeReg

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `GExt` from a region of emitted blocks (track TOT, run twenty-five, task 1)

The two large steps of the flag path of a deferred `%mean` (the chain of the tries in front of the bond, the cold
branch behind `last`) add a run of emitted blocks, described as a `Reg` (`Reg.lean`), and change ONE old block
`c`, which now enters the run at its last block.  `regExt` gives the local facts `GExt` (`GExt.lean`) of such a
step: the new labels are those of the region, every new block has the home `hm`, and what is available at a new
block (`AvR`) is what the caller says is available behind the changed block (`AvC`) or a definition of a block
above in whose scope the block is; the caller may add to it (`Ex`: what is available at a block for another reason,
kept along the edges between the new blocks by `hExN`).

From the region: the edges between new blocks (`Reg.jmp`), the reads of the new blocks (`Reg.read`), one place
for every definition (`Reg.ddis`, `Reg.dnd`).  From the caller: the facts of the changed block, the exits of the
region (`eNO`), the sources, and the two clauses on parameters and arguments (`nPar`, `nArg`), which get the
projection of reach (`GExt.reach`) to argue with.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs poleRegs jmpRegs)
open Formalization.SkaModel.TotOpt (twoWay)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-- **What is available at a new block of a region**: what is available behind the changed block, or a definition
of a block above in whose scope the block is. -/
def AvR (G' : BG) (L1 : Nat) (lo : Nat → Nat) (AvC : Nat → Prop) (x r : Nat) : Prop :=
  AvC r ∨ ∃ y b', x < y ∧ lo y ≤ x ∧ y < L1 ∧ G' y = some b' ∧ r ∈ blockDefs b'

/-- Reach behind a step whose edges stay in a home or are one edge between the homes is reach of the homes. -/
theorem reach_of_edge {G G' : BG} {π : Nat → Nat}
    (edge : ∀ x b j, G' x = some b → j ∈ getJmps b.fin →
      π j.there = π x ∨ ∃ b0 j0, G (π x) = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = π j.there)
    {x z : Nat} (hf : GFrom G' x z) : GFrom G (π x) (π z) := by
  induction hf with
  | refl x => exact GFrom.refl _
  | @step x z b j hb hj _ ih =>
    rcases edge x b j hb hj with c | ⟨b0, j0, hb0, hj0, e0⟩
    · rw [← c]; exact ih
    · exact GFrom.step hb0 hj0 (by rw [e0]; exact ih)

set_option maxHeartbeats 1600000 in
/-- **The local facts of a step that adds a region and changes one block** (see the head of the file). -/
theorem regExt {G G' : BG} {c hm : Nat} {bc bc' : Blob} {u : Nat → Nat} {B lo0 : Nat} {g g' : Comp.Gen TM}
    {lo : Nat → Nat} {T : Nat → Prop} {Src : Nat → Nat → Prop} {ASrc Dfs Mv AvC : Nat → Prop}
    {Ex : Nat → Nat → Prop}
    (R : Reg B lo0 g g' lo T Src ASrc Dfs)
    (hnew : ∀ x, g.bo ≤ x → x < g'.bo → G' x = (HoonMap.get g'.blocks x).map (renBlob u))
    (h0 : 0 < g.bo)
    (fresh : ∀ x, g.bo ≤ x → x < g'.bo → G x = none)
    (closed : ∀ x b j, G x = some b → j ∈ getJmps b.fin → ¬ (g.bo ≤ j.there ∧ j.there < g'.bo))
    (hmN : ¬ (g.bo ≤ hm ∧ hm < g'.bo)) (hc : G c = some bc) (hc' : G' c = some bc')
    (hsame : ∀ x, ¬ (g.bo ≤ x ∧ x < g'.bo) → x ≠ c → G' x = G x)
    (cpar : bc.par = bc'.par)
    (cedgeN : ∀ j ∈ getJmps bc'.fin, (g.bo ≤ j.there ∧ j.there < g'.bo) →
      (hm = c ∨ ∃ j0 ∈ getJmps bc.fin, j0.there = hm) ∧ j.there + 1 = g'.bo)
    (cedgeO : ∀ j ∈ getJmps bc'.fin, ¬ (g.bo ≤ j.there ∧ j.there < g'.bo) →
      (∃ j0 ∈ getJmps bc.fin, j0.there = j.there) ∧ ∀ r ∈ blockDefs bc, r ∈ blockDefs bc')
    (hT : ∀ t, T t → g.bo ≤ t ∨ ∃ b0 j0, G hm = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = t)
    (cRead : ∀ i r, ReadAt bc' i r →
      r ∈ (bc'.body.take i).filterMap aliasDst ∨ (avOf G 0 c r ∧ GDefd G' r) ∨
        ∃ i0, ReadAt bc i0 r ∧
          ∀ d ∈ (bc.body.take i0).filterMap aliasDst, d ∈ (bc'.body.take i).filterMap aliasDst)
    (cDef : ∀ (i : Nat) (op : Pole) (r : Nat), bc'.body[i]? = some op → aliasDst op = some r →
      bc.body[i]? = some op ∨ (¬ GDefd G r ∧ ¬ GRead G r))
    (cJ : ∀ j r, j ∈ getJmps bc'.fin → some r ∈ j.args → j ∈ getJmps bc.fin)
    (hAvC : ∀ r, AvC r → GFrom G 0 c → avOf G 0 c r ∨ r ∈ blockDefs bc')
    (eNO : ∀ x b j r, (g.bo ≤ x ∧ x < g'.bo) → G' x = some b → j ∈ getJmps b.fin →
      ¬ (g.bo ≤ j.there ∧ j.there < g'.bo) → GFrom G 0 hm → avOf G 0 j.there r →
      (AvR G' g'.bo lo AvC x r ∨ Ex x r) ∨ r ∈ blockDefs b)
    (hExT : ∀ x r, Ex x r → x + 1 ≠ g'.bo)
    (hExN : ∀ x b j r, (g.bo ≤ x ∧ x < g'.bo) → G' x = some b → j ∈ getJmps b.fin → Ex j.there r →
      (AvR G' g'.bo lo AvC x r ∨ Ex x r) ∨ r ∈ blockDefs b)
    (hDf : ∀ r, Dfs r → u r = r ∧ (Mv r ∨ (¬ GDefd G r ∧ ¬ GRead G r)))
    (hS : ∀ x r, Src x r → GFrom G 0 hm → (AvC (u r) ∨ Ex x (u r)) ∧ GDefd G' (u r))
    (cKeep : ∀ r ∈ blockDefs bc, GDefd G' r)
    (mvDefd : ∀ r, Mv r → GDefd G r)
    (mvGone : ∀ r x k, Mv r → ¬ (g.bo ≤ x ∧ x < g'.bo) → GFrom G 0 x → GFrom G 0 hm → GDefSite G r (x, k) →
      GDefSite G' r (x, k) → False)
    (cFr : ∀ r k s', ¬ GDefd G r → GDefSite G' r (c, k) → GDefSite G' r s' → s' = (c, k))
    (nPar : ∀ z b0 d, g.bo ≤ z → HoonMap.get g'.blocks z = some b0 → d ∈ b0.par →
      ∀ y b j, G y = some b → j ∈ getJmps b.fin → some d ∉ j.args)
    (nArg : (∀ x z, GFrom G' x z → GFrom G (homeOf (fun x => g.bo ≤ x ∧ x < g'.bo) hm x)
        (homeOf (fun x => g.bo ≤ x ∧ x < g'.bo) hm z)) →
      ∀ y b0 j0 r0 z bz, g.bo ≤ y → HoonMap.get g'.blocks y = some b0 → j0 ∈ getJmps b0.fin → some r0 ∈ j0.args →
        GFrom G' j0.there z → G' z = some bz → u r0 ∉ bz.par) :
    GExt G G' (fun x => g.bo ≤ x ∧ x < g'.bo) (homeOf (fun x => g.bo ≤ x ∧ x < g'.bo) hm)
      (fun x r => AvR G' g'.bo lo AvC x r ∨ Ex x r) Mv := by
  have newB : ∀ x b, (g.bo ≤ x ∧ x < g'.bo) → G' x = some b →
      ∃ b0, HoonMap.get g'.blocks x = some b0 ∧ b = renBlob u b0 := by
    intro x b hx hb
    rw [hnew x hx.1 hx.2] at hb
    cases hg : HoonMap.get g'.blocks x with
    | none => rw [hg] at hb; cases hb
    | some b0 => rw [hg] at hb; exact ⟨b0, rfl, (Option.some.inj hb).symm⟩
  have newB' : ∀ x b0, g.bo ≤ x → HoonMap.get g'.blocks x = some b0 → G' x = some (renBlob u b0) := by
    intro x b0 hx hb
    rw [hnew x hx (R.lab x b0 hb), hb]
    rfl
  have newJ : ∀ b0 j, j ∈ getJmps (renBlob u b0).fin → ∃ j0, j0 ∈ getJmps b0.fin ∧ j = renJmp u j0 := by
    intro b0 j hj
    have hj : j ∈ getJmps (renFin u b0.fin) := hj
    rw [getJmps_ren] at hj
    obtain ⟨j0, hj0, e⟩ := List.mem_map.1 hj
    exact ⟨j0, hj0, e.symm⟩
  have argU : ∀ j0 r, some r ∈ (renJmp u j0).args → ∃ r0, some r0 ∈ j0.args ∧ u r0 = r := by
    intro j0 r hr
    have hr : some r ∈ j0.args.map (Option.map u) := hr
    obtain ⟨a, ha, e⟩ := List.mem_map.1 hr
    cases a with
    | none => cases e
    | some r0 => exact ⟨r0, ha, by simpa using e⟩
  have dfx : ∀ x b0 d, g.bo ≤ x → HoonMap.get g'.blocks x = some b0 → d ∈ blockDefs b0 → u d = d :=
    fun x b0 d hx hb hd => (hDf d (R.defs x b0 d hx hb hd)).1
  have vdef : ∀ x b0 r, g.bo ≤ x → HoonMap.get g'.blocks x = some b0 → r ∈ blockDefs (renBlob u b0) →
      r ∈ blockDefs b0 := by
    intro x b0 r hx hb hr
    rw [blockDefs_ren] at hr
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hr
    rw [dfx x b0 d hx hb hd] at e
    rw [← e]
    exact hd
  have rdef : ∀ b0 r, r ∈ blockDefs b0 → u r ∈ blockDefs (renBlob u b0) := by
    intro b0 r hr
    rw [blockDefs_ren]
    exact List.mem_map.2 ⟨r, hr, rfl⟩
  have newRead : ∀ x b0 i r, g.bo ≤ x → HoonMap.get g'.blocks x = some b0 → ReadAt (renBlob u b0) i r →
      ∃ r0, r = u r0 ∧ (r0 ∈ b0.par ∨ r0 ∈ (b0.body.take i).filterMap aliasDst ∨ Src x r0 ∨
        ∃ y b', x < y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r0 ∈ blockDefs b') := by
    intro x b0 i r hx hb hr
    obtain ⟨r0, hr0, e⟩ := readAt_renU u hr
    exact ⟨r0, e, R.read x b0 i r0 hx hb hr0⟩
  have hcN : ¬ (g.bo ≤ c ∧ c < g'.bo) := fun h => by rw [fresh c h.1 h.2] at hc; cases hc
  -- the edges of the new blocks
  have nedge : ∀ x b j, (g.bo ≤ x ∧ x < g'.bo) → G' x = some b → j ∈ getJmps b.fin →
      (g.bo ≤ j.there ∧ j.there < g'.bo) ∨ ∃ b0 j0, G hm = some b0 ∧ j0 ∈ getJmps b0.fin ∧ j0.there = j.there := by
    intro x b j hx hb hj
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    obtain ⟨j1, j2, _⟩ := R.jmp x b0 j0 hx.1 hb0 hj0
    rcases hT _ j2 with c1 | c1
    · exact Or.inl ⟨c1, by show j0.there < g'.bo; omega⟩
    · exact Or.inr c1
  -- reach behind the step is reach of the homes
  have reachP : ∀ x z, GFrom G' x z → GFrom G (homeOf (fun x => g.bo ≤ x ∧ x < g'.bo) hm x)
      (homeOf (fun x => g.bo ≤ x ∧ x < g'.bo) hm z) := by
    intro x z hf
    refine reach_of_edge (fun x b j hb hj => ?_) hf
    by_cases hxN : g.bo ≤ x ∧ x < g'.bo
    · rw [homeOf_new (N := fun x => g.bo ≤ x ∧ x < g'.bo) hxN]
      rcases nedge x b j hxN hb hj with c1 | ⟨b0, j0, hb0, hj0, e0⟩
      · exact Or.inl (homeOf_new (N := fun x => g.bo ≤ x ∧ x < g'.bo) c1)
      · have hjN : ¬ (g.bo ≤ j.there ∧ j.there < g'.bo) := by rw [← e0]; exact closed hm b0 j0 hb0 hj0
        exact Or.inr ⟨b0, j0, hb0, hj0, by
          rw [homeOf_old (N := fun x => g.bo ≤ x ∧ x < g'.bo) hjN]; exact e0⟩
    · rw [homeOf_old (N := fun x => g.bo ≤ x ∧ x < g'.bo) hxN]
      by_cases hxc : x = c
      · rw [hxc, hc'] at hb
        cases hb
        rw [hxc]
        by_cases hjN : g.bo ≤ j.there ∧ j.there < g'.bo
        · rw [homeOf_new (N := fun x => g.bo ≤ x ∧ x < g'.bo) hjN]
          rcases (cedgeN j hj hjN).1 with c1 | ⟨j0, hj0, e0⟩
          · exact Or.inl c1
          · exact Or.inr ⟨bc, j0, hc, hj0, e0⟩
        · rw [homeOf_old (N := fun x => g.bo ≤ x ∧ x < g'.bo) hjN]
          obtain ⟨j0, hj0, e0⟩ := (cedgeO j hj hjN).1
          exact Or.inr ⟨bc, j0, hc, hj0, e0⟩
      · rw [hsame x hxN hxc] at hb
        exact Or.inr ⟨b, j, hb, hj,
          (homeOf_old (N := fun x => g.bo ≤ x ∧ x < g'.bo) (closed x b j hb hj)).symm⟩
  refine gExt_one (c := c) (bc := bc) (bc' := bc') (fun h => by omega) (fun x hx => fresh x hx.1 hx.2) closed hmN hc
    hc' hsame cpar (fun j hj => ⟨fun h => (cedgeN j hj h).1, fun h => (cedgeO j hj h).1⟩)
    (fun j hj h => (cedgeO j hj h).2) nedge cRead cDef cJ ?_ ?_ eNO ?_ ?_ cKeep mvDefd ?_ mvGone ?_ cFr ?_ ?_
  · -- cON: the entry of the region is in no scope
    intro j r hj hjN hcG h2
    rcases h2 with (c1 | ⟨y, b', hy, _, hy1, _, _⟩) | c3
    · exact hAvC r c1 hcG
    · have := (cedgeN j hj hjN).2
      omega
    · exact absurd (cedgeN j hj hjN).2 (hExT _ r c3)
  · -- eNN
    intro x b j r hx hb hj hjN h2
    rcases h2 with h2 | h2
    case inr => exact hExN x b j r hx hb hj h2
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    obtain ⟨j1, _, j3⟩ := R.jmp x b0 j0 hx.1 hb0 hj0
    rcases h2 with c1 | ⟨y, b', hy, hlo, hy1, hb', hd⟩
    · exact Or.inl (Or.inl (Or.inl c1))
    · have hy : j0.there < y := hy
      have hlo : lo y ≤ j0.there := hlo
      have hjN : g.bo ≤ j0.there := hjN.1
      rcases Nat.lt_trichotomy y x with c1 | c1 | c1
      · have := j3 y (by omega) hy c1
        omega
      · subst c1
        rw [hb] at hb'
        cases hb'
        exact Or.inr hd
      · exact Or.inl (Or.inl (Or.inr ⟨y, b', c1, by omega, hy1, hb', hd⟩))
  · -- nR
    intro x b i r hx hb hreach hr _
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨r0, e, c1 | c1 | c1 | ⟨y, b', hy, hlo, hb', hd⟩⟩ := newRead x b0 i r hx.1 hb0 hr
    · exact Or.inl (List.mem_map.2 ⟨r0, c1, e.symm⟩)
    · right; left
      show r ∈ ((b0.body.map (renPole u)).take i).filterMap aliasDst
      rw [← List.map_take, defs_ren]
      exact List.mem_map.2 ⟨r0, c1, e.symm⟩
    · right; right
      rw [e]
      exact (hS x r0 c1 hreach).1.elim (fun a => Or.inl (Or.inl a)) Or.inr
    · right; right; left; right
      refine ⟨y, renBlob u b', hy, hlo, R.lab y b' hb', newB' y b' (by omega) hb', ?_⟩
      rw [e]
      exact rdef b' r0 hd
  · -- nRd
    intro x b i r hx hb hreach hr
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨r0, e, c1 | c1 | c1 | ⟨y, b', hy, hlo, hb', hd⟩⟩ := newRead x b0 i r hx.1 hb0 hr
    · exact ⟨x, _, hb, by rw [e]; exact rdef b0 r0 (List.mem_append_left _ c1)⟩
    · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c1
      exact ⟨x, _, hb, by
        rw [e]
        exact rdef b0 r0 (List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_mem_take hop, hd⟩))⟩
    · rw [e]
      exact (hS x r0 c1 hreach).2
    · exact ⟨y, _, newB' y b' (by omega) hb', by rw [e]; exact rdef b' r0 hd⟩
  · -- nDef
    intro x b r hx hb hr
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    have hr0 := vdef x b0 r hx.1 hb0 hr
    exact (hDf r (R.defs x b0 r hx.1 hb0 hr0)).2
  · -- nUniq
    intro r s s' hs0 hs0' hs hs'
    obtain ⟨o1, i1⟩ := s
    obtain ⟨o2, i2⟩ := s'
    have hs0 : g.bo ≤ o1 ∧ o1 < g'.bo := hs0
    have hs0' : g.bo ≤ o2 ∧ o2 < g'.bo := hs0'
    have raw : ∀ (o' : Nat) (i' : Option Nat), (g.bo ≤ o' ∧ o' < g'.bo) → GDefSite G' r (o', i') →
        ∃ b0, HoonMap.get g'.blocks o' = some b0 ∧ r ∈ blockDefs b0 ∧
          (match i' with
            | none => r ∈ b0.par
            | some i => ∃ op0, b0.body[i]? = some op0 ∧ aliasDst op0 = some r) := by
      intro o' i' ho' hsite
      cases i' with
      | none =>
        obtain ⟨b, hb, hp⟩ := hsite
        obtain ⟨b0, hb0, e⟩ := newB o' b ho' hb
        subst e
        have hp : r ∈ b0.par.map u := hp
        obtain ⟨d, hd, e⟩ := List.mem_map.1 hp
        rw [dfx o' b0 d ho'.1 hb0 (List.mem_append_left _ hd)] at e
        subst e
        exact ⟨b0, hb0, List.mem_append_left _ hd, hd⟩
      | some i =>
        obtain ⟨b, op, hb, hop, hd⟩ := hsite
        obtain ⟨b0, hb0, e⟩ := newB o' b ho' hb
        subst e
        have hop : (b0.body.map (renPole u))[i]? = some op := hop
        rw [List.getElem?_map] at hop
        cases hb1 : b0.body[i]? with
        | none => rw [hb1] at hop; cases hop
        | some op0 =>
          rw [hb1] at hop
          have e : renPole u op0 = op := Option.some.inj hop
          rw [← e, aliasDst_ren] at hd
          cases hd0 : aliasDst op0 with
          | none => rw [hd0] at hd; cases hd
          | some d =>
            rw [hd0] at hd
            have e' : u d = r := by simpa using hd
            have hmem : d ∈ blockDefs b0 :=
              List.mem_append_right _ (List.mem_filterMap.2 ⟨op0, List.mem_of_getElem? hb1, hd0⟩)
            rw [dfx o' b0 d ho'.1 hb0 hmem] at e'
            subst e'
            exact ⟨b0, hb0, hmem, op0, hb1, hd0⟩
    obtain ⟨b1, hb1, hm1, hk1⟩ := raw o1 i1 hs0 hs
    obtain ⟨b2, hb2, hm2, hk2⟩ := raw o2 i2 hs0' hs'
    have eo : o1 = o2 := R.ddis o1 b1 o2 b2 r hs0.1 hs0'.1 hb1 hb2 hm1 hm2
    subst eo
    rw [hb1] at hb2
    cases hb2
    have hnd : (b1.par ++ b1.body.filterMap aliasDst).Nodup := R.dnd o1 b1 hs0.1 hb1
    cases i1 with
    | none =>
      cases i2 with
      | none => rfl
      | some i =>
        obtain ⟨op0, hop, hd⟩ := hk2
        exact absurd rfl ((List.nodup_append.1 hnd).2.2 r hk1 r
          (List.mem_filterMap.2 ⟨op0, List.mem_of_getElem? hop, hd⟩))
    | some i =>
      obtain ⟨op0, hop, hd⟩ := hk1
      cases i2 with
      | none =>
        exact absurd rfl ((List.nodup_append.1 hnd).2.2 r hk2 r
          (List.mem_filterMap.2 ⟨op0, List.mem_of_getElem? hop, hd⟩))
      | some i' =>
        obtain ⟨op0', hop', hd'⟩ := hk2
        have := uniq_of_nodup b1.body (List.nodup_append.1 hnd).2.1 i i' op0 op0' r hop hop' hd hd'
        rw [this]
  · -- nPar
    intro z bz r hz hbz hr y b j hb hj
    obtain ⟨b0, hb0, e⟩ := newB z bz hz hbz
    subst e
    have hr : r ∈ b0.par.map u := hr
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hr
    rw [dfx z b0 d hz.1 hb0 (List.mem_append_left _ hd)] at e
    rw [← e]
    exact nPar z b0 d hz.1 hb0 hd y b j hb hj
  · -- nArg
    intro y b j r z bz hy hb hj hr hz _ hbz
    obtain ⟨b0, hb0, e⟩ := newB y b hy hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    obtain ⟨r0, hr0, e⟩ := argU j0 r hr
    rw [← e]
    exact nArg reachP y b0 j0 r0 z bz hy.1 hb0 hj0 hr0 hz hbz

#print axioms regExt

end Formalization.SkaModel.Total
