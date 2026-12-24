import lemmas.Total.GFree
import lemmas.Total.Reg
import lemmas.Total.SoftStepNoTry

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The local facts of the free path from a region of emitted blocks (track TOT, run twenty-four, task 1)

`freeExt_of_reg`: the fields of `FreeExt` (`GFree.lean`) that speak of the new blocks, from a `Reg` (`Reg.lean`)
of the blocks emitted, seen through a renaming `u` (the view reads proxies as their bases).  The registers
available at a new block `x` (`AvReg`): those available at `last` before the step that the ops `X` do not define,
and those defined by a new block above `x` whose scope reaches down to `x`.

What the caller owes: the fields of the old graph; `u` fixes the registers that the region defines and the new
ones; a source of the region is available at `last` and not of `X`; a source passed as an argument is an old
register and no parameter at or below the block of the call; every jump to the block of the call comes from a
block with every register of `X` defined at or above it, in scope.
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

/-- A read of a renamed block is the name of a read of the block (the renaming need not be one to one). -/
theorem readAt_renU (u : Nat → Nat) {b : Blob} {i r' : Nat} (h : ReadAt (renBlob u b) i r') :
    ∃ r, ReadAt b i r ∧ r' = u r := by
  rcases readAt_inv h with ⟨op', hop, hr⟩ | ⟨hi, hf⟩
  · have hop : (b.body.map (renPole u))[i]? = some op' := hop
    rw [List.getElem?_map] at hop
    cases hb : b.body[i]? with
    | none => rw [hb] at hop; cases hop
    | some op =>
      rw [hb] at hop
      have e : renPole u op = op' := Option.some.inj hop
      rw [← e] at hr
      obtain ⟨x, hx, e'⟩ := reads_ren u hr
      exact ⟨x, readAt_body hb hx, e'⟩
  · have hf : r' ∈ finRegs (renFin u b.fin) := hf
    rw [finRegs_ren] at hf
    obtain ⟨x, hx, e'⟩ := List.mem_map.1 hf
    have hi : i = (b.body.map (renPole u)).length := hi
    rw [List.length_map] at hi
    exact ⟨x, Or.inr ⟨hi, hx⟩, e'.symm⟩

/-- Ops that define distinct registers: no two of them define the same one. -/
theorem uniq_of_nodup : ∀ (l : List Pole), (l.filterMap aliasDst).Nodup →
    ∀ (i i' : Nat) (op op' : Pole) (r : Nat), l[i]? = some op → l[i']? = some op' → aliasDst op = some r →
      aliasDst op' = some r → i = i'
  | [], _, i, i', op, op', r, h1, _, _, _ => by simp at h1
  | a :: l, hn, i, i', op, op', r, h1, h2, h3, h4 => by
    have hn' : (l.filterMap aliasDst).Nodup := by
      cases hd : aliasDst a with
      | none => rw [List.filterMap_cons_none hd] at hn; exact hn
      | some d => rw [List.filterMap_cons_some hd] at hn; exact (List.nodup_cons.1 hn).2
    have hhead : ∀ (k : Nat) (q : Pole), l[k]? = some q → aliasDst q = some r → aliasDst a = some r → False := by
      intro k q hk hq ha
      rw [List.filterMap_cons_some ha] at hn
      exact (List.nodup_cons.1 hn).1 (List.mem_filterMap.2 ⟨q, List.mem_of_getElem? hk, hq⟩)
    cases i with
    | zero =>
      cases i' with
      | zero => rfl
      | succ k' =>
        have e1 : a = op := by simpa using h1
        have h2 : l[k']? = some op' := by simpa using h2
        exact (hhead k' op' h2 h4 (by rw [e1]; exact h3)).elim
    | succ k =>
      have h1 : l[k]? = some op := by simpa using h1
      cases i' with
      | zero =>
        have e2 : a = op' := by simpa using h2
        exact (hhead k op h1 h3 (by rw [e2]; exact h4)).elim
      | succ k' =>
        have h2 : l[k']? = some op' := by simpa using h2
        have := uniq_of_nodup l hn' k k' op op' r h1 h2 h3 h4
        omega

/-- **What is available at a new block** (see the head of the file). -/
def AvReg (G G' : BG) (l L0 : Nat) (lo : Nat → Nat) (X : List Pole) (x r : Nat) : Prop :=
  (avOf G 0 l r ∧ r ∉ X.filterMap aliasDst) ∨
    ∃ y b', x < y ∧ lo y ≤ x ∧ L0 ≤ y ∧ G' y = some b' ∧ r ∈ blockDefs b'

set_option maxHeartbeats 1600000 in
/-- **The local facts of the free path from a region.** -/
theorem freeExt_of_reg {G G' : BG} {h o l p L0 first : Nat} {body X bo : List Pole} {Xo Sx : Nat → Prop}
    {u : Nat → Nat} {B lo0 : Nat} {g g' : Comp.Gen TM} {lo : Nat → Nat} {T : Nat → Prop} {Src : Nat → Nat → Prop}
    {ASrc Dfs : Nat → Prop}
    (R : Reg B lo0 g g' lo T Src ASrc Dfs) (hL0 : g.bo = L0)
    (hnew : ∀ x, L0 ≤ x → G' x = (HoonMap.get g'.blocks x).map (renBlob u))
    (hh : G h = some ⟨[], body ++ X, Termin.hop ⟨[], o⟩⟩)
    (ho : G o = some ⟨[], bo, Termin.hop ⟨[], l⟩⟩)
    (hl : G l = some ⟨[], [], Termin.hop ⟨[], p⟩⟩)
    (predO : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = o → x = h)
    (predL : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there = l → x = o)
    (ne : h ≠ o ∧ h ≠ l ∧ o ≠ l ∧ o ≠ 0 ∧ l ≠ 0)
    (lt : h < L0 ∧ o < L0 ∧ l < L0 ∧ p < L0 ∧ 0 < L0)
    (fresh : ∀ x, L0 ≤ x → G x = none)
    (closed : ∀ x b j, G x = some b → j ∈ getJmps b.fin → j.there < L0)
    (old : ∀ x, x < L0 → x ≠ h → x ≠ l → G' x = G x)
    (hh' : G' h = some ⟨[], body, Termin.hop ⟨[], o⟩⟩)
    (hl' : G' l = some ⟨[], [], Termin.hop ⟨[], first⟩⟩)
    (xoC : ∀ x b j, Xo x → G x = some b → j ∈ getJmps b.fin → Xo j.there)
    (xoN : ∀ x, Xo x → x < L0 ∧ x ≠ h ∧ x ≠ o ∧ x ≠ l)
    (xoP : ∀ x, Xo x → GFrom G p x)
    (xoR : ∀ x b i r, Xo x → G x = some b → ReadAt b i r → ¬ Sx r)
    (oR : ∀ i r, ReadAt ⟨[], bo, Termin.hop ⟨[], l⟩⟩ i r → r ∉ X.filterMap aliasDst)
    (hfirst : first + 1 = g'.bo) (hfL : L0 ≤ first)
    (hT : ∀ t, T t → L0 ≤ t ∨ t = p ∨ Xo t)
    (hDf : ∀ r, Dfs r → u r = r ∧ (r ∈ X.filterMap aliasDst ∨ (¬ GDefd G r ∧ ¬ GRead G r)))
    (hB : ∀ r, B ≤ r → u r = r)
    (hXa : ∀ r ∈ X.filterMap aliasDst, ∀ y b j, G y = some b → j ∈ getJmps b.fin → some r ∉ j.args)
    (hS : ∀ x r, Src x r → GFrom G 0 l → avOf G 0 l (u r) ∧ u r ∉ X.filterMap aliasDst)
    (hA : ∀ r, ASrc r → u r < B ∧ ∀ z bz, GFrom G p z → G z = some bz → u r ∉ bz.par)
    (hXB : ∀ r ∈ X.filterMap aliasDst, r < B)
    (hP : ∀ x b j, L0 ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → j.there = p →
      ∀ r ∈ X.filterMap aliasDst,
        ∃ y b', x ≤ y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b')
    (hXj : ∀ x b j, L0 ≤ x → G' x = some b → j ∈ getJmps b.fin → Xo j.there → GFrom G 0 l →
      ∀ r, avOf G 0 j.there r → ¬ Sx r → (avOf G 0 l r ∧ r ∉ X.filterMap aliasDst) ∨ r ∈ blockDefs b)
    (hdK : ∀ r ∈ X.filterMap aliasDst,
      ∃ y b', L0 ≤ y ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b') :
    FreeExt G G' h o l p L0 first body X bo Xo Sx (AvReg G G' l L0 lo X) := by
  have newB : ∀ x b, L0 ≤ x → G' x = some b → ∃ b0, HoonMap.get g'.blocks x = some b0 ∧ b = renBlob u b0 := by
    intro x b hx hb
    rw [hnew x hx] at hb
    cases hg : HoonMap.get g'.blocks x with
    | none => rw [hg] at hb; cases hb
    | some b0 => rw [hg] at hb; exact ⟨b0, rfl, (Option.some.inj hb).symm⟩
  have newB' : ∀ x b0, L0 ≤ x → HoonMap.get g'.blocks x = some b0 → G' x = some (renBlob u b0) := by
    intro x b0 hx hb
    rw [hnew x hx, hb]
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
  have dfx : ∀ x b0 d, L0 ≤ x → HoonMap.get g'.blocks x = some b0 → d ∈ blockDefs b0 → u d = d :=
    fun x b0 d hx hb hd => (hDf d (R.defs x b0 d (by omega) hb hd)).1
  have vdef : ∀ x b0 r, L0 ≤ x → HoonMap.get g'.blocks x = some b0 → r ∈ blockDefs (renBlob u b0) →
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
  have keepD : ∀ o' b' r, G o' = some b' → r ∈ blockDefs b' → r ∉ X.filterMap aliasDst → GDefd G' r := by
    intro o' b' r hb hd hn
    have ho' : o' < L0 := by
      refine Nat.lt_of_not_le fun hc => ?_
      rw [fresh o' hc] at hb
      cases hb
    by_cases c1 : o' = h
    · rw [c1, hh] at hb
      cases hb
      have hd : r ∈ ([] : List Nat) ++ (body ++ X).filterMap aliasDst := hd
      rw [List.nil_append, List.filterMap_append] at hd
      rcases List.mem_append.1 hd with c | c
      · exact ⟨h, _, hh', by show r ∈ ([] : List Nat) ++ body.filterMap aliasDst; simpa using c⟩
      · exact absurd c hn
    · by_cases c2 : o' = l
      · rw [c2, hl] at hb
        cases hb
        have hd : r ∈ ([] : List Nat) ++ ([] : List Pole).filterMap aliasDst := hd
        simp at hd
      · exact ⟨o', b', by rw [old o' ho' c1 c2]; exact hb, hd⟩
  have newRead : ∀ x b0 i r, L0 ≤ x → HoonMap.get g'.blocks x = some b0 → ReadAt (renBlob u b0) i r →
      ∃ r0, r = u r0 ∧ (r0 ∈ b0.par ∨ r0 ∈ (b0.body.take i).filterMap aliasDst ∨ Src x r0 ∨
        ∃ y b', x < y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r0 ∈ blockDefs b') := by
    intro x b0 i r hx hb hr
    obtain ⟨r0, hr0, e⟩ := readAt_renU u hr
    exact ⟨r0, e, R.read x b0 i r0 (by omega) hb hr0⟩
  refine ⟨hh, ho, hl, predO, predL, ne, lt, fresh, closed, old, hh', hl', hfL, xoC, xoN, xoP, xoR, oR,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- nJ
    intro x b j hx hb hj
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    exact hT _ (R.jmp x b0 j0 (by omega) hb0 hj0).2.1
  · -- nFirst
    intro r hr
    rcases hr with c | ⟨y, b', hy, _, hy0, hb', _⟩
    · exact c
    · obtain ⟨b0, hb0, _⟩ := newB y b' hy0 hb'
      have := R.lab y b0 hb0
      omega
  · -- nE
    intro x b j hx hb hj hjn r hr
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    obtain ⟨j1, _, j3⟩ := R.jmp x b0 j0 (by omega) hb0 hj0
    have hjn : L0 ≤ j0.there := hjn
    rcases hr with c | ⟨y, b', hy, hlo, hy0, hb', hd⟩
    · exact Or.inl (Or.inl c)
    · have hy : j0.there < y := hy
      have hlo : lo y ≤ j0.there := hlo
      rcases Nat.lt_trichotomy y x with c | c | c
      · have := j3 y (by omega) hy c
        omega
      · subst c
        rw [hb] at hb'
        cases hb'
        exact Or.inr hd
      · exact Or.inl (Or.inr ⟨y, b', c, by omega, hy0, hb', hd⟩)
  · -- nP
    intro x b j hx hb hj hjp hreach r hr
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    by_cases c : r ∈ X.filterMap aliasDst
    · obtain ⟨y, b', hxy, hlo, hb', hd⟩ := hP x b0 j0 hx hb0 hj0 hjp r c
      have hur : u r = r := dfx y b' r (by omega) hb' hd
      rcases Nat.eq_or_lt_of_le hxy with c' | c'
      · subst c'
        rw [hb0] at hb'
        cases hb'
        right
        rw [← hur]
        exact rdef b0 r hd
      · left; right
        refine ⟨y, renBlob u b', c', hlo, by omega, newB' y b' (by omega) hb', ?_⟩
        rw [← hur]
        exact rdef b' r hd
    · exact Or.inl (Or.inl ⟨hr, c⟩)
  · -- nX
    intro x b j hx hb hj hjx hreach r hr hs
    exact (hXj x b j hx hb hj hjx hreach r hr hs).imp_left Or.inl
  · -- nR
    intro x b i r hx hb hreach hr _
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨r0, e, c | c | c | ⟨y, b', hy, hlo, hb', hd⟩⟩ := newRead x b0 i r hx hb0 hr
    · exact Or.inl (List.mem_map.2 ⟨r0, c, e.symm⟩)
    · right; left
      show r ∈ ((b0.body.map (renPole u)).take i).filterMap aliasDst
      rw [← List.map_take, defs_ren]
      exact List.mem_map.2 ⟨r0, c, e.symm⟩
    · right; right; left
      rw [e]
      exact hS x r0 c hreach
    · right; right; right
      refine ⟨y, renBlob u b', hy, hlo, by omega, newB' y b' (by omega) hb', ?_⟩
      rw [e]
      exact rdef b' r0 hd
  · -- nRd
    intro x b i r hx hb hreach hr
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    obtain ⟨r0, e, c | c | c | ⟨y, b', hy, hlo, hb', hd⟩⟩ := newRead x b0 i r hx hb0 hr
    · exact ⟨x, _, hb, by rw [e]; exact rdef b0 r0 (List.mem_append_left _ c)⟩
    · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
      exact ⟨x, _, hb, by
        rw [e]
        exact rdef b0 r0 (List.mem_append_right _ (List.mem_filterMap.2 ⟨op, List.mem_of_mem_take hop, hd⟩))⟩
    · obtain ⟨hav, hnx⟩ := hS x r0 c hreach
      obtain ⟨o', b', _, hb', hd⟩ := avOf_def hreach hav
      rw [e]
      exact keepD o' b' _ hb' hd hnx
    · exact ⟨y, _, newB' y b' (by omega) hb', by rw [e]; exact rdef b' r0 hd⟩
  · -- defsKeep
    intro r hr
    obtain ⟨y, b', hy, hb', hd⟩ := hdK r hr
    refine ⟨y, _, newB' y b' hy hb', ?_⟩
    rw [← dfx y b' r hy hb' hd]
    exact rdef b' r hd
  · -- nDef
    intro x b r hx hb hr
    obtain ⟨b0, hb0, e⟩ := newB x b hx hb
    subst e
    have hr0 := vdef x b0 r hx hb0 hr
    exact (hDf r (R.defs x b0 r (by omega) hb0 hr0)).2
  · -- nUniq
    intro r s s' hs0 hs0' hs hs'
    obtain ⟨o1, i1⟩ := s
    obtain ⟨o2, i2⟩ := s'
    have hs0 : L0 ≤ o1 := hs0
    have hs0' : L0 ≤ o2 := hs0'
    -- a site of the view is a site of the block emitted
    have raw : ∀ (o' : Nat) (i' : Option Nat), L0 ≤ o' → GDefSite G' r (o', i') →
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
        rw [dfx o' b0 d ho' hb0 (List.mem_append_left _ hd)] at e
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
            rw [dfx o' b0 d ho' hb0 hmem] at e'
            subst e'
            exact ⟨b0, hb0, hmem, op0, hb1, hd0⟩
    obtain ⟨b1, hb1, hm1, hk1⟩ := raw o1 i1 hs0 hs
    obtain ⟨b2, hb2, hm2, hk2⟩ := raw o2 i2 hs0' hs'
    have eo : o1 = o2 := R.ddis o1 b1 o2 b2 r (by omega) (by omega) hb1 hb2 hm1 hm2
    subst eo
    rw [hb1] at hb2
    cases hb2
    have hnd : (b1.par ++ b1.body.filterMap aliasDst).Nodup := R.dnd o1 b1 (by omega) hb1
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
    have hBd := R.par z b0 d (by omega) hb0 hd
    rw [hB d hBd] at e
    rw [← e]
    rcases (hDf d (R.defs z b0 d (by omega) hb0 (List.mem_append_left _ hd))).2 with c | c
    · exact hXa d c y b j hb hj
    · exact fun hm => c.2 ⟨y, b, b.body.length, hb, Or.inr ⟨rfl, finRegs_of_arg hj hm⟩⟩
  · -- nArgN
    intro y b j r z bz hy hb hj hr hz hbz hpar
    obtain ⟨b0, hb0, e⟩ := newB y b hy hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    obtain ⟨r0, hr0, e⟩ := argU j0 r hr
    obtain ⟨bz0, hbz0, e'⟩ := newB z bz hz hbz
    subst e'
    have hpar : r ∈ bz0.par.map u := hpar
    obtain ⟨d, hd, e''⟩ := List.mem_map.1 hpar
    have hBd := R.par z bz0 d (by omega) hbz0 hd
    rw [hB d hBd] at e''
    rcases R.arg y b0 j0 r0 (by omega) hb0 hj0 hr0 with c | ⟨c0, y', b', hy', hb', hd'⟩
    · have := (hA r0 c).1
      omega
    · rw [hB r0 c0] at e
      have e3 : d = r0 := by omega
      subst e3
      have hm' : d ∈ blockDefs b' := List.mem_append_right _ hd'
      have ez : z = y' := R.ddis z bz0 y' b' d (by omega) hy' hbz0 hb' (List.mem_append_left _ hd) hm'
      subst ez
      rw [hbz0] at hb'
      cases hb'
      have hnd : (bz0.par ++ bz0.body.filterMap aliasDst).Nodup := R.dnd z bz0 (by omega) hbz0
      exact absurd rfl ((List.nodup_append.1 hnd).2.2 d hd d hd')
  · -- nArgO
    intro y b j r z bz hy hb hj hr hz hbz hpar
    obtain ⟨b0, hb0, e⟩ := newB y b hy hb
    subst e
    obtain ⟨j0, hj0, e⟩ := newJ b0 j hj
    subst e
    obtain ⟨r0, hr0, e⟩ := argU j0 r hr
    rcases R.arg y b0 j0 r0 (by omega) hb0 hj0 hr0 with c | ⟨c0, y', b', hy', hb', hd'⟩
    · rw [← e] at hpar
      exact (hA r0 c).2 z bz hz hbz hpar
    · rw [hB r0 c0] at e
      rcases (hDf r0 (R.defs y' b' r0 hy' hb' (List.mem_append_right _ hd'))).2 with c | c
      · have := hXB r0 c
        omega
      · exact c.1 ⟨z, bz, hbz, List.mem_append_left _ (by rw [e]; exact hpar)⟩

#print axioms freeExt_of_reg

end Formalization.SkaModel.Total
