import lemmas.Total.GFreeReg
import lemmas.Total.FinishMid

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `MidN` behind the free path of one `softEmit` (track TOT, run twenty-four, task 1)

`free_mid`: the clauses of `MidN` (`FinishMid.lean`) for the state `g'` behind the free path, from

* `MidN` of the state `gB` in front of the blocks of the free path (the head block `h` owes the ops `X` of the
  tries in its view: `preB h`),
* the local facts `FreeExt` of the two views (`GFree.lean`; `gInv_free` gives the clause `view`),
* the run `Reg` of the new blocks (`Reg.lean`), from the label `L0` up, and what ties the three states: `g'`
  has the blocks of `gB` below `L0` but `last`, which hops to `first`, and the new blocks of `g6` from `L0` up.

The view behind the step owes nothing at the head block (`pre' h = []`) and what `preB` owes elsewhere.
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

/-- The view at a label that is not 0. -/
theorem midView_ne0 {g : Comp.Gen TM} {o : Nat} {giv : List Nat} {pre : Nat → List Pole} {k : Nat} (hk : k ≠ 0) :
    midView g o giv pre k = (HoonMap.get g.blocks k).map fun b =>
      ⟨b.par.map (unproxy g.cond), (b.body ++ pre k).map (renPole (unproxy g.cond)),
        renFin (unproxy g.cond) b.fin⟩ := by
  unfold midView
  rw [if_neg hk]

set_option maxHeartbeats 1600000 in
/-- **`MidN` behind the free path** (see the head of the file). -/
theorem free_mid {gB gR g6 g' : Comp.Gen TM} {ent : Nat} {giv : List Nat} {preB pre' : Nat → List Pole}
    {h o l p L0 first : Nat} {body X bo : List Pole} {Xo Sx : Nat → Prop} {A2 : Nat → Nat → Prop}
    {B lo0 : Nat} {lo : Nat → Nat} {T : Nat → Prop} {Src : Nat → Nat → Prop} {ASrc Dfs : Nat → Prop}
    (hMB : MidN gB ent giv preB)
    (F : FreeExt (midView gB ent giv preB) (midView g' ent giv pre') h o l p L0 first body X bo Xo Sx A2)
    (R : Reg B lo0 gR g6 lo T Src ASrc Dfs) (hL0 : gR.bo = L0)
    (hpre' : ∀ k, pre' k = if k = h then [] else preB k)
    (hpreL : ∀ k, L0 ≤ k → preB k = [])
    (hcond : g'.cond = gB.cond) (hre : gB.re ≤ g'.re) (hre6 : g6.re ≤ g'.re) (hdrop : g'.drop = false)
    (hlab : ∀ x b, HoonMap.get gB.blocks x = some b → x < L0)
    (hclosed : ∀ x b j, HoonMap.get gB.blocks x = some b → j ∈ getJmps b.fin → j.there < L0)
    (hlB : ∀ bl, HoonMap.get gB.blocks l = some bl → bl.par = [])
    (hlow : ∀ x, x < L0 → x ≠ l → HoonMap.get g'.blocks x = HoonMap.get gB.blocks x)
    (hl' : HoonMap.get g'.blocks l = some ⟨[], [], Termin.hop (jmp0 first)⟩)
    (hnew : ∀ x, L0 ≤ x → HoonMap.get g'.blocks x = HoonMap.get g6.blocks x)
    (hfp : ∀ b, HoonMap.get g6.blocks first = some b → b.par = [])
    (hfL : L0 ≤ first)
    (harT : ∀ x b j b2, L0 ≤ x → HoonMap.get g6.blocks x = some b → j ∈ getJmps b.fin →
      HoonMap.get g'.blocks j.there = some b2 → HoonMap.get g6.blocks j.there = some b2)
    (hDfc : ∀ r, Dfs r → HoonMap.get gB.cond r = none ∧ r ∉ giv)
    (hBc : ∀ r, B ≤ r → HoonMap.get gB.cond r = none)
    (hpd : ∀ k' d, d ∈ (preB k').filterMap aliasDst → d < B)
    (hAa : ∀ r, ASrc r → ∀ k', unproxy gB.cond r ∉ (preB k').filterMap aliasDst)
    (hpreU : ∀ k op r, op ∈ preB k → r ∈ aliasReads (renPole (unproxy gB.cond) op) → r < B) :
    MidN g' ent giv pre' := by
  subst hL0
  -- a block behind the step: a new one, `last`, or an old one
  have hcase : ∀ k b, HoonMap.get g'.blocks k = some b →
      (gR.bo ≤ k ∧ HoonMap.get g6.blocks k = some b) ∨
      (k = l ∧ b = ⟨[], [], Termin.hop (jmp0 first)⟩) ∨
      (k < gR.bo ∧ k ≠ l ∧ HoonMap.get gB.blocks k = some b) := by
    intro k b hb
    by_cases hk : gR.bo ≤ k
    · exact Or.inl ⟨hk, by rw [← hnew k hk]; exact hb⟩
    · by_cases hkl : k = l
      · subst hkl
        rw [hl'] at hb
        exact Or.inr (Or.inl ⟨rfl, (Option.some.inj hb).symm⟩)
      · exact Or.inr (Or.inr ⟨by omega, hkl, by rw [← hlow k (by omega) hkl]; exact hb⟩)
  have hsub : ∀ k' d, d ∈ (pre' k').filterMap aliasDst → d ∈ (preB k').filterMap aliasDst := by
    intro k' d hd
    rw [hpre'] at hd
    by_cases c : k' = h
    · rw [if_pos c] at hd
      exact absurd hd List.not_mem_nil
    · rw [if_neg c] at hd
      exact hd
  have hsubO : ∀ k op, op ∈ pre' k → op ∈ preB k ∧ k ≠ h := by
    intro k op hop
    rw [hpre'] at hop
    by_cases c : k = h
    · rw [if_pos c] at hop
      exact absurd hop List.not_mem_nil
    · rw [if_neg c] at hop
      exact ⟨hop, c⟩
  have hdsub : ∀ (b : Blob) (r : Nat), r ∈ blockDefs b → r ∈ b.par ++ (b.body.flatMap poleRegs ++ finRegs b.fin) := by
    intro b r hr
    have hr : r ∈ b.par ++ b.body.filterMap aliasDst := hr
    rcases List.mem_append.1 hr with c | c
    · exact List.mem_append_left _ c
    · obtain ⟨op, hop, hd⟩ := List.mem_filterMap.1 c
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨op, hop, aliasDst_regs hd⟩))
  have hlastD : ∀ r, r ∉ blockDefs (Blob.mk [] [] (Termin.hop (jmp0 first))) := by
    intro r hr
    have hr : r ∈ ([] : List Nat) ++ ([] : List Pole).filterMap aliasDst := hr
    simp at hr
  refine ⟨?_, ?_, ?_, ⟨?_, ?_⟩, ⟨hMB.given.1, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, hdrop, ?_, ?_, gInv_free F hMB.view, ?_, ?_⟩
  · -- par
    intro k b hb
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · have hnd := R.dnd k b hk hb6
      have hnd : (b.par ++ b.body.filterMap aliasDst).Nodup := hnd
      exact (List.nodup_append.1 hnd).1
    · rw [hbe]
      exact List.nodup_nil
    · exact hMB.par k b hbB
  · -- two
    intro k b j hb htw hj
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · exact R.two k b j hk hb6 htw hj
    · rw [hbe] at htw
      simp [twoWay] at htw
    · exact hMB.two k b j hbB htw hj
  · -- arity
    intro k b j b2 hb hj hb2
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · exact R.arity k b j b2 hk hb6 hj (harT k b j b2 hk hb6 hj hb2)
    · rw [hbe] at hj
      have := hop_jmp hj
      subst this
      have hb2' : HoonMap.get g6.blocks first = some b2 := by rw [← hnew first hfL]; exact hb2
      rw [hfp b2 hb2']
      rfl
    · have hlt := hclosed k b j hbB hj
      by_cases htl : j.there = l
      · rw [htl, hl'] at hb2
        cases hb2
        cases hbl : HoonMap.get gB.blocks l with
        | none =>
          -- the view has a block at `last`
          have h1 := F.hl
          rw [midView_ne0 F.ne.2.2.2.2, hbl] at h1
          cases h1
        | some bl =>
          have := hMB.arity k b j bl hbB hj (by rw [htl]; exact hbl)
          rw [this, hlB bl hbl]
      · exact hMB.arity k b j b2 hbB hj (by rw [← hlow j.there hlt htl]; exact hb2)
  · -- proxy, the definitions
    intro k b hb r hr
    rw [hcond]
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · exact (hDfc r (R.defs k b r hk hb6 hr)).1
    · rw [hbe] at hr
      exact absurd hr (hlastD r)
    · exact hMB.proxy.1 k b hbB r hr
  · -- proxy, the bases
    intro k e he
    rw [hcond] at he ⊢
    exact hMB.proxy.2 k e he
  · -- given, below re-gen
    intro r hr
    have := hMB.given.2.1 r hr
    exact ⟨by rw [hcond]; exact this.1, by omega⟩
  · -- given, no block defines one
    intro r hr k b hb hd
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · exact (hDfc r (R.defs k b r hk hb6 hd)).2 hr
    · rw [hbe] at hd
      exact hlastD r hd
    · exact hMB.given.2.2 r hr k b hbB hd
  · -- ent
    obtain ⟨b, hb, hp⟩ := hMB.ent
    by_cases c : ent = l
    · exact ⟨_, by rw [c]; exact hl', rfl⟩
    · exact ⟨b, by rw [hlow ent (hlab ent b hb) c]; exact hb, hp⟩
  · -- regs, the definitions
    intro k b hb x hx
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · have hx' : x ∈ b.par ++ (b.body.flatMap poleRegs ++ finRegs b.fin) := by
        rcases List.mem_append.1 hx with c | c
        · exact List.mem_append_left _ c
        · exact hdsub b x c
      have := R.regs k b hk hb6 x hx'
      omega
    · rw [hbe] at hx
      rcases List.mem_append.1 hx with c | c
      · cases c
      · exact absurd c (hlastD x)
    · have := hMB.regs.1 k b hbB x hx
      omega
  · -- regs, the registers named
    intro k b hb x hx
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · have := R.regs k b hk hb6 x (List.mem_append_right _ hx)
      omega
    · rw [hbe] at hx
      simp [finRegs, jmp0, jmpRegs] at hx
    · have := hMB.regs.2.1 k b hbB x hx
      omega
  · -- regs, cond
    intro k e he
    rw [hcond] at he
    have := hMB.regs.2.2 k e he
    exact ⟨by omega, by omega⟩
  · -- args
    intro k b j r hb hj hr k' hm
    rw [hcond] at hm
    have hm := hsub k' _ hm
    rcases hcase k b hb with ⟨hk, hb6⟩ | ⟨_, hbe⟩ | ⟨_, _, hbB⟩
    · rcases R.arg k b j r hk hb6 hj hr with c | c
      · exact hAa r c k' hm
      · rw [unproxy_fix (hBc r c.1)] at hm
        have := hpd k' r hm
        omega
    · rw [hbe] at hj
      have := hop_jmp hj
      subst this
      simp [jmp0] at hr
    · exact hMB.args k b j r hbB hj hr k' hm
  · -- gpre
    intro r hr k hm
    exact hMB.gpre r hr k (hsub k r hm)
  · -- psrc
    intro k op r z bz hop hr hf hz
    obtain ⟨hopB, hkh⟩ := hsubO k op hop
    rw [hcond] at hr
    have hkL : k < gR.bo := by
      refine Nat.lt_of_not_le fun c => ?_
      rw [hpreL k c] at hopB
      exact absurd hopB List.not_mem_nil
    by_cases hzL : z < gR.bo
    · by_cases hzh : z = h
      · rw [hzh, F.hh'] at hz
        cases hz
        exact List.not_mem_nil
      · by_cases hzl : z = l
        · rw [hzl, F.hl'] at hz
          cases hz
          exact List.not_mem_nil
        · rw [F.old z hzL hzh hzl] at hz
          exact hMB.psrc k op r z bz hopB hr ((F.reach hf).1 hkL hzL) hz
    · have hzL : gR.bo ≤ z := by omega
      have h0 : z ≠ 0 := by have := F.lt.2.2.2.2; omega
      rw [midView_ne0 h0, hnew z hzL] at hz
      cases hb0 : HoonMap.get g6.blocks z with
      | none => rw [hb0] at hz; cases hz
      | some b0 =>
        rw [hb0] at hz
        cases hz
        intro hm
        obtain ⟨r', hr', e'⟩ := List.mem_map.1 hm
        have hB' := R.par z b0 r' hzL hb0 hr'
        rw [hcond, unproxy_fix (hBc r' hB')] at e'
        have := hpreU k op r hopB hr
        omega
  · -- rsrc
    intro k k' op r hop hr hm
    rw [hcond] at hm
    exact hMB.rsrc k k' op r (hsubO k op hop).1 hr (hsub k' _ hm)

#print axioms free_mid

end Formalization.SkaModel.Total
