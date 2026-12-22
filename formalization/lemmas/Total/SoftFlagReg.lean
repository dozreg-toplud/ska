import lemmas.Total.SoftChainReg
import lemmas.Total.MeanOpen
import lemmas.RunS.RunLaxOrd

/-!
# The chain of the flag path as a region (track TOT, run twenty-five, task 1)

`flag` of `+soft-emit` (Hoon 5361; `softFlag`, `softFlagLoop`, `softTry`) puts the tries in front of the bond.
For each try, against the direction of the jumps: a merge block whose parameters are the registers of the need
of the try and its flag, a block `good` that passes the registers `tem` that the try filled and the flag so far,
a block `bad` that passes zeros and the flag 1, and the blocks of `+mono-try-call` that fill `tem` from the
source and leave to `bad` at an atom.

* `softTry_reg`: the blocks of one try are a `Reg` (`Reg.lean`) with `B = 0` (the parameters of the merge block
  are old registers).  The registers `tem` are defined by the blocks of `+mono-try-call` and read by `good`, which
  is in the scope of none of them (the block `bad` lies between): they are sources of `good` in the region (`Tm`),
  and the last clause says that they are defined on the one way into `good`.
* `softFlagLoop_reg`: the loop over the tries.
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

/-- A region behind a step that only moves `re-gen`. -/
theorem Reg.re_left {B lo0 : Nat} {g0 g1 g2 : Comp.Gen TM} {lo : Nat → Nat} {T : Nat → Prop}
    {Src : Nat → Nat → Prop} {ASrc Dfs : Nat → Prop} (h : Reg B lo0 g1 g2 lo T Src ASrc Dfs)
    (e : g1 = { g0 with re := g1.re }) (hle : g0.re ≤ g1.re) : Reg B lo0 g0 g2 lo T Src ASrc Dfs := by
  have hb : g1.bo = g0.bo := by have := congrArg Comp.Gen.bo e; exact this
  have hk : g1.blocks = g0.blocks := by have := congrArg Comp.Gen.blocks e; exact this
  have hc : g1.cond = g0.cond := by have := congrArg Comp.Gen.cond e; exact this
  have hd : g1.drop = g0.drop := by have := congrArg Comp.Gen.drop e; exact this
  have hbo := h.bo
  have hre := h.re
  refine ⟨fun x hx => ?_, by omega, by omega, h.cond.trans hc, h.drop.trans hd, h.lab, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [h.keep x (by omega), hk]
  · intro x b j hx hb' hj
    obtain ⟨p1, p2, p3⟩ := h.jmp x b j (by omega) hb' hj
    exact ⟨p1, p2, fun y hy => p3 y (by omega)⟩
  · intro y hy hy'
    exact h.lob y (by omega) hy'
  · intro x b i r hx
    exact h.read x b i r (by omega)
  · intro x b r hx
    exact h.defs x b r (by omega)
  · intro x b hx
    exact h.dnd x b (by omega)
  · intro x b x' b' r hx hx'
    exact h.ddis x b x' b' r (by omega) (by omega)
  · intro x b r hx
    exact h.par x b r (by omega)
  · intro x b j r hx hb' hj hr
    rcases h.arg x b j r (by omega) hb' hj hr with c | ⟨c0, y, b', hy, c1, c2⟩
    · exact Or.inl c
    · exact Or.inr ⟨c0, y, b', by omega, c1, c2⟩
  · intro x b j b2 hx
    exact h.arity x b j b2 (by omega)
  · intro x b j hx
    exact h.two x b j (by omega)
  · intro x b hx
    exact h.regs x b (by omega)

theorem hop_args_regs {args : List (Option Nat)} {t r : Nat} (h : r ∈ finRegs (Termin.hop ⟨args, t⟩)) :
    some r ∈ args := by
  have h : r ∈ args.filterMap id := h
  obtain ⟨a, ha, e⟩ := List.mem_filterMap.1 h
  have e : a = some r := e
  rw [← e]
  exact ha

theorem mem_args_snoc {l : List Nat} {p r : Nat} (h : some r ∈ l.map some ++ [some p]) : r ∈ l ∨ r = p := by
  rcases List.mem_append.1 h with c | c
  · obtain ⟨a, ha, e⟩ := List.mem_map.1 c
    exact Or.inl (by rw [← Option.some.inj e]; exact ha)
  · exact Or.inr (Option.some.inj (List.mem_singleton.1 c))

theorem mem_args_const {l : List Nat} {z p r : Nat} (h : some r ∈ l.map (fun _ => some z) ++ [some p]) :
    r = z ∨ r = p := by
  rcases List.mem_append.1 h with c | c
  · obtain ⟨a, _, e⟩ := List.mem_map.1 c
    exact Or.inl (Option.some.inj e).symm
  · exact Or.inr (Option.some.inj (List.mem_singleton.1 c))

/-- A need of the shape of a pair is a pair. -/
theorem pair_of_ord {a : Need} {h t : Need} (e : needToOrd a = needToOrd (Need.pair h t)) : a ≠ Need.none := by
  intro c
  subst c
  cases e

set_option maxHeartbeats 6400000 in
/-- **The blocks of one try of the flag path** (see the head of the file). -/
theorem softTry_reg {lo0 K : Nat} {src : Nat} {ned : Need} {pre fl nxt n : Nat} {g g' : Comp.Gen TM}
    (hrun : (softTry src ned pre fl nxt : CM TM Nat) g = some (n, g')) (hd : g.drop = false) (hl : Lab g)
    (hnx : nxt < g.bo) (hlo : lo0 ≤ g.bo)
    (hnd : (flattenNeed ned).Nodup) (hK : ∀ x ∈ flattenNeed ned, x < K) (hKg : K ≤ g.re)
    (hfl : K ≤ fl ∧ fl < g.re) (hpre : pre < g.re) (hsrc : src < g.re)
    (hpair : ∃ h t, ned = Need.pair h t)
    (hnp : ∀ b2, HoonMap.get g.blocks nxt = some b2 → b2.par = []) :
    n + 1 = g'.bo ∧ g.bo + 3 < g'.bo ∧ g.re ≤ g'.re ∧ (∀ b, HoonMap.get g'.blocks n = some b → b.par = []) ∧
    HoonMap.get g'.blocks g.bo = some ⟨flattenNeed ned ++ [fl], [], Termin.hop (jmp0 nxt)⟩ ∧
    ∃ (lo : Nat → Nat) (Tm : Nat → Nat → Prop),
      Reg 0 lo0 g g' lo (fun t => t = nxt ∨ g.bo ≤ t) (fun x r => r = src ∨ r = pre ∨ Tm x r) (fun r => r = pre)
        (fun r => r ∈ flattenNeed ned ∨ r = fl ∨ (g.re ≤ r ∧ r < g'.re)) ∧
      lo g.bo = lo0 ∧
      (∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ b.par → x = g.bo) ∧
      (∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ b.body.filterMap aliasDst →
        g.re ≤ r ∧ r < g'.re) ∧
      (∀ x b j, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → j.there < g.bo →
        x = g.bo ∧ j.there = nxt) ∧
      (∀ x b j r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → some r ∈ j.args →
        (g.re ≤ r ∧ r < g'.re) ∨ r = pre) ∧
      (∀ x r, Tm x r → g.bo ≤ x ∧ x + 1 < g'.bo ∧ g.re ≤ r ∧ r < g'.re) ∧
      (∀ x b j r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → Tm j.there r →
        r ∈ blockDefs b ∨ ∃ y b', x < y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b') := by
  unfold softTry at hrun
  obtain ⟨merge, g1, h1, hrun⟩ := bindC_some hrun
  obtain ⟨em, e1⟩ := emitC_at hd h1
  subst em
  obtain ⟨tem, g2, h2, hrun⟩ := bindC_some hrun
  obtain ⟨e2, hre2, tnd, trng, tord, _⟩ := alloc_sem _ _ _ _ h2
  obtain ⟨good, g3, h3, hrun⟩ := bindC_some hrun
  have hd1 : g1.drop = false := by rw [e1]; exact hd
  have hb1 : g1.bo = g.bo + 1 := by rw [e1]
  have hr1 : g1.re = g.re := by rw [e1]
  have hd2 : g2.drop = false := by have := congrArg Comp.Gen.drop e2; exact this.trans hd1
  have hb2 : g2.bo = g.bo + 1 := by have := congrArg Comp.Gen.bo e2; exact this.trans hb1
  have hk2 : g2.blocks = g1.blocks := by have := congrArg Comp.Gen.blocks e2; exact this
  obtain ⟨eg, e3⟩ := emitC_at hd2 h3
  have eg' : good = g.bo + 1 := eg.trans hb2
  subst eg'
  obtain ⟨zer, g4, h4, hrun⟩ := bindC_some hrun
  have e4 : some (g3.re, { g3 with re := g3.re + 1 }) = some (zer, g4) := h4
  cases e4
  obtain ⟨one, g5', h5, hrun⟩ := bindC_some hrun
  have e5 : some (g3.re + 1, { g3 with re := g3.re + 1 + 1 }) = some (one, g5') := h5
  cases e5
  obtain ⟨g5, hg5⟩ : ∃ g5 : Comp.Gen TM, g5 = { g3 with re := g3.re + 1 + 1 } := ⟨_, rfl⟩
  rw [← hg5] at hrun
  obtain ⟨bad, g6, h6, hrun⟩ := bindC_some hrun
  have hd3 : g3.drop = false := by rw [e3]; exact hd2
  have hb3 : g3.bo = g.bo + 2 := by rw [e3]; show g2.bo + 1 = _; omega
  have hr3 : g3.re = g2.re := by rw [e3]
  have hd5 : g5.drop = false := by rw [hg5]; exact hd3
  have hb5 : g5.bo = g.bo + 2 := by rw [hg5]; exact hb3
  have hr5 : g5.re = g2.re + 2 := by rw [hg5]; show g3.re + 1 + 1 = _; omega
  have hk5 : g5.blocks = g3.blocks := by rw [hg5]
  obtain ⟨eb, e6⟩ := emitC_at hd5 h6
  have eb' : bad = g.bo + 2 := eb.trans hb5
  subst eb'
  have hrun : (monoTryLoop (g.bo + 2) tem src (g.bo + 1) : CM TM Nat) g6 = some (n, g') := hrun
  have hre2' : g.re ≤ g2.re := by omega
  -- the blocks so far
  have hget1 : ∀ k, HoonMap.get g1.blocks k =
      if k = g.bo then some ⟨flattenNeed ned ++ [fl], [], Termin.hop (jmp0 nxt)⟩ else HoonMap.get g.blocks k := by
    intro k
    rw [e1]
    exact HoonMap.get_put _ _ _ _
  have hget3 : ∀ k, HoonMap.get g3.blocks k =
      if k = g.bo + 1 then some ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], g.bo⟩⟩
      else HoonMap.get g1.blocks k := by
    intro k
    rw [e3]
    show HoonMap.get (HoonMap.put g2.blocks g2.bo _) k = _
    rw [HoonMap.get_put, hb2, hk2]
  have hget6 : ∀ k, HoonMap.get g6.blocks k =
      if k = g.bo + 2 then some ⟨[], [Pole.imm (A 0) g3.re, Pole.imm (A 1) (g3.re + 1)],
        Termin.hop ⟨(flattenNeed ned).map (fun _ => some g3.re) ++ [some (g3.re + 1)], g.bo⟩⟩
      else HoonMap.get g3.blocks k := by
    intro k
    rw [e6]
    show HoonMap.get (HoonMap.put g5.blocks g5.bo _) k = _
    rw [HoonMap.get_put, hb5, hk5]
  -- the merge block
  obtain ⟨_, _, _, _, _, hgm, Rm⟩ := reg_emit (B := 0) (lo0 := lo0) (fun _ => lo0) (T := fun t => t = nxt)
    (Src := fun _ _ => False) (ASrc := fun _ => False) (Dfs := fun r => r ∈ flattenNeed ned ∨ r = fl) h1 hd hl
    (fun j hj => by
      have := hop_jmp hj
      subst this
      exact ⟨hnx, rfl⟩)
    (Nat.le_refl _)
    (fun i r hr => by
      rcases readAt_inv hr with ⟨op, hop, _⟩ | ⟨_, hf⟩
      · simp at hop
      · simp [finRegs, jmp0, jmpRegs] at hf)
    (fun r hr => by
      have hr : r ∈ (flattenNeed ned ++ [fl]) ++ ([] : List Pole).filterMap aliasDst := hr
      rw [List.filterMap_nil, List.append_nil] at hr
      rcases List.mem_append.1 hr with c | c
      · exact Or.inl c
      · exact Or.inr (List.mem_singleton.1 c))
    (by
      show ((flattenNeed ned ++ [fl]) ++ ([] : List Pole).filterMap aliasDst).Nodup
      rw [List.filterMap_nil, List.append_nil]
      refine List.nodup_append.2 ⟨hnd, nodup_single _, fun a ha b hb => ?_⟩
      have := hK a ha
      have := List.mem_singleton.1 hb
      omega)
    (fun r _ => Nat.zero_le _)
    (fun j hj r hr => by
      have := hop_jmp hj
      subst this
      simp [jmp0] at hr)
    (fun j hj b2 hb2 => by
      have := hop_jmp hj
      subst this
      rw [hnp b2 hb2]
      rfl)
    (fun h => by simp [twoWay] at h)
    (fun r hr => by
      rcases List.mem_append.1 hr with c | c
      · rcases List.mem_append.1 c with c | c
        · have := hK r c
          omega
        · have := List.mem_singleton.1 c
          omega
      · simp [finRegs, jmp0, jmpRegs] at c)
  -- the block `good`
  have hl2 : Lab g2 := fun x b hb => by
    rw [hb2, ← hb1]
    exact Rm.lab x b (by rw [← hk2]; exact hb)
  obtain ⟨_, _, _, _, _, hgg, Rg0⟩ := reg_emit (B := 0) (lo0 := lo0) (fun _ => g.bo + 1) (T := fun t => t = g.bo)
    (Src := fun x r => x = g.bo + 1 ∧ r ∈ flattenNeed tem ∨ r = pre)
    (ASrc := fun r => r ∈ flattenNeed tem ∨ r = pre) (Dfs := fun _ => False) h3 hd2 hl2
    (fun j hj => by
      have := hop_jmp hj
      subst this
      exact ⟨by rw [hb2]; exact Nat.lt_succ_self _, rfl⟩)
    (by show lo0 ≤ g.bo + 1; omega)
    (fun i r hr => by
      rcases readAt_inv hr with ⟨op, hop, _⟩ | ⟨_, hf⟩
      · simp at hop
      · rcases mem_args_snoc (hop_args_regs hf) with c | c
        · exact Or.inr (Or.inr (Or.inl ⟨hb2, c⟩))
        · exact Or.inr (Or.inr (Or.inr c)))
    (fun r hr => by simp [blockDefs] at hr)
    (by simp [blockDefs])
    (fun r hr => by cases hr)
    (fun j hj r hr => by
      have := hop_jmp hj
      subst this
      exact Or.inl (mem_args_snoc hr))
    (fun j hj b2 hb2 => by
      have := hop_jmp hj
      subst this
      have hb2' : HoonMap.get g2.blocks g.bo = some b2 := hb2
      rw [hk2, hget1, if_pos rfl] at hb2'
      cases hb2'
      show ((flattenNeed tem).map some ++ [some pre]).length = (flattenNeed ned ++ [fl]).length
      rw [List.length_append, List.length_append, List.length_map, flat_len tem ned tord]
      rfl)
    (fun h => by simp [twoWay] at h)
    (fun r hr => by
      rcases List.mem_append.1 hr with c | c
      · cases c
      · rcases List.mem_append.1 c with c | c
        · simp at c
        · rcases mem_args_snoc (hop_args_regs c) with c | c
          · exact (trng r c).2
          · omega)
  have Rg := Rg0.re_left e2 hre2
  -- the block `bad`
  have hl5 : Lab g5 := fun x b hb => by
    rw [hb5, ← hb3]
    exact Rg0.lab x b (by rw [← hk5]; exact hb)
  obtain ⟨_, hb6, hr6, _, hd6, hgb, Rb0⟩ := reg_emit (B := 0) (lo0 := lo0) (fun _ => g.bo + 2)
    (T := fun t => t = g.bo) (Src := fun _ _ => False) (ASrc := fun _ => False)
    (Dfs := fun r => r = g3.re ∨ r = g3.re + 1) h6 hd5 hl5
    (fun j hj => by
      have := hop_jmp hj
      subst this
      exact ⟨by rw [hb5]; show g.bo < g.bo + 2; omega, rfl⟩)
    (by show lo0 ≤ g.bo + 2; omega)
    (fun i r hr => by
      rcases readAt_inv hr with ⟨op, hop, hrr⟩ | ⟨hi, hf⟩
      · have hop' : op = Pole.imm (A 0) g3.re ∨ op = Pole.imm (A 1) (g3.re + 1) := by
          have := List.mem_of_getElem? hop
          simpa using this
        rcases hop' with c | c
        · subst c; rw [reads_imm] at hrr; cases hrr
        · subst c; rw [reads_imm] at hrr; cases hrr
      · right; left
        have hi : i = 2 := hi
        subst hi
        show r ∈ [g3.re, g3.re + 1]
        rcases mem_args_const (hop_args_regs hf) with c | c
        · rw [c]; exact List.mem_cons_self
        · rw [c]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun r hr => by
      have hr : r ∈ [g3.re, g3.re + 1] := hr
      simpa using hr)
    (by
      show ([g3.re, g3.re + 1] : List Nat).Nodup
      simp)
    (fun r hr => by cases hr)
    (fun j hj r hr => by
      have := hop_jmp hj
      subst this
      refine Or.inr ⟨Nat.zero_le _, ?_⟩
      show r ∈ [g3.re, g3.re + 1]
      rcases mem_args_const hr with c | c
      · rw [c]; exact List.mem_cons_self
      · rw [c]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    (fun j hj b2 hb2 => by
      have := hop_jmp hj
      subst this
      have hb2' : HoonMap.get g5.blocks g.bo = some b2 := hb2
      rw [hk5, hget3, if_neg (by omega), hget1, if_pos rfl] at hb2'
      cases hb2'
      show ((flattenNeed ned).map (fun _ => some g3.re) ++ [some (g3.re + 1)]).length =
        (flattenNeed ned ++ [fl]).length
      rw [List.length_append, List.length_append, List.length_map]
      rfl)
    (fun h => by simp [twoWay] at h)
    (fun r hr => by
      rcases List.mem_append.1 hr with c | c
      · cases c
      · rcases List.mem_append.1 c with c | c
        · have c : r ∈ [g3.re, g3.re + 1] := c
          have : r = g3.re ∨ r = g3.re + 1 := by simpa using c
          omega
        · have := mem_args_const (hop_args_regs c)
          omega)
  have hg5' : g5 = { g3 with re := g5.re } := by rw [hg5]
  have Rb := Rb0.re_left hg5' (by omega)
  have hb6 : g6.bo = g.bo + 3 := by omega
  have hr6 : g6.re = g2.re + 2 := by omega
  have hd6 : g6.drop = false := hd6.trans hd5
  -- the blocks of `+mono-try-call`
  obtain ⟨ph, pt, hned⟩ := hpair
  have htne : tem ≠ Need.none := pair_of_ord (by rw [tord, hned])
  obtain ⟨SG, hn, cov, hne⟩ := monoTryLoop_seg (L0 := g.bo + 2) (e := g.bo + 1) (K := g2.re) tem src (g.bo + 1) g6 n
    g' hrun hd6 Rb0.lab (by omega) (by unfold prevL; rw [if_pos (by omega)]) tnd (fun x hx => (trng x hx).2)
    (by omega) (by omega)
  have hlt := hne htne
  have hre6 := SG.re
  have Rc := seg_reg (B := 0) (lo0 := lo0) SG (by omega) (by omega) (by omega)
    (fun b2 hb2 => by
      rw [hget6, if_pos rfl] at hb2
      cases hb2
      rfl)
    (fun b2 hb2 => by
      rw [hget6, if_neg (by omega), hget3, if_pos rfl] at hb2
      cases hb2
      rfl)
  have hn' : n + 1 = g'.bo := by
    rw [hn]
    unfold prevL
    rw [if_neg (by omega)]
    omega
  -- a block of the try
  have hcase : ∀ x b, g.bo ≤ x → HoonMap.get g'.blocks x = some b →
      (x = g.bo ∧ b = ⟨flattenNeed ned ++ [fl], [], Termin.hop (jmp0 nxt)⟩) ∨
      (x = g.bo + 1 ∧ b = ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], g.bo⟩⟩) ∨
      (x = g.bo + 2 ∧ b = ⟨[], [Pole.imm (A 0) g3.re, Pole.imm (A 1) (g3.re + 1)],
        Termin.hop ⟨(flattenNeed ned).map (fun _ => some g3.re) ++ [some (g3.re + 1)], g.bo⟩⟩) ∨
      (g.bo + 3 ≤ x ∧ b.par = [] ∧
        (∀ j ∈ getJmps b.fin, j.args = [] ∧ (j.there = g.bo + 2 ∨ j.there = prevL (g.bo + 2) (g.bo + 1) x)) ∧
        ∀ r ∈ blockDefs b, r ∈ flattenNeed tem ∨ (g6.re ≤ r ∧ r < g'.re)) := by
    intro x b hx hb
    by_cases c3 : g.bo + 3 ≤ x
    · obtain ⟨p1, p2, _⟩ := SG.shape x b (by omega) hb
      exact Or.inr (Or.inr (Or.inr ⟨c3, p1, p2, fun r hr => SG.defs x b r (by omega) hb hr⟩))
    · rw [SG.keep x (by omega), hget6] at hb
      by_cases c2 : x = g.bo + 2
      · rw [if_pos c2] at hb
        exact Or.inr (Or.inr (Or.inl ⟨c2, (Option.some.inj hb).symm⟩))
      · rw [if_neg c2, hget3] at hb
        by_cases c1 : x = g.bo + 1
        · rw [if_pos c1] at hb
          exact Or.inr (Or.inl ⟨c1, (Option.some.inj hb).symm⟩)
        · rw [if_neg c1, hget1, if_pos (by omega)] at hb
          exact Or.inl ⟨by omega, (Option.some.inj hb).symm⟩
  have hbdC : ∀ x b, g.bo + 3 ≤ x → HoonMap.get g'.blocks x = some b → blockDefs b = b.body.filterMap aliasDst := by
    intro x b hx hb
    show b.par ++ b.body.filterMap aliasDst = _
    rw [(SG.shape x b (by omega) hb).1, List.nil_append]
  -- the three regions put together
  have RA := Reg.app (T := fun t => t = nxt ∨ g.bo ≤ t)
    (S := fun x r => x = g.bo + 1 ∧ r ∈ flattenNeed tem ∨ r = pre)
    (A := fun r => r ∈ flattenNeed tem ∨ r = pre) (D := fun r => r ∈ flattenNeed ned ∨ r = fl) Rm Rg
    (fun t ht => Or.inl ht) (fun t ht => Or.inr (by have ht : t = g.bo := ht; omega))
    (fun x b j hx hb hj y hy hy' hlt' => by
      have h1 : j.there = g.bo := (Rg.jmp x b j hx hb hj).2.1
      omega)
    (fun x r hx hx' hs => hs.elim) (fun x r hx hs => hs)
    (fun r hr => hr.elim) (fun r hr => hr)
    (fun r hr => hr) (fun r hr => hr.elim) (fun r h1 h2 => h2)
  have RB := Reg.app (T := fun t => t = nxt ∨ g.bo ≤ t)
    (S := fun x r => x = g.bo + 1 ∧ r ∈ flattenNeed tem ∨ r = pre)
    (A := fun r => r ∈ flattenNeed tem ∨ r = pre)
    (D := fun r => r ∈ flattenNeed ned ∨ r = fl ∨ r = g3.re ∨ r = g3.re + 1) RA Rb
    (fun t ht => ht) (fun t ht => Or.inr (by have ht : t = g.bo := ht; omega))
    (fun x b j hx hb hj y hy hy' hlt' => by
      have h1 : j.there = g.bo := (Rb.jmp x b j hx hb hj).2.1
      show j.there < (if y < g1.bo then lo0 else g.bo + 1)
      rw [if_neg (by omega)]
      omega)
    (fun x r hx hx' hs => Or.inl hs) (fun x r hx hs => hs.elim)
    (fun r hr => Or.inl hr) (fun r hr => hr.elim)
    (fun r hr => hr.elim Or.inl (fun c => Or.inr (Or.inl c))) (fun r hr => Or.inr (Or.inr hr))
    (fun r h1 h2 => by
      have h2 : r = g3.re ∨ r = g3.re + 1 := h2
      rcases h1 with c | c
      · have := hK r c
        omega
      · omega)
  have RC := Reg.app (T := fun t => t = nxt ∨ g.bo ≤ t)
    (S := fun x r => r = src ∨ r = pre ∨ (x = g.bo + 1 ∧ r ∈ flattenNeed tem))
    (A := fun r => r = pre)
    (D := fun r => r ∈ flattenNeed ned ∨ r = fl ∨ (g.re ≤ r ∧ r < g'.re)) RB Rc
    (fun t ht => ht)
    (fun t ht => Or.inr (by
      have ht : t = g.bo + 2 ∨ t = g.bo + 1 ∨ g6.bo ≤ t := ht
      omega))
    (fun x b j hx hb hj y hy hy' hlt' => by
      have h1 : j.there = g.bo + 2 ∨ j.there = g.bo + 1 ∨ g6.bo ≤ j.there := (Rc.jmp x b j hx hb hj).2.1
      show j.there < (if y < g3.bo then (if y < g1.bo then lo0 else g.bo + 1) else g.bo + 2)
      have hy2 : y = g.bo + 2 := by omega
      rw [if_neg (by omega)]
      omega)
    (fun x r hx hx' hs => by
      rcases hs with c | c
      · exact Or.inl (Or.inr (Or.inr c))
      · exact Or.inl (Or.inr (Or.inl c)))
    (fun x r hx hs => Or.inl hs)
    (fun r hr => by
      rcases hr with c | c
      · obtain ⟨y, b', hy, hb', hd'⟩ := cov r c
        refine Or.inr ⟨Nat.zero_le _, y, b', hy, hb', ?_⟩
        rw [← hbdC y b' (by omega) hb']
        exact hd'
      · exact Or.inl c)
    (fun r hr => hr.elim)
    (fun r hr => by
      rcases hr with c | c | c | c
      · exact Or.inl c
      · exact Or.inr (Or.inl c)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, by omega⟩))
    (fun r hr => by
      rcases hr with c | c
      · have := trng r c
        exact Or.inr (Or.inr ⟨by omega, by omega⟩)
      · exact Or.inr (Or.inr ⟨by omega, c.2⟩))
    (fun r h1 h2 => by
      have h2 : r ∈ flattenNeed tem ∨ (g6.re ≤ r ∧ r < g'.re) := h2
      have h2' : g1.re ≤ r ∧ r ≠ g3.re ∧ r ≠ g3.re + 1 := by
        rcases h2 with c | c
        · have := trng r c
          omega
        · omega
      rcases h1 with c | c | c | c
      · have := hK r c
        omega
      · omega
      · omega
      · omega)
  refine ⟨hn', by omega, by omega, fun b hb => (SG.shape n b (by omega) hb).1, ?_,
    _, fun x r => x = g.bo + 1 ∧ r ∈ flattenNeed tem,
    RC.mono (Nat.le_refl _) (fun r h => h) (fun x r _ h => h) (fun r h => h) (fun r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SG.keep g.bo (by omega), hget6, if_neg (by omega), hget3, if_neg (by omega), hget1, if_pos rfl]
  · show (if g.bo < g6.bo then (if g.bo < g3.bo then (if g.bo < g1.bo then lo0 else g.bo + 1) else g.bo + 2)
      else g6.bo) = lo0
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
  · -- the parameters
    intro x b r hx hb hr
    rcases hcase x b hx hb with ⟨c, _⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c, _⟩
    · exact c
    · rw [c] at hr; cases hr
    · rw [c] at hr; cases hr
    · rw [c] at hr; cases hr
  · -- the definitions of the ops
    intro x b r hx hb hr
    rcases hcase x b hx hb with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨c0, _, _, c⟩
    · rw [c] at hr; cases hr
    · rw [c] at hr; cases hr
    · rw [c] at hr
      have hr : r ∈ [g3.re, g3.re + 1] := hr
      have : r = g3.re ∨ r = g3.re + 1 := by simpa using hr
      omega
    · rcases c r (by rw [hbdC x b c0 hb]; exact hr) with c | c
      · have := trng r c
        omega
      · omega
  · -- the exits
    intro x b j hx hb hj hlt'
    rcases hcase x b hx hb with ⟨c0, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨c0, _, c, _⟩
    · rw [c] at hj
      have := hop_jmp hj
      subst this
      exact ⟨c0, rfl⟩
    · rw [c] at hj
      have := hop_jmp hj
      subst this
      exact absurd hlt' (Nat.lt_irrefl _)
    · rw [c] at hj
      have := hop_jmp hj
      subst this
      exact absurd hlt' (Nat.lt_irrefl _)
    · rcases (c j hj).2 with c | c
      · omega
      · unfold prevL at c
        by_cases cx : x = g.bo + 2 + 1
        · rw [if_pos cx] at c; omega
        · rw [if_neg cx] at c; omega
  · -- the arguments
    intro x b j r hx hb hj hr
    rcases hcase x b hx hb with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, _, c, _⟩
    · rw [c] at hj
      have := hop_jmp hj
      subst this
      simp [jmp0] at hr
    · rw [c] at hj
      have := hop_jmp hj
      subst this
      rcases mem_args_snoc hr with c | c
      · have := trng r c
        exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr c
    · rw [c] at hj
      have := hop_jmp hj
      subst this
      have := mem_args_const hr
      exact Or.inl ⟨by omega, by omega⟩
    · rw [(c j hj).1] at hr
      cases hr
  · -- the registers read by `good`
    intro x r hx
    have := trng r hx.2
    exact ⟨by omega, by omega, by omega, by omega⟩
  · -- they are defined on the one way into `good`
    intro x b j r hx hb hj hT
    obtain ⟨hjt, hrt⟩ := hT
    have hx3 : x = g.bo + 3 := by
      rcases hcase x b hx hb with ⟨_, c⟩ | ⟨_, c⟩ | ⟨_, c⟩ | ⟨c0, _, c, _⟩
      · rw [c] at hj
        have := hop_jmp hj
        subst this
        have hjt : nxt = g.bo + 1 := hjt
        omega
      · rw [c] at hj
        have := hop_jmp hj
        subst this
        have hjt : g.bo = g.bo + 1 := hjt
        omega
      · rw [c] at hj
        have := hop_jmp hj
        subst this
        have hjt : g.bo = g.bo + 1 := hjt
        omega
      · rcases (c j hj).2 with c | c
        · omega
        · unfold prevL at c
          by_cases cx : x = g.bo + 2 + 1
          · omega
          · rw [if_neg cx] at c; omega
    obtain ⟨y, b', hy, hb', hd'⟩ := cov r hrt
    by_cases hyx : y = x
    · subst hyx
      rw [hb] at hb'
      cases hb'
      exact Or.inl hd'
    · refine Or.inr ⟨y, b', by omega, ?_, hb', hd'⟩
      show (if y < g6.bo then _ else g6.bo) ≤ x
      rw [if_neg (by omega)]
      omega

#print axioms softTry_reg

end Formalization.SkaModel.Total
