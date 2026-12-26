import proofs.Total.SoftChainReg
import proofs.Total.MeanOpen
import proofs.Sound.Run.RunLaxOrd

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The chain of the flag path as a region

`flag` of `+soft-emit` (`softFlag`, `softFlagLoop`, `softTry`) puts the tries in front of the bond.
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
open Formalization.SkaModel.Opt (ReadAt)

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
    ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · intro x b j hx
    exact h.nn x b j (by omega)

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
        r ∈ blockDefs b ∨ ∃ y b', x < y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b') ∧
      (∀ x r, Tm x r → ∃ y b', g.bo ≤ y ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b') := by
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
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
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
      rw [hk2, hget1, ite_eq_left rfl] at hb2'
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
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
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
      rw [hk5, hget3, ite_eq_right (by omega), hget1, ite_eq_left rfl] at hb2'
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
    (by intro j hj hn
        first
          | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
          | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
          | exact absurd hj (hJ j))
  have hg5' : g5 = { g3 with re := g5.re } := by rw [hg5]
  have Rb := Rb0.re_left hg5' (by omega)
  have hb6 : g6.bo = g.bo + 3 := by omega
  have hr6 : g6.re = g2.re + 2 := by omega
  have hd6 : g6.drop = false := hd6.trans hd5
  -- the blocks of `+mono-try-call`
  obtain ⟨ph, pt, hned⟩ := hpair
  have htne : tem ≠ Need.none := pair_of_ord (by rw [tord, hned])
  obtain ⟨SG, hn, cov, hne⟩ := monoTryLoop_seg (L0 := g.bo + 2) (e := g.bo + 1) (K := g2.re) tem src (g.bo + 1) g6 n
    g' hrun hd6 Rb0.lab (by omega) (by unfold prevL; rw [ite_eq_left (by omega)]) tnd (fun x hx => (trng x hx).2)
    (by omega) (by omega)
  have hlt := hne htne
  have hre6 := SG.re
  have Rc := seg_reg (B := 0) (lo0 := lo0) SG (by omega) (by omega) (by omega)
    (fun b2 hb2 => by
      rw [hget6, ite_eq_left rfl] at hb2
      cases hb2
      rfl)
    (fun b2 hb2 => by
      rw [hget6, ite_eq_right (by omega), hget3, ite_eq_left rfl] at hb2
      cases hb2
      rfl)
  have hn' : n + 1 = g'.bo := by
    rw [hn]
    unfold prevL
    rw [ite_eq_right (by omega)]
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
      · rw [ite_eq_left c2] at hb
        exact Or.inr (Or.inr (Or.inl ⟨c2, (Option.some.inj hb).symm⟩))
      · rw [ite_eq_right c2, hget3] at hb
        by_cases c1 : x = g.bo + 1
        · rw [ite_eq_left c1] at hb
          exact Or.inr (Or.inl ⟨c1, (Option.some.inj hb).symm⟩)
        · rw [ite_eq_right c1, hget1, ite_eq_left (by omega)] at hb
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
      rw [ite_eq_right (by omega)]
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
      rw [ite_eq_right (by omega)]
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
    RC.mono (Nat.le_refl _) (fun r h => h) (fun x r _ h => h) (fun r h => h) (fun r h => h), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SG.keep g.bo (by omega), hget6, ite_eq_right (by omega), hget3, ite_eq_right (by omega), hget1, ite_eq_left rfl]
  · show (if g.bo < g6.bo then (if g.bo < g3.bo then (if g.bo < g1.bo then lo0 else g.bo + 1) else g.bo + 2)
      else g6.bo) = lo0
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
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
        · rw [ite_eq_left cx] at c; omega
        · rw [ite_eq_right cx] at c; omega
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
          · rw [ite_eq_right cx] at c; omega
    obtain ⟨y, b', hy, hb', hd'⟩ := cov r hrt
    by_cases hyx : y = x
    · subst hyx
      rw [hb] at hb'
      cases hb'
      exact Or.inl hd'
    · refine Or.inr ⟨y, b', by omega, ?_, hb', hd'⟩
      show (if y < g6.bo then _ else g6.bo) ≤ x
      rw [ite_eq_right (by omega)]
      omega
  · -- they are defined by blocks of the try
    intro x r hT
    obtain ⟨y, b', hy, hb', hd'⟩ := cov r hT.2
    exact ⟨y, b', by omega, hb', hd'⟩

/-- The flag that `good` of a try passes: the flag of the try emitted next, or `f0`. -/
def flagPre (f0 : Nat) : List Nat → Nat
  | [] => f0
  | p :: _ => p

set_option maxHeartbeats 6400000 in
/-- **The blocks of the loop of the flags** (see the head of the file): the tries one after the other.  The flag
that `good` of a try passes is the parameter of the merge block of the try emitted next (a higher label), or
`f0`. -/
theorem softFlagLoop_reg (f0 lo0 K : Nat) : ∀ (L : List (Nat × Nat × Need)) (F : List Nat) (nxt : Nat)
    (g : Comp.Gen TM) (res : Nat × Nat) (g' : Comp.Gen TM),
    (softFlagLoop f0 L F nxt : CM TM (Nat × Nat)) g = some (res, g') → g.drop = false → Lab g → nxt < g.bo →
    lo0 ≤ g.bo → F.length = L.length →
    (L.flatMap fun t => flattenNeed t.2.2).Nodup → (∀ x ∈ L.flatMap fun t => flattenNeed t.2.2, x < K) →
    K ≤ g.re → F.Nodup → (∀ x ∈ F, K ≤ x ∧ x < g.re) → f0 < g.re → (∀ t ∈ L, t.2.1 < g.re) →
    (∀ t ∈ L, ∃ h t', t.2.2 = Need.pair h t') →
    (∀ b2, HoonMap.get g.blocks nxt = some b2 → b2.par = []) →
    g.re ≤ g'.re ∧
    (L ≠ [] → res.1 + 1 = g'.bo ∧ g.bo < g'.bo ∧ (∀ b, HoonMap.get g'.blocks res.1 = some b → b.par = []) ∧
      ∃ fl fla, F = fl :: fla ∧ res.2 = fl) ∧
    ∃ (lo : Nat → Nat) (Tm : Nat → Nat → Prop),
      Reg 0 lo0 g g' lo (fun t => t = nxt ∨ g.bo ≤ t)
        (fun x r => (∃ t ∈ L, r = t.2.1) ∨ r = f0 ∨ Tm x r) (fun r => r = f0 ∨ r ∈ F)
        (fun r => (∃ t ∈ L, r ∈ flattenNeed t.2.2) ∨ r ∈ F ∨ (g.re ≤ r ∧ r < g'.re)) ∧
      (∀ t Lr, L = t :: Lr → ∃ fl fla, F = fl :: fla ∧
        HoonMap.get g'.blocks g.bo = some ⟨flattenNeed t.2.2 ++ [fl], [], Termin.hop (jmp0 nxt)⟩ ∧ lo g.bo = lo0) ∧
      (∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ b.par →
        ((∃ t ∈ L, r ∈ flattenNeed t.2.2) ∨ r ∈ F) ∧ lo x = lo0) ∧
      (∀ t ∈ L, ∀ r ∈ flattenNeed t.2.2,
        ∃ x b, g.bo ≤ x ∧ HoonMap.get g'.blocks x = some b ∧ r ∈ b.par ∧ lo x = lo0) ∧
      (∀ x b r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → r ∈ b.body.filterMap aliasDst →
        g.re ≤ r ∧ r < g'.re) ∧
      (∀ x b j, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → j.there < g.bo →
        x = g.bo ∧ j.there = nxt) ∧
      (∀ x b j r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → some r ∈ j.args →
        (g.re ≤ r ∧ r < g'.re) ∨ r = f0 ∨
          (r ∈ F ∧ ∀ z bz, g.bo ≤ z → HoonMap.get g'.blocks z = some bz → r ∈ bz.par → x < z)) ∧
      (∀ x r, Tm x r → g.bo ≤ x ∧ x + 1 < g'.bo ∧ g.re ≤ r ∧ r < g'.re) ∧
      (∀ x b j r, g.bo ≤ x → HoonMap.get g'.blocks x = some b → j ∈ getJmps b.fin → Tm j.there r →
        r ∈ blockDefs b ∨ ∃ y b', x < y ∧ lo y ≤ x ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b') ∧
      (∀ x r, Tm x r → ∃ y b', g.bo ≤ y ∧ HoonMap.get g'.blocks y = some b' ∧ r ∈ blockDefs b')
  | [], F, nxt, g, res, g', hrun, hd, hl, hnx, hlo, hlen, hnd, hK, hKg, hFn, hF, hf0, hsrc, hpair, hnp => by
    have e : some ((nxt, f0), g) = some (res, g') := hrun
    cases e
    refine ⟨Nat.le_refl _, fun h => absurd rfl h, fun _ => 0, fun _ _ => False, Reg.refl hl _ _ _ _ _, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t Lr h; cases h
    · intro x b r hx hb; exact absurd (hl x b hb) (Nat.not_lt.mpr hx)
    · intro t ht; cases ht
    · intro x b r hx hb; exact absurd (hl x b hb) (Nat.not_lt.mpr hx)
    · intro x b j hx hb; exact absurd (hl x b hb) (Nat.not_lt.mpr hx)
    · intro x b j r hx hb; exact absurd (hl x b hb) (Nat.not_lt.mpr hx)
    · intro x r h; exact h.elim
    · intro x b j r hx hb; exact absurd (hl x b hb) (Nat.not_lt.mpr hx)
    · intro x r h; exact h.elim
  | _ :: _, [], nxt, g, res, g', hrun, hd, hl, hnx, hlo, hlen, hnd, hK, hKg, hFn, hF, hf0, hsrc, hpair, hnp => by
    simp at hlen
  | (q, rr, ned) :: tops, fl :: fla, nxt, g, res, g', hrun, hd, hl, hnx, hlo, hlen, hnd, hK, hKg, hFn, hF, hf0,
      hsrc, hpair, hnp => by
    unfold softFlagLoop at hrun
    obtain ⟨n, g1, h1, hrun⟩ := bindC_some hrun
    obtain ⟨⟨fir', f'⟩, g2, h2, hrun⟩ := bindC_some hrun
    have e : some ((fir', fl), g2) = some (res, g') := hrun
    cases e
    have h1 : (softTry rr ned (flagPre f0 fla) fl nxt : CM TM Nat) g = some (n, g1) := h1
    obtain ⟨pre, hpre⟩ : ∃ pre : Nat, pre = flagPre f0 fla := ⟨_, rfl⟩
    have h1' : (softTry rr ned pre fl nxt : CM TM Nat) g = some (n, g1) := by rw [hpre]; exact h1
    rw [List.flatMap_cons] at hnd
    obtain ⟨hn1, hn2, hn12⟩ := List.nodup_append.1 hnd
    have hK1 : ∀ x ∈ flattenNeed ned, x < K := fun x hx =>
      hK x (by rw [List.flatMap_cons]; exact List.mem_append_left _ hx)
    have hK2 : ∀ x ∈ tops.flatMap (fun t => flattenNeed t.2.2), x < K := fun x hx =>
      hK x (by rw [List.flatMap_cons]; exact List.mem_append_right _ hx)
    have hFfl := hF fl List.mem_cons_self
    obtain ⟨hfln, hFn'⟩ := List.nodup_cons.1 hFn
    have hprelt : pre < g.re := by
      rw [hpre]
      cases fla with
      | nil => exact hf0
      | cons p fla' => exact (hF p (List.mem_cons_of_mem _ List.mem_cons_self)).2
    obtain ⟨e1, hb1, hre1, p1, hgm, lo1, Tm1, R1, hlo1, hpar1, hbd1, hex1, harg1, hT1, hT2, hT3⟩ :=
      softTry_reg (lo0 := lo0) (K := K) h1' hd hl hnx hlo hn1 hK1 hKg hFfl hprelt (hsrc _ List.mem_cons_self)
        (hpair _ List.mem_cons_self) hnp
    have hd1 := R1.drop.trans hd
    have hlen' : fla.length = tops.length := by simpa using hlen
    obtain ⟨hre2, hfirst, lo2, Tm2, R2, E2, E3, E4, E5, E6, E7, T1, T2, T3⟩ :=
      softFlagLoop_reg f0 lo0 K tops fla n g1 (fir', f') g' h2 hd1 R1.lab (by omega) (by omega) hlen' hn2 hK2
        (by omega) hFn'
        (fun x hx => ⟨(hF x (List.mem_cons_of_mem _ hx)).1, by
          have := (hF x (List.mem_cons_of_mem _ hx)).2
          omega⟩)
        (by omega)
        (fun t ht => by
          have := hsrc t (List.mem_cons_of_mem _ ht)
          omega)
        (fun t ht => hpair t (List.mem_cons_of_mem _ ht)) p1
    have hbo1 := R1.bo
    have hbo2 := R2.bo
    have low : ∀ x b, x < g1.bo → HoonMap.get g'.blocks x = some b → HoonMap.get g1.blocks x = some b :=
      fun x b hx hb => by rw [← R2.keep x hx]; exact hb
    have up : ∀ x b, HoonMap.get g1.blocks x = some b → HoonMap.get g'.blocks x = some b :=
      fun x b hb => by rw [R2.keep x (R1.lab x b hb)]; exact hb
    have par1 : ∀ x b r, g.bo ≤ x → x < g1.bo → HoonMap.get g'.blocks x = some b → r ∈ b.par →
        x = g.bo ∧ (r ∈ flattenNeed ned ∨ r = fl) := by
      intro x b r hx hx1 hb hr
      have hb1' := low x b hx1 hb
      have hxe := hpar1 x b r hx hb1' hr
      subst hxe
      rw [hgm] at hb1'
      cases hb1'
      rcases List.mem_append.1 hr with c | c
      · exact ⟨rfl, Or.inl c⟩
      · exact ⟨rfl, Or.inr (List.mem_singleton.1 c)⟩
    -- the flag that `good` passes
    have hpre2 : pre = f0 ∨ (pre ∈ fla ∧ ∃ b, HoonMap.get g'.blocks g1.bo = some b ∧ pre ∈ b.par ∧
        lo2 g1.bo = lo0) := by
      cases hfla : fla with
      | nil => left; rw [hpre, hfla]; rfl
      | cons p fla' =>
        right
        cases htops : tops with
        | nil => rw [hfla, htops] at hlen'; simp at hlen'
        | cons t' tops' =>
          obtain ⟨fl2, fla2, e1', e2', e3'⟩ := E2 t' tops' htops
          rw [hfla] at e1'
          injection e1' with e1a e1b
          have hp : pre = p := by rw [hpre, hfla]; rfl
          refine ⟨by rw [hp]; exact List.mem_cons_self, _, e2', ?_, e3'⟩
          rw [hp, e1a]
          exact List.mem_append_right _ (List.mem_singleton.2 rfl)
    have hent : fir' + 1 = g'.bo ∧ ∀ b, HoonMap.get g'.blocks fir' = some b → b.par = [] := by
      cases htops : tops with
      | nil =>
        rw [htops] at h2
        have e : some ((n, f0), g1) = some ((fir', f'), g') := h2
        cases e
        exact ⟨e1, p1⟩
      | cons t' tops' =>
        have := hfirst (by rw [htops]; exact List.cons_ne_nil _ _)
        exact ⟨this.1, this.2.2.1⟩
    have RA := Reg.app (T := fun t => t = nxt ∨ g.bo ≤ t)
      (S := fun x r => (∃ t ∈ (q, rr, ned) :: tops, r = t.2.1) ∨ r = f0 ∨ (Tm1 x r ∨ Tm2 x r))
      (A := fun r => r = f0 ∨ r ∈ fl :: fla)
      (D := fun r => (∃ t ∈ (q, rr, ned) :: tops, r ∈ flattenNeed t.2.2) ∨ r ∈ fl :: fla ∨ (g.re ≤ r ∧ r < g'.re))
      R1 R2
      (fun t ht => ht)
      (fun t ht => Or.inr (by
        have ht : t = n ∨ g1.bo ≤ t := ht
        omega))
      (fun x b j hx hb hj y hy hy' hlt' => by
        have h1 : j.there = n ∨ g1.bo ≤ j.there := (R2.jmp x b j hx hb hj).2.1
        omega)
      (fun x r hx hx' hs => by
        rcases hs with c | c | c
        · exact Or.inl (Or.inl ⟨_, List.mem_cons_self, c⟩)
        · rcases hpre2 with d | ⟨_, b0, hb0, hp0, hl0⟩
          · exact Or.inl (Or.inr (Or.inl (c.trans d)))
          · refine Or.inr ⟨g1.bo, b0, Nat.le_refl _, by rw [hl0]; omega, hb0, List.mem_append_left _ ?_⟩
            rw [c]
            exact hp0
        · exact Or.inl (Or.inr (Or.inr (Or.inl c))))
      (fun x r hx hs => by
        rcases hs with ⟨t, ht, c⟩ | c | c
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, c⟩
        · exact Or.inr (Or.inl c)
        · exact Or.inr (Or.inr (Or.inr c)))
      (fun r hr => by
        have hr : r = pre := hr
        rcases hpre2 with c | ⟨c, _⟩
        · exact Or.inl (Or.inl (hr.trans c))
        · exact Or.inl (Or.inr (List.mem_cons_of_mem _ (by rw [hr]; exact c))))
      (fun r hr => hr.elim Or.inl (fun c => Or.inr (List.mem_cons_of_mem _ c)))
      (fun r hr => by
        rcases hr with c | c | c
        · exact Or.inl ⟨_, List.mem_cons_self, c⟩
        · exact Or.inr (Or.inl (by rw [c]; exact List.mem_cons_self))
        · exact Or.inr (Or.inr ⟨c.1, by omega⟩))
      (fun r hr => by
        rcases hr with ⟨t, ht, c⟩ | c | c
        · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, c⟩
        · exact Or.inr (Or.inl (List.mem_cons_of_mem _ c))
        · exact Or.inr (Or.inr ⟨by omega, c.2⟩))
      (fun r h1 h2 => by
        have h1 : r ∈ flattenNeed ned ∨ r = fl ∨ (g.re ≤ r ∧ r < g1.re) := h1
        have h2 : (∃ t ∈ tops, r ∈ flattenNeed t.2.2) ∨ r ∈ fla ∨ (g1.re ≤ r ∧ r < g'.re) := h2
        rcases h1 with c | c | c
        · rcases h2 with ⟨t, ht, d⟩ | d | d
          · exact hn12 r c r (List.mem_flatMap.2 ⟨t, ht, d⟩) rfl
          · have := hK1 r c
            have := (hF r (List.mem_cons_of_mem _ d)).1
            omega
          · have := hK1 r c
            omega
        · rcases h2 with ⟨t, ht, d⟩ | d | d
          · have := hK2 r (List.mem_flatMap.2 ⟨t, ht, d⟩)
            omega
          · exact hfln (by rw [← c]; exact d)
          · omega
        · rcases h2 with ⟨t, ht, d⟩ | d | d
          · have := hK2 r (List.mem_flatMap.2 ⟨t, ht, d⟩)
            omega
          · have := (hF r (List.mem_cons_of_mem _ d)).2
            omega
          · omega)
    refine ⟨by omega, fun _ => ⟨hent.1, by omega, hent.2, fl, fla, rfl, rfl⟩,
      fun y => if y < g1.bo then lo1 y else lo2 y, fun x r => Tm1 x r ∨ Tm2 x r, RA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t Lr hL
      cases hL
      refine ⟨fl, fla, rfl, up _ _ hgm, ?_⟩
      show (if g.bo < g1.bo then lo1 g.bo else lo2 g.bo) = lo0
      rw [ite_eq_left (by omega), hlo1]
    · intro x b r hx hb hr
      by_cases c : x < g1.bo
      · obtain ⟨hxe, hrr⟩ := par1 x b r hx c hb hr
        refine ⟨?_, ?_⟩
        · rcases hrr with d | d
          · exact Or.inl ⟨_, List.mem_cons_self, d⟩
          · exact Or.inr (by rw [d]; exact List.mem_cons_self)
        · show (if x < g1.bo then lo1 x else lo2 x) = lo0
          rw [ite_eq_left c, hxe, hlo1]
      · obtain ⟨hrr, hlx⟩ := E3 x b r (by omega) hb hr
        refine ⟨?_, ?_⟩
        · rcases hrr with ⟨t, ht, d⟩ | d
          · exact Or.inl ⟨t, List.mem_cons_of_mem _ ht, d⟩
          · exact Or.inr (List.mem_cons_of_mem _ d)
        · show (if x < g1.bo then lo1 x else lo2 x) = lo0
          rw [ite_eq_right c, hlx]
    · intro t ht r hr
      rcases List.mem_cons.1 ht with c | c
      · subst c
        refine ⟨g.bo, _, Nat.le_refl _, up _ _ hgm, List.mem_append_left _ hr, ?_⟩
        show (if g.bo < g1.bo then lo1 g.bo else lo2 g.bo) = lo0
        rw [ite_eq_left (by omega), hlo1]
      · obtain ⟨x, b, hx, hb, hrp, hlx⟩ := E4 t c r hr
        refine ⟨x, b, by omega, hb, hrp, ?_⟩
        show (if x < g1.bo then lo1 x else lo2 x) = lo0
        rw [ite_eq_right (by omega), hlx]
    · intro x b r hx hb hr
      by_cases c : x < g1.bo
      · have := hbd1 x b r hx (low x b c hb) hr
        exact ⟨this.1, by omega⟩
      · have := E5 x b r (by omega) hb hr
        exact ⟨by omega, this.2⟩
    · intro x b j hx hb hj hlt'
      by_cases c : x < g1.bo
      · exact hex1 x b j hx (low x b c hb) hj hlt'
      · have h1 : j.there = n ∨ g1.bo ≤ j.there := (R2.jmp x b j (by omega) hb hj).2.1
        omega
    · intro x b j r hx hb hj hr
      by_cases c : x < g1.bo
      · rcases harg1 x b j r hx (low x b c hb) hj hr with d | d
        · exact Or.inl ⟨d.1, by omega⟩
        · rcases hpre2 with e | ⟨e, _⟩
          · exact Or.inr (Or.inl (d.trans e))
          · have hrf : r ∈ fla := by rw [d]; exact e
            refine Or.inr (Or.inr ⟨List.mem_cons_of_mem _ hrf, fun z bz hz hbz hrz => ?_⟩)
            by_cases cz : z < g1.bo
            · obtain ⟨_, hrr⟩ := par1 z bz r hz cz hbz hrz
              exfalso
              rcases hrr with f | f
              · have := hK1 r f
                have := (hF r (List.mem_cons_of_mem _ hrf)).1
                omega
              · exact hfln (by rw [← f]; exact hrf)
            · omega
      · rcases E7 x b j r (by omega) hb hj hr with d | d | ⟨d, hz⟩
        · exact Or.inl ⟨by omega, d.2⟩
        · exact Or.inr (Or.inl d)
        · refine Or.inr (Or.inr ⟨List.mem_cons_of_mem _ d, fun z bz hz' hbz hrz => ?_⟩)
          by_cases cz : z < g1.bo
          · obtain ⟨_, hrr⟩ := par1 z bz r hz' cz hbz hrz
            exfalso
            rcases hrr with f | f
            · have := hK1 r f
              have := (hF r (List.mem_cons_of_mem _ d)).1
              omega
            · exact hfln (by rw [← f]; exact d)
          · exact hz z bz (by omega) hbz hrz
    · intro x r hT
      rcases hT with c | c
      · have := hT1 x r c
        exact ⟨by omega, by omega, by omega, by omega⟩
      · have := T1 x r c
        exact ⟨by omega, by omega, by omega, by omega⟩
    · intro x b j r hx hb hj hT
      by_cases c : x < g1.bo
      · have hb1' := low x b c hb
        have hjx := (R1.jmp x b j hx hb1' hj).1
        rcases hT with d | d
        · rcases hT2 x b j r hx hb1' hj d with e | ⟨y, b', hy, hly, hb', hd'⟩
          · exact Or.inl e
          · refine Or.inr ⟨y, b', hy, ?_, up y b' hb', hd'⟩
            show (if y < g1.bo then lo1 y else lo2 y) ≤ x
            rw [ite_eq_left (R1.lab y b' hb')]
            exact hly
        · have := (T1 _ r d).1
          omega
      · have h1 : j.there = n ∨ g1.bo ≤ j.there := (R2.jmp x b j (by omega) hb hj).2.1
        rcases hT with d | d
        · have := (hT1 _ r d).2.1
          omega
        · rcases T2 x b j r (by omega) hb hj d with e | ⟨y, b', hy, hly, hb', hd'⟩
          · exact Or.inl e
          · refine Or.inr ⟨y, b', hy, ?_, hb', hd'⟩
            show (if y < g1.bo then lo1 y else lo2 y) ≤ x
            rw [ite_eq_right (by omega)]
            exact hly
    · intro x r hT
      rcases hT with c | c
      · obtain ⟨y, b', hy, hb', hd'⟩ := hT3 x r c
        exact ⟨y, b', hy, up y b' hb', hd'⟩
      · obtain ⟨y, b', hy, hb', hd'⟩ := T3 x r c
        exact ⟨y, b', by omega, hb', hd'⟩

end Formalization.SkaModel.Total
