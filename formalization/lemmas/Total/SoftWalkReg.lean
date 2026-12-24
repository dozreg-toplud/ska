import lemmas.Total.Reg
import lemmas.Total.GFree
import lemmas.RunS.RunSoftWalkRun

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The blocks of `+soft-walk-emit` as a region with scopes (track TOT, run twenty-four, task 1)

`softWalk_reg`: the blocks that `softWalkM src ned k res nxt` emits (`lemmas/Run/Model/Ska/CoerceSoft.lean`, Hoon
line 5878) are a `Reg` (`Reg.lean`): every jump goes to a lower label, at or above `nxt`; the blocks read `src`
and what they define; they define `res` (in a block whose scope goes down to the bound `lo0` given) and new
registers; the block produced is the last one emitted.  By induction on the need, the pair case by `Reg.app`
over the seven runs of blocks (the merge block, the atom block, the cons block, the walk of the tail, the walk of
the head, the block that fetches the halves, the cell test).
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

/-- A region from a state that differs in `re-gen` only. -/
theorem Reg.left {B lo0 : Nat} {g ga g' : Comp.Gen TM} {lo : Nat → Nat} {T : Nat → Prop} {S : Nat → Nat → Prop}
    {A D : Nat → Prop} (h : Reg B lo0 g g' lo T S A D)
    (e1 : g.bo = ga.bo) (e2 : g.blocks = ga.blocks) (e3 : g.cond = ga.cond) (e4 : g.drop = ga.drop)
    (e5 : ga.re ≤ g.re) : Reg B lo0 ga g' lo T S A D := by
  refine ⟨fun x hx => by rw [← e2]; exact h.keep x (by omega), by have := h.bo; omega, Nat.le_trans e5 h.re,
    h.cond.trans e3, h.drop.trans e4, h.lab, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x b j hx hb hj
    obtain ⟨a1, a2, a3⟩ := h.jmp x b j (by omega) hb hj
    exact ⟨a1, a2, fun y hy => a3 y (by omega)⟩
  · intro y hy hy'; exact h.lob y (by omega) hy'
  · intro x b i r hx hb hr; exact h.read x b i r (by omega) hb hr
  · intro x b r hx; exact h.defs x b r (by omega)
  · intro x b hx; exact h.dnd x b (by omega)
  · intro x b x' b' r hx hx'; exact h.ddis x b x' b' r (by omega) (by omega)
  · intro x b r hx; exact h.par x b r (by omega)
  · intro x b j r hx hb hj hr
    rcases h.arg x b j r (by omega) hb hj hr with a | ⟨a0, y, b', hy, a⟩
    · exact Or.inl a
    · exact Or.inr ⟨a0, y, b', by omega, a⟩
  · intro x b j b2 hx; exact h.arity x b j b2 (by omega)
  · intro x b j hx; exact h.two x b j (by omega)
  · intro x b hx; exact h.regs x b (by omega)
  · intro x b j hx; exact h.nn x b j (by omega)

theorem re_some {g g' : Comp.Gen TM} {r : Nat} (h : (re : CM TM Nat) g = some (r, g')) :
    r = g.re ∧ g'.re = g.re + 1 ∧ g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.drop = g.drop := by
  have h' : some (g.re, { g with re := g.re + 1 }) = some (r, g') := h
  cases h'
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ifRe_some {c : Bool} {a p : Nat} {g g' : Comp.Gen TM}
    (h : ((if c = true then re else pure a : CM TM Nat)) g = some (p, g')) :
    g'.bo = g.bo ∧ g'.blocks = g.blocks ∧ g'.cond = g.cond ∧ g'.drop = g.drop ∧
      ((c = true ∧ p = g.re ∧ g'.re = g.re + 1) ∨ (c = false ∧ p = a ∧ g'.re = g.re)) := by
  cases c with
  | true =>
    rw [if_pos rfl] at h
    have h' : some (g.re, { g with re := g.re + 1 }) = some (p, g') := h
    cases h'
    exact ⟨rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
  | false =>
    rw [if_neg (by simp)] at h
    have h' : some (a, g) = some (p, g') := h
    cases h'
    exact ⟨rfl, rfl, rfl, rfl, Or.inr ⟨rfl, rfl, rfl⟩⟩

/-- A block without an op reads the registers of its end only. -/
theorem read_nobody {par : List Nat} {fin : Termin} {i r : Nat} (h : ReadAt ⟨par, [], fin⟩ i r) :
    r ∈ finRegs fin := by
  rcases readAt_inv h with ⟨op, hop, _⟩ | ⟨_, hf⟩
  · have hop : ([] : List Pole)[i]? = some op := hop
    simp at hop
  · exact hf

theorem read_one {par : List Nat} {op : Pole} {fin : Termin} {i r : Nat} (h : ReadAt ⟨par, [op], fin⟩ i r) :
    (i = 0 ∧ r ∈ aliasReads op) ∨ (i = 1 ∧ r ∈ finRegs fin) := by
  rcases readAt_inv h with ⟨op', hop, hr⟩ | ⟨hi, hf⟩
  · have hop : [op][i]? = some op' := hop
    cases i with
    | zero =>
      simp at hop
      subst hop
      exact Or.inl ⟨rfl, hr⟩
    | succ i => simp at hop
  · exact Or.inr ⟨hi, hf⟩

/-- **What the blocks of one call of `+soft-walk-emit` are.** -/
def WalkReg (B lo0 : Nat) (ned : Need) (src res nxt ent : Nat) (g g' : Comp.Gen TM) : Prop :=
  ent + 1 = g'.bo ∧ (∀ b2, HoonMap.get g'.blocks ent = some b2 → b2.par = []) ∧
  ∃ lo, Reg B lo0 g g' lo (fun u => nxt ≤ u) (fun _ r => ned ≠ Need.none ∧ r = src)
      (fun r => ned ≠ Need.none ∧ r = src)
      (fun r => (needHasNone ned = true ∧ r = res) ∨ (g.re ≤ r ∧ r < g'.re)) ∧
    (needHasNone ned = true →
      ∃ x b, g.bo ≤ x ∧ HoonMap.get g'.blocks x = some b ∧ res ∈ blockDefs b ∧ lo x = lo0)

theorem softWalk_whole_reg {B lo0 : Nat} {ned : Need} {src : Nat} {k : Sock} {res nxt : Nat} {g : Comp.Gen TM}
    {ent : Nat} {g' : Comp.Gen TM} (hn : needHasNone ned = false)
    (hrun : (softWalkM src ned k res nxt : CM TM Nat) g = some (ent, g')) (hl : Lab g) (hnx : nxt + 1 = g.bo)
    (hp : ∀ b2, HoonMap.get g.blocks nxt = some b2 → b2.par = []) :
    WalkReg B lo0 ned src res nxt ent g g' := by
  rw [softWalkM_whole _ _ _ _ _ hn] at hrun
  have e : some (nxt, g) = some (ent, g') := hrun
  cases e
  exact ⟨hnx, hp, fun _ => 0, Reg.refl hl _ _ _ _ _, fun h => by rw [hn] at h; cases h⟩

set_option maxHeartbeats 3200000 in
/-- **The blocks of `+soft-walk-emit`.** -/
theorem softWalk_reg (B : Nat) : ∀ (ned : Need) (src : Nat) (k : Sock) (res nxt lo0 : Nat) (g : Comp.Gen TM)
    (ent : Nat) (g' : Comp.Gen TM),
    (softWalkM src ned k res nxt : CM TM Nat) g = some (ent, g') → g.drop = false → Lab g → nxt + 1 = g.bo →
    lo0 ≤ nxt → src < g.re → res < g.re → B ≤ res →
    (∀ b2, HoonMap.get g.blocks nxt = some b2 → b2.par = []) →
    WalkReg B lo0 ned src res nxt ent g g'
  | Need.this _, src, k, res, nxt, lo0, g, ent, g', hrun, hd, hl, hnx, hlo, hsrc, hres, hB, hp =>
    softWalk_whole_reg rfl hrun hl hnx hp
  | Need.both _ _ _, src, k, res, nxt, lo0, g, ent, g', hrun, hd, hl, hnx, hlo, hsrc, hres, hB, hp =>
    softWalk_whole_reg rfl hrun hl hnx hp
  | Need.lax _ _ _ _, src, k, res, nxt, lo0, g, ent, g', hrun, hd, hl, hnx, hlo, hsrc, hres, hB, hp =>
    softWalk_whole_reg rfl hrun hl hnx hp
  | Need.none, src, k, res, nxt, lo0, g, ent, g', hrun, hd, hl, hnx, hlo, hsrc, hres, hB, hp => by
    cases k with
    | void =>
      rw [softWalkM.eq_def] at hrun
      simp [needHasNone, crashM] at hrun
    | mk c d =>
      rw [softWalkM_none] at hrun
      obtain ⟨ex, ebo, ere, _, _, eget, R⟩ := reg_emit (B := B) (lo0 := lo0) (fun _ => lo0)
        (T := fun u => nxt ≤ u) (Src := fun _ r => Need.none ≠ Need.none ∧ r = src)
        (ASrc := fun r => Need.none ≠ Need.none ∧ r = src)
        (Dfs := fun r => (needHasNone Need.none = true ∧ r = res) ∨ (g.re ≤ r ∧ r < g'.re)) hrun hd hl
        (by intro j hj; have e := hop_jmp hj; subst e; exact ⟨by show nxt < g.bo; omega, Nat.le_refl _⟩)
        (Nat.le_refl _)
        (by intro i r hr
            rcases read_one hr with ⟨_, h1⟩ | ⟨_, h1⟩
            · rw [reads_imm] at h1; cases h1
            · have h1 : r ∈ ([] : List (Option Nat)).filterMap id := h1
              simp at h1)
        (by intro r hr
            have hr : r ∈ ([] : List Nat) ++ [Pole.imm d res].filterMap aliasDst := hr
            simp [aliasDst] at hr
            exact Or.inl ⟨rfl, hr⟩)
        (by show (([] : List Nat) ++ [Pole.imm d res].filterMap aliasDst).Nodup; simp [aliasDst])
        (by intro r hr; cases hr)
        (by intro j hj r hr; have e := hop_jmp hj; subst e; simp [jmp0] at hr)
        (by intro j hj b2 hb2; have e := hop_jmp hj; subst e; rw [hp b2 hb2]; rfl)
        (by intro h; simp [twoWay] at h)
        (by intro r hr
            have hr : r ∈ ([] : List Nat) ++
                ([Pole.imm d res].flatMap poleRegs ++ ([] : List (Option Nat)).filterMap id) := hr
            simp [poleRegs] at hr
            omega)
        (by intro j hj hn
            first
              | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
              | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
              | exact absurd hj (hJ j))
      subst ex
      refine ⟨by omega, fun b2 hb2 => by rw [eget] at hb2; cases hb2; rfl, fun _ => lo0, R,
        fun _ => ⟨g.bo, _, Nat.le_refl _, eget, ?_, rfl⟩⟩
      show res ∈ ([] : List Nat) ++ [Pole.imm d res].filterMap aliasDst
      simp [aliasDst]
  | Need.pair h t, src, k, res, nxt, lo0, g, ent, g', hrun, hd, hl, hnx, hlo, hsrc, hres, hB, hp => by
    by_cases hn : needHasNone (Need.pair h t) = true
    case neg => exact softWalk_whole_reg (by simpa using hn) hrun hl hnx hp
    rw [softWalkM_pair _ _ _ _ _ _ hn] at hrun
    -- the merge block
    obtain ⟨mer, g1, h1, hrun⟩ := bindO_some hrun
    obtain ⟨e1x, e1bo, e1re, e1c, e1d, e1get, R1⟩ := reg_emit (B := B) (lo0 := lo0) (fun _ => lo0)
      (T := fun u => nxt ≤ u) (Src := fun _ _ => False) (ASrc := fun _ => False) (Dfs := fun r => r = res) h1 hd hl
      (by intro j hj; have e := hop_jmp hj; subst e; exact ⟨by show nxt < g.bo; omega, Nat.le_refl _⟩)
      (Nat.le_refl _)
      (by intro i r hr
          have h1 : r ∈ ([] : List (Option Nat)).filterMap id := read_nobody hr
          simp at h1)
      (by intro r hr
          have hr : r ∈ [res] ++ ([] : List Pole).filterMap aliasDst := hr
          simpa using hr)
      (by show ([res] ++ ([] : List Pole).filterMap aliasDst).Nodup; simp)
      (by intro r hr; have hr : r ∈ [res] := hr; rw [List.mem_singleton.1 hr]; exact hB)
      (by intro j hj r hr; have e := hop_jmp hj; subst e; simp [jmp0] at hr)
      (by intro j hj b2 hb2; have e := hop_jmp hj; subst e; rw [hp b2 hb2]; rfl)
      (by intro h; simp [twoWay] at h)
      (by intro r hr
          have hr : r ∈ [res] ++ (([] : List Pole).flatMap poleRegs ++ ([] : List (Option Nat)).filterMap id) := hr
          simp at hr
          omega)
      (by intro j hj hn
          first
            | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
            | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
            | exact absurd hj (hJ j))
    subst e1x
    have hd1 : g1.drop = false := e1d.trans hd
    -- the atom block
    obtain ⟨atm, g2, h2, hrun⟩ := bindO_some hrun
    obtain ⟨e2x, e2bo, e2re, e2c, e2d, e2get, R2⟩ := reg_emit (B := B) (lo0 := lo0) (fun y => y)
      (T := fun u => g.bo ≤ u) (Src := fun _ r => r = src) (ASrc := fun r => r = src) (Dfs := fun _ => False)
      h2 hd1 R1.lab
      (by intro j hj; have e := hop_jmp hj; subst e; exact ⟨by show g.bo < g1.bo; omega, Nat.le_refl _⟩)
      (by show lo0 ≤ g1.bo; omega)
      (by intro i r hr
          have h1 : r ∈ [some src].filterMap id := read_nobody hr
          simp at h1
          exact Or.inr (Or.inr h1))
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ ([] : List Pole).filterMap aliasDst := hr
          simp at hr)
      (by show (([] : List Nat) ++ ([] : List Pole).filterMap aliasDst).Nodup; simp)
      (by intro r hr; cases hr)
      (by intro j hj r hr; have e := hop_jmp hj; subst e; simp at hr; exact Or.inl hr)
      (by intro j hj b2 hb2; have e := hop_jmp hj; subst e
          have hb2 : HoonMap.get g1.blocks g.bo = some b2 := hb2
          rw [e1get] at hb2; cases hb2; rfl)
      (by intro h; simp [twoWay] at h)
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ (([] : List Pole).flatMap poleRegs ++ [some src].filterMap id) := hr
          simp at hr
          omega)
      (by intro j hj hn
          first
            | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
            | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
            | exact absurd hj (hJ j))
    subst e2x
    -- the registers
    obtain ⟨rh, g3a, h3, hrun⟩ := bindO_some hrun
    obtain ⟨erh, a_re, a_bo, a_bl, a_c, a_d⟩ := re_some h3
    obtain ⟨rt, g3b, h4, hrun⟩ := bindO_some hrun
    obtain ⟨ert, b_re, b_bo, b_bl, b_c, b_d⟩ := re_some h4
    obtain ⟨ph, gA, h5, hrun⟩ := bindO_some hrun
    obtain ⟨A_bo, A_bl, A_c, A_d, hph⟩ := ifRe_some h5
    obtain ⟨pt, gB, h6, hrun⟩ := bindO_some hrun
    obtain ⟨B_bo, B_bl, B_c, B_d, hpt⟩ := ifRe_some h6
    obtain ⟨c, gC, h7, hrun⟩ := bindO_some hrun
    obtain ⟨ec, C_re, C_bo, C_bl, C_c, C_d⟩ := re_some h7
    have n1 : rh = g.re := by omega
    have n2 : rt = g.re + 1 := by omega
    have ph_fr : needHasNone h = true → g.re + 2 ≤ ph := by
      intro nh
      rcases hph with ⟨_, a, _⟩ | ⟨a, _, _⟩
      · omega
      · rw [nh] at a; cases a
    have pt_fr : needHasNone t = true → g.re + 2 ≤ pt := by
      intro nt
      rcases hpt with ⟨_, a, _⟩ | ⟨a, _, _⟩
      · rcases hph with ⟨_, _, a'⟩ | ⟨_, _, a'⟩ <;> omega
      · rw [nt] at a; cases a
    have ph_c : ph < c ∧ g.re ≤ ph := by
      rcases hph with ⟨_, a, a'⟩ | ⟨_, a, a'⟩ <;> rcases hpt with ⟨_, b, b'⟩ | ⟨_, b, b'⟩ <;> omega
    have pt_c : pt < c ∧ g.re ≤ pt := by
      rcases hph with ⟨_, a, a'⟩ | ⟨_, a, a'⟩ <;> rcases hpt with ⟨_, b, b'⟩ | ⟨_, b, b'⟩ <;> omega
    have ph_pt : ph ≠ pt := by
      rcases hph with ⟨_, a, a'⟩ | ⟨_, a, a'⟩ <;> rcases hpt with ⟨_, b, b'⟩ | ⟨_, b, b'⟩ <;> omega
    have c_lo : g.re + 2 ≤ c := by
      rcases hph with ⟨_, a, a'⟩ | ⟨_, a, a'⟩ <;> rcases hpt with ⟨_, b, b'⟩ | ⟨_, b, b'⟩ <;> omega
    have n6 : gC.re = c + 1 := by omega
    have C_blocks : gC.blocks = g2.blocks := by rw [C_bl, B_bl, A_bl, b_bl, a_bl]
    have C_bo' : gC.bo = g2.bo := by rw [C_bo, B_bo, A_bo, b_bo, a_bo]
    have C_cond : gC.cond = g2.cond := by rw [C_c, B_c, A_c, b_c, a_c]
    have C_drop' : gC.drop = g2.drop := by rw [C_d, B_d, A_d, b_d, a_d]
    have C_drop : gC.drop = false := by rw [C_drop', e2d]; exact hd1
    have C_lab : Lab gC := by
      intro x b hb
      rw [C_blocks] at hb
      rw [C_bo']
      exact R2.lab x b hb
    have hphc : ph ≠ c := by omega
    have hptc : pt ≠ c := by omega
    -- the cons block
    obtain ⟨con, g3, h8, hrun⟩ := bindO_some hrun
    obtain ⟨e3x, e3bo, e3re, e3c, e3d, e3get, R3⟩ := reg_emit (B := B) (lo0 := lo0) (fun y => y)
      (T := fun u => u = g.bo) (Src := fun x r => g.bo + 2 ≤ x ∧ (r = ph ∨ r = pt)) (ASrc := fun _ => False)
      (Dfs := fun r => r = c) h8 C_drop C_lab
      (by intro j hj; have e := hop_jmp hj; subst e; exact ⟨by show g.bo < gC.bo; omega, rfl⟩)
      (by show lo0 ≤ gC.bo; omega)
      (by intro i r hr
          rcases read_one hr with ⟨_, h1⟩ | ⟨hi, h1⟩
          · have h1' : r ∈ [ph, pt, c].erase c := h1
            have e : [ph, pt, c].erase c = [ph, pt] := by simp [List.erase_cons, hphc, hptc]
            rw [e] at h1'
            simp at h1'
            exact Or.inr (Or.inr ⟨by omega, h1'⟩)
          · have h1 : r ∈ [some c].filterMap id := h1
            simp at h1
            right; left
            rw [hi, h1]
            show c ∈ ([Pole.con ph pt c].take 1).filterMap aliasDst
            simp [aliasDst])
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ [Pole.con ph pt c].filterMap aliasDst := hr
          simpa [aliasDst] using hr)
      (by show (([] : List Nat) ++ [Pole.con ph pt c].filterMap aliasDst).Nodup; simp [aliasDst])
      (by intro r hr; cases hr)
      (by intro j hj r hr; have e := hop_jmp hj; subst e
          simp at hr
          right
          refine ⟨by omega, ?_⟩
          rw [hr]
          show c ∈ [Pole.con ph pt c].filterMap aliasDst
          simp [aliasDst])
      (by intro j hj b2 hb2; have e := hop_jmp hj; subst e
          have hb2 : HoonMap.get gC.blocks g.bo = some b2 := hb2
          rw [C_blocks, R2.keep g.bo (by omega), e1get] at hb2
          cases hb2; rfl)
      (by intro h; simp [twoWay] at h)
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ ([Pole.con ph pt c].flatMap poleRegs ++ [some c].filterMap id) := hr
          simp [poleRegs] at hr
          omega)
      (by intro j hj hn
          first
            | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
            | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
            | exact absurd hj (hJ j))
    subst e3x
    have hd3 : g3.drop = false := e3d.trans C_drop
    have R3' : Reg B lo0 g2 g3 (fun y => y) (fun u => u = g.bo)
        (fun x r => g.bo + 2 ≤ x ∧ (r = ph ∨ r = pt)) (fun _ => False) (fun r => r = c) :=
      R3.left C_bo' C_blocks C_cond C_drop' (by omega)
    -- the walks of the halves
    obtain ⟨wt, g4, h9, hrun⟩ := bindO_some hrun
    obtain ⟨wh, g5, h10, hrun⟩ := bindO_some hrun
    obtain ⟨et, etP, lot, RT, rdT⟩ := softWalk_reg B t rt (So.tel k) pt gC.bo (g.bo + 2) g3 wt g4 h9 hd3 R3.lab
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro b2 hb2; rw [e3get] at hb2; cases hb2; rfl)
    have hd4 : g4.drop = false := RT.drop.trans hd3
    have hT_bo := RT.bo
    have hT_re := RT.re
    obtain ⟨eh, ehP, loh, RH, rdH⟩ := softWalk_reg B h rh (So.hed k) ph wt (g.bo + 2) g4 wh g5 h10 hd4 RT.lab et
      (by omega) (by omega) (by omega) (by omega) etP
    have hd5 : g5.drop = false := RH.drop.trans hd4
    have hH_bo := RH.bo
    have hH_re := RH.re
    -- the block that fetches the halves
    obtain ⟨cel, g6, h11, hrun⟩ := bindO_some hrun
    have hcel : ∀ op, op ∈ (if h = Need.none then [] else [Pole.hed src rh]) ++
        (if t = Need.none then [] else [Pole.tal src rt]) →
        (h ≠ Need.none ∧ op = Pole.hed src rh) ∨ (t ≠ Need.none ∧ op = Pole.tal src rt) := by
      intro op hop
      rcases List.mem_append.1 hop with c' | c'
      · by_cases e : h = Need.none
        · rw [if_pos e] at c'; cases c'
        · rw [if_neg e] at c'; exact Or.inl ⟨e, List.mem_singleton.1 c'⟩
      · by_cases e : t = Need.none
        · rw [if_pos e] at c'; cases c'
        · rw [if_neg e] at c'; exact Or.inr ⟨e, List.mem_singleton.1 c'⟩
    have hsrh : src ≠ rh := by omega
    have hsrt : src ≠ rt := by omega
    obtain ⟨e6x, e6bo, e6re, e6c, e6d, e6get, R6⟩ := reg_emit (B := B) (lo0 := lo0) (fun _ => g.bo + 2)
      (T := fun u => u = wh) (Src := fun _ r => r = src) (ASrc := fun _ => False)
      (Dfs := fun r => r = rh ∨ r = rt) h11 hd5 RH.lab
      (by intro j hj; have e := hop_jmp hj; subst e; exact ⟨by show wh < g5.bo; omega, rfl⟩)
      (by omega)
      (by intro i r hr
          rcases readAt_inv hr with ⟨op, hop, hro⟩ | ⟨_, hf⟩
          · right; right
            rcases hcel op (List.mem_of_getElem? hop) with ⟨_, e⟩ | ⟨_, e⟩
            · rw [e] at hro
              have h1 : r ∈ [src, rh].erase rh := hro
              have e' : [src, rh].erase rh = [src] := by simp [List.erase_cons, hsrh]
              rw [e'] at h1
              exact List.mem_singleton.1 h1
            · rw [e] at hro
              have h1 : r ∈ [src, rt].erase rt := hro
              have e' : [src, rt].erase rt = [src] := by simp [List.erase_cons, hsrt]
              rw [e'] at h1
              exact List.mem_singleton.1 h1
          · have hf : r ∈ ([] : List (Option Nat)).filterMap id := hf
            simp at hf)
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ ((if h = Need.none then [] else [Pole.hed src rh]) ++
            (if t = Need.none then [] else [Pole.tal src rt])).filterMap aliasDst := hr
          rw [List.nil_append] at hr
          obtain ⟨op, hop, hd'⟩ := List.mem_filterMap.1 hr
          rcases hcel op hop with ⟨_, e⟩ | ⟨_, e⟩
          · rw [e] at hd'; left; exact (Option.some.inj hd').symm
          · rw [e] at hd'; right; exact (Option.some.inj hd').symm)
      (by show (([] : List Nat) ++ ((if h = Need.none then [] else [Pole.hed src rh]) ++
            (if t = Need.none then [] else [Pole.tal src rt])).filterMap aliasDst).Nodup
          by_cases e1 : h = Need.none <;> by_cases e2 : t = Need.none <;> simp [e1, e2, aliasDst, n1, n2])
      (by intro r hr; cases hr)
      (by intro j hj r hr; have e := hop_jmp hj; subst e; simp [jmp0] at hr)
      (by intro j hj b2 hb2; have e := hop_jmp hj; subst e; rw [ehP b2 hb2]; rfl)
      (by intro h'; simp [twoWay] at h')
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ (((if h = Need.none then [] else [Pole.hed src rh]) ++
            (if t = Need.none then [] else [Pole.tal src rt])).flatMap poleRegs ++
              ([] : List (Option Nat)).filterMap id) := hr
          simp only [List.nil_append, List.filterMap_nil, List.append_nil] at hr
          obtain ⟨op, hop, hr'⟩ := List.mem_flatMap.1 hr
          rcases hcel op hop with ⟨_, e⟩ | ⟨_, e⟩
          · rw [e] at hr'
            have hr' : r ∈ [src, rh] := hr'
            simp at hr'
            omega
          · rw [e] at hr'
            have hr' : r ∈ [src, rt] := hr'
            simp at hr'
            omega)
      (by intro j hj hn
          first
            | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
            | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
            | exact absurd hj (hJ j))
    subst e6x
    have hd6 : g6.drop = false := e6d.trans hd5
    have low6 : ∀ x, x < g2.bo → HoonMap.get g6.blocks x = HoonMap.get g2.blocks x := by
      intro x hx
      rw [R6.keep x (by omega), RH.keep x (by omega), RT.keep x (by omega), R3.keep x (by omega), C_blocks]
    have hatm6 : HoonMap.get g6.blocks g1.bo = some ⟨[], [], Termin.hop ⟨[some src], g.bo⟩⟩ := by
      rw [low6 g1.bo (by omega)]; exact e2get
    -- the cell test
    have clqJ : ∀ j, j ∈ getJmps (Termin.clq src (jmp0 g5.bo) (jmp0 g1.bo)) → j = jmp0 g5.bo ∨ j = jmp0 g1.bo := by
      intro j hj
      have hj : j ∈ [jmp0 g5.bo, jmp0 g1.bo] := hj
      simpa using hj
    obtain ⟨e7x, e7bo, e7re, e7c, e7d, e7get, R7⟩ := reg_emit (B := B) (lo0 := lo0) (fun y => y)
      (T := fun u => u = g5.bo ∨ u = g1.bo) (Src := fun _ r => r = src) (ASrc := fun _ => False)
      (Dfs := fun _ => False) hrun hd6 R6.lab
      (by intro j hj
          rcases clqJ j hj with e | e
          · subst e; exact ⟨by show g5.bo < g6.bo; omega, Or.inl rfl⟩
          · subst e; exact ⟨by show g1.bo < g6.bo; omega, Or.inr rfl⟩)
      (by show lo0 ≤ g6.bo; omega)
      (by intro i r hr
          have h1 : r ∈ src :: (([] : List (Option Nat)).filterMap id ++ ([] : List (Option Nat)).filterMap id) :=
            read_nobody hr
          simp at h1
          exact Or.inr (Or.inr h1))
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ ([] : List Pole).filterMap aliasDst := hr
          simp at hr)
      (by show (([] : List Nat) ++ ([] : List Pole).filterMap aliasDst).Nodup; simp)
      (by intro r hr; cases hr)
      (by intro j hj r hr
          rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hr)
      (by intro j hj b2 hb2
          rcases clqJ j hj with e | e
          · subst e
            have hb2 : HoonMap.get g6.blocks g5.bo = some b2 := hb2
            rw [e6get] at hb2; cases hb2; rfl
          · subst e
            have hb2 : HoonMap.get g6.blocks g1.bo = some b2 := hb2
            rw [hatm6] at hb2; cases hb2; rfl)
      (by intro _ j hj
          rcases clqJ j hj with e | e <;> subst e <;> rfl)
      (by intro r hr
          have hr : r ∈ ([] : List Nat) ++ (([] : List Pole).flatMap poleRegs ++
            (src :: (([] : List (Option Nat)).filterMap id ++ ([] : List (Option Nat)).filterMap id))) := hr
          simp at hr
          omega)
      (by intro j hj hn
          first
            | (have e := hop_jmp hj; subst e; simp [jmp0] at hn)
            | (rcases clqJ j hj with e | e <;> subst e <;> simp [jmp0] at hn)
            | exact absurd hj (hJ j))
    subst e7x
    -- the seven runs of blocks, one after the other
    have R12 := R1.app R2 (T := fun u => nxt ≤ u) (S := fun _ r => r = src) (A := fun r => r = src)
      (D := fun r => r = res)
      (fun u hu => hu) (fun u hu => by have hu : g.bo ≤ u := hu; show nxt ≤ u; omega)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : g.bo ≤ j.there := (R2.jmp x b j hx hb hj).2.1
          omega)
      (fun x r _ _ hh => hh.elim) (fun x r _ hh => hh)
      (fun r hh => hh.elim) (fun r hh => hh)
      (fun r hh => hh) (fun r hh => hh.elim) (fun r _ hh => hh)
    have R123 := R12.app R3' (T := fun u => nxt ≤ u)
      (S := fun x r => r = src ∨ (g.bo + 2 ≤ x ∧ (r = ph ∨ r = pt))) (A := fun r => r = src)
      (D := fun r => r = res ∨ r = c)
      (fun u hu => hu) (fun u hu => by have hu : u = g.bo := hu; show nxt ≤ u; omega)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : j.there = g.bo := (R3'.jmp x b j hx hb hj).2.1
          show j.there < (if y < g1.bo then lo0 else y)
          rw [if_neg (by omega)]; omega)
      (fun x r _ _ hh => Or.inl (Or.inl hh)) (fun x r _ hh => Or.inr hh)
      (fun r hh => Or.inl hh) (fun r hh => hh.elim)
      (fun r hh => Or.inl hh) (fun r hh => Or.inr hh)
      (fun r h1 h2 => by have h1 : r = res := h1; have h2 : r = c := h2; omega)
    have RT' : Reg B lo0 g3 g4 lot (fun u => nxt ≤ u) (fun x r => t ≠ Need.none ∧ r = rt)
        (fun r => t ≠ Need.none ∧ r = rt)
        (fun r => (needHasNone t = true ∧ r = pt) ∨ (g3.re ≤ r ∧ r < g4.re)) :=
      RT.mono (by omega) (fun r hr => by have hr : gC.bo ≤ r := hr; show nxt ≤ r; omega) (fun x r _ hh => hh)
        (fun r hh => hh) (fun r hh => hh)
    have R1234 := R123.app RT' (T := fun u => nxt ≤ u)
      (S := fun x r => r = src ∨ (g.bo + 2 ≤ x ∧ (r = ph ∨ (t ≠ Need.none ∧ r = rt))))
      (A := fun r => r = src ∨ (t ≠ Need.none ∧ r = rt))
      (D := fun r => r = res ∨ r = c ∨ (needHasNone t = true ∧ r = pt) ∨ (g3.re ≤ r ∧ r < g4.re))
      (fun u hu => hu) (fun u hu => hu)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : gC.bo ≤ j.there := (RT.jmp x b j hx hb hj).2.1
          omega)
      (by intro x r hx hx' hh
          rcases hh with hh | ⟨h1, hh | hh⟩
          · exact Or.inl (Or.inl hh)
          · exact Or.inl (Or.inr ⟨h1, Or.inl hh⟩)
          · rcases hpt with ⟨nt, _, _⟩ | ⟨nt, e, _⟩
            · obtain ⟨y, b', hy, hyb, hyd, hylo⟩ := rdT nt
              exact Or.inr ⟨y, b', hy, by rw [hylo]; exact h1, hyb, by rw [hh]; exact hyd⟩
            · refine Or.inl (Or.inr ⟨h1, Or.inr ⟨?_, by rw [hh, e]⟩⟩)
              intro e0
              rw [e0] at nt
              simp [needHasNone] at nt)
      (fun x r hx hh => Or.inr ⟨by omega, Or.inr hh⟩)
      (fun r hh => Or.inl (Or.inl hh)) (fun r hh => Or.inr hh)
      (fun r hh => hh.elim (fun a => Or.inl a) (fun a => Or.inr (Or.inl a)))
      (fun r hh => Or.inr (Or.inr hh))
      (by intro r h1 h2
          have h1 : r = res ∨ r = c := h1
          have h2 : (needHasNone t = true ∧ r = pt) ∨ (g3.re ≤ r ∧ r < g4.re) := h2
          rcases h1 with h1 | h1 <;> rcases h2 with ⟨_, h2⟩ | h2 <;> omega)
    have RH' : Reg B lo0 g4 g5 loh (fun u => nxt ≤ u) (fun x r => h ≠ Need.none ∧ r = rh)
        (fun r => h ≠ Need.none ∧ r = rh)
        (fun r => (needHasNone h = true ∧ r = ph) ∨ (g4.re ≤ r ∧ r < g5.re)) :=
      RH.mono (by omega) (fun r hr => by have hr : wt ≤ r := hr; show nxt ≤ r; omega) (fun x r _ hh => hh)
        (fun r hh => hh) (fun r hh => hh)
    have R12345 := R1234.app RH' (T := fun u => nxt ≤ u)
      (S := fun x r => r = src ∨ (g.bo + 2 ≤ x ∧ ((h ≠ Need.none ∧ r = rh) ∨ (t ≠ Need.none ∧ r = rt))))
      (A := fun r => r = src ∨ (h ≠ Need.none ∧ r = rh) ∨ (t ≠ Need.none ∧ r = rt))
      (D := fun r => r = res ∨ r = c ∨ (needHasNone t = true ∧ r = pt) ∨ (g3.re ≤ r ∧ r < g4.re) ∨
        (needHasNone h = true ∧ r = ph) ∨ (g4.re ≤ r ∧ r < g5.re))
      (fun u hu => hu) (fun u hu => hu)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : wt ≤ j.there := (RH.jmp x b j hx hb hj).2.1
          omega)
      (by intro x r hx hx' hh
          rcases hh with hh | ⟨h1, hh | hh⟩
          · exact Or.inl (Or.inl hh)
          · rcases hph with ⟨nh, _, _⟩ | ⟨nh, e, _⟩
            · obtain ⟨y, b', hy, hyb, hyd, hylo⟩ := rdH nh
              exact Or.inr ⟨y, b', hy, by rw [hylo]; exact h1, hyb, by rw [hh]; exact hyd⟩
            · refine Or.inl (Or.inr ⟨h1, Or.inl ⟨?_, by rw [hh, e]⟩⟩)
              intro e0
              rw [e0] at nh
              simp [needHasNone] at nh
          · exact Or.inl (Or.inr ⟨h1, Or.inr hh⟩))
      (fun x r hx hh => Or.inr ⟨by omega, Or.inl hh⟩)
      (fun r hh => Or.inl (hh.elim Or.inl (fun a => Or.inr (Or.inr a)))) (fun r hh => Or.inr (Or.inl hh))
      (by intro r hh
          rcases hh with a | a | a | a
          · exact Or.inl a
          · exact Or.inr (Or.inl a)
          · exact Or.inr (Or.inr (Or.inl a))
          · exact Or.inr (Or.inr (Or.inr (Or.inl a))))
      (fun r hh => Or.inr (Or.inr (Or.inr (Or.inr hh))))
      (by intro r h1 h2
          have h1 : r = res ∨ r = c ∨ (needHasNone t = true ∧ r = pt) ∨ (g3.re ≤ r ∧ r < g4.re) := h1
          have h2 : (needHasNone h = true ∧ r = ph) ∨ (g4.re ≤ r ∧ r < g5.re) := h2
          rcases h1 with h1 | h1 | ⟨_, h1⟩ | h1 <;> rcases h2 with ⟨_, h2⟩ | h2 <;> omega)
    have R6' : Reg B lo0 g5 g6 (fun _ => g.bo + 2) (fun u => nxt ≤ u) (fun _ r => r = src) (fun _ => False)
        (fun r => r = rh ∨ r = rt) :=
      R6.mono (Nat.le_refl _) (fun r hr => by have hr : r = wh := hr; show nxt ≤ r; omega) (fun x r _ hh => hh)
        (fun r hh => hh) (fun r hh => hh)
    have R123456 := R12345.app R6' (T := fun u => nxt ≤ u) (S := fun _ r => r = src) (A := fun r => r = src)
      (D := fun r => r = res ∨ (g.re ≤ r ∧ r < g5.re))
      (fun u hu => hu) (fun u hu => hu)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : j.there = wh := (R6.jmp x b j hx hb hj).2.1
          omega)
      (by intro x r hx hx' hh
          rcases hh with hh | ⟨h1, ⟨e0, hh⟩ | ⟨e0, hh⟩⟩
          · exact Or.inl hh
          · refine Or.inr ⟨g5.bo, _, Nat.le_refl _, h1, e6get, ?_⟩
            rw [hh]
            show rh ∈ ([] : List Nat) ++ ((if h = Need.none then [] else [Pole.hed src rh]) ++
              (if t = Need.none then [] else [Pole.tal src rt])).filterMap aliasDst
            simp [e0, aliasDst]
          · refine Or.inr ⟨g5.bo, _, Nat.le_refl _, h1, e6get, ?_⟩
            rw [hh]
            show rt ∈ ([] : List Nat) ++ ((if h = Need.none then [] else [Pole.hed src rh]) ++
              (if t = Need.none then [] else [Pole.tal src rt])).filterMap aliasDst
            simp [e0, aliasDst])
      (fun x r _ hh => hh)
      (by intro r hh
          rcases hh with hh | ⟨e0, hh⟩ | ⟨e0, hh⟩
          · exact Or.inl hh
          · refine Or.inr ⟨by omega, g5.bo, _, Nat.le_refl _, e6get, ?_⟩
            rw [hh]
            show rh ∈ ((if h = Need.none then [] else [Pole.hed src rh]) ++
              (if t = Need.none then [] else [Pole.tal src rt])).filterMap aliasDst
            simp [e0, aliasDst]
          · refine Or.inr ⟨by omega, g5.bo, _, Nat.le_refl _, e6get, ?_⟩
            rw [hh]
            show rt ∈ ((if h = Need.none then [] else [Pole.hed src rh]) ++
              (if t = Need.none then [] else [Pole.tal src rt])).filterMap aliasDst
            simp [e0, aliasDst])
      (fun r hh => hh.elim)
      (by intro r hh
          rcases hh with a | a | ⟨_, a⟩ | a | ⟨_, a⟩ | a
          · exact Or.inl a
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩
          · exact Or.inr ⟨by omega, by omega⟩)
      (by intro r hh
          have hh : r = rh ∨ r = rt := hh
          exact Or.inr ⟨by omega, by omega⟩)
      (by intro r h1 h2
          have h2 : r = rh ∨ r = rt := h2
          rcases h1 with h1 | h1 | ⟨nt, h1⟩ | h1 | ⟨nh, h1⟩ | h1
          · rcases h2 with h2 | h2 <;> omega
          · rcases h2 with h2 | h2 <;> omega
          · have := pt_fr nt; rcases h2 with h2 | h2 <;> omega
          · rcases h2 with h2 | h2 <;> omega
          · have := ph_fr nh; rcases h2 with h2 | h2 <;> omega
          · rcases h2 with h2 | h2 <;> omega)
    have R7' : Reg B lo0 g6 g' (fun y => y) (fun u => nxt ≤ u) (fun _ r => r = src) (fun _ => False)
        (fun _ => False) :=
      R7.mono (Nat.le_refl _) (fun r hr => by have hr : r = g5.bo ∨ r = g1.bo := hr; show nxt ≤ r; omega)
        (fun x r _ hh => hh) (fun r hh => hh) (fun r hh => hh)
    have RA := R123456.app R7' (T := fun u => nxt ≤ u) (S := fun _ r => r = src) (A := fun r => r = src)
      (D := fun r => r = res ∨ (g.re ≤ r ∧ r < g5.re))
      (fun u hu => hu) (fun u hu => hu)
      (by intro x b j hx hb hj y hy hy' hlt
          have h1 : j.there = g5.bo ∨ j.there = g1.bo := (R7.jmp x b j hx hb hj).2.1
          rcases h1 with h1 | h1
          · omega
          · show j.there < (if y < g5.bo then (if y < g4.bo then (if y < g3.bo then
              (if y < g2.bo then (if y < g1.bo then lo0 else y) else y) else lot y) else loh y) else g.bo + 2)
            by_cases c5 : y < g5.bo
            · rw [if_pos c5]
              by_cases c4 : y < g4.bo
              · rw [if_pos c4]
                by_cases c3 : y < g3.bo
                · rw [if_pos c3, if_neg (by omega)]
                  exact hlt
                · rw [if_neg c3]
                  have := RT.lob y (by omega) c4
                  omega
              · rw [if_neg c4]
                have := RH.lob y (by omega) c5
                omega
            · rw [if_neg c5]; omega)
      (fun x r _ _ hh => Or.inl hh) (fun x r _ hh => hh)
      (fun r hh => Or.inl hh) (fun r hh => hh.elim)
      (fun r hh => hh) (fun r hh => hh.elim) (fun r _ hh => hh)
    have hmer := e1get
    rw [← R2.keep g.bo (by omega), ← low6 g.bo (by omega), ← R7.keep g.bo (by omega)] at hmer
    refine ⟨by omega, fun b2 hb2 => by rw [e7get] at hb2; cases hb2; rfl, _,
      RA.mono (Nat.le_refl _) (fun u hu => hu) (fun x r _ hh => ⟨(by intro e; cases e), hh⟩)
        (fun r hh => ⟨(by intro e; cases e), hh⟩)
        (fun r hh => hh.elim (fun a => Or.inl ⟨hn, a⟩) (fun a => Or.inr ⟨a.1, by omega⟩)),
      fun _ => ⟨g.bo, _, Nat.le_refl _, hmer, ?_, ?_⟩⟩
    · show res ∈ [res] ++ ([] : List Pole).filterMap aliasDst
      simp
    · have b1 : g.bo < g1.bo := by omega
      have b2 : g.bo < g2.bo := by omega
      have b3 : g.bo < g3.bo := by omega
      have b4 : g.bo < g4.bo := by omega
      have b5 : g.bo < g5.bo := by omega
      have b6 : g.bo < g6.bo := by omega
      simp [b1, b2, b3, b4, b5, b6]

#print axioms softWalk_reg

end Formalization.SkaModel.Total
