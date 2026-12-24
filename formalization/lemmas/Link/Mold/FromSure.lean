import lemmas.Link.Mold.Lazy
import lemmas.Link.Lib.SetOps
import lemmas.Hoon.Axis
import lemmas.Compiler.Axes
import lemmas.Pill.Facts

/-!
# `+from-sure` at the look set of the model (helper k2)

A PORT of the dead `lemmas/Compiler/CompFrom.lean` (`cf_loop`, `cf_peg_gate`, `comp_from_sure`: the scripts are
unchanged) from `CSet` to `LS`, on a context `ctx` of which only the core of layer 2 at `1048575` is known, with
`runIn_l2` of track LIB for `+run:in`.  The side condition `h0` of `from_sure_gate`: no look is `0`.  There
`(peg axe 0)` does not return, and since 2026-12-23 (track GRD) the model's `fromSure` is `none` there too, so a
return of the model gives `h0` (`fromSure_nz`) and the link of the arm carries no hypothesis about the looks.
-/

namespace Formalization
namespace Link

open Nock Pill Hoon SkaModel SkaModel.Comp Compiler

variable {ctx : Noun}

theorem fs_layer1 (hc : slot? 1048575 ctx = some layer2) : slot? 2097151 ctx = some layer1 := by
  have h := slot_bit 1048575 (by decide) 1 (by decide) ctx
  rw [hc] at h
  rw [show (2097151 : Nat) = 2 * 1048575 + 1 from rfl, h]
  exact (slot_three layer2).symm.trans layer2_layer1

theorem fs_arith : AddIn layer1 ∧ ModIn layer1 ∧ MulIn layer1 ∧ DivIn layer1 := by
  obtain ⟨ha, _, hm, _, _, _, _, _, _, _, hdv, hmd⟩ := Hoon.arith_layer1
  exact ⟨ha, hmd, hm, hdv⟩

theorem fs_run_in_arm (d : Noun) :
    nock d in.run.arm = some (C in.run.battery (C (C (C (A 0) (A 15)) (C (A 0) (C (A 0) (A 0)))) d)) := by
  nock_open in.run.arm; simp only [nock_exec]

/-- The loop of `+from-sure`: the need of the noun at `axe` as a need of the noun that holds it. -/
theorem fs_loop (hc : slot? 1048575 ctx = some layer2) (B L : Noun) (ned : Need) :
    ∀ axe, 1 ≤ axe →
    nock (C comp.from_sure.loop (C B (C (C (A axe) (C (needNoun ned) L)) ctx))) comp.from_sure.loop
      = some (needNoun (fromPath ned axe)) := by
  have hl1 := fs_layer1 hc
  have har := fs_arith
  intro axe
  induction axe using Nat.strongRecOn with
  | ind axe ih =>
    intro ha
    by_cases a1 : axe = 1
    · subst a1
      nock_open comp.from_sure.loop
      rw [fromPath.eq_def]
      simp [nock_exec]
    · have h2 : 2 ≤ axe := by omega
      have hcap := cap_gate layer1 har.2.2.2 axe h2
      have hmas := mas_gate layer1 har axe h2
      have hm1 : 1 ≤ masF axe := masF_pos axe h2
      have ihm := ih (masF axe) (by rw [masF_eq_mas]; exact mas_lt axe h2) hm1
      have hne : ¬ (1 = axe) := by omega
      nock_open comp.from_sure.loop
      rw [fromPath.eq_def]
      rcases (capF_eq_cap axe ▸ SkaModel.cap_cases axe h2 : capF axe = 2 ∨ capF axe = 3) with hc2 | hc3
      · simp [nock_exec, hl1, hne, cap_arm, cap.arm_at, hcap, hc2, mas_arm, mas.arm_at, hmas, ihm,
          show ¬ axe ≤ 1 by omega, ← capF_eq_cap, ← masF_eq_mas, needNoun, Tag.none]
      · simp [nock_exec, hl1, hne, cap_arm, cap.arm_at, hcap, hc3, mas_arm, mas.arm_at, hmas, ihm,
          show ¬ axe ≤ 1 by omega, ← capF_eq_cap, ← masF_eq_mas, needNoun, Tag.none]

/-- The battery of the gate `|=(x=@ (peg axe x))`. -/
def fsPegBat : Noun :=
  C (A 8) (C (C (A 9) (C (A 46) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10)
    (C (C (A 6) (C (C (A 0) (A 124)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))

theorem fs_peg_gate (hc : slot? 1048575 ctx = some layer2) (B L : Noun) (axe y : Nat) (ha : 1 ≤ axe) (hy : 1 ≤ y) :
    nock (C fsPegBat (C (A y) (C B (C (C (A axe) L) ctx)))) fsPegBat = some (A (pegF axe y)) := by
  have hl1 := fs_layer1 hc
  have hp := peg_gate layer1 fs_arith axe ha y hy
  unfold fsPegBat
  simp [nock_exec, hl1, peg_arm, peg.arm_at, hp]

theorem fs_setOne (a : Nat) : HoonSet.toNoun (setOne a : LS) = C (A a) (C (A 0) (A 0)) := by
  have h := ls_putIn (HoonSet.empty : LS) a
  rw [HoonSet.toNoun_empty] at h
  simp only [putInF, Option.some.injEq] at h
  exact h.symm

/-- **`+from-sure`**, with no look at axis `0`. -/
theorem from_sure_gate (lib : Lib) (hc : slot? 1048575 ctx = some layer2) (axe : Nat) (sur : Sure LS)
    (h0 : ∀ y ∈ HoonSet.toList sur.lok, y ≠ 0) :
    nock (C comp.from_sure.battery (C (C (A axe) (sureNoun sur)) ctx)) comp.from_sure.battery
      = (fromSure axe sur).map sureNoun := by
  obtain ⟨ned, lok⟩ := sur
  simp only at h0
  have hz : ¬ (0 ∈ HoonSet.toList lok) := fun h => h0 0 h rfl
  have hrun : ∀ (B : Noun), 1 ≤ axe →
      nock (C in.run.battery (C (C fsPegBat (C (A 0) (C B (C (C (A axe) (C (needNoun ned)
        (HoonSet.toNoun lok))) ctx)))) (C in.battery (C (HoonSet.toNoun lok) layer2)))) in.run.battery
        = some (HoonSet.toNoun (setRun (pegF axe) lok)) := by
    intro B ha
    exact nock_of_minkR (runIn_l2 lib (pegF axe) rfl
      (fun y hy gul tr => minkR_of_nock lib gul tr (fs_peg_gate hc B _ axe y ha (Nat.pos_of_ne_zero (h0 y hy)))) (A 0) [])
  have hl := fs_loop hc comp.from_sure.battery (HoonSet.toNoun lok) ned
  simp only [sureNoun]
  nock_open comp.from_sure.battery
  by_cases a0 : axe = 0
  · subst a0; simp [nock_exec, fromSure]
  have ha : 1 ≤ axe := Nat.pos_of_ne_zero a0
  have ha0 : ¬ (0 = axe) := fun h => a0 h.symm
  have hr := hrun comp.from_sure.battery ha
  have hl' := hl axe ha
  cases ned with
  | none =>
    by_cases a1 : axe = 1
    · subst a1; simp [nock_exec, fromSure, hz, needNoun, Tag.none]
    have ha1 : ¬ (1 = axe) := fun h => a1 h.symm
    cases hi : HoonSet.isEmpty lok with
    | true =>
      have hn := (ls_isEmpty_noun lok).1 hi
      simp [nock_exec, fromSure, hz, needNoun, Tag.none, hn, ha0, ha1, a0, a1, hi, fs_setOne, sureNoun]
    | false =>
      have hn : ¬ (A 0 = HoonSet.toNoun lok) := fun h => by
        rw [(ls_isEmpty_noun lok).2 h.symm] at hi; cases hi
      simp only [needNoun, Tag.none, fsPegBat] at hr
      simp [nock_exec, fromSure, hz, needNoun, Tag.none, hn, ha0, ha1, a0, a1, hi, hc, in_arm,
        in.arm_at, in.run.arm_at, fs_run_in_arm, hr, sureNoun]
  | pair p q =>
    obtain ⟨a, b, hp⟩ : ∃ a b, needNoun p = C a b := by cases p <;> exact ⟨_, _, rfl⟩
    simp only [needNoun, fsPegBat, hp] at hr hl'
    simp [nock_exec, fromSure, hz, needNoun, hp, ha0, a0, hc, in_arm, in.arm_at, in.run.arm_at,
      fs_run_in_arm, hr, hl', sureNoun]
  | both r h t =>
    simp only [needNoun, fsPegBat, Tag.both] at hr hl'
    simp [nock_exec, fromSure, hz, needNoun, Tag.both, Tag.none, ha0, a0, hc, in_arm, in.arm_at,
      in.run.arm_at, fs_run_in_arm, hr, hl', sureNoun]
  | this r =>
    simp only [needNoun, fsPegBat, Tag.this] at hr hl'
    simp [nock_exec, fromSure, hz, needNoun, Tag.this, Tag.none, ha0, a0, hc, in_arm, in.arm_at,
      in.run.arm_at, fs_run_in_arm, hr, hl', sureNoun]
  | lax g r h t =>
    simp only [needNoun, fsPegBat, Tag.lax] at hr hl'
    simp [nock_exec, fromSure, hz, needNoun, Tag.lax, Tag.none, ha0, a0, hc, in_arm, in.arm_at,
      in.run.arm_at, fs_run_in_arm, hr, hl', sureNoun]

/-- Where the model's `+from-sure` returns, no look is `0` (the guard of `fromSure`). -/
theorem fromSure_nz {axe : Nat} {sur r : Sure LS} (he : fromSure axe sur = some r) :
    ∀ y ∈ HoonSet.toList sur.lok, y ≠ 0 := by
  intro y hy hy0
  subst hy0
  unfold fromSure at he
  by_cases ha : axe = 0
  · rw [if_pos ha] at he; cases he
  · rw [if_neg ha, if_pos hy] at he; cases he

end Link
end Formalization

#print axioms Formalization.Link.from_sure_gate
#print axioms Formalization.Link.fromSure_nz
