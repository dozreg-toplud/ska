import lemmas.Compiler.CompRunRes

/-!
# What the runs of the plain class return: the leaves and `%7`

`ResFor`, `ResForR` (what a run returns on every goal with `GInv`), the results of the leaves
(`res_n0`, `res_n1`) and of `%7`: **`resT_seven`**, the case stated once against any two models in
`CM` (track M23, by `gres_comp`), and `res_n7`, its instance at `runLC`.  Since track M23 the results
of `%3`, `%4`, `%5`, `%2`, cons and `%10` against `runLC`, and the induction `res_all` / `runResL`
over the plain class (`PlainOk`), are in `CompRunStRes.lean`, the instances of the cases stated once
there; their tails (`tail_all`, `tail_fresh`, `tail_bunt`, `res_last`, `res_cons_next`) are gone.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- What a run of `n` against `R` returns, on every goal with the invariant (moved here from
`CompRunDirectMonoP.lean` by track M23). -/
def ResForR (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (n : Nomm)
    (region : List Nat) : Prop :=
  ∀ (goal : CGoalL CSet) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet), GInv g goal →
    R n goal region g = some (nex, g') → GRes g goal g' nex

/-- What a run of `n` returns, on every goal with the invariant. -/
def ResFor (env : CallEnv) (msup : Option Nomm) (n : Nomm) (region : List Nat) : Prop :=
  ∀ (goal : CGoalL CSet) (g g' : Gen (TreapMap mugF)) (nex : NextL CSet), GInv g goal →
    runLC env msup n goal region g = some (nex, g') → GRes g goal g' nex

/-- A result that asks nothing. -/
theorem gres_bunt {g g' : Gen (TreapMap mugF)} {goal : CGoalL CSet} {j : Jmp} (hr : g.re ≤ g'.re)
    (hb : g.bo ≤ g'.bo) (hd : g'.drop = false) (hj : JmpIn (· < g'.re) j) :
    GRes g goal g' ⟨Lazy.ofSure Sure.bunt, j⟩ :=
  ⟨hr, hb, ginv_bunt_j hd hj, fun x hx => by simp [lregs_bunt] at hx⟩

/-- `+simple-next` of a goal with the invariant. -/
theorem simpleNextL_res {g g1 : Gen (TreapMap mugF)} {goal : CGoalL CSet} {nex : NextL CSet} (hi : GInv g goal)
    (e : simpleNextL goal g = some (nex, g1)) : GRes g goal g1 nex := by
  obtain ⟨l, b, d⟩ := (km_simpleNextL _).keep g _ g1 e
  cases goal with
  | next laz th =>
    simp only [simpleNextL, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨Nat.le_refl _, Nat.le_refl _, hi, fun x hx => Or.inr hx⟩
  | done =>
    simp only [simpleNextL] at e
    obtain ⟨r, g5, h5, e⟩ := bind_some e
    rw [re_apply] at h5
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    obtain ⟨o, g6, h6, e⟩ := bind_some e
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨l6, b6, d6⟩ := (KM.emit' _).keep _ _ g6 h6
    refine ⟨l, b, ⟨linv_reg (show g.re < g6.re by simp at l6; omega), d.trans hi, jmpIn_jmp0 _ _⟩, fun x hx => ?_⟩
    simp [lregs_ofSure, flattenNeed] at hx
    exact Or.inl (by omega)
  | pick z o =>
    simp only [simpleNextL] at e
    obtain ⟨r, g5, h5, e⟩ := bind_some e
    rw [re_apply] at h5
    simp only [Option.some.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    obtain ⟨o', g6, h6, e⟩ := bind_some e
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨l6, b6, d6⟩ := (KM.emit' _).keep _ _ g6 h6
    refine ⟨l, b, ⟨linv_reg (show g.re < g6.re by simp at l6; omega), d.trans hi.1, jmpIn_jmp0 _ _⟩, fun x hx => ?_⟩
    simp [lregs_ofSure, flattenNeed] at hx
    exact Or.inl (by omega)

/-- The mode of a goal with the invariant. -/
theorem ginv_drop {g : Gen (TreapMap mugF)} {goal : CGoalL CSet} (h : GInv g goal) : g.drop = false := by
  cases goal with
  | next laz th => exact h.2.1
  | pick z o => exact h.1
  | done => exact h

/-! ## The cases -/

theorem km_drop {α : Type} {m : CM (TreapMap mugF) α} (hm : KM m) {g g' : Gen (TreapMap mugF)} {x : α}
    (h : m g = some (x, g')) (hd : g.drop = false) : g.re ≤ g'.re ∧ g.bo ≤ g'.bo ∧ g'.drop = false :=
  let k := hm.keep g x g' h; ⟨k.1, k.2.1, k.2.2.trans hd⟩

theorem re_step {g g1 : Gen (TreapMap mugF)} {r : Nat} (h : (re : CM (TreapMap mugF) Nat) g = some (r, g1)) :
    r = g.re ∧ g1 = { g with re := g.re + 1 } := by
  rw [re_apply] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩

theorem res_n0 (env : CallEnv) (msup : Option Nomm) (ax : Nat) (region : List Nat) :
    ResFor env msup (Nomm.n0 ax) region := by
  intro goal g g' nex hi h
  have hd := ginv_drop hi
  simp only [runLC, runLCG] at h
  split at h
  · obtain ⟨l, b, d⟩ := km_drop (km_bombL _) h hd
    simp only [bombL] at h
    obtain ⟨o, g1, e1, h⟩ := bind_some h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact gres_bunt l b d (jmpIn_jmp0 _ _)
  · obtain ⟨nex0, g1, e1, h⟩ := bind_some h
    have S := simpleNextL_res hi e1
    split at h
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact S
    · cases hf : Lazy.fromL ax nex0.laz with
      | none => simp [hf] at h
      | some laz' =>
        simp only [hf, pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨l, b, ⟨i, d, j⟩, s⟩ := S
        obtain ⟨i', r'⟩ := fromL_inv i hf
        exact ⟨l, b, ⟨i', d, j⟩, fun x hx => s x (by rw [← r']; exact hx)⟩

theorem res_n1 (env : CallEnv) (msup : Option Nomm) (k : Noun) (region : List Nat) :
    ResFor env msup (Nomm.n1 k) region := by
  intro goal g g' nex hi h
  have hd := ginv_drop hi
  cases goal with
  | done =>
    simp only [runLC, runLCG] at h
    obtain ⟨r, g1, e1, h⟩ := bind_some h
    obtain ⟨o, g2, e2, h⟩ := bind_some h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨l1, b1, d1⟩ := km_drop KM.re' e1 hd
    obtain ⟨l2, b2, d2⟩ := km_drop (KM.emit' _) e2 d1
    exact gres_bunt (by omega) (by omega) d2 (jmpIn_jmp0 _ _)
  | pick z o =>
    simp only [runLC, runLCG] at h
    split at h
    · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact gres_bunt (Nat.le_refl _) (Nat.le_refl _) hd hi.2.1
    · split at h
      · simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact gres_bunt (Nat.le_refl _) (Nat.le_refl _) hd hi.2.2
      · obtain ⟨l, b, d⟩ := km_drop (km_bombL _) h hd
        simp only [bombL] at h
        obtain ⟨o', g1, e1, h⟩ := bind_some h
        simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact gres_bunt l b d (jmpIn_jmp0 _ _)
  | next laz th =>
    simp only [runLC, runLCG] at h
    obtain ⟨o, g1, e1, h⟩ := bind_some h
    simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨l, b, d⟩ := km_drop (km_medeL _ _ _) e1 hd
    exact gres_bunt l b d (jmpIn_jmp0 _ _)

/-- **What `%7` returns, against any two models in `CM`** (track M23): `q` against `R1`, then `p` against
`R0` at the goal `q` returned (`hR`, the model's equation of the case), by `gres_comp`. -/
theorem resT_seven (R0 R1 : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p q : Nomm)
    (region : List Nat) (hR : ∀ goal, R0 (Nomm.n7 p q) goal region = R1 q goal region >>= fun nex => R0 p nex.goal region)
    (hq : ResForR R1 q region) (hp : ResForR R0 p region) : ResForR R0 (Nomm.n7 p q) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  obtain ⟨nex1, g1, e1, h⟩ := bind_some h
  have R1 := hq _ _ _ _ hi e1
  exact gres_comp R1 (hp _ _ _ _ R1.2.2.1 h)

/-- **What `%7` returns**: the instance of `resT_seven` at `runLC`. -/
theorem res_n7 {env : CallEnv} {msup : Option Nomm} {p q : Nomm} {region : List Nat}
    (ihq : ResFor env (some p) q region) (ihp : ResFor env msup p region) : ResFor env msup (Nomm.n7 p q) region :=
  resT_seven (runLC env msup) (runLC env (some p)) p q region (fun goal => by simp only [runLC, runLCG]) ihq ihp

/-- A run from a state reached from an earlier one, the goal's registers
fresh or the earlier goal's. -/
theorem gres_pre {g g1 g' : Gen (TreapMap mugF)} {goal goal' : CGoalL CSet} {nex : NextL CSet}
    (R : GRes g1 goal' g' nex) (hl : g.re ≤ g1.re) (hb : g.bo ≤ g1.bo)
    (hs : ∀ x ∈ gregs goal', g.re ≤ x ∨ x ∈ gregs goal) : GRes g goal g' nex := by
  obtain ⟨l, b, i, s⟩ := R
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases s x hx with e | e
  · exact Or.inl (by omega)
  · exact hs x e

end Compiler
end Formalization
