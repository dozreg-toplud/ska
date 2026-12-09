import lemmas.Compiler.CompRunStSixSoft
import lemmas.Compiler.CompRunStFive

/-! # `%3` and `%4` of `+run` on any run state `M : RunSt` (track K39)

The two cases (lines 4091 to 4141 of `desk/lib/nock-compilation.hoon`) have ONE part: a head by the
goal, then `p` into a fresh register's goal, in tail position.  Only the `%next` branch of the head
reads `soft.gen` (through `+collapse-lazy-atom`); under `%pick` and `%done` it is `+re` and `+emit`.
The model text is stated ONCE on `M : RunSt` with `+collapse-lazy-atom` a parameter `cla`:

* `fourM`, `threeM`: the cases (at `MS` with `collapseLazyAtomLS` they ARE the cases of `runLCS2`:
  `runLCS2_n4`, `runLCS2_n3`, at every goal);
* `fourM_done`, `fourM_pick`, `threeM_done`, `threeM_pick`: the head as one step;
* **`linkM_four`**, **`linkM_three`**: the pill's case against the model, from the link of `p` at
  the goals of a register;
* **`res_fourM`**, **`res_threeM`**: the result `GRes`, from the result of `p` at those goals.

Since track M15 `fourM`, `threeM`, their steps, `linkM_four`, `linkM_three` (and `ClaAt`, `ClaRes`,
`forlG`, `forl_apply` of `CompRunStFive.lean`) are in `CompRunStLeaf.lean`, under the first copy of
the cases (`CompRunLeafL.lean`), so that every copy is an instance (`linkT_four`, `linkT_three`);
this file keeps the results and the cases of `runLCS2`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The results

(The cases `fourM`, `threeM`, their steps (`doneG`, `doneBlocks_apply`, `fourM_done`, ...,
`threeM_next_some`) and the links `linkM_four`, `linkM_three` are in `CompRunStLeaf.lean` since
track M15.) -/

/-- **The result of the case `%4` on `M`**, from the result of `p` at the goals of a register (under
`%next` from what `+collapse-lazy-atom` keeps, track K40). -/
theorem res_fourM {M : RunSt} {cla : NextL CSet → M.M (Option (Nat × Nat))}
    {rp : CGoalL CSet → List Nat → M.M (NextL CSet)} {region : List Nat} (goal : CGoalL CSet)
    (hcla : ∀ laz th, goal = CGoalL.next laz th → ClaRes M cla laz th)
    (ih : ∀ r o, ResAt M rp region (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o))) (s s' : M.σ)
    (nex : NextL CSet) (hi : GInv (M.g s) goal) (h : fourM M cla rp goal region s = some (nex, s')) :
    GRes (M.g s) goal (M.g s') nex := by
  have hd := ginv_drop hi
  cases goal with
  | next laz th =>
    obtain ⟨args, there⟩ := th
    have hR := hcla laz _ rfl
    rcases ecl : cla ⟨laz, ⟨args, there⟩⟩ s with _ | ⟨a, s1⟩
    · rw [fourM_next_fail M cla rp laz _ region s ecl] at h; cases h
    · obtain ⟨k1, k2, d1⟩ := hR s s1 a hd ecl
      rcases a with _ | ⟨pro, th'⟩
      · cases args with
        | cons a0 rest => rw [fourM_next_cons M cla rp laz a0 rest there region s s1 ecl] at h; cases h
        | nil =>
          rw [fourM_next_nil M cla rp laz there region s s1 ecl] at h
          have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact d1)) h
          rw [M.g_up] at R
          exact gres_fresh R (by omega) (by rw [cf_emitG_re]; show (M.g s).re ≤ (M.g s1).re + 1 + 1; omega)
            (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (M.g s1).bo + 1; omega)
      · rw [fourM_next_some M cla rp laz _ region s s1 pro th' ecl] at h
        have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact d1)) h
        rw [M.g_up] at R
        exact gres_fresh R k1 (by rw [cf_emitG_re]; show (M.g s).re ≤ (M.g s1).re + 1; omega)
          (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (M.g s1).bo + 1; omega)
  | done =>
    rw [fourM_done] at h
    have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd)) h
    rw [M.g_up] at R
    exact gres_fresh R (by omega) (by rw [cf_emitG_re]; show (M.g s).re ≤ (M.g s).re + 1 + 1; omega)
      (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (M.g s).bo + 1; omega)
  | pick z o =>
    rw [fourM_pick] at h
    have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd)) h
    rw [M.g_up] at R
    exact gres_fresh R (by omega) (by rw [cf_emitG_re]; show (M.g s).re ≤ (M.g s).re + 1 + 1; omega)
      (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (M.g s).bo + 1; omega)

theorem doneG_re (g : Gen (TreapMap mugF)) : (doneG g).re = g.re + 1 + 1 := by
  unfold doneG; rw [cf_emitG_re, cf_emitG_re]

theorem doneG_bo (g : Gen (TreapMap mugF)) : (doneG g).bo = g.bo + 1 + 1 := by
  unfold doneG; rw [cf_emitG_bo, cf_emitG_bo]

/-- **The result of the case `%3` on `M`**, at every goal (track K41: under `%next` from what
`+collapse-lazy-atom` keeps, and from the result of `p` at the goal itself where `+none-equivalent`
says yes). -/
theorem res_threeM {M : RunSt} {cla : NextL CSet → M.M (Option (Nat × Nat))}
    {rp : CGoalL CSet → List Nat → M.M (NextL CSet)} {region : List Nat} (goal : CGoalL CSet)
    (hcla : ∀ laz th, goal = CGoalL.next laz th → ClaRes M cla laz th)
    (ihg : ∀ laz th, goal = CGoalL.next laz th → Lazy.noneEquivalentL laz = true → ResAt M rp region goal)
    (ih : ∀ r o, ResAt M rp region (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o))) (s s' : M.σ)
    (nex : NextL CSet) (hi : GInv (M.g s) goal) (h : threeM M cla rp goal region s = some (nex, s')) :
    GRes (M.g s) goal (M.g s') nex := by
  have hd := ginv_drop hi
  cases goal with
  | next laz th =>
    obtain ⟨args, there⟩ := th
    by_cases hne : Lazy.noneEquivalentL laz = true
    · rw [threeM_next_ne M cla rp laz _ region s hne] at h
      exact ihg laz _ rfl hne s nex s' hi h
    · have hne' : Lazy.noneEquivalentL laz = false := by simpa using hne
      have hR := hcla laz _ rfl
      rcases ecl : cla ⟨laz, ⟨args, there⟩⟩ s with _ | ⟨a, s1⟩
      · rw [threeM_next_fail M cla rp laz _ region s hne' ecl] at h; cases h
      · obtain ⟨k1, k2, d1⟩ := hR s s1 a hd ecl
        rcases a with _ | ⟨r, o⟩
        · rw [threeM_next_none M cla rp laz _ region s s1 hne' ecl] at h; cases h
        · rw [threeM_next_some M cla rp laz _ region s s1 r o hne' ecl] at h
          have e1 := forlG_re r o (M.g s1)
          have e2 := forlG_bo r o (M.g s1)
          have hd2 : (forlG r o (M.g s1)).drop = false := by rw [forlG_drop]; exact d1
          have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd2)) h
          rw [M.g_up] at R
          exact gres_fresh R (by omega)
            (by rw [cf_emitG_re]; show (M.g s).re ≤ (forlG r o (M.g s1)).re + 1; omega)
            (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (forlG r o (M.g s1)).bo + 1; omega)
  | pick z o =>
    rw [threeM_pick] at h
    have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd)) h
    rw [M.g_up] at R
    exact gres_fresh R (Nat.le_refl _) (by rw [cf_emitG_re]; show (M.g s).re ≤ (M.g s).re + 1; omega)
      (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (M.g s).bo + 1; omega)
  | done =>
    rw [threeM_done] at h
    have hdG : (doneG (M.g s)).drop = false := by
      unfold doneG; rw [cf_emitG_drop, cf_emitG_drop]; exact hd
    have R := ih _ _ _ _ _ (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hdG)) h
    rw [M.g_up] at R
    have e1 := doneG_re (M.g s)
    have e2 := doneG_bo (M.g s)
    exact gres_fresh R (by omega)
      (by rw [cf_emitG_re]; show (M.g s).re ≤ (doneG (M.g s)).re + 1; omega)
      (by rw [cf_emitG_bo]; show (M.g s).bo ≤ (doneG (M.g s)).bo + 1; omega)

/-! ## The cases of `runLCS2` -/

/-- **The case `%4` of `runLCS2` is `fourM` at `MS`** with `collapseLazyAtomLS`, at EVERY goal. -/
theorem runLCS2_n4 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n4 p) goal region
      = fourM MS collapseLazyAtomLS (runLCS2 env snd sup p) goal region := by
  cases goal <;> simp only [runLCS2, fourM, lift_S] <;> rfl

/-- **The case `%3` of `runLCS2` is `threeM` at `MS`** with `collapseLazyAtomLS`, at EVERY goal. -/
theorem runLCS2_n3 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n3 p) goal region
      = threeM MS collapseLazyAtomLS (runLCS2 env snd sup p) goal region := by
  cases goal <;> simp only [runLCS2, threeM, lift_S] <;> rfl

end Compiler
end Formalization

#check @Formalization.Compiler.fourM
#check @Formalization.Compiler.threeM
#check @Formalization.Compiler.linkM_four
#check @Formalization.Compiler.linkM_three
#check @Formalization.Compiler.res_fourM
#check @Formalization.Compiler.res_threeM
#check @Formalization.Compiler.runLCS2_n4
#check @Formalization.Compiler.runLCS2_n3
#print axioms Formalization.Compiler.linkM_four
#print axioms Formalization.Compiler.linkM_three
#print axioms Formalization.Compiler.res_fourM
#print axioms Formalization.Compiler.res_threeM
#print axioms Formalization.Compiler.runLCS2_n4
#print axioms Formalization.Compiler.runLCS2_n3
#check @Formalization.Compiler.threeM_next_ne
#check @Formalization.Compiler.threeM_next_fail
#check @Formalization.Compiler.threeM_next_none
#check @Formalization.Compiler.threeM_next_some
