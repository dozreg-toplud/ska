import lemmas.Compiler.CompRunFiveL

/-! # The results of `+run`'s cases on any run state, and against a model in `CM` (track M19)

The results (`GRes`) of the cases stated once on the run state `M : RunSt`, moved here unchanged by
track M19 so that they sit ABOVE the copies of the towers (`CompRunRRes.lean` imports this file):

* from `CompRunStCons.lean` (tracks K23, K24): `res_consTailM`, `res_consNextM`, **`res_consM`**,
  **`res_tenM`**;
* from `CompRunStFive.lean` (track K38): **`res_fiveM`**;
* from `CompRunStUnary.lean` (tracks K39 to K41): **`res_fourM`**, `doneG_re`, `doneG_bo`,
  **`res_threeM`**.

New: **`resT_cons`**, **`resT_ten`**, **`resT_five`**, **`resT_four`**, **`resT_three`**: what the case
returns against ANY model `R` in `CM` whose case is the text on `MT` (the model equation is the one
hypothesis on `R`), from `ResForR` of the parts.  Their instances are `res_consR`, `res_n10R`,
`res_n5R`, `res_n4R`, `res_n3R` (`CompRunRRes.lean`) and their copies; `res_n2R` is the instance of
`resT_ind` (`CompRunStInd.lean`).

**Track M23**: the file sits ABOVE `CompRunFiveL.lean` (it imports that file only; `ResAt` moved here
from `CompRunStSix.lean`), so that the originals of the results against `runLC` are instances too:
`res_n3`, `res_n4`, `res_n5`, `res_n2`, `res_cons`, `res_n10` (moved here from `CompRunResAll.lean`
with their statements) and, unchanged, `res_all`, `runResL`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The result of the cons case on `M` -/

/-- **The result of the tail** (`consTailM`, shared by cons and `%10`): from needs `hed`, `tel`
with the invariant and no register twice, a goal with the invariant whose registers are theirs or
fresh. -/
theorem res_consTailM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {p q : Nomm} {region : List Nat} (hP : ResM M rp region) (hQ : ResM M rq region) {hed tel : Lazy CSet} {o : Nat}
    {s s' : M.σ} {nex : NextL CSet} (ih : LInv (M.g s).re (M.g s).bo hed) (it : LInv (M.g s).re (M.g s).bo tel)
    (hd : (M.g s).drop = false) (nd : (lregs hed ++ lregs tel).Nodup)
    (h : consTailM M cd rp rq p q region hed tel o s = some (nex, s')) :
    (M.g s).re ≤ (M.g s').re ∧ (M.g s).bo ≤ (M.g s').bo ∧ GInv (M.g s') nex.goal ∧
      ∀ x ∈ lregs nex.laz, x ∈ lregs hed ++ lregs tel ∨ (M.g s).re ≤ x := by
  simp only [consTailM] at h
  obtain ⟨nexh, s2, e2, h⟩ := RunSt.bind_some h
  obtain ⟨n2, s3, e3, h⟩ := RunSt.bind_some h
  obtain ⟨n2', s4, e4, h⟩ := RunSt.bind_some h
  obtain ⟨n1, s5, e5, e6⟩ := RunSt.bind_some h
  replace e2 := RunSt.lift_some e2
  replace e4 := RunSt.lift_some e4
  replace e6 := RunSt.lift_some e6
  obtain ⟨r2, b2, d2, i2, j2, rg2⟩ := pastL_inv ih (jmpIn_jmp0 _ _) e2
  have hq : GInv (M.g s2) (CGoalL.next tel nexh.th) := ⟨linv_mono it (by omega) b2, d2.trans hd, j2⟩
  have R2 := hQ _ _ _ _ hq e3
  have R1 := hP _ _ _ _ (tail_pgoal hq i2 R2 e4).1 e5
  obtain ⟨l, b, i, sr⟩ := tail_res hq i2 (by rw [rg2]; exact nd) R2 e4 R1 e6
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sr x hx with e | e
  · rw [rg2] at e
    exact Or.inl e
  · exact Or.inr (by omega)

/-- The result of the `%next` branch of the cons case on `M`. -/
theorem res_consNextM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {p q : Nomm} {region : List Nat} (hP : ResM M rp region) (hQ : ResM M rq region) {laz : Lazy CSet} {th : Jmp}
    {s s' : M.σ} {nex : NextL CSet} (hi : GInv (M.g s) (CGoalL.next laz th))
    (h : consNextM M cd rp rq p q region laz th s = some (nex, s')) :
    GRes (M.g s) (CGoalL.next laz th) (M.g s') nex := by
  simp only [consNextM] at h
  obtain ⟨⟨hed, tel, o⟩, s1, e1, h⟩ := RunSt.bind_some h
  replace e1 := RunSt.lift_some e1
  obtain ⟨l1, b1, d1, ih, it, nd, src⟩ := splitL_inv hi e1
  obtain ⟨l, b, i, sr⟩ := res_consTailM hP hQ ih it d1 nd h
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sr x hx with e | e
  · rcases src x e with e' | e'
    · exact Or.inr e'
    · exact Or.inl e'
  · exact Or.inl (by omega)

/-- **The result of the cons case on `M`** (the proof of `res_consRNG`): from the results of the
parts, `GRes` on every goal with the invariant. -/
theorem res_consM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {p q : Nomm} {region : List Nat} (hP : ResM M rp region) (hQ : ResM M rq region) :
    ResM M (consM M cd rp rq p q) region := by
  intro goal s nex s' hi h
  cases goal with
  | next laz th => exact res_consNextM hP hQ hi h
  | pick z o =>
    simp only [consM, consPickM] at h
    obtain ⟨o', s2, e2, h⟩ := RunSt.bind_some h
    obtain ⟨n2, s3, e3, h⟩ := RunSt.bind_some h
    obtain ⟨n2', s4, e4, h⟩ := RunSt.bind_some h
    obtain ⟨n1, s5, e5, e6⟩ := RunSt.bind_some h
    replace e2 := RunSt.lift_some e2
    replace e4 := RunSt.lift_some e4
    replace e6 := RunSt.lift_some e6
    obtain ⟨l2, b2, d2⟩ := UpM.off (UpM.emit' _) e2 hi.1
    have hq : GInv (M.g s2) (CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 o')) := ginv_bunt_j d2 (jmpIn_jmp0 _ _)
    have R2 := hQ _ _ _ _ hq e3
    have R1 := hP _ _ _ _ (tail_pgoal hq (linv_bunt _ _) R2 e4).1 e5
    obtain ⟨l, b, i, sr⟩ := tail_res hq (linv_bunt _ _) (by simp [lregs_bunt]) R2 e4 R1 e6
    refine ⟨by omega, by omega, i, fun x hx => Or.inl ?_⟩
    rcases sr x hx with e | e
    · simp [lregs_bunt] at e
    · omega
  | done =>
    rw [consM_done] at h
    have R := res_consNextM hP hQ (s := M.up s (cfEmitG ⟨[], [], Termin.don (M.g s).re⟩ { M.g s with re := (M.g s).re + 1 }))
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; simp) (by rw [cf_emitG_drop]; exact hi)) h
    rw [M.g_up] at R
    refine gres_pre R (by rw [cf_emitG_re]; simp) (by rw [cf_emitG_bo]; simp) (fun x hx => Or.inl ?_)
    simp [gregs, lregs_ofSure, lazyReg, flattenNeed] at hx
    omega

/-- **The result of `%10` on `M`** (the proof of `res_n10RNG`). -/
theorem res_tenM {M : RunSt} {cd : Bell → Option Bool} {rv rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {a : Nat} {v q : Nomm} {region : List Nat} (ha : a ≠ 0) (hV : ResM M rv region) (hQ : ResM M rq region) :
    ResM M (tenM M cd rv rq a v q) region := by
  intro goal s nex s' hi h
  simp only [tenM] at h
  obtain ⟨nx, s1, e1, h⟩ := RunSt.bind_some h
  obtain ⟨⟨don, rec, o⟩, s2, e2, h⟩ := RunSt.bind_some h
  replace e1 := RunSt.lift_some e1
  replace e2 := RunSt.lift_some e2
  obtain ⟨sl, sb, si, ss⟩ := simpleNextL_res hi e1
  obtain ⟨l2, b2, d2, id, ir, nd, src⟩ := intoL_inv ha si e2
  have nd' : (lregs rec ++ lregs don).Nodup := by
    rw [List.nodup_append]
    obtain ⟨a1, a2, a3⟩ := List.nodup_append.1 nd
    exact ⟨a2, a1, fun x hx y hy e => a3 y hy x hx e.symm⟩
  obtain ⟨l, b, i, sr⟩ := res_consTailM hQ hV ir id d2 nd' h
  refine ⟨by omega, by omega, i, fun x hx => ?_⟩
  rcases sr x hx with e | e
  · have e' : x ∈ lregs don ++ lregs rec := by
      rcases List.mem_append.1 e with e | e
      · exact List.mem_append_right _ e
      · exact List.mem_append_left _ e
    rcases src x e' with e'' | e''
    · rcases ss x e'' with f | f
      · exact Or.inl f
      · exact Or.inr f
    · exact Or.inl (by omega)
  · exact Or.inl (by omega)

/-- **The result of the case `%5` on `M`** (the proof of `res_n5`): from the results of the parts
and what the head keeps, `GRes` at every goal with the invariant; every register of the need
returned is fresh. -/
theorem res_fiveM {M : RunSt} {cd : Bell → Option Bool} {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {hd : Nat → Nat → CGoalL CSet → M.M Nat} {p : Nomm} {region : List Nat} (hP : ResM M rp region)
    (hQ : ResM M rq region) (goal : CGoalL CSet) (hR : FiveHeadRes M hd goal) (s s' : M.σ) (nex : NextL CSet)
    (hi : GInv (M.g s) goal) (h : fiveM M cd rp rq hd p goal region s = some (nex, s')) :
    GRes (M.g s) goal (M.g s') nex := by
  have hd0 := ginv_drop hi
  rw [fiveM_eq] at h
  obtain ⟨o, s3, e3, h⟩ := RunSt.bind_some h
  obtain ⟨l1, b1, d1⟩ := hR _ _ _ _ _ (by rw [M.g_up]; exact hd0) e3
  simp only [M.g_up] at l1 b1
  simp only [fiveTailM] at h
  obtain ⟨n2, s4, e4, h⟩ := RunSt.bind_some h
  obtain ⟨n2', s5, e5, h⟩ := RunSt.bind_some h
  obtain ⟨n1, s6, e6, e7⟩ := RunSt.bind_some h
  replace e5 := RunSt.lift_some e5
  replace e7 := RunSt.lift_some e7
  have iq : GInv (M.g s3) (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s).re + 1))) (jmp0 o)) :=
    ginv_reg o (by omega) d1
  have lp : LInv (M.g s3).re (M.g s3).bo (Lazy.ofSure (lazyReg (S := CSet) (M.g s).re)) := linv_reg (by omega)
  have ap : (lregs (Lazy.ofSure (lazyReg (S := CSet) (M.g s).re))
      ++ lregs (Lazy.ofSure (lazyReg (S := CSet) ((M.g s).re + 1)))).Nodup := by
    simp [lregs_reg]
  have R2 := hQ _ _ _ _ iq e4
  have R1 := hP _ _ _ _ (tail_pgoal iq lp R2 e5).1 e6
  obtain ⟨l, b, i, sr⟩ := tail_res iq lp ap R2 e5 R1 e7
  refine ⟨by omega, by omega, i, fun x hx => Or.inl ?_⟩
  rcases sr x hx with e | e
  · simp only [lregs_reg, List.mem_append, List.mem_singleton] at e
    omega
  · omega

/-- What a run function returns from ONE goal with the invariant (`ResM` is this at every goal).
Track K38: the test of a `%6` runs under `%pick` goals only, so `linkM_six` and `res_sixM` ask the
result of `p` there and no longer at every goal (`ResM`); a test that is linked under `%pick` only
(a `%5`, a `%6`) is then a test.  Moved here from `CompRunStSix.lean` by track M23. -/
def ResAt (M : RunSt) (r : CGoalL CSet → List Nat → M.M (NextL CSet)) (region : List Nat) (goal : CGoalL CSet) : Prop :=
  ∀ s nex s', GInv (M.g s) goal → r goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex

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

/-! ## Against a model in `CM` (track M19) -/

/-- **What the cons case returns, against a model in `CM`** (`res_consM` at `MT`). -/
theorem resT_cons (cd : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (p q : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.cons p q) goal region = consM MT cd (R p) (R q) p q goal region)
    (hP : ResForR R p region) (hQ : ResForR R q region) : ResForR R (Nomm.cons p q) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  exact res_consM (M := MT) (fun goal s nex s' hi h => hP goal s s' nex hi h)
    (fun goal s nex s' hi h => hQ goal s s' nex hi h) goal g nex g' hi h

/-- **What `%10` returns, against a model in `CM`** (`res_tenM` at `MT`). -/
theorem resT_ten (cd : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (a : Nat) (v q : Nomm) (region : List Nat) (ha : a ≠ 0)
    (hR : ∀ goal, R (Nomm.n10 a v q) goal region = tenM MT cd (R v) (R q) a v q goal region)
    (hV : ResForR R v region) (hQ : ResForR R q region) : ResForR R (Nomm.n10 a v q) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  exact res_tenM (M := MT) ha (fun goal s nex s' hi h => hV goal s s' nex hi h)
    (fun goal s nex s' hi h => hQ goal s s' nex hi h) goal g nex g' hi h

/-- **What `%5` returns, against a model in `CM`** (`res_fiveM` at `MT`, the head `cr5BrML`). -/
theorem resT_five (cd : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet))
    (p q : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n5 p q) goal region = fiveM MT cd (R p) (R q) cr5BrML p goal region)
    (hP : ResForR R p region) (hQ : ResForR R q region) : ResForR R (Nomm.n5 p q) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  exact res_fiveM (M := MT) (fun goal s nex s' hi h => hP goal s s' nex hi h)
    (fun goal s nex s' hi h => hQ goal s s' nex hi h) goal
    (fun rp rq _ _ _ hd h => UpM.off (up_cr5BrML rp rq goal) h hd) g g' nex hi h

/-- **What `%4` returns, against a model in `CM`** (`res_fourM` at `MT`, `+collapse-lazy-atom` by
`claT_res`). -/
theorem resT_four (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n4 p) goal region = fourM MT collapseLazyAtomL (R p) goal region)
    (hP : ResForR R p region) : ResForR R (Nomm.n4 p) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  exact res_fourM (M := MT) goal (fun laz th _ => claT_res laz th)
    (fun _ _ s nex s' hi h => hP _ s s' nex hi h) g g' nex hi h

/-- **What `%3` returns, against a model in `CM`** (`res_threeM` at `MT`). -/
theorem resT_three (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n3 p) goal region = threeM MT collapseLazyAtomL (R p) goal region)
    (hP : ResForR R p region) : ResForR R (Nomm.n3 p) region := by
  intro goal g g' nex hi h
  rw [hR] at h
  exact res_threeM (M := MT) goal (fun laz th _ => claT_res laz th)
    (fun _ _ _ _ s nex s' hi h => hP _ s s' nex hi h) (fun _ _ s nex s' hi h => hP _ s s' nex hi h) g g' nex hi h

/-! ## The results against `runLC` (track M23)

Moved here from `CompRunResAll.lean` by track M23, each now the instance of the case stated once
(`resT_three`, `resT_four`, `resT_five`, `resT_cons`, `resT_ten` above, `resT_ind` in
`CompRunStInd.lean`; `res_n7` is the instance of `resT_seven` in `CompRunResAll.lean`), its model
equation by unfolding `runLC`; then `res_all` and `runResL`, the induction over the plain class. -/

/-- **What `%3` returns** against `runLC env msup`: the instance of `resT_three`. -/
theorem res_n3 {env : CallEnv} {msup : Option Nomm} {p : Nomm} {region : List Nat}
    (ih : ResFor env msup p region) : ResFor env msup (Nomm.n3 p) region :=
  resT_three (runLC env msup) p region
    (fun goal => by cases goal <;> simp only [runLC, runLCG, runLCX, threeM, lift_T] <;> rfl) ih

/-- **What `%4` returns** against `runLC env msup`: the instance of `resT_four`. -/
theorem res_n4 {env : CallEnv} {msup : Option Nomm} {p : Nomm} {region : List Nat}
    (ih : ResFor env msup p region) : ResFor env msup (Nomm.n4 p) region :=
  resT_four (runLC env msup) p region
    (fun goal => by cases goal <;> simp only [runLC, runLCG, runLCX, fourM, lift_T] <;> rfl) ih

/-- **What `%5` returns** against `runLC env msup`: the instance of `resT_five`. -/
theorem res_n5 {env : CallEnv} {msup : Option Nomm} {p q : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ResFor env msup q region) : ResFor env msup (Nomm.n5 p q) region :=
  resT_five env.cod (runLC env msup) p q region
    (fun goal => by cases goal <;> simp only [runLC, runLCG, runLCX, fiveM, fiveTailM, cr5BrML, lift_T, bind_assoc] <;> rfl) ihp ihq

/-- **What the indirect `%2` returns** against `runLC env msup`: the instance of `resT_ind` at
`spy = false`. -/
theorem res_n2 {env : CallEnv} {msup : Option Nomm} {p q : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ResFor env msup q region) :
    ResFor env msup (Nomm.n2 p q Option.none) region :=
  resT_ind false env.cod (runLC env msup) p q region
    (fun goal => by simp only [indNomm, runLC, runLCG, runLCX, callL, indM, indKfM, indCallM, fiveTailM, indPole, indRp, indRq, lift_T])
    ihp ihq

/-- **What the cons returns** against `runLC env msup`: the instance of `resT_cons`. -/
theorem res_cons {env : CallEnv} {msup : Option Nomm} {p q : Nomm} {region : List Nat}
    (ihp : ResFor env msup p region) (ihq : ResFor env msup q region) : ResFor env msup (Nomm.cons p q) region :=
  resT_cons env.cod (runLC env msup) p q region
    (fun goal => by
      cases goal <;> simp only [runLC, runLCG, runLCX, consM, consNextM, consTailM, consPickM, lift_T, bind_assoc, pure_bind])
    ihp ihq

/-- **What `%10` returns** against `runLC env msup`: the instance of `resT_ten`. -/
theorem res_n10 {env : CallEnv} {msup : Option Nomm} {a : Nat} {v q : Nomm} {region : List Nat} (ha : a ≠ 0)
    (ihv : ResFor env msup v region) (ihq : ResFor env msup q region) :
    ResFor env msup (Nomm.n10 a v q) region :=
  resT_ten env.cod (runLC env msup) a v q region ha
    (fun goal => by (conv => lhs; unfold runLC runLCG runLCX); simp only [tenM, consTailM, lift_T]) ihv ihq

/-- **What the runs of the plain class return** (`RunResL`). -/
theorem res_all (env : CallEnv) : ∀ (n : Nomm), PlainOk n = true → ∀ (msup : Option Nomm) (region : List Nat),
    ResFor env msup n region
  | Nomm.cons p q, h, msup, region => by
    simp only [PlainOk, Bool.and_eq_true] at h
    exact res_cons (res_all env p h.1 msup region) (res_all env q h.2 msup region)
  | Nomm.n0 ax, _, msup, region => res_n0 env msup ax region
  | Nomm.n1 k, _, msup, region => res_n1 env msup k region
  | Nomm.n2 p q Option.none, h, msup, region => by
    simp only [PlainOk, Bool.and_eq_true] at h
    exact res_n2 (res_all env p h.1 msup region) (res_all env q h.2 msup region)
  | Nomm.n3 p, h, msup, region => by
    simp only [PlainOk] at h
    exact res_n3 (res_all env p h msup region)
  | Nomm.n4 p, h, msup, region => by
    simp only [PlainOk] at h
    exact res_n4 (res_all env p h msup region)
  | Nomm.n5 p q, h, msup, region => by
    simp only [PlainOk, Bool.and_eq_true] at h
    exact res_n5 (res_all env p h.1 msup region) (res_all env q h.2 msup region)
  | Nomm.n7 p q, h, msup, region => by
    simp only [PlainOk, Bool.and_eq_true] at h
    exact res_n7 (res_all env q h.2 (some p) region) (res_all env p h.1 msup region)
  | Nomm.n10 a v q, h, msup, region => by
    simp only [PlainOk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    exact res_n10 h.1.1 (res_all env v h.1.2 msup region) (res_all env q h.2 msup region)
  | Nomm.n2 _ _ (some _), h, _, _ => by simp [PlainOk] at h
  | Nomm.n6 _ _ _, h, _, _ => by simp [PlainOk] at h
  | Nomm.n11s _ _ _, h, _, _ => by simp [PlainOk] at h
  | Nomm.n11d _ _ _ _, h, _, _ => by simp [PlainOk] at h
  | Nomm.n12 _ _, h, _, _ => by simp [PlainOk] at h
  | Nomm.mean _ _ _ _ _, h, _, _ => by simp [PlainOk] at h

/-- **`RunResL` holds.** -/
theorem runResL : RunResL := fun env n hn msup goal region g g' nex hi h =>
  res_all env n hn msup region goal g g' nex hi h

end Compiler
end Formalization

#check @Formalization.Compiler.resT_cons
#check @Formalization.Compiler.resT_ten
#check @Formalization.Compiler.resT_five
#check @Formalization.Compiler.resT_four
#check @Formalization.Compiler.resT_three
#print axioms Formalization.Compiler.resT_cons
#print axioms Formalization.Compiler.resT_ten
#print axioms Formalization.Compiler.resT_five
#print axioms Formalization.Compiler.resT_four
#print axioms Formalization.Compiler.resT_three
