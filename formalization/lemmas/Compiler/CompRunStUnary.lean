import lemmas.Compiler.CompRunStSix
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
* **`res_fourM`**, **`res_threeM`**: the result `GRes`, from the result of `p` at those goals. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- The state after the two blocks of `%done` (`doneBlocks`). -/
noncomputable def doneG (g : Gen (TreapMap mugF)) : Gen (TreapMap mugF) :=
  cfEmitG ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩
    (cfEmitG ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩ { g with re := g.re + 1 + 1 })

theorem doneBlocks_apply (g : Gen (TreapMap mugF)) :
    (doneBlocks : CM (TreapMap mugF) (Nat × Nat)) g = some ((g.bo, g.bo + 1), doneG g) := by
  simp [doneBlocks, doneG, re, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo]

/-- **The case `%4` on `M`** (the text of `runLCS2`, every step on the `Gen` lifted,
`+collapse-lazy-atom` the parameter `cla`). -/
noncomputable def fourM (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) : CGoalL CSet → List Nat → M.M (NextL CSet)
  | CGoalL.done, region => do
      let pro ← M.lift re
      let arg ← M.lift re
      let o ← M.lift (emit ⟨[], [Pole.inc arg pro], Termin.don pro⟩)
      rp (CGoalL.next (Lazy.ofSure (lazyReg arg)) (jmp0 o)) region
  | CGoalL.pick z o, region => do
      let pro ← M.lift re
      let arg ← M.lift re
      let o' ← M.lift (emit ⟨[], [Pole.inc arg pro], Termin.brn pro z o⟩)
      rp (CGoalL.next (Lazy.ofSure (lazyReg arg)) (jmp0 o')) region
  | CGoalL.next laz th, region => do
      let a ← cla ⟨laz, th⟩
      let (pro, th') ← (match a with
        | some x => pure x
        | Option.none => do
            let r ← M.lift re
            if th.args = [] then pure (r, th.there) else fun _ => Option.none : M.M (Nat × Nat))
      let arg ← M.lift re
      let o ← M.lift (emit ⟨[], [Pole.inc arg pro], Termin.hop (jmp0 th')⟩)
      rp (CGoalL.next (Lazy.ofSure (lazyReg arg)) (jmp0 o)) region

/-- **The case `%3` on `M`.** -/
noncomputable def threeM (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) : CGoalL CSet → List Nat → M.M (NextL CSet)
  | CGoalL.next laz th, region =>
      if Lazy.noneEquivalentL laz then rp (CGoalL.next laz th) region else do
        let a ← cla ⟨laz, th⟩
        match a with
        | Option.none => fun _ => Option.none
        | some (r, o) => do
            let (z, o') ← M.lift (forl r o)
            let r' ← M.lift re
            let oc ← M.lift (emit ⟨[], [], Termin.clq r' (jmp0 z) (jmp0 o')⟩)
            rp (CGoalL.next (Lazy.ofSure (lazyReg r')) (jmp0 oc)) region
  | CGoalL.pick z o, region => do
      let r ← M.lift re
      let oc ← M.lift (emit ⟨[], [], Termin.clq r z o⟩)
      rp (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 oc)) region
  | CGoalL.done, region => do
      let (o0, o1) ← M.lift doneBlocks
      let r ← M.lift re
      let oc ← M.lift (emit ⟨[], [], Termin.clq r (jmp0 o0) (jmp0 o1)⟩)
      rp (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 oc)) region

/-! ## The heads off `%next`, as one step -/

theorem fourM_done (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (region : List Nat) (s : M.σ) :
    fourM M cla rp CGoalL.done region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg ((M.g s).re + 1))) (jmp0 (M.g s).bo)) region
          (M.up s (cfEmitG ⟨[], [Pole.inc ((M.g s).re + 1) (M.g s).re], Termin.don (M.g s).re⟩
            { M.g s with re := (M.g s).re + 1 + 1 })) := by
  simp only [fourM, bind, StateT.bind, RunSt.lift_apply, re_apply, cf_emit_g, Option.map_some, Option.bind_some,
    M.g_up, M.up_up]
  all_goals rfl

theorem fourM_pick (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (z o : Jmp) (region : List Nat) (s : M.σ) :
    fourM M cla rp (CGoalL.pick z o) region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg ((M.g s).re + 1))) (jmp0 (M.g s).bo)) region
          (M.up s (cfEmitG ⟨[], [Pole.inc ((M.g s).re + 1) (M.g s).re], Termin.brn (M.g s).re z o⟩
            { M.g s with re := (M.g s).re + 1 + 1 })) := by
  simp only [fourM, bind, StateT.bind, RunSt.lift_apply, re_apply, cf_emit_g, Option.map_some, Option.bind_some,
    M.g_up, M.up_up]
  all_goals rfl

theorem threeM_pick (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (z o : Jmp) (region : List Nat) (s : M.σ) :
    threeM M cla rp (CGoalL.pick z o) region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg (M.g s).re)) (jmp0 (M.g s).bo)) region
          (M.up s (cfEmitG ⟨[], [], Termin.clq (M.g s).re z o⟩ { M.g s with re := (M.g s).re + 1 })) := by
  simp only [threeM, bind, StateT.bind, RunSt.lift_apply, re_apply, cf_emit_g, Option.map_some, Option.bind_some,
    M.g_up, M.up_up]
  all_goals rfl

theorem threeM_done (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (region : List Nat) (s : M.σ) :
    threeM M cla rp CGoalL.done region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg (doneG (M.g s)).re)) (jmp0 (doneG (M.g s)).bo)) region
          (M.up s (cfEmitG ⟨[], [], Termin.clq (doneG (M.g s)).re (jmp0 (M.g s).bo) (jmp0 ((M.g s).bo + 1))⟩
            { doneG (M.g s) with re := (doneG (M.g s)).re + 1 })) := by
  simp only [threeM, bind, StateT.bind, RunSt.lift_apply, doneBlocks_apply, re_apply, cf_emit_g, Option.map_some,
    Option.bind_some, M.g_up, M.up_up]
  all_goals rfl

/-! ## `%4` under `%next`, as one step after `+collapse-lazy-atom` (track K40) -/


theorem fourM_next_fail (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s : M.σ)
    (h : cla ⟨laz, th⟩ s = none) : fourM M cla rp (CGoalL.next laz th) region s = none := by
  simp only [fourM, bind, StateT.bind, h]
  all_goals rfl

theorem fourM_next_some (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s s1 : M.σ)
    (pro th' : Nat) (h : cla ⟨laz, th⟩ s = some (some (pro, th'), s1)) :
    fourM M cla rp (CGoalL.next laz th) region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg (M.g s1).re)) (jmp0 (M.g s1).bo)) region
          (M.up s1 (cfEmitG ⟨[], [Pole.inc (M.g s1).re pro], Termin.hop (jmp0 th')⟩
            { M.g s1 with re := (M.g s1).re + 1 })) := by
  simp only [fourM, bind, StateT.bind, h, pure, StateT.pure, RunSt.lift_apply, re_apply, cf_emit_g, Option.map_some,
    Option.bind_some, M.g_up, M.up_up]
  all_goals rfl

theorem fourM_next_nil (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (there : Nat) (region : List Nat) (s s1 : M.σ)
    (h : cla ⟨laz, ⟨[], there⟩⟩ s = some (none, s1)) :
    fourM M cla rp (CGoalL.next laz ⟨[], there⟩) region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg ((M.g s1).re + 1))) (jmp0 (M.g s1).bo)) region
          (M.up s1 (cfEmitG ⟨[], [Pole.inc ((M.g s1).re + 1) (M.g s1).re], Termin.hop (jmp0 there)⟩
            { M.g s1 with re := (M.g s1).re + 1 + 1 })) := by
  simp only [fourM, bind, StateT.bind, h, pure, StateT.pure, RunSt.lift_apply, re_apply, cf_emit_g, Option.map_some,
    Option.bind_some, M.g_up, M.up_up, if_true]
  all_goals rfl

theorem fourM_next_cons (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (a0 : Option Nat) (rest : List (Option Nat))
    (there : Nat) (region : List Nat) (s s1 : M.σ) (h : cla ⟨laz, ⟨a0 :: rest, there⟩⟩ s = some (none, s1)) :
    fourM M cla rp (CGoalL.next laz ⟨a0 :: rest, there⟩) region s = none := by
  simp only [fourM, bind, StateT.bind, h, pure, StateT.pure, RunSt.lift_apply, re_apply, Option.map_some,
    Option.bind_some, reduceCtorEq, if_false]
  all_goals rfl

/-! ## `%3` under `%next`, as one step after `+none-equivalent` and `+collapse-lazy-atom` (track K41) -/

theorem threeM_next_ne (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s : M.σ)
    (hne : Lazy.noneEquivalentL laz = true) :
    threeM M cla rp (CGoalL.next laz th) region s = rp (CGoalL.next laz th) region s := by
  simp only [threeM, hne, if_true]

theorem threeM_next_fail (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s : M.σ)
    (hne : Lazy.noneEquivalentL laz = false) (h : cla ⟨laz, th⟩ s = none) :
    threeM M cla rp (CGoalL.next laz th) region s = none := by
  simp only [threeM, hne, Bool.false_eq_true, if_false, bind, StateT.bind, h]
  all_goals rfl

theorem threeM_next_none (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s s1 : M.σ)
    (hne : Lazy.noneEquivalentL laz = false) (h : cla ⟨laz, th⟩ s = some (none, s1)) :
    threeM M cla rp (CGoalL.next laz th) region s = none := by
  simp only [threeM, hne, Bool.false_eq_true, if_false, bind, StateT.bind, h]
  all_goals rfl

theorem threeM_next_some (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat)))
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s s1 : M.σ)
    (r o : Nat) (hne : Lazy.noneEquivalentL laz = false) (h : cla ⟨laz, th⟩ s = some (some (r, o), s1)) :
    threeM M cla rp (CGoalL.next laz th) region s
      = rp (CGoalL.next (Lazy.ofSure (lazyReg (forlG r o (M.g s1)).re)) (jmp0 (forlG r o (M.g s1)).bo)) region
          (M.up s1 (cfEmitG ⟨[], [], Termin.clq (forlG r o (M.g s1)).re (jmp0 ((M.g s1).bo + 1))
              (jmp0 ((M.g s1).bo + 1 + 1))⟩
            { forlG r o (M.g s1) with re := (forlG r o (M.g s1)).re + 1 })) := by
  simp only [threeM, hne, Bool.false_eq_true, if_false, bind, StateT.bind, h, RunSt.lift_apply, forl_apply, re_apply,
    cf_emit_g, Option.map_some, Option.bind_some, M.g_up, M.up_up]
  all_goals rfl

/-! ## The links -/

/-- **The case `%4` of `+run` on any run state**, at a goal with the invariant that is not `%next`
(two registers, the increment into a `%don` or a `%brn`), from the link of `p` at the goal of the
argument register: the proof of `comp_run_n4CRTNG` with the state threaded. -/
theorem linkM_four (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK)
    (cla : NextL CSet → M.M (Option (Nat × Nat))) (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (p : Nomm)
    (region : List Nat) (goal : CGoalL CSet)
    (hcla : ∀ laz th, goal = CGoalL.next laz th → ClaAt M cla ctx laz th ∧ ClaRes M cla laz th)
    (hp : ∀ r o s', GInv (M.g s') (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o)) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o)) region s')
    (s : M.σ) (hinv : GInv (M.g s) goal) :
    LinkM M (fun _ => fourM M cla rp) ctx X Y (Nomm.n4 p) goal region s := by
  have hd := ginv_drop hinv
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  intro x mono sup hx hX
  show ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.n4 p).toNoun goal.toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx)) crDol = (fourM M cla rp goal region s).map _
  simp only [Nomm.toNoun]
  rw [cr_disp_n4]
  have hre := comp_re' ctx x (M.g s)
  have hre2 := comp_re' ctx x { M.g s with re := (M.g s).re + 1 }
  have hD1 := comp_re_at
  have hD2 := comp_emit_at
  cases goal with
  | next laz th =>
    -- track K40: the text of `comp_run_n4_next` with the state threaded, `+collapse-lazy-atom` by `ClaAt`
    obtain ⟨args, there⟩ := th
    obtain ⟨hC, hR⟩ := hcla laz _ rfl
    have hcl := hC x s (M.g s) hx hinv
    have hDc := comp_cla_at
    simp only [compCore, Jmp.toNoun] at hcl ⊢
    rcases ecl : cla ⟨laz, ⟨args, there⟩⟩ s with _ | ⟨a, s1⟩
    · rw [ecl] at hcl
      rw [fourM_next_fail M cla rp laz _ region s ecl]
      refine ⟨x, hYk.refl x, ?_⟩
      generalize comp.door = Dr at hDc hD1 hD2 hcl ⊢
      nock_open crK4
      simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun]
    · rw [ecl] at hcl
      have d1 := (hR s s1 a hd ecl).2.2
      have hx1 : M.pre s1 (M.out s1 x) := hYk.keep s1 hx (hYk.refl x)
      have hX1 := hYk.outX (mono := mono) (sup := sup) s1 hX
      have hy0 : Y x (M.out s1 x) := hYk.outY s1 (hYk.refl x)
      rcases a with _ | ⟨pro, th'⟩
      · cases args with
        | cons a0 rest =>
          have hre1 := comp_re' ctx (M.out s1 x) (M.g s1)
          simp only [listNoun, unitNoun, Option.map_some] at hcl
          rw [fourM_next_cons M cla rp laz a0 rest there region s s1 ecl]
          refine ⟨x, hYk.refl x, ?_⟩
          try simp only [compCore] at hre1
          generalize comp.door = Dr at hDc hD1 hD2 hcl hre1 ⊢
          nock_open crK4
          simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, hre1, hD1, unitNoun, listNoun]
        | nil =>
          simp only [listNoun] at hcl
          have hre1 := comp_re' ctx (M.out s1 x) (M.g s1)
          have hre12 := comp_re' ctx (M.out s1 x) { M.g s1 with re := (M.g s1).re + 1 }
          have he := cf_emit (x := M.out s1 x) hc { M.g s1 with re := (M.g s1).re + 1 + 1 }
            ⟨[], [Pole.inc ((M.g s1).re + 1) (M.g s1).re], Termin.hop (jmp0 there)⟩
          rw [cr_blob_inc_hop] at he
          obtain ⟨x1, hy1, hr⟩ := hp ((M.g s1).re + 1) (M.g s1).bo
            (M.up s1 (cfEmitG ⟨[], [Pole.inc ((M.g s1).re + 1) (M.g s1).re], Termin.hop (jmp0 there)⟩
              { M.g s1 with re := (M.g s1).re + 1 + 1 }))
            (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact d1))
            (M.out s1 x) mono sup (by rw [M.pre_up]; exact hx1) hX1
          rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s1).re + 1))) (jmp0 (M.g s1).bo)).toNoun = _
            from cr_goal_reg ((M.g s1).re + 1) (M.g s1).bo] at hr
          simp only [crSubj, compCore, M.g_up] at hr
          rw [fourM_next_nil M cla rp laz there region s s1 ecl]
          try simp only [compCore] at hre1 hre12
          generalize comp.door = Dr at hDc hD1 hD2 hcl hre1 hre12 he hr ⊢
          refine ⟨x1, hYk.trans hy0 hy1, ?_⟩
          nock_open crK4
          simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, hre1, hre12, hD1, hD2,
            comp_emit_arm, he, unitNoun, listNoun, cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr]
      · have hre1 := comp_re' ctx (M.out s1 x) (M.g s1)
        have he := cf_emit (x := M.out s1 x) hc { M.g s1 with re := (M.g s1).re + 1 }
          ⟨[], [Pole.inc (M.g s1).re pro], Termin.hop (jmp0 th')⟩
        rw [cr_blob_inc_hop] at he
        obtain ⟨x1, hy1, hr⟩ := hp (M.g s1).re (M.g s1).bo
          (M.up s1 (cfEmitG ⟨[], [Pole.inc (M.g s1).re pro], Termin.hop (jmp0 th')⟩
            { M.g s1 with re := (M.g s1).re + 1 }))
          (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact d1))
          (M.out s1 x) mono sup (by rw [M.pre_up]; exact hx1) hX1
        rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) (M.g s1).re)) (jmp0 (M.g s1).bo)).toNoun = _
          from cr_goal_reg (M.g s1).re (M.g s1).bo] at hr
        simp only [crSubj, compCore, M.g_up] at hr
        rw [fourM_next_some M cla rp laz _ region s s1 pro th' ecl]
        try simp only [compCore] at hre1
        generalize comp.door = Dr at hDc hD1 hD2 hcl hre1 he hr ⊢
        refine ⟨x1, hYk.trans hy0 hy1, ?_⟩
        nock_open crK4
        simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, hre1, hD1, hD2,
          comp_emit_arm, he, unitNoun, listNoun, cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr]
  | done =>
    have he := cf_emit (x := x) hc { M.g s with re := (M.g s).re + 1 + 1 }
      ⟨[], [Pole.inc ((M.g s).re + 1) (M.g s).re], Termin.don (M.g s).re⟩
    simp only [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.don, Tag.inc] at he
    obtain ⟨x1, hy1, hr⟩ := hp ((M.g s).re + 1) (M.g s).bo
      (M.up s (cfEmitG ⟨[], [Pole.inc ((M.g s).re + 1) (M.g s).re], Termin.don (M.g s).re⟩
        { M.g s with re := (M.g s).re + 1 + 1 }))
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd)) x mono sup (by rw [M.pre_up]; exact hx) hX
    rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s).re + 1))) (jmp0 (M.g s).bo)).toNoun = _
      from cr_goal_reg ((M.g s).re + 1) (M.g s).bo] at hr
    simp only [crSubj, compCore, M.g_up] at hr
    rw [fourM_done]
    simp only [compCore] at hre hre2 ⊢
    generalize comp.door = Dr at hD1 hD2 he hre hre2 hr ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open crK4
    simp [nock_exec, crSubj, CGoalL.toNoun, hre, hre2, hD1, hD2, comp_emit_arm, he,
      cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr]
  | pick z o =>
    have he := cf_emit (x := x) hc { M.g s with re := (M.g s).re + 1 + 1 }
      ⟨[], [Pole.inc ((M.g s).re + 1) (M.g s).re], Termin.brn (M.g s).re z o⟩
    simp only [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.brn, Tag.inc] at he
    obtain ⟨x1, hy1, hr⟩ := hp ((M.g s).re + 1) (M.g s).bo
      (M.up s (cfEmitG ⟨[], [Pole.inc ((M.g s).re + 1) (M.g s).re], Termin.brn (M.g s).re z o⟩
        { M.g s with re := (M.g s).re + 1 + 1 }))
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd)) x mono sup (by rw [M.pre_up]; exact hx) hX
    rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s).re + 1))) (jmp0 (M.g s).bo)).toNoun = _
      from cr_goal_reg ((M.g s).re + 1) (M.g s).bo] at hr
    simp only [crSubj, compCore, M.g_up] at hr
    rw [fourM_pick]
    simp only [compCore] at hre hre2 ⊢
    generalize comp.door = Dr at hD1 hD2 he hre hre2 hr ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open crK4
    simp [nock_exec, crSubj, CGoalL.toNoun, hre, hre2, hD1, hD2, comp_emit_arm, he,
      cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr]

/-- **The case `%3` of `+run` on any run state**, at EVERY goal with the invariant (under `%done` the
two blocks of `0` and `1`; a `%clq` block on a fresh register), from the link of `p` at the goal of
that register: the proof of `comp_run_n3CRTNG` with the state threaded.  Track K41: under `%next`
too, by `+none-equivalent` (`ne_all`): either `p` at the goal itself (`hg`), or
`+collapse-lazy-atom` (`ClaAt`), `+forl` and the `%clq` block (the text of `comp_run_n3_next`). -/
theorem linkM_three (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK)
    (cla : NextL CSet → M.M (Option (Nat × Nat))) (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (p : Nomm)
    (region : List Nat) (goal : CGoalL CSet)
    (hcla : ∀ laz th, goal = CGoalL.next laz th → ClaAt M cla ctx laz th ∧ ClaRes M cla laz th)
    (hp : ∀ r o s', GInv (M.g s') (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o)) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure (lazyReg r)) (jmp0 o)) region s')
    (s : M.σ) (hinv : GInv (M.g s) goal)
    (hg : ∀ laz th, goal = CGoalL.next laz th → Lazy.noneEquivalentL laz = true →
      LinkM M (fun _ => rp) ctx X Y p goal region s) :
    LinkM M (fun _ => threeM M cla rp) ctx X Y (Nomm.n3 p) goal region s := by
  have hd := ginv_drop hinv
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  intro x mono sup hx hX
  show ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.n3 p).toNoun goal.toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx)) crDol = (threeM M cla rp goal region s).map _
  simp only [Nomm.toNoun]
  rw [cr_disp_n3]
  have hD1 := comp_re_at
  have hD2 := comp_emit_at
  cases goal with
  | next laz th =>
    -- track K41: the text of `comp_run_n3_next` with the state threaded, `+collapse-lazy-atom` by `ClaAt`
    obtain ⟨args, there⟩ := th
    have hD0 := compK_ne
    have hne0 := ne_all laz
    by_cases hne : Lazy.noneEquivalentL laz = true
    · obtain ⟨x1, hy1, hr⟩ := hg laz _ rfl hne x mono sup hx hX
      rw [threeM_next_ne M cla rp laz _ region s hne]
      simp only [crSubj, compCore, CGoalL.toNoun] at hr
      simp only [compCore]
      generalize comp.door = Dr at hr ⊢
      refine ⟨x1, hy1, ?_⟩
      nock_open crK3
      simp [nock_exec, crSubj, CGoalL.toNoun, h7, hD0, ne_arm, hne0, hne, loob, cr_bat_dol, hr]
    · have hne' : Lazy.noneEquivalentL laz = false := by simpa using hne
      obtain ⟨hC, hR⟩ := hcla laz _ rfl
      have hcl := hC x s (M.g s) hx hinv
      have hDc := comp_cla_at
      have hDf := comp_fl_at
      simp only [compCore, Jmp.toNoun] at hcl ⊢
      rcases ecl : cla ⟨laz, ⟨args, there⟩⟩ s with _ | ⟨a, s1⟩
      · rw [ecl] at hcl
        rw [threeM_next_fail M cla rp laz _ region s hne' ecl]
        refine ⟨x, hYk.refl x, ?_⟩
        generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
        nock_open crK3
        simp [nock_exec, crSubj, CGoalL.toNoun, h7, hD0, ne_arm, hne0, hne', loob, hDc, cr_cla_arm, hcl, Jmp.toNoun]
      · rw [ecl] at hcl
        have d1 := (hR s s1 a hd ecl).2.2
        have hx1 : M.pre s1 (M.out s1 x) := hYk.keep s1 hx (hYk.refl x)
        have hX1 := hYk.outX (mono := mono) (sup := sup) s1 hX
        have hy0 : Y x (M.out s1 x) := hYk.outY s1 (hYk.refl x)
        rcases a with _ | ⟨r, o⟩
        · rw [threeM_next_none M cla rp laz _ region s s1 hne' ecl]
          refine ⟨x, hYk.refl x, ?_⟩
          generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
          nock_open crK3
          simp [nock_exec, crSubj, CGoalL.toNoun, h7, hD0, ne_arm, hne0, hne', loob, hDc, cr_cla_arm, hcl,
            Jmp.toNoun, unitNoun]
        · have hfl := comp_forl (x := M.out s1 x) hc (M.g s1) r o
          rw [forl_apply] at hfl
          simp only [Option.map_some] at hfl
          rw [threeM_next_some M cla rp laz _ region s s1 r o hne' ecl]
          have hd2 : (forlG r o (M.g s1)).drop = false := by rw [forlG_drop]; exact d1
          generalize forlG r o (M.g s1) = g2 at hfl hd2 ⊢
          have hre := comp_re' ctx (M.out s1 x) g2
          have he := cf_emit (x := M.out s1 x) hc { g2 with re := g2.re + 1 }
            ⟨[], [], Termin.clq g2.re (jmp0 ((M.g s1).bo + 1)) (jmp0 ((M.g s1).bo + 1 + 1))⟩
          rw [cr_blob_clq0] at he
          obtain ⟨x1, hy1, hr⟩ := hp g2.re g2.bo
            (M.up s1 (cfEmitG ⟨[], [], Termin.clq g2.re (jmp0 ((M.g s1).bo + 1)) (jmp0 ((M.g s1).bo + 1 + 1))⟩
              { g2 with re := g2.re + 1 }))
            (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd2))
            (M.out s1 x) mono sup (by rw [M.pre_up]; exact hx1) hX1
          rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) g2.re)) (jmp0 g2.bo)).toNoun = _
            from cr_goal_reg g2.re g2.bo] at hr
          simp only [crSubj, compCore, M.g_up] at hr
          try simp only [compCore] at hre hfl
          generalize comp.door = Dr at hDc hD1 hD2 hDf hcl hre he hr hfl ⊢
          refine ⟨x1, hYk.trans hy0 hy1, ?_⟩
          nock_open crK3
          simp [nock_exec, crSubj, CGoalL.toNoun, h7, hD0, ne_arm, hne0, hne', loob, hDc, cr_cla_arm, hcl,
            Jmp.toNoun, unitNoun, hDf, comp_fl_arm, hfl, hre, hD1, hD2, comp_emit_arm, he, cr_bat_dol, h15,
            ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hr, cf_emitG_bo]
  | pick z o =>
    have hre := comp_re' ctx x (M.g s)
    have he := cf_emit (x := x) hc { M.g s with re := (M.g s).re + 1 } ⟨[], [], Termin.clq (M.g s).re z o⟩
    rw [cr_blob_clq] at he
    obtain ⟨x1, hy1, hr⟩ := hp (M.g s).re (M.g s).bo
      (M.up s (cfEmitG ⟨[], [], Termin.clq (M.g s).re z o⟩ { M.g s with re := (M.g s).re + 1 }))
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hd)) x mono sup (by rw [M.pre_up]; exact hx) hX
    rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) (M.g s).re)) (jmp0 (M.g s).bo)).toNoun = _
      from cr_goal_reg (M.g s).re (M.g s).bo] at hr
    simp only [crSubj, compCore, M.g_up] at hr
    rw [threeM_pick]
    simp only [compCore] at hre ⊢
    generalize comp.door = Dr at hD1 hD2 he hre hr ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open crK3
    simp [nock_exec, crSubj, CGoalL.toNoun, hre, hD1, hD2, comp_emit_arm, he,
      cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hr]
  | done =>
    have hre0 := comp_re' ctx x (M.g s)
    have hre1 := comp_re' ctx x { M.g s with re := (M.g s).re + 1 }
    have he0 := cf_emit (x := x) hc { M.g s with re := (M.g s).re + 1 + 1 }
      ⟨[], [Pole.imm (A 0) (M.g s).re], Termin.don (M.g s).re⟩
    rw [cr_blob_imm_don] at he0
    have he1 := cf_emit (x := x) hc (cfEmitG ⟨[], [Pole.imm (A 0) (M.g s).re], Termin.don (M.g s).re⟩
      { M.g s with re := (M.g s).re + 1 + 1 }) ⟨[], [Pole.imm (A 1) ((M.g s).re + 1)], Termin.don ((M.g s).re + 1)⟩
    rw [cr_blob_imm_don] at he1
    have hdG : (doneG (M.g s)).drop = false := by
      unfold doneG; rw [cf_emitG_drop, cf_emitG_drop]; exact hd
    rw [threeM_done]
    generalize hgC : cfEmitG ⟨[], [Pole.imm (A 1) ((M.g s).re + 1)], Termin.don ((M.g s).re + 1)⟩
      (cfEmitG ⟨[], [Pole.imm (A 0) (M.g s).re], Termin.don (M.g s).re⟩ { M.g s with re := (M.g s).re + 1 + 1 })
      = gC at he1
    have hgC' : doneG (M.g s) = gC := hgC
    rw [hgC'] at hdG ⊢
    have hre2 := comp_re' ctx x gC
    have he2 := cf_emit (x := x) hc { gC with re := gC.re + 1 }
      ⟨[], [], Termin.clq gC.re (jmp0 (M.g s).bo) (jmp0 ((M.g s).bo + 1))⟩
    rw [cr_blob_clq0] at he2
    obtain ⟨x1, hy1, hr⟩ := hp gC.re gC.bo
      (M.up s (cfEmitG ⟨[], [], Termin.clq gC.re (jmp0 (M.g s).bo) (jmp0 ((M.g s).bo + 1))⟩
        { gC with re := gC.re + 1 }))
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; exact Nat.lt_succ_self _) (by rw [cf_emitG_drop]; exact hdG)) x mono sup (by rw [M.pre_up]; exact hx) hX
    rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) gC.re)) (jmp0 gC.bo)).toNoun = _
      from cr_goal_reg gC.re gC.bo] at hr
    simp only [crSubj, compCore, M.g_up] at hr
    simp only [compCore, cf_emitG_bo] at hre0 hre1 hre2 he1 ⊢
    generalize comp.door = Dr at hD1 hD2 he0 he1 he2 hre0 hre1 hre2 hr ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open crK3
    simp [nock_exec, crSubj, CGoalL.toNoun, hre0, hre1, hre2, hD1, hD2, comp_emit_arm, he0, he1,
      he2, cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hr, cf_emitG_bo]

/-! ## The results -/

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
