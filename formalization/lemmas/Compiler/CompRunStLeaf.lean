import lemmas.Compiler.CompRunStTen

/-! # `%3` and `%4` of `+run` stated once, under their first copy (track M15)

The cases `%3` and `%4` of `+run` were proved once per model (`CompRunLeafL.lean` against `runLC`,
then the copies in `CompRunRLeaf`, `CompRunRNLeaf`, `CompRunTLeaf`, `CompRunTNLeaf`,
`CompRunTNGLeaf`, `CompRunHintLeaf` and the `%3`, `%4` of `CompRunTGCase`, each with its own
`%next` lemma and its `%pick` / `%done` branch by a copy of `comp_run_n4C` / `comp_run_n3C`).  Track
K39 had stated them on any run state (`CompRunStUnary.lean`); here that statement sits under
`CompRunLeafL.lean`, so that every copy is an instance.

Moved here unchanged (track M15) from `CompRunStFive.lean` (`ClaAt`, `ClaRes`, `forlG`, `forl_apply`,
`forlG_drop`, `forlG_re`, `forlG_bo`), `CompRunStUnary.lean` (`fourM`, `threeM`, `doneG`,
`doneBlocks_apply`, the steps `fourM_done`, `fourM_pick`, `threeM_pick`, `threeM_done`,
`fourM_next_*`, `threeM_next_*`, `linkM_four`, `linkM_three`) and `CompRunConsL.lean`
(`crR_of_linkM`):

* `ClaAt`, `ClaRes`: the pill link of `+collapse-lazy-atom` on a run state, and what it keeps;
* `fourM`, `threeM`: the cases on `M` with `+collapse-lazy-atom` a parameter `cla`, and their heads
  as one step;
* **`linkM_four`**, **`linkM_three`**: the pill's case against the model on any run state;
* `crR_of_linkM`: the link with `Y = (· = ·)` and the rest predicate `True` is `CompRunAtR`.

New (track M15), for the models in `CM`:

* `claT_at`, `claT_res`: `ClaAt` and `ClaRes` at `MT` with `collapseLazyAtomL`
  (`comp_collapse_lazy_atom_all`, `km_collapseLazyAtomL`);
* `linkM_of_crR`: `CompRunAtR` is the link at `MT` with the rest predicate `True`;
* **`linkT_four`**, **`linkT_three`**: the case against any `R` in `CM` whose case is `fourM MT
  collapseLazyAtomL` / `threeM MT collapseLazyAtomL` of its run of `p` (the model equation is the
  only hypothesis on `R`), from the link of `p` at every goal with the invariant. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## The cases on `M` (moved here by track M15) -/

/-- **The pill link of `+collapse-lazy-atom` on a run state, at one `%next` goal** (track K40): the
arm on the goal with its invariant gives the model's `cla` and the state; the rest is the state's
output.  At `MT` it is `comp_collapse_lazy_atom_all`, at `MS` `comp_claS` (`linkS_cla`).  Track K41:
`g0` is any `Gen` at which the goal has its invariant (as in `FiveHeadAt`: the head of `%5` runs the
arm two registers after the state of the invariant; the arm reads the goal's `lok` only). -/
def ClaAt (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (ctx : Noun) (laz : Lazy CSet) (th : Jmp) : Prop :=
  ∀ (x : GenRest) (s : M.σ) (g0 : Gen (TreapMap mugF)), M.pre s x → GInv g0 (CGoalL.next laz th) →
    nock (C claBat (C (C (A 0x7478656e) (C laz.toNoun th.toNoun)) (compCore (M.g s) x ctx))) claBat
      = (cla ⟨laz, th⟩ s).map fun p => C (unitNoun (fun q => C (A q.1) (A q.2)) p.1) (genNoun (M.g p.2) (M.out p.2 x))

/-- **What `+collapse-lazy-atom` keeps** (a fact of the model): the counters do not go down and
`drop` stays off. -/
def ClaRes (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (laz : Lazy CSet) (th : Jmp) : Prop :=
  ∀ (s s' : M.σ) (a : Option (Nat × Nat)), (M.g s).drop = false → cla ⟨laz, th⟩ s = some (a, s') →
    (M.g s).re ≤ (M.g s').re ∧ (M.g s).bo ≤ (M.g s').bo ∧ (M.g s').drop = false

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

/-- The `Gen` after `+forl` (`fl_forl_eq`, the three blocks). -/
noncomputable def forlG (r o : Nat) (g : Gen (TreapMap mugF)) : Gen (TreapMap mugF) :=
  cfEmitG (flB3 (g.re + 1) g.bo) (cfEmitG (flB2 g.re g.bo) (cfEmitG (flB1 r o) { g with re := g.re + 1 + 1 }))

theorem forl_apply (r o : Nat) (g : Gen (TreapMap mugF)) :
    forl r o g = some ((g.bo + 1, g.bo + 1 + 1), forlG r o g) := by
  rw [fl_forl_eq]
  simp [forlG, cf_emitG_bo]

theorem forlG_drop (r o : Nat) (g : Gen (TreapMap mugF)) : (forlG r o g).drop = g.drop := by
  unfold forlG; rw [cf_emitG_drop, cf_emitG_drop, cf_emitG_drop]

theorem forlG_re (r o : Nat) (g : Gen (TreapMap mugF)) : (forlG r o g).re = g.re + 1 + 1 := by
  unfold forlG; rw [cf_emitG_re, cf_emitG_re, cf_emitG_re]

theorem forlG_bo (r o : Nat) (g : Gen (TreapMap mugF)) : (forlG r o g).bo = g.bo + 1 + 1 + 1 := by
  unfold forlG; rw [cf_emitG_bo, cf_emitG_bo, cf_emitG_bo]

/-- The state after the two blocks of `%done` (`doneBlocks`). -/
noncomputable def doneG (g : Gen (TreapMap mugF)) : Gen (TreapMap mugF) :=
  cfEmitG ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩
    (cfEmitG ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩ { g with re := g.re + 1 + 1 })

theorem doneBlocks_apply (g : Gen (TreapMap mugF)) :
    (doneBlocks : CM (TreapMap mugF) (Nat × Nat)) g = some ((g.bo, g.bo + 1), doneG g) := by
  simp [doneBlocks, doneG, re, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo]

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

/-- The link with `Y = (· = ·)` and the rest predicate `True` is `CompRunAtR`. -/
theorem crR_of_linkM {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {n : Nomm}
    {goal : CGoalL CSet} {region : List Nat} {g : Gen (TreapMap mugF)}
    (h : LinkM MT R ctx (fun _ _ _ => True) (· = ·) n goal region g) : CompRunAtR R ctx n goal region g := by
  intro x mono sup hx
  obtain ⟨_, rfl, e⟩ := h x mono sup hx trivial
  exact e

/-! ## The instances in `CM` (track M15) -/

/-- **`+collapse-lazy-atom` is linked at `MT`** (`comp_collapse_lazy_atom_all`): the goal's sure
need looks at no axis `0`, its forks and bonds walk under `mdP x`. -/
theorem claT_at (h7 : slot? 7 ctx = some compK) (laz : Lazy CSet) (th : Jmp) :
    ClaAt MT collapseLazyAtomL ctx laz th := by
  intro x s g0 hx hi
  obtain ⟨sur, fk, bd⟩ := laz
  have hlok : LAll CrLok (Lazy.mk sur fk bd) := lall_mono (fun _ hs => hs.1) hi.1.1
  obtain ⟨hF, hB⟩ := walk_mdP_parts hx hlok
  exact comp_collapse_lazy_atom_all h7 x s sur fk bd th hlok.1 hF hB (hx _) (fun _ g' _ => hx g'.bo)

/-- What `+collapse-lazy-atom` keeps at `MT` (`km_collapseLazyAtomL`). -/
theorem claT_res (laz : Lazy CSet) (th : Jmp) : ClaRes MT collapseLazyAtomL laz th :=
  fun _ _ _ hd h => km_drop (km_collapseLazyAtomL _) h hd

/-- **`CompRunAtR` is the link at `MT`** with the rest predicate `True` and `Y = (· = ·)`. -/
theorem linkM_of_crR {R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {n : Nomm}
    {goal : CGoalL CSet} {region : List Nat} {g : Gen (TreapMap mugF)} (h : CompRunAtR R ctx n goal region g) :
    LinkM MT R ctx (fun _ _ _ => True) (· = ·) n goal region g :=
  fun x mono sup hx _ => ⟨x, rfl, h x mono sup hx⟩

/-- **The case `%4` of `+run` on every goal with the invariant, against a model in `CM`**: any `R`
whose case `%4` is `fourM MT collapseLazyAtomL` of its run of `p` (`hR`, the model equation), from
the link of `p` at every goal with the invariant.  Every copy of the case is this lemma at its
model. -/
theorem linkT_four (hYk : YOkM MT X Y) (h7 : slot? 7 ctx = some compK)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n4 p) goal region = fourM MT collapseLazyAtomL (R p) goal region)
    (hp : ∀ goal g, GInv g goal → LinkM MT R ctx X Y p goal region g)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    LinkM MT R ctx X Y (Nomm.n4 p) goal region g :=
  linkM_congr (by rw [hR]) (linkM_four MT hYk h7 collapseLazyAtomL (R p) p region goal
    (fun laz th _ => ⟨claT_at h7 laz th, claT_res laz th⟩) (fun _ _ g' hi => hp _ g' hi) g hinv)

/-- **The case `%3` of `+run` on every goal with the invariant, against a model in `CM`**: any `R`
whose case `%3` is `threeM MT collapseLazyAtomL` of its run of `p` (`hR`), from the link of `p` at
every goal with the invariant. -/
theorem linkT_three (hYk : YOkM MT X Y) (h7 : slot? 7 ctx = some compK)
    (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n3 p) goal region = threeM MT collapseLazyAtomL (R p) goal region)
    (hp : ∀ goal g, GInv g goal → LinkM MT R ctx X Y p goal region g)
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    LinkM MT R ctx X Y (Nomm.n3 p) goal region g :=
  linkM_congr (by rw [hR]) (linkM_three MT hYk h7 collapseLazyAtomL (R p) p region goal
    (fun laz th _ => ⟨claT_at h7 laz th, claT_res laz th⟩) (fun _ _ g' hi => hp _ g' hi) g hinv
    (fun _ _ _ _ => hp goal g hinv))

end Compiler
end Formalization
