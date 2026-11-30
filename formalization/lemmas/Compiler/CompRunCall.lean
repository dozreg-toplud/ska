import lemmas.Compiler.CompRunTwo

/-!
# `+run` on the fragment with indirect calls

The cases of `+run` against `runLC env msup` (`CompRunAtR`, `CompRunAtC` of
`CompRunTwo.lean`): `%3` and `%4` (`comp_run_n3C`, `comp_run_n4C`, the
proofs of `comp_run_n3` and `comp_run_n4` with `runLC` for `runL`: the
bodies of the two models are the same), `%7` (`comp_run_n7C`: the model
compiles `q` with `sup` set to `p`, as the Hoon does), `%5` with a `q` that
may call (`comp_run_n5C`, through `cr5_tailC` of `CompRunTwo.lean`), and
`%2` for an indirect call (`comp_run_n2`).

## The fragment

`indOk` is the fragment where no bond arises (the header of
`CompRunTwo.lean`): the pure nomms with no `%6` whose `%10` axes are not
`0` (`tenOk`), closed under the indirect call `[2 p q ~]` and the test
`[5 p q]` with `p` pure (no `%6`, `tenOk`) and `q` in the fragment, under
`%3`, `%4`, and under `%7` with both parts in it.  In Nock order `p` runs
before `q`, so its run comes after `q`'s in the compilation, and `+past`
over `p` is the identity exactly because `p` is pure; `q` may call.  So `[7 c [2 [0 1] [0 b]]]` (a
Nock `9`) is in it for every `c` in it, and so are calls in sequence
(`[7 [2 a b] [2 c d]]`) and a call whose formula is the product of a call
(`[2 [0 1] [2 [0 3] [0 2]]]`).  A cons, `%5` or `%10` whose part that runs
first calls is not (it makes a bond).

## What is proved

* `crf_run`: the invariant.  A run of `runLC env msup` of a nomm of the
  fragment from a goal with `CrInv` returns a fork-free `next` (`CrRes`):
  below the new counter, made of fresh registers and the goal's need,
  distinct, no look at `0`.
* `comp_run_all_c`: **`CompRunAtC` on every nomm of the fragment**, on every
  goal and state with `CrInv`, every region, given only `slot? 7 ctx = some
  compK` and `slot? 52 ctx = some cod`, for every `env`.  `comp_run_all'`
  stays as it was; on a pure nomm `runLC env msup` is `runL`.
* `comp_run_entry_c`: from the bunt state with `[%done ~]`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false

variable {ctx : Noun}

/-! ## `%4` and `%3` against `runLC` -/

/-- **The case `%4` of `+run`** on a fork-free goal with no look at `0`:
`%done` and `%pick` take two registers and emit the increment; `%next` runs
`+collapse-lazy-atom` (or takes a fresh register when the goal needs nothing,
where the `?>` on the arguments of `then` crashes as the model does), then the
increment with a `%hop`; then `p` into the argument register. -/
theorem comp_run_n4C (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p : Nomm) (gl : CGoal CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hinv : CrInv g gl)
    (hp : ∀ s th g1, CrInv g1 (CGoal.next s th) → CompRunAtR (runLC env msup) ctx p (CGoal.toL (CGoal.next s th)) region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n4 p) (CGoal.toL gl) region g := by
  have hlok := hinv.1
  have hd := hinv.2.1
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  intro x mono sup hx
  simp only [Nomm.toNoun]
  rw [cr_disp_n4]
  cases gl with
  | done =>
    have hre := comp_re' ctx x g
    have hre2 := comp_re' ctx x { g with re := g.re + 1 }
    have he := cf_emit (x := x) hc { g with re := g.re + 1 + 1 }
      ⟨[], [Pole.inc (g.re + 1) g.re], Termin.don g.re⟩
    simp only [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.don, Tag.inc] at he
    have hr := hp (lazyReg (g.re + 1)) (jmp0 g.bo) (cfEmitG ⟨[], [Pole.inc (g.re + 1) g.re], Termin.don g.re⟩
      { g with re := g.re + 1 + 1 }) (cri_reg_emit _ _ _ _ _ (by omega) hd) x mono sup hx
    rw [cr_goal_reg] at hr
    simp only [crSubj, compCore] at hr
    have hD1 := comp_re_at
    have hD2 := comp_emit_at
    simp only [compCore] at hre hre2 ⊢
    generalize comp.door = Dr at hD1 hD2 he hre hre2 hr ⊢
    nock_open crK4
    simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hre, hre2, hD1, hD2, comp_emit_arm, he,
      cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr, runLC, re, bind, StateT.bind, cf_emit_g]
  | pick z o =>
    have hre := comp_re' ctx x g
    have hre2 := comp_re' ctx x { g with re := g.re + 1 }
    have he := cf_emit (x := x) hc { g with re := g.re + 1 + 1 }
      ⟨[], [Pole.inc (g.re + 1) g.re], Termin.brn g.re z o⟩
    simp only [Blob.toNoun, listNoun, Termin.toNoun, Pole.toNoun, Tag.brn, Tag.inc] at he
    have hr := hp (lazyReg (g.re + 1)) (jmp0 g.bo) (cfEmitG ⟨[], [Pole.inc (g.re + 1) g.re], Termin.brn g.re z o⟩
      { g with re := g.re + 1 + 1 }) (cri_reg_emit _ _ _ _ _ (by omega) hd) x mono sup hx
    rw [cr_goal_reg] at hr
    simp only [crSubj, compCore] at hr
    have hD1 := comp_re_at
    have hD2 := comp_emit_at
    simp only [compCore] at hre hre2 ⊢
    generalize comp.door = Dr at hD1 hD2 he hre hre2 hr ⊢
    nock_open crK4
    simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hre, hre2, hD1, hD2, comp_emit_arm, he,
      cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr, runLC, re, bind, StateT.bind, cf_emit_g]
  | next laz th =>
    obtain ⟨args, there⟩ := th
    have hcl := comp_collapse_lazy_atom h7 x g laz ⟨args, there⟩ hlok (hx there) (fun _ g' _ => hx g'.bo)
    have hDc := comp_cla_at
    have hD1 := comp_re_at
    have hD2 := comp_emit_at
    simp only [compCore, Jmp.toNoun] at hcl ⊢
    rcases ecl : collapseLazyAtomL (⟨Lazy.ofSure laz, ⟨args, there⟩⟩ : NextL CSet) g with _ | ⟨a, g1⟩
    · rw [ecl] at hcl
      generalize comp.door = Dr at hDc hD1 hD2 hcl ⊢
      nock_open crK4
      simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hDc, cr_cla_arm, hcl, runLC, ecl, bind,
        StateT.bind, Jmp.toNoun, Lazy.toNoun_ofSure]
    · rw [ecl] at hcl
      rcases a with _ | ⟨pro, th'⟩
      · cases args with
        | cons a0 rest =>
          have hre := comp_re' ctx x g1
          simp only [listNoun, unitNoun, Option.map_some] at hcl
          generalize comp.door = Dr at hDc hD1 hD2 hcl hre ⊢
          nock_open crK4
          simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hDc, cr_cla_arm, hcl, runLC, ecl, bind,
            StateT.bind, Jmp.toNoun, Lazy.toNoun_ofSure, hre, hD1, unitNoun, listNoun, re]
        | nil =>
          simp only [listNoun] at hcl
          have hre := comp_re' ctx x g1
          have hre2 := comp_re' ctx x { g1 with re := g1.re + 1 }
          have he := cf_emit (x := x) hc { g1 with re := g1.re + 1 + 1 }
            ⟨[], [Pole.inc (g1.re + 1) g1.re], Termin.hop (jmp0 there)⟩
          rw [cr_blob_inc_hop] at he
          have hr := hp (lazyReg (g1.re + 1)) (jmp0 g1.bo) (cfEmitG ⟨[], [Pole.inc (g1.re + 1) g1.re], Termin.hop (jmp0 there)⟩
            { g1 with re := g1.re + 1 + 1 }) (cri_reg_emit _ _ _ _ _ (by omega) (cri_cla hd ecl).2) x mono sup hx
          rw [cr_goal_reg] at hr
          simp only [crSubj, compCore] at hr hre hre2
          generalize comp.door = Dr at hDc hD1 hD2 hcl hre hre2 he hr ⊢
          nock_open crK4
          simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hDc, cr_cla_arm, hcl, runLC, ecl, bind,
            StateT.bind, Jmp.toNoun, Lazy.toNoun_ofSure, hre, hre2, hD1, hD2, comp_emit_arm, he, unitNoun,
            listNoun, re, pure, StateT.pure, cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr,
            cf_emit_g]
      · have hre := comp_re' ctx x g1
        have he := cf_emit (x := x) hc { g1 with re := g1.re + 1 }
          ⟨[], [Pole.inc g1.re pro], Termin.hop (jmp0 th')⟩
        rw [cr_blob_inc_hop] at he
        have hr := hp (lazyReg g1.re) (jmp0 g1.bo) (cfEmitG ⟨[], [Pole.inc g1.re pro], Termin.hop (jmp0 th')⟩
          { g1 with re := g1.re + 1 }) (cri_reg_emit _ _ _ _ _ (by omega) (cri_cla hd ecl).2) x mono sup hx
        rw [cr_goal_reg] at hr
        simp only [crSubj, compCore] at hr hre
        generalize comp.door = Dr at hDc hD1 hD2 hcl hre he hr ⊢
        nock_open crK4
        simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hDc, cr_cla_arm, hcl, runLC, ecl, bind,
          StateT.bind, Jmp.toNoun, Lazy.toNoun_ofSure, hre, hD1, hD2, comp_emit_arm, he, unitNoun,
          listNoun, re, pure, StateT.pure, cr_bat_dol, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, hr,
          cf_emit_g]

/-- **The case `%3` of `+run`** on a fork-free goal with no look at `0`: on a
`%next` goal whose need is `+none-equivalent`, `p` with the same goal;
otherwise `%done` makes the two blocks of `0` and `1`, `%next` runs
`+collapse-lazy-atom` (a crash on `~`) and `+forl`, and a `%clq` block on a
fresh register is the goal of `p` (`lazy-from-need`). -/
theorem comp_run_n3C (h7 : slot? 7 ctx = some compK) (env : CallEnv) (msup : Option Nomm) (p : Nomm) (gl : CGoal CSet) (region : List Nat)
    (g : Gen (TreapMap mugF)) (hinv : CrInv g gl)
    (hg : CompRunAtR (runLC env msup) ctx p (CGoal.toL gl) region g)
    (hp : ∀ s th g1, CrInv g1 (CGoal.next s th) → CompRunAtR (runLC env msup) ctx p (CGoal.toL (CGoal.next s th)) region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n3 p) (CGoal.toL gl) region g := by
  have hlok := hinv.1
  have hd := hinv.2.1
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  intro x mono sup hx
  simp only [Nomm.toNoun]
  rw [cr_disp_n3]
  cases gl with
  | pick z o =>
    have hre := comp_re' ctx x g
    have he := cf_emit (x := x) hc { g with re := g.re + 1 } ⟨[], [], Termin.clq g.re z o⟩
    rw [cr_blob_clq] at he
    have hr := hp (lazyReg g.re) (jmp0 g.bo) (cfEmitG ⟨[], [], Termin.clq g.re z o⟩ { g with re := g.re + 1 })
      (cri_reg_emit _ _ _ _ _ (by omega) hd) x mono sup hx
    rw [cr_goal_reg] at hr
    simp only [crSubj, compCore] at hr
    have hD1 := comp_re_at
    have hD2 := comp_emit_at
    simp only [compCore] at hre ⊢
    generalize comp.door = Dr at hD1 hD2 he hre hr ⊢
    nock_open crK3
    simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hre, hD1, hD2, comp_emit_arm, he,
      cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hr, runLC, re, bind, StateT.bind, cf_emit_g]
  | done =>
    have hre0 := comp_re' ctx x g
    have hre1 := comp_re' ctx x { g with re := g.re + 1 }
    have he0 := cf_emit (x := x) hc { g with re := g.re + 1 + 1 } ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩
    rw [cr_blob_imm_don] at he0
    have he1 := cf_emit (x := x) hc (cfEmitG ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩
      { g with re := g.re + 1 + 1 }) ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩
    rw [cr_blob_imm_don] at he1
    generalize hgC : cfEmitG ⟨[], [Pole.imm (A 1) (g.re + 1)], Termin.don (g.re + 1)⟩
      (cfEmitG ⟨[], [Pole.imm (A 0) g.re], Termin.don g.re⟩ { g with re := g.re + 1 + 1 }) = gC at he1
    have hre2 := comp_re' ctx x gC
    have he2 := cf_emit (x := x) hc { gC with re := gC.re + 1 }
      ⟨[], [], Termin.clq gC.re (jmp0 g.bo) (jmp0 (g.bo + 1))⟩
    rw [cr_blob_clq0] at he2
    have hr := hp (lazyReg gC.re) (jmp0 gC.bo) (cfEmitG ⟨[], [], Termin.clq gC.re (jmp0 g.bo) (jmp0 (g.bo + 1))⟩
      { gC with re := gC.re + 1 }) (cri_reg_emit _ _ _ _ _ (by omega)
        (by rw [← hgC, cf_emitG_drop, cf_emitG_drop]; exact hd)) x mono sup hx
    rw [cr_goal_reg] at hr
    simp only [crSubj, compCore] at hr
    have hD1 := comp_re_at
    have hD2 := comp_emit_at
    simp only [compCore, cf_emitG_bo] at hre0 hre1 hre2 he1 ⊢
    have hm : runLC (S := CSet) (Map := TreapMap mugF) env msup (Nomm.n3 p) (CGoal.toL CGoal.done) region g
        = runLC env msup p (CGoal.toL (CGoal.next (lazyReg gC.re) (jmp0 gC.bo))) region
            (cfEmitG ⟨[], [], Termin.clq gC.re (jmp0 g.bo) (jmp0 (g.bo + 1))⟩ { gC with re := gC.re + 1 }) := by
      rw [← hgC]
      simp [runLC, CGoal.toL, doneBlocks, re, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo,
        cf_emitG_re]
    rw [hm]
    generalize comp.door = Dr at hD1 hD2 he0 he1 he2 hre0 hre1 hre2 hr ⊢
    nock_open crK3
    simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, hre0, hre1, hre2, hD1, hD2, comp_emit_arm, he0, he1,
      he2, cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hr, cf_emitG_bo]
  | next laz th =>
    obtain ⟨args, there⟩ := th
    have hD0 := compK_ne
    by_cases hne : noneEquivalent laz = true
    · have hr := hg x mono sup hx
      simp only [crSubj, compCore, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure] at hr
      simp only [compCore]
      generalize comp.door = Dr at hr ⊢
      nock_open crK3
      simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, h7, hD0, ne_arm, ne_gate,
        hne, loob, cr_bat_dol, hr, runLC, Lazy.noneEquivalentL_ofSure]
    · have hne' : noneEquivalent laz = false := by simpa using hne
      have hcl := comp_collapse_lazy_atom h7 x g laz ⟨args, there⟩ hlok (hx there) (fun _ g' _ => hx g'.bo)
      have hDc := comp_cla_at
      have hD1 := comp_re_at
      have hD2 := comp_emit_at
      have hDf := comp_fl_at
      simp only [compCore, Jmp.toNoun] at hcl ⊢
      rcases ecl : collapseLazyAtomL (⟨Lazy.ofSure laz, ⟨args, there⟩⟩ : NextL CSet) g with _ | ⟨a, g1⟩
      · rw [ecl] at hcl
        generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
        nock_open crK3
        simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, h7, hD0, ne_arm, ne_gate,
          hne', loob, hDc, cr_cla_arm, hcl, runLC, ecl, bind, StateT.bind, Jmp.toNoun,
          Lazy.noneEquivalentL_ofSure]
      · rw [ecl] at hcl
        rcases a with _ | ⟨r, o⟩
        · generalize comp.door = Dr at hDc hD1 hD2 hDf hcl ⊢
          nock_open crK3
          simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, h7, hD0, ne_arm, ne_gate,
            hne', loob, hDc, cr_cla_arm, hcl, runLC, ecl, bind, StateT.bind, Jmp.toNoun,
            Lazy.noneEquivalentL_ofSure, unitNoun]
        · have hfl := comp_forl (x := x) hc g1 r o
          rw [fl_forl_eq] at hfl
          simp only [cf_emitG_bo, Option.map_some] at hfl
          generalize hg2 : cfEmitG (flB3 (g1.re + 1) g1.bo) (cfEmitG (flB2 g1.re g1.bo)
            (cfEmitG (flB1 r o) { g1 with re := g1.re + 1 + 1 })) = g2 at hfl
          have hre := comp_re' ctx x g2
          have he := cf_emit (x := x) hc { g2 with re := g2.re + 1 }
            ⟨[], [], Termin.clq g2.re (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩
          rw [cr_blob_clq0] at he
          have hr := hp (lazyReg g2.re) (jmp0 g2.bo) (cfEmitG ⟨[], [], Termin.clq g2.re (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩
            { g2 with re := g2.re + 1 }) (cri_reg_emit _ _ _ _ _ (by omega)
              (by rw [← hg2, cf_emitG_drop, cf_emitG_drop, cf_emitG_drop]; exact (cri_cla hd ecl).2)) x mono sup hx
          rw [cr_goal_reg] at hr
          simp only [crSubj, compCore, cf_emitG_bo, Option.map_some] at hr hre hfl
          have hm : runLC (S := CSet) (Map := TreapMap mugF) env msup (Nomm.n3 p) (CGoal.toL (CGoal.next laz ⟨args, there⟩))
              region g = runLC env msup p (CGoal.toL (CGoal.next (lazyReg g2.re) (jmp0 g2.bo))) region
                (cfEmitG ⟨[], [], Termin.clq g2.re (jmp0 (g1.bo + 1)) (jmp0 (g1.bo + 1 + 1))⟩
                  { g2 with re := g2.re + 1 }) := by
            rw [← hg2]
            simp [runLC, CGoal.toL, Lazy.noneEquivalentL_ofSure, hne', ecl, fl_forl_eq, re, bind, StateT.bind,
              pure, StateT.pure, cf_emit_g, cf_emitG_bo, cf_emitG_re]
          rw [hm]
          generalize comp.door = Dr at hDc hD1 hD2 hDf hcl hre he hr hfl ⊢
          nock_open crK3
          simp [nock_exec, crSubj, CGoal.toL, CGoalL.toNoun, Lazy.toNoun_ofSure, h7, hD0, ne_arm, ne_gate,
            hne', loob, hDc, cr_cla_arm, hcl, Jmp.toNoun, unitNoun, hDf, comp_fl_arm, hfl, hre, hD1, hD2,
            comp_emit_arm, he, cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hr, cf_emitG_bo]

/-! ## `%7` against `runLC` -/

/-- **The case `%7` of `+run` against `runLC`**: `q` with the goal and `sup`
set to `p` (the Hoon's `$(nomm q.nomm, sup `p.nomm)`), then `p` with the
goal that `q` returns. -/
theorem comp_run_n7C (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet) (region : List Nat)
    (g : Gen (TreapMap mugF))
    (hq : CompRunAtR (runLC env (some p)) ctx q goal region g)
    (hp : ∀ nex g1, runLC env (some p) q goal region g = some (nex, g1) →
      CompRunAtR (runLC env msup) ctx p nex.goal region g1) :
    CompRunAtR (runLC env msup) ctx (Nomm.n7 p q) goal region g := by
  intro x mono sup hx
  have h1 := hq x mono (C (A 0) p.toNoun) hx
  simp only [crSubj, compCore] at h1
  simp only [Nomm.toNoun]
  rw [cr_disp_n7]
  cases e : runLC (S := CSet) (Map := TreapMap mugF) env (some p) q goal region g with
  | none =>
    rw [e] at h1
    simp only [compCore]
    generalize comp.door = Dr at h1 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, runLC, e, bind, StateT.bind]
  | some r =>
    obtain ⟨nex, g1⟩ := r
    rw [e] at h1
    have h2 := hp nex g1 e x mono sup hx
    simp only [crSubj, compCore] at h2 h1
    simp only [compCore]
    generalize comp.door = Dr at h1 h2 ⊢
    nock_open crK7
    simp [nock_exec, crSubj, cr_bat_dol, h1, h2, runLC, e, bind, StateT.bind]

/-! ## `%5` against `runLC`, with `q` that may call -/

/-! ## The fragment -/

/-! ## The invariant -/

/-! ## The summary -/

end Compiler
end Formalization
