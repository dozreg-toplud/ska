import lemmas.Compiler.CompRunStCons
import lemmas.Compiler.CompRunHintFive
import lemmas.Compiler.CompKernSoft
import lemmas.Compiler.CompRunSoftLift
import lemmas.Ska.SccLoopSoft2
import lemmas.Ska.SoftRunRes

/-! # `%5` of `+run` on any run state `M : RunSt` (track K38)

The case (lines 4145 to 4177 of `desk/lib/nock-compilation.hoon`): two registers, THE HEAD (the
block `o` that compares them, by the goal), then the tail: `q` into `o`, `+past` over `p`, `p` with
the `then` of that `+past`, `+copy`.  Only the head reads `soft.gen`, and only under `%next`
(`+collapse-lazy-atom`, whose `+crash-need` asks at a soft block); under `%pick` and `%done` it is
`+re` and `+emit`.  So the case is stated ONCE on `M : RunSt`, the head a parameter `hd` with its
pill link `FiveHeadAt` and its result `FiveHeadRes` (as K37's `linkM_six` takes the tail):

* `fiveTailM`, **`linkM_fiveTail`**: the tail and the pill's `cr5Tail`, the two sub-runs free to
  change the state (at `MS`: the soft map);
* `fiveM`, `FiveHeadAt`, `FiveHeadRes`, **`linkM_five`**, **`res_fiveM`**: the case at a goal where
  the head is linked, and its result `GRes`;
* `cr5_brA`: the head under `%pick` / `%done` at ANY rest (`cr5_br` of the generated
  `CompRunCases.lean` takes `x.NoSoft` at every goal and cannot be edited; its two cases that read no
  `soft.gen` are restated here at any rest);
* `fiveHeadM`, **`linkM_fiveHead`**, **`res_fiveHeadM`** (track K41): THE HEAD ON `M` AT EVERY GOAL,
  `+collapse-lazy-atom` a parameter with its link `ClaAt` and its result `ClaRes` (K40); under
  `%next` it is the `%next` case of `cr5_br` with the state threaded (`fiveHeadM_next_*`: the head
  as one step after the arm);
* `fiveHeadS`, **`runLCS2_n5`**: the case of `runLCS2` IS `fiveM MS .. fiveHeadS` at EVERY goal;
  `fiveHeadS_eq`: `fiveHeadS` is `fiveHeadM MS collapseLazyAtomLS`; `linkS_fiveHead`,
  `fiveHeadS_res` at every goal (`linkS_cla`, `claS_res`).  So `%5` is linked at every goal, at every
  soft map.

Since track M15 `fiveTailM`, `linkM_fiveTail`, `fiveM`, `FiveHeadAt`, `FiveHeadRes`, `fiveM_eq`,
`linkM_five` are in `CompRunStFiveL.lean` (under the first copy of the case, `CompRunFiveL.lean`,
whose `linkT_five` makes every copy an instance), and `ClaAt`, `ClaRes`, `forlG`, `forl_apply`,
`forlG_drop`, `forlG_re`, `forlG_bo` in `CompRunStLeaf.lean`; this file keeps the result, the head
on `M` and the soft instances. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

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

/-! ## The head that reads no `soft.gen`: under `%pick` and `%done` -/

/-- **The branch of `%5` under `%pick` and `%done`, at ANY rest**: `+re` and `+emit` only (the two
cases of `cr5_br` that read no `soft.gen`; that lemma is generated text at `x.NoSoft`). -/
theorem cr5_brA (h7 : slot? 7 ctx = some compK) (x : GenRest) (goal : CGoalL CSet)
    (hng : ∀ laz th, goal ≠ CGoalL.next laz th) (mono nomm region sup : Noun) (rp rq : Nat)
    (g : Gen (TreapMap mugF)) :
    nock (C (A rq) (C (A rp) (crSubj mono nomm goal.toNoun region sup (compCore g x ctx)))) cr5Br
      = (cr5BrML rp rq goal g).map fun p => C (A p.1) (genNoun p.2 x) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hD1 := comp_re_at
  have hD2 := comp_emit_at
  cases goal with
  | next laz th => exact absurd rfl (hng laz th)
  | pick z o =>
    have he := cf_emit (x := x) hc g ⟨[], [], Termin.eqq rp rq z o⟩
    rw [cr_blob_eqq] at he
    simp only [compCore]
    generalize comp.door = Dr at hD1 hD2 he ⊢
    nock_open cr5Br
    simp [nock_exec, crSubj, CGoalL.toNoun, hD2, comp_emit_arm, he, cr5BrML, cf_emit_g]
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
    have he2 := cf_emit (x := x) hc gC ⟨[], [], Termin.eqq rp rq (jmp0 g.bo) (jmp0 (g.bo + 1))⟩
    rw [cr_blob_eqq0] at he2
    simp only [compCore, cf_emitG_bo] at hre0 hre1 he1 ⊢
    have hm : cr5BrML rp rq CGoalL.done g = some (gC.bo, cfEmitG ⟨[], [], Termin.eqq rp rq (jmp0 g.bo)
        (jmp0 (g.bo + 1))⟩ gC) := by
      rw [← hgC]
      simp [cr5BrML, doneBlocks, re, bind, StateT.bind, pure, StateT.pure, cf_emit_g, cf_emitG_bo, cf_emitG_re]
    rw [hm]
    generalize comp.door = Dr at hD1 hD2 he0 he1 he2 hre0 hre1 ⊢
    nock_open cr5Br
    simp [nock_exec, crSubj, CGoalL.toNoun, hre0, hre1, hD1, hD2, comp_emit_arm, he0, he1,
      he2, cf_emitG_bo]

/-! ## The head on `M`, at every goal (track K41): `+collapse-lazy-atom` a parameter under `%next` -/

/-- **The head of `%5` on `M`** (lines 4148 to 4168): under `%pick` and `%done` the step on the
`Gen` lifted (`cr5BrML`: `+re`, `+emit`), under `%next` `+collapse-lazy-atom` (the parameter `cla`),
then one block, after `+forl` where the arm returned a register.  At `MS` with `collapseLazyAtomLS`
it is the head of `runLCS2` (`fiveHeadS_eq`). -/
noncomputable def fiveHeadM (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (r_p r_q : Nat) :
    CGoalL CSet → M.M Nat
  | CGoalL.pick z o => M.lift (cr5BrML r_p r_q (CGoalL.pick z o))
  | CGoalL.done => M.lift (cr5BrML r_p r_q CGoalL.done)
  | CGoalL.next laz th => do
      let a ← cla ⟨laz, th⟩
      match a with
      | Option.none =>
          if th.args = [] then M.lift (emit ⟨[], [Pole.equ r_p r_q], Termin.hop (jmp0 th.there)⟩)
          else fun _ => Option.none
      | some (r, o) => do
          let (z, o') ← M.lift (forl r o)
          M.lift (emit ⟨[], [], Termin.eqq r_p r_q (jmp0 z) (jmp0 o')⟩)

theorem fiveHeadM_next_fail (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (r_p r_q : Nat)
    (laz : Lazy CSet) (th : Jmp) (s : M.σ) (h : cla ⟨laz, th⟩ s = none) :
    fiveHeadM M cla r_p r_q (CGoalL.next laz th) s = none := by
  simp only [fiveHeadM, bind, StateT.bind, h]
  all_goals rfl

theorem fiveHeadM_next_cons (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (r_p r_q : Nat)
    (laz : Lazy CSet) (a0 : Option Nat) (rest : List (Option Nat)) (there : Nat) (s s1 : M.σ)
    (h : cla ⟨laz, ⟨a0 :: rest, there⟩⟩ s = some (none, s1)) :
    fiveHeadM M cla r_p r_q (CGoalL.next laz ⟨a0 :: rest, there⟩) s = none := by
  simp only [fiveHeadM, bind, StateT.bind, h, reduceCtorEq, if_false]
  all_goals rfl

theorem fiveHeadM_next_nil (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (r_p r_q : Nat)
    (laz : Lazy CSet) (there : Nat) (s s1 : M.σ) (h : cla ⟨laz, ⟨[], there⟩⟩ s = some (none, s1)) :
    fiveHeadM M cla r_p r_q (CGoalL.next laz ⟨[], there⟩) s
      = some ((M.g s1).bo, M.up s1 (cfEmitG ⟨[], [Pole.equ r_p r_q], Termin.hop (jmp0 there)⟩ (M.g s1))) := by
  simp only [fiveHeadM, bind, StateT.bind, h, RunSt.lift_apply, cf_emit_g, Option.map_some, if_true]
  all_goals rfl

theorem fiveHeadM_next_some (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (r_p r_q : Nat)
    (laz : Lazy CSet) (th : Jmp) (s s1 : M.σ) (r o : Nat) (h : cla ⟨laz, th⟩ s = some (some (r, o), s1)) :
    fiveHeadM M cla r_p r_q (CGoalL.next laz th) s
      = some ((forlG r o (M.g s1)).bo, M.up s1 (cfEmitG
          ⟨[], [], Termin.eqq r_p r_q (jmp0 ((M.g s1).bo + 1)) (jmp0 ((M.g s1).bo + 1 + 1))⟩ (forlG r o (M.g s1)))) := by
  simp only [fiveHeadM, bind, StateT.bind, h, RunSt.lift_apply, forl_apply, cf_emit_g, Option.map_some,
    Option.bind_some, M.g_up, M.up_up]
  all_goals rfl

/-- **The head of `%5` is linked on a run state at every goal** (track K41; it was `fiveHead_lift`,
under `%pick` and `%done` only): there the step on the `Gen` at a rest that is its own output
(`hout`: `rfl` at `MT`, the soft map of the rest at `MS`), under `%next` from the link of
`+collapse-lazy-atom` (`ClaAt`): the `%next` case of `cr5_br` with the state threaded. -/
theorem linkM_fiveHead (M : RunSt) (hout : ∀ s x, M.pre s x → M.out s x = x) (h7 : slot? 7 ctx = some compK)
    (cla : NextL CSet → M.M (Option (Nat × Nat))) (goal : CGoalL CSet)
    (hcla : ∀ laz th, goal = CGoalL.next laz th → ClaAt M cla ctx laz th) :
    FiveHeadAt M (fiveHeadM M cla) ctx goal := by
  intro x s g0 hx hi mono nomm region sup r_p r_q
  cases goal with
  | next laz th =>
    obtain ⟨args, there⟩ := th
    obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
    have hD2 := comp_emit_at
    have hDc := comp_cla_at
    have hDf := comp_fl_at
    have hcl := hcla laz _ rfl x s g0 hx hi
    simp only [compCore, Jmp.toNoun] at hcl ⊢
    rcases ecl : cla ⟨laz, ⟨args, there⟩⟩ s with _ | ⟨a, s1⟩
    · rw [ecl] at hcl
      rw [fiveHeadM_next_fail M cla r_p r_q laz _ s ecl]
      generalize comp.door = Dr at hDc hD2 hDf hcl ⊢
      nock_open cr5Br
      simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun]
    · rw [ecl] at hcl
      rcases a with _ | ⟨r, o⟩
      · cases args with
        | cons a0 rest =>
          simp only [listNoun, unitNoun, Option.map_some] at hcl
          rw [fiveHeadM_next_cons M cla r_p r_q laz a0 rest there s s1 ecl]
          generalize comp.door = Dr at hDc hD2 hDf hcl ⊢
          nock_open cr5Br
          simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, unitNoun, listNoun]
        | nil =>
          simp only [listNoun] at hcl
          have he := cf_emit (x := M.out s1 x) hc (M.g s1) ⟨[], [Pole.equ r_p r_q], Termin.hop (jmp0 there)⟩
          rw [cr_blob_equ] at he
          rw [fiveHeadM_next_nil M cla r_p r_q laz there s s1 ecl]
          generalize comp.door = Dr at hDc hD2 hDf hcl he ⊢
          nock_open cr5Br
          simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, unitNoun, listNoun, hD2,
            comp_emit_arm, he, M.g_up, M.out_up]
      · have hfl := comp_forl (x := M.out s1 x) hc (M.g s1) r o
        rw [forl_apply] at hfl
        simp only [Option.map_some] at hfl
        generalize hg2 : forlG r o (M.g s1) = g2 at hfl
        have he := cf_emit (x := M.out s1 x) hc g2
          ⟨[], [], Termin.eqq r_p r_q (jmp0 ((M.g s1).bo + 1)) (jmp0 ((M.g s1).bo + 1 + 1))⟩
        rw [cr_blob_eqq0] at he
        simp only [compCore] at hfl
        rw [fiveHeadM_next_some M cla r_p r_q laz _ s s1 r o ecl, hg2]
        generalize comp.door = Dr at hDc hD2 hDf hcl he hfl ⊢
        nock_open cr5Br
        simp [nock_exec, crSubj, CGoalL.toNoun, hDc, cr_cla_arm, hcl, Jmp.toNoun, unitNoun, hDf, comp_fl_arm, hfl,
          hD2, comp_emit_arm, he, M.g_up, M.out_up]
  | pick z o =>
    rw [cr5_brA h7 x _ (fun _ _ e => by cases e) mono nomm region sup r_p r_q (M.g s)]
    show _ = (M.lift (cr5BrML r_p r_q (CGoalL.pick z o)) s).map _
    simp only [RunSt.lift_apply, Option.map_map]
    cases cr5BrML r_p r_q (CGoalL.pick z o) (M.g s) <;> simp [M.g_up, M.out_up, hout s x hx]
  | done =>
    rw [cr5_brA h7 x _ (fun _ _ e => by cases e) mono nomm region sup r_p r_q (M.g s)]
    show _ = (M.lift (cr5BrML r_p r_q CGoalL.done) s).map _
    simp only [RunSt.lift_apply, Option.map_map]
    cases cr5BrML r_p r_q CGoalL.done (M.g s) <;> simp [M.g_up, M.out_up, hout s x hx]

/-- **What the head keeps, at every goal** (track K41; it was `fiveHead_lift_res`): `km_cr5BrML` off
`%next`, under `%next` what `+collapse-lazy-atom` keeps (`ClaRes`), `+forl`, `+emit`. -/
theorem res_fiveHeadM (M : RunSt) (cla : NextL CSet → M.M (Option (Nat × Nat))) (goal : CGoalL CSet)
    (hcla : ∀ laz th, goal = CGoalL.next laz th → ClaRes M cla laz th) :
    FiveHeadRes M (fiveHeadM M cla) goal := by
  intro r_p r_q s s' o hd h
  cases goal with
  | next laz th =>
    obtain ⟨args, there⟩ := th
    have hR := hcla laz _ rfl
    rcases ecl : cla ⟨laz, ⟨args, there⟩⟩ s with _ | ⟨a, s1⟩
    · rw [fiveHeadM_next_fail M cla r_p r_q laz _ s ecl] at h; cases h
    · obtain ⟨k1, k2, d1⟩ := hR s s1 a hd ecl
      rcases a with _ | ⟨r, o'⟩
      · cases args with
        | cons a0 rest => rw [fiveHeadM_next_cons M cla r_p r_q laz a0 rest there s s1 ecl] at h; cases h
        | nil =>
          rw [fiveHeadM_next_nil M cla r_p r_q laz there s s1 ecl] at h
          cases h
          rw [M.g_up, cf_emitG_re, cf_emitG_bo, cf_emitG_drop]
          exact ⟨k1, by omega, d1⟩
      · rw [fiveHeadM_next_some M cla r_p r_q laz _ s s1 r o' ecl] at h
        cases h
        rw [M.g_up, cf_emitG_re, cf_emitG_bo, cf_emitG_drop, forlG_re, forlG_bo, forlG_drop]
        exact ⟨by omega, by omega, d1⟩
  | pick z o' => exact km_drop (km_cr5BrML _ _ _) (RunSt.lift_some h) hd
  | done => exact km_drop (km_cr5BrML _ _ _) (RunSt.lift_some h) hd

/-! ## The case of `runLCS2` -/

/-- **The head of `%5` in `runLCS2`** (the text of the model, `Ska/SccLoopSoft2.lean`): under
`%next` it is `+collapse-lazy-atom` at the soft map. -/
noncomputable def fiveHeadS (r_p r_q : Nat) : CGoalL CSet → CMS (TreapMap mugF) Nat
  | CGoalL.pick z o => liftS (emit ⟨[], [], Termin.eqq r_p r_q z o⟩)
  | CGoalL.done => do
      let (o0, o1) ← liftS doneBlocks
      liftS (emit ⟨[], [], Termin.eqq r_p r_q (jmp0 o0) (jmp0 o1)⟩)
  | CGoalL.next laz th => do
      let a ← collapseLazyAtomLS ⟨laz, th⟩
      match a with
      | Option.none =>
          if th.args = [] then liftS (emit ⟨[], [Pole.equ r_p r_q], Termin.hop (jmp0 th.there)⟩)
          else fun _ => Option.none
      | some (r, o) => do
          let (z, o') ← liftS (forl r o)
          liftS (emit ⟨[], [], Termin.eqq r_p r_q (jmp0 z) (jmp0 o')⟩)

/-- **The case `%5` of `runLCS2` is `fiveM` at `MS`** with the head `fiveHeadS`, at EVERY goal
(the case stated once on `M : RunSt`). -/
theorem runLCS2_n5 (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q : Nomm)
    (goal : CGoalL CSet) (region : List Nat) :
    runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n5 p q) goal region
      = fiveM MS env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) fiveHeadS p goal region := by
  cases goal <;> simp only [runLCS2, fiveM, fiveTailM, fiveHeadS, lift_S, bind_assoc] <;> rfl

/-- **`+collapse-lazy-atom` is linked at every soft map** (track K40, `comp_claS`): no sure need of
a goal with the invariant looks at axis `0` (`crInvL_lok`). -/
theorem linkS_cla (h7 : slot? 7 ctx = some compK) (laz : Lazy CSet) (th : Jmp) :
    ClaAt MS collapseLazyAtomLS ctx laz th := by
  intro x s g0 hx hi
  have h := comp_claS h7 x s ⟨laz, th⟩ (crInvL_lok (crInvL_of_gInv hi) 0)
  have hxe : czSx x s.soft = x := by
    cases x; simp only [MS] at hx; simp only [czSx]; rw [← hx]
  rw [hxe] at h
  exact h

/-- What the soft model's `+collapse-lazy-atom` keeps (`boUpS_collapseLazyAtomLS`). -/
theorem claS_res (laz : Lazy CSet) (th : Jmp) : ClaRes MS collapseLazyAtomLS laz th := by
  intro s s' a hd h
  have k := (boUpS_collapseLazyAtomLS ⟨laz, th⟩).keep s a s' h
  exact ⟨k.1, ((boUpS_collapseLazyAtomLS ⟨laz, th⟩).le s a s' h).bo, k.2.trans hd⟩

/-- **The head of `runLCS2` is the head on `M` at `MS`** with `collapseLazyAtomLS`, at every goal
(track K41; it was `fiveHeadS_lift`, off `%next`). -/
theorem fiveHeadS_eq (r_p r_q : Nat) (goal : CGoalL CSet) :
    fiveHeadS r_p r_q goal = fiveHeadM MS collapseLazyAtomLS r_p r_q goal := by
  cases goal with
  | next laz th => rfl
  | pick z o => rfl
  | done =>
    simp only [fiveHeadS, fiveHeadM, cr5BrML, lift_S]
    rw [← liftS_bind]

/-- **The head of `runLCS2` is linked at every goal, at every soft map** (track K41: under `%next`
too, `linkS_cla`). -/
theorem linkS_fiveHead (h7 : slot? 7 ctx = some compK) (goal : CGoalL CSet) : FiveHeadAt MS fiveHeadS ctx goal := by
  have h := linkM_fiveHead MS (ctx := ctx) (fun s x (hp : x.soft = softMapNoun s.soft) => by
    cases x; simp only at hp; subst hp; rfl) h7 collapseLazyAtomLS goal (fun laz th _ => linkS_cla h7 laz th)
  intro x s g0 hx hi mono nomm region sup r_p r_q
  rw [fiveHeadS_eq r_p r_q goal]
  exact h x s g0 hx hi mono nomm region sup r_p r_q

/-- What the head of `runLCS2` keeps, at every goal. -/
theorem fiveHeadS_res (goal : CGoalL CSet) : FiveHeadRes MS fiveHeadS goal := by
  intro r_p r_q s s' o hd h
  rw [fiveHeadS_eq r_p r_q goal] at h
  exact res_fiveHeadM MS collapseLazyAtomLS goal (fun laz th _ => claS_res laz th) r_p r_q s s' o hd h

end Compiler
end Formalization

#check @Formalization.Compiler.fiveTailM
#check @Formalization.Compiler.linkM_fiveTail
#check @Formalization.Compiler.fiveM
#check @Formalization.Compiler.FiveHeadAt
#check @Formalization.Compiler.FiveHeadRes
#check @Formalization.Compiler.linkM_five
#check @Formalization.Compiler.res_fiveM
#check @Formalization.Compiler.cr5_brA
#check @Formalization.Compiler.fiveHeadM
#check @Formalization.Compiler.linkM_fiveHead
#check @Formalization.Compiler.res_fiveHeadM
#check @Formalization.Compiler.fiveHeadS_eq
#print axioms Formalization.Compiler.linkM_fiveHead
#check @Formalization.Compiler.fiveHeadS
#check @Formalization.Compiler.runLCS2_n5
#check @Formalization.Compiler.linkS_fiveHead
#check @Formalization.Compiler.fiveHeadS_res
#print axioms Formalization.Compiler.linkM_five
#print axioms Formalization.Compiler.res_fiveM
#print axioms Formalization.Compiler.runLCS2_n5
#print axioms Formalization.Compiler.linkS_fiveHead
#check @Formalization.Compiler.ClaAt
#check @Formalization.Compiler.ClaRes
#check @Formalization.Compiler.linkS_cla
#check @Formalization.Compiler.claS_res
#print axioms Formalization.Compiler.linkS_cla
#check @Formalization.Compiler.forlG
#check @Formalization.Compiler.forl_apply
#check @Formalization.Compiler.fiveHeadM_next_fail
#check @Formalization.Compiler.fiveHeadM_next_cons
#check @Formalization.Compiler.fiveHeadM_next_nil
#check @Formalization.Compiler.fiveHeadM_next_some
#print axioms Formalization.Compiler.res_fiveHeadM
#print axioms Formalization.Compiler.fiveHeadS_res
