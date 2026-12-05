import lemmas.Compiler.CompRunStFive
import lemmas.Compiler.CompRunStSixAll

/-! # The indirect call `[%2 p q ~]` of `+run` on any run state `M : RunSt` (track K47)

The case (lines 3906 to 3923 of `desk/lib/nock-compilation.hoon`): `+simple-next`, `+kerf` of the
`next`, two registers, the block `[%nok r-sub r-fol pro]` that hops to `out`, then the tail: `q`
into that block, `+past` over `p`, `p` with the `then` of that `+past`, `+copy`.  Only `+kerf`
reads `soft.gen`, so it is a parameter (`kf`, linked by `KerfAt`, with `KerfRes`: `kerf` at `MT`,
`kerfS` at `MS`, `kerfS_at` / `kerfS_res`), as it is in the `%6` under `%next`
(`linkM_sixKerf`).  The tail's model text is the tail of `%5` (`fiveTailM`: the same four steps);
the pill's code of the tail is another formula (`cr2Tail`, not `cr5Tail`), so its link is a lemma
of its own.

* `indCallM`, `indKfM`, `indM`: the model text; `indCallM_eq`: the two `+re` and the `+emit`;
* `linkM_indTail`: the pill's `cr2Tail` against `fiveTailM` (the proof of `cr2_tailLRTNG`, the
  state threaded as in `linkM_fiveTail`);
* `linkM_indKf`: from `+kerf` on (the proof of `cr2_kfLRTNG`);
* **`linkM_ind`**: the case on every goal with the invariant, the parts as `PartM` (the proof of
  `comp_run_n2LRTNG`);
* **`res_indM`**: what the case returns (the proof of `res_n2RNG`).

The instance at the soft state is `runLCS2_ind` (`CompRunSoftChain2.lean`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- The indirect call from the two registers on, on `M`: the block `[%nok r-sub r-fol pro]`, then
the tail (`fiveTailM`: `q`, `+past` over `p`, `p`, `+copy`). -/
noncomputable def indCallM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p : Nomm) (region : List Nat) (out pro : Nat) : M.M (NextL CSet) := do
  let rSub ← M.lift re
  let rFol ← M.lift re
  let o ← M.lift (emit ⟨[], [Pole.nok rSub rFol pro], Termin.hop (jmp0 out)⟩)
  fiveTailM M cd rp rq p region rSub rFol o

/-- The indirect call from `+kerf` on, on `M`; `kf` is the model of `+kerf`. -/
noncomputable def indKfM (M : RunSt) (kf : NextL CSet → M.M (Nat × Nat)) (cd : Bell → Option Bool)
    (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p : Nomm) (region : List Nat) (nex : NextL CSet) :
    M.M (NextL CSet) := do
  let (out, pro) ← kf nex
  indCallM M cd rp rq p region out pro

/-- **The indirect call `[%2 p q ~]` of `+run` on `M`**: `+simple-next`, then `indKfM`. -/
noncomputable def indM (M : RunSt) (kf : NextL CSet → M.M (Nat × Nat)) (cd : Bell → Option Bool)
    (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p : Nomm) (goal : CGoalL CSet) (region : List Nat) :
    M.M (NextL CSet) := do
  let nex ← M.lift (simpleNextL goal)
  indKfM M kf cd rp rq p region nex

/-- The `Gen` after the two `+re` and the `+emit` of the call block. -/
noncomputable def indGen (g : Gen (TreapMap mugF)) (out pro : Nat) : Gen (TreapMap mugF) :=
  cfEmitG ⟨[], [Pole.nok g.re (g.re + 1) pro], Termin.hop (jmp0 out)⟩
    { { g with re := g.re + 1 } with re := g.re + 1 + 1 }

/-- The two `+re` and the `+emit` of the case on `M`. -/
theorem indCallM_eq (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p : Nomm) (region : List Nat) (out pro : Nat) (s : M.σ) :
    indCallM M cd rp rq p region out pro s
      = fiveTailM M cd rp rq p region (M.g s).re ((M.g s).re + 1) (M.g s).bo (M.up s (indGen (M.g s) out pro)) := by
  simp only [indCallM, indGen, bind, StateT.bind, RunSt.lift_apply, re_apply, cf_emit_g, Option.map_some,
    Option.bind_some, M.g_up, M.up_up]
  all_goals rfl

/-- **The tail of the indirect call, on any run state** (the proof of `cr2_tailLRTNG`, the state
threaded as in `linkM_fiveTail`): the pill's `cr2Tail` against the model text `fiveTailM`. -/
theorem linkM_indTail (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (hpn : PastAt ctx cd p) (region : List Nat) (x : GenRest) (s1 : M.σ)
    (hx : M.pre s1 x) (mono goalN sup nexN : Noun) (out pro r_p r_q o : Nat) (hX : X x mono sup)
    (hq : LinkM M (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1)
    (hp : ∀ n2 s3 n2' g4, rq (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1 = some (n2, s3) →
      pastL cd n2 p region (M.g s3) = some (n2', g4) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure (lazyReg r_p)) n2'.th) region (M.up s3 g4))
    (hcp : ∀ n2 s3 n2' g4 n1 s5, rq (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1 = some (n2, s3) →
      pastL cd n2 p region (M.g s3) = some (n2', g4) →
      rp (CGoalL.next (Lazy.ofSure (lazyReg r_p)) n2'.th) region (M.up s3 g4) = some (n1, s5) →
      CopyH (M.g s5).re n1.laz n2'.laz) :
    ∃ x', Y x x' ∧ nock (C (A o) (C (A r_q) (C (A r_p) (C (C (A out) (A pro)) (C nexN
      (crSubj mono (Nomm.n2 p q Option.none).toNoun goalN (listNoun A region) sup (compCore (M.g s1) x ctx))))))) cr2Tail
      = (fiveTailM M cd rp rq p region r_p r_q o s1).map
          fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  have h15 := cr_ctx15 h7
  obtain ⟨x1, hy1, hq1⟩ := hq x mono sup hx hX
  rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) r_q)) (jmp0 o)).toNoun = _ from cr_goal_reg r_q o] at hq1
  simp only [crSubj, compCore] at hq1
  have hD1 := cr_past_at
  have hD2 := comp_cp_at
  simp only [compCore]
  cases e2 : rq (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1 with
  | none =>
    rw [e2] at hq1
    generalize comp.door = Dr at hq1 hD1 hD2 ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open cr2Tail
    simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hq1, fiveTailM, bind,
      StateT.bind, e2]
  | some r2 =>
    obtain ⟨n2, s3⟩ := r2
    rw [e2] at hq1
    simp only [Option.map_some, cr_next_nounL] at hq1
    obtain ⟨hx3, hX3, hY3⟩ := hYk.step s3 hx hX hy1
    have hpa2 := hpn (M.out s3 x1) (M.g s3) n2 region
    simp only [cr_next_nounL, compCore] at hpa2
    cases e3 : pastL (S := CSet) (Map := TreapMap mugF) cd n2 p region (M.g s3) with
    | none =>
      rw [e3] at hpa2
      generalize comp.door = Dr at hq1 hD1 hD2 hpa2 ⊢
      unfold cr2Tail cr2T2 cr2T3
      refine ⟨x1, hy1, ?_⟩
      simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hq1, fiveTailM, bind,
        StateT.bind, RunSt.lift_apply, h7, hcode, hD1, cr_past_arm, hpa2, e2, e3]
    | some r3 =>
      obtain ⟨n2', g4⟩ := r3
      rw [e3] at hpa2
      simp only [Option.map_some, cr_next_nounL] at hpa2
      obtain ⟨x2, hy2, hp1⟩ := hp n2 s3 n2' g4 e2 e3 (M.out s3 x1) mono sup (by rw [M.pre_up]; exact hx3) hX3
      rw [show (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) r_p)) n2'.th).toNoun = _ from cr_goal_reg' r_p n2'.th]
        at hp1
      simp only [crSubj, compCore, M.g_up] at hp1
      cases e4 : rp (CGoalL.next (Lazy.ofSure (lazyReg r_p)) n2'.th) region (M.up s3 g4) with
      | none =>
        rw [e4] at hp1
        generalize comp.door = Dr at hq1 hD1 hD2 hpa2 hp1 ⊢
        unfold cr2Tail cr2T2 cr2T3
        refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
        simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hq1, fiveTailM, bind,
          StateT.bind, RunSt.lift_apply, h7, hcode, hD1, cr_past_arm, hpa2, hp1, e2, e3, e4]
      | some r4 =>
        obtain ⟨n1, s5⟩ := r4
        rw [e4] at hp1
        simp only [Option.map_some, cr_next_nounL] at hp1
        have hcpy := comp_copy_all h7 (M.out s5 x2) (M.g s5) n1 n2'.laz (hcp n2 s3 n2' g4 n1 s5 e2 e3 e4)
        simp only [compCore, cr_next_nounL] at hcpy
        cases e5 : copyL (S := CSet) (Map := TreapMap mugF) n1 n2'.laz (M.g s5) <;>
          (rw [e5] at hcpy
           generalize comp.door = Dr at hq1 hD1 hD2 hpa2 hp1 hcpy ⊢
           unfold cr2Tail cr2T2 cr2T3
           refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
           simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hq1, fiveTailM,
             bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1, cr_past_arm, hpa2, hp1, hD2, cr_cp_arm, hcpy, e2, e3,
             e4, e5, cr_next_nounL, M.g_up, M.out_up, Function.comp_def])

/-- **From `+kerf` on, on any run state** (the proof of `cr2_kfLRTNG`): `+kerf` (`KerfAt`), the
two registers, the call block and `linkM_indTail`, the parts as `PartM`. -/
theorem linkM_indKf (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (kf : NextL CSet → M.M (Nat × Nat))
    (hKf : KerfAt M kf ctx) (hKr : KerfRes M kf) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm)
    (region : List Nat) (P : PartM M rp ctx cd X Y p region) (Q : PartM M rq ctx cd X Y q region)
    (x : GenRest) (s1 : M.σ) (hx : M.pre s1 x) (mono goalN sup : Noun) (nex0 : NextL CSet)
    (hd : (M.g s1).drop = false) (hlok : LAll CrLok nex0.laz) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex0.goal.toNoun
      (crSubj mono (Nomm.n2 p q Option.none).toNoun goalN (listNoun A region) sup (compCore (M.g s1) x ctx))) cr2Kf
      = (indKfM M kf cd rp rq p region nex0 s1).map fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  have hpn := P.past
  have hk := hKf x s1 nex0 hx hlok
  have hD1 := comp_kerf_at
  have hD2 := comp_re_at
  have hD3 := comp_emit_at
  rw [cr_next_nounL]
  simp only [compCore] at hk ⊢
  cases ek : kf nex0 s1 with
  | none =>
    rw [ek] at hk
    simp only [Option.map_none] at hk
    generalize comp.door = Dr at hk hD1 hD2 hD3 ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open cr2Kf
    simp [nock_exec, crSubj, hD1, comp_kerf_arm, hk, indKfM, bind, StateT.bind, ek]
  | some r =>
    obtain ⟨⟨out, pro⟩, s2⟩ := r
    rw [ek] at hk
    simp only [Option.map_some] at hk
    obtain ⟨-, -, -, -, d2'⟩ := hKr s1 s2 nex0 out pro ek
    have d2 : (M.g s2).drop = false := d2'.trans hd
    obtain ⟨hx2, hX2, hY2⟩ := hYk.step s2 hx hX (hYk.refl x)
    have hmod : indKfM M kf cd rp rq p region nex0 s1
        = fiveTailM M cd rp rq p region (M.g s2).re ((M.g s2).re + 1) (M.g s2).bo
            (M.up s2 (indGen (M.g s2) out pro)) := by
      rw [← indCallM_eq]
      simp only [indKfM, bind, StateT.bind, ek]
      rfl
    have hre0 := comp_re' ctx (M.out s2 x) (M.g s2)
    have hre1 := comp_re' ctx (M.out s2 x) { M.g s2 with re := (M.g s2).re + 1 }
    have he := cf_emit (x := M.out s2 x) hc { { M.g s2 with re := (M.g s2).re + 1 } with re := (M.g s2).re + 1 + 1 }
      ⟨[], [Pole.nok (M.g s2).re ((M.g s2).re + 1) pro], Termin.hop (jmp0 out)⟩
    rw [cr_blob_nok_hop] at he
    have hg5 : cfEmitG ⟨[], [Pole.nok (M.g s2).re ((M.g s2).re + 1) pro], Termin.hop (jmp0 out)⟩
      { { M.g s2 with re := (M.g s2).re + 1 } with re := (M.g s2).re + 1 + 1 } = indGen (M.g s2) out pro := rfl
    rw [hg5] at he
    have r5 : (indGen (M.g s2) out pro).re = (M.g s2).re + 1 + 1 := by unfold indGen; rw [cf_emitG_re]
    have d5 : (indGen (M.g s2) out pro).drop = false := by unfold indGen; rw [cf_emitG_drop]; exact d2
    generalize indGen (M.g s2) out pro = g5 at hmod he r5 d5
    have iq : GInv g5 (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s2).re + 1))) (jmp0 (M.g s2).bo)) :=
      ginv_reg (M.g s2).bo (by omega) d5
    have lp : LInv g5.re g5.bo (Lazy.ofSure (lazyReg (S := CSet) (M.g s2).re)) := linv_reg (by omega)
    have ap : (lregs (Lazy.ofSure (lazyReg (S := CSet) (M.g s2).re)) ++
        lregs (Lazy.ofSure (lazyReg (S := CSet) ((M.g s2).re + 1)))).Nodup := by simp [lregs_reg]
    have iq' : GInv (M.g (M.up s2 g5))
        (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s2).re + 1))) (jmp0 (M.g s2).bo)) := by
      rw [M.g_up]; exact iq
    obtain ⟨x1, hy1, ht⟩ := linkM_indTail M hYk h7 hcode cd rp rq p q hpn region (M.out s2 x) (M.up s2 g5)
      (by rw [M.pre_up]; exact hx2) mono goalN sup (C (A 0x7478656e) (C nex0.laz.toNoun nex0.th.toNoun)) out pro
      (M.g s2).re ((M.g s2).re + 1) (M.g s2).bo hX2 (Q.link _ _ iq')
      (fun n2 s4 n2' g6 e e3 => P.link _ _ (by
        have R2 := Q.res _ _ _ _ iq' e
        rw [M.g_up] at R2 ⊢
        exact (tail_pgoal iq lp R2 e3).1))
      (fun n2 s4 n2' g6 n1 s6 e e3 e4 => by
        have R2 := Q.res _ _ _ _ iq' e
        rw [M.g_up] at R2
        have R1 := P.res _ _ _ _ (by rw [M.g_up]; exact (tail_pgoal iq lp R2 e3).1) e4
        rw [M.g_up] at R1
        exact (tail_copyH iq lp ap R2 e3 R1).1)
    rw [hmod]
    simp only [crSubj, compCore, M.g_up] at ht hre0 hre1 he ⊢
    generalize comp.door = Dr at hk hD1 hD2 hD3 hre0 hre1 he ht ⊢
    refine ⟨x1, hYk.trans hY2 hy1, ?_⟩
    nock_open cr2Kf
    simp [nock_exec, crSubj, hD1, comp_kerf_arm, hk, hD2, hre0, hre1, hD3, comp_emit_arm, he, ht]

/-- **The indirect call `[%2 p q ~]` of `+run` on every goal with the invariant, on any run
state** (the proof of `comp_run_n2LRTNG` with the state threaded): the link of the pill's case
against `indM`, from the link of `+kerf` and the parts as `PartM`. -/
theorem linkM_ind (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (kf : NextL CSet → M.M (Nat × Nat))
    (hKf : KerfAt M kf ctx) (hKr : KerfRes M kf) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm)
    (region : List Nat) (P : PartM M rp ctx cd X Y p region) (Q : PartM M rq ctx cd X Y q region)
    (goal : CGoalL CSet) (s : M.σ) (hinv : GInv (M.g s) goal) :
    LinkM M (fun _ => indM M kf cd rp rq p) ctx X Y (Nomm.n2 p q Option.none) goal region s := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  intro x mono sup hx hX
  show ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.n2 p q Option.none).toNoun goal.toNoun (listNoun A region) sup
    (compCore (M.g s) x ctx)) crDol
      = (indM M kf cd rp rq p goal region s).map fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x'))
  rw [cr2_noun, cr_disp_n2, cr2_ind]
  have hsn := comp_simple_next hc x (M.g s) goal mono (C (A 2) (C p.toNoun (C q.toNoun (A 0)))) (listNoun A region) sup
  cases e : simpleNextL (S := CSet) (Map := TreapMap mugF) goal (M.g s) with
  | none =>
    rw [e] at hsn
    simp only [Option.map_none] at hsn
    simp only [crSubj, compCore] at hsn ⊢
    generalize comp.door = Dr at hsn ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open cr2Ind
    simp [nock_exec, crSubj, hsn, cr_bat_sn, indM, bind, StateT.bind, RunSt.lift_apply, e]
  | some r =>
    obtain ⟨nex0, g1⟩ := r
    rw [e] at hsn
    simp only [Option.map_some] at hsn
    obtain ⟨-, -, ⟨⟨lnb, -⟩, d1, -⟩, -⟩ := simpleNextL_res hinv e
    have hmod : indM M kf cd rp rq p goal region s = indKfM M kf cd rp rq p region nex0 (M.up s g1) := by
      simp only [indM, bind, StateT.bind, RunSt.lift_apply, e, Option.map_some, Option.bind_some]
    obtain ⟨x1, hy1, hk⟩ := linkM_indKf M hYk h7 hcode cd kf hKf hKr rp rq p q region P Q x (M.up s g1)
      (by rw [M.pre_up]; exact hx) mono goal.toNoun sup nex0 (by rw [M.g_up]; exact d1)
      (lall_mono (fun _ hs => hs.1) lnb) hX
    rw [cr2_noun] at hk
    rw [hmod]
    simp only [crSubj, compCore, M.g_up] at hsn hk ⊢
    generalize comp.door = Dr at hsn hk ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open cr2Ind
    simp [nock_exec, crSubj, hsn, cr_bat_sn, hk]

/-- **The result of the indirect call on `M`** (the proof of `res_n2RNG`): from the results of the
parts and what `+kerf` keeps, `GRes` at every goal with the invariant; every register of the need
returned is fresh. -/
theorem res_indM {M : RunSt} {kf : NextL CSet → M.M (Nat × Nat)} {cd : Bell → Option Bool}
    {rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)} {p : Nomm} {region : List Nat} (hK : KerfRes M kf)
    (hP : ResM M rp region) (hQ : ResM M rq region) (goal : CGoalL CSet) (s s' : M.σ) (nex : NextL CSet)
    (hi : GInv (M.g s) goal) (h : indM M kf cd rp rq p goal region s = some (nex, s')) :
    GRes (M.g s) goal (M.g s') nex := by
  have hd := ginv_drop hi
  unfold indM at h
  obtain ⟨nex0, s1, e1, h⟩ := RunSt.bind_some h
  replace e1 := RunSt.lift_some e1
  obtain ⟨l1, b1, d1⟩ := km_drop (km_simpleNextL _) e1 hd
  unfold indKfM at h
  obtain ⟨⟨out, pro⟩, s2, e2, h⟩ := RunSt.bind_some h
  obtain ⟨-, l2, l2', b2, d2'⟩ := hK _ _ _ _ _ e2
  have d2 : (M.g s2).drop = false := d2'.trans d1
  change indCallM M cd rp rq p region out pro s2 = some (nex, s') at h
  rw [indCallM_eq] at h
  have r5 : (indGen (M.g s2) out pro).re = (M.g s2).re + 1 + 1 := by unfold indGen; rw [cf_emitG_re]
  have b5 : (indGen (M.g s2) out pro).bo = (M.g s2).bo + 1 := by unfold indGen; rw [cf_emitG_bo]
  have d5 : (indGen (M.g s2) out pro).drop = false := by unfold indGen; rw [cf_emitG_drop]; exact d2
  generalize indGen (M.g s2) out pro = g5 at h r5 b5 d5
  simp only [fiveTailM] at h
  obtain ⟨n2, s4, e4, h⟩ := RunSt.bind_some h
  obtain ⟨n2', s5, e5, h⟩ := RunSt.bind_some h
  obtain ⟨n1, s6, e6, e7⟩ := RunSt.bind_some h
  replace e5 := RunSt.lift_some e5
  replace e7 := RunSt.lift_some e7
  have iq : GInv (M.g (M.up s2 g5))
      (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s2).re + 1))) (jmp0 (M.g s2).bo)) := by
    rw [M.g_up]; exact ginv_reg (M.g s2).bo (by omega) d5
  have lp : LInv (M.g (M.up s2 g5)).re (M.g (M.up s2 g5)).bo (Lazy.ofSure (lazyReg (S := CSet) (M.g s2).re)) := by
    rw [M.g_up]; exact linv_reg (by omega)
  have ap : (lregs (Lazy.ofSure (lazyReg (S := CSet) (M.g s2).re))
      ++ lregs (Lazy.ofSure (lazyReg (S := CSet) ((M.g s2).re + 1)))).Nodup := by
    simp [lregs_reg]
  have R2 := hQ _ _ _ _ iq e4
  have R1 := hP _ _ _ _ (tail_pgoal iq lp R2 e5).1 e6
  obtain ⟨l, b, i, sr⟩ := tail_res iq lp ap R2 e5 R1 e7
  rw [M.g_up] at l b
  refine ⟨by omega, by omega, i, fun x hx => Or.inl ?_⟩
  rcases sr x hx with e | e
  · simp only [lregs_reg, List.mem_append, List.mem_singleton] at e
    omega
  · rw [M.g_up] at e
    omega

end Compiler
end Formalization

#check @Formalization.Compiler.indCallM_eq
#check @Formalization.Compiler.linkM_indTail
#check @Formalization.Compiler.linkM_indKf
#check @Formalization.Compiler.linkM_ind
#check @Formalization.Compiler.res_indM
#print axioms Formalization.Compiler.linkM_ind
#print axioms Formalization.Compiler.res_indM
