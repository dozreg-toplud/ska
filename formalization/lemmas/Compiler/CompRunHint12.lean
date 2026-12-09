import lemmas.Compiler.CompRunHintClass
import lemmas.Compiler.CompRunStInd

/-!
# The case `%12` of `+run` (README Gaps 25)

`crLast` (door axis `144095121988648959`, 318 cells, the last case of the
`?-` of `crDol`) is `[11 [%toss c12Clue] c12Ind]` (`c12_eq`, nouns by
`tools/gen/runhint12.py`): a hint whose clue tests the nomm and never
crashes, around the body `c12Ind`, which has the pushes of the indirect call
(`CompRunTwo.lean`): `+simple-next`, `+kerf`, `r-path` then `r-ref` (two
`+re`), `+emit` of `[%spy r-ref r-path pro] %hop out`, `q` under
`(lazy-from-reg r-path)` to that block, `+past` over `p`, `p` under
`(lazy-from-reg r-ref)`, `+copy`.

* `cr_disp_n12`, `c12_head`: `crDol` on `[12 p q]` runs `c12Ind`.
* `c12KfM`, `runLCHR_n12`: the model of the case from `+kerf` on.
* `c12_tail`, `c12_kf`: the pushes from the run of `q` and from `+kerf` on
  (the proofs of `cr2_tailLRH`, `cr2_kfLRH` with the `%spy` block and
  `+lazy-from-reg`, `ct_lfr_gate`).
* **`comp_run_n12H`**: the case on every goal with `GInv`, against `runLCHR
  env snd mo msup` at a rest predicate, threaded (`CompRunAtXT`, any `Y` with `YOk`, K12), from
  the threaded parts (`PartRTR .. runLCHR`) of `p` and `q`; `res_n12H` its `GRes`; **`partH_n12`**.

Track M19: the nouns and `c12_eq`, `c12_noun`, `cr_disp_n12`, `c12_head`, `cr_blob_spy_hop` moved to
`CompRunStInd.lean`; `comp_run_n12H` and `res_n12H` are the instances of `linkT_ind`, `resT_ind` at
`spy = true` (`c12_tail`, `c12_kf` stay: `AuditRunHint.lean` prints them).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

variable {ctx : Noun} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {X : GenRest → Noun → Noun → Prop} {region : List Nat}
  {Y : GenRest → GenRest → Prop}

/-! ## The model -/

/-- The model of `%12` from `+kerf` on. -/
noncomputable def c12KfM (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mo : Bool) (msup : Option Nomm) (p q : Nomm)
    (region : List Nat) (nex : NextL CSet) : CM (TreapMap mugF) (NextL CSet) := do
  let (out, pro) ← kerf nex
  let rPath ← re
  let rRef ← re
  let o ← emit ⟨[], [Pole.spy rRef rPath pro], Termin.hop (jmp0 out)⟩
  let nexF ← runLCHR env snd mo msup q (CGoal.toL (CGoal.next (lazyReg rPath) (jmp0 o))) region
  let nexF ← pastL env.cod nexF p region
  let nexS ← runLCHR env snd mo msup p (CGoal.toL (CGoal.next (lazyReg rRef) nexF.th)) region
  copyL nexS nexF.laz

theorem runLCHR_n12 (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (goal : CGoalL CSet) :
    (runLCHR env snd mo msup (Nomm.n12 p q) goal region : CM (TreapMap mugF) (NextL CSet)) =
      simpleNextL goal >>= c12KfM env snd mo msup p q region := by
  rfl

/-! ## The tail -/

/-- **The tail of `%12`**: `q` under `r-path` into the `%spy` block `o`,
`+past` over `p`, `p` under `r-ref` with the `then` of `q`'s `+past`,
`+copy`. -/
theorem c12_tail (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (hpn : PastAt ctx env.cod p) (hYk : YOk X Y)
    (region : List Nat) (x : GenRest) (hx : x.NoSoft) (mono goalN sup nexN : Noun) (out pro rPath rRef o : Nat)
    (g1 : Gen (TreapMap mugF))
    (hq : CompRunAtXT (runLCHR env snd mo msup) ctx X Y q (CGoal.toL (CGoal.next (lazyReg (S := CSet) rPath) (jmp0 o)))
      region g1)
    (hp : ∀ nexF g2 nexF' g3, runLCHR env snd mo msup q (CGoal.toL (CGoal.next (lazyReg (S := CSet) rPath) (jmp0 o))) region g1
      = some (nexF, g2) → pastL env.cod nexF p region g2 = some (nexF', g3) →
      CompRunAtXT (runLCHR env snd mo msup) ctx X Y p (CGoal.toL (CGoal.next (lazyReg (S := CSet) rRef) nexF'.th))
        region g3)
    (hcp : ∀ nexF g2 nexF' g3 nexS g4, runLCHR env snd mo msup q (CGoal.toL (CGoal.next (lazyReg (S := CSet) rPath) (jmp0 o)))
      region g1 = some (nexF, g2) → pastL env.cod nexF p region g2 = some (nexF', g3) →
      runLCHR env snd mo msup p (CGoal.toL (CGoal.next (lazyReg (S := CSet) rRef) nexF'.th)) region g3 = some (nexS, g4) →
      CopyH g4.re nexS.laz nexF'.laz) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (A o) (C (A rRef) (C (A rPath) (C (C (A out) (A pro)) (C nexN
      (crSubj mono (Nomm.n12 p q).toNoun goalN (listNoun A region) sup (compCore g1 x ctx))))))) c12Tail
      = ((do
          let nexF ← runLCHR env snd mo msup q (CGoal.toL (CGoal.next (lazyReg (S := CSet) rPath) (jmp0 o))) region
          let nexF ← pastL env.cod nexF p region
          let nexS ← runLCHR env snd mo msup p (CGoal.toL (CGoal.next (lazyReg (S := CSet) rRef) nexF.th)) region
          copyL nexS nexF.laz : CM (TreapMap mugF) (NextL CSet)) g1).map
          fun p => C p.1.goal.toNoun (genNoun p.2 x') := by
  have h15 := cr_ctx15 h7
  obtain ⟨x1, hy1, hq1⟩ := hq x mono sup hx hX
  have hx1 := hYk.soft hx hy1
  have hX1 := hYk.pres hX hy1
  rw [cr_goal_reg] at hq1
  simp only [crSubj, compCore] at hq1
  have hD1 := cr_past_at
  have hD2 := comp_cp_at
  simp only [compCore]
  cases eq : runLCHR (S := CSet) (Map := TreapMap mugF) env snd mo msup q (CGoal.toL (CGoal.next (lazyReg rPath) (jmp0 o)))
      region g1 with
  | none =>
    refine ⟨x1, hy1, ?_⟩
    rw [eq] at hq1
    generalize comp.door = Dr at hq1 hD1 hD2 ⊢
    nock_open c12Tail
    simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, cr_bat_dol, hq1, bind,
      StateT.bind, eq]
  | some r =>
    obtain ⟨nexF, g2⟩ := r
    rw [eq] at hq1
    simp only [Option.map_some, cr_next_nounL] at hq1
    have hpa := hpn x1 g2 nexF region
    simp only [cr_next_nounL, compCore] at hpa
    cases e3 : pastL (S := CSet) (Map := TreapMap mugF) env.cod nexF p region g2 with
    | none =>
      refine ⟨x1, hy1, ?_⟩
      rw [e3] at hpa
      generalize comp.door = Dr at hq1 hD1 hD2 hpa ⊢
      unfold c12Tail c12T2 c12T3
      simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, cr_bat_dol, hq1, bind,
        StateT.bind, h7, hcode, hD1, cr_past_arm, hpa, eq, e3]
    | some r3 =>
      obtain ⟨nexF', g3⟩ := r3
      rw [e3] at hpa
      simp only [Option.map_some, cr_next_nounL] at hpa
      obtain ⟨x2, hy2, hp1⟩ := hp nexF g2 nexF' g3 eq e3 x1 mono sup hx1 hX1
      refine ⟨x2, hYk.trans hy1 hy2, ?_⟩
      rw [cr_goal_reg'] at hp1
      simp only [crSubj, compCore] at hp1
      cases eq2 : runLCHR (S := CSet) (Map := TreapMap mugF) env snd mo msup p (CGoal.toL (CGoal.next (lazyReg rRef) nexF'.th))
          region g3 with
      | none =>
        rw [eq2] at hp1
        generalize comp.door = Dr at hq1 hD1 hD2 hpa hp1 ⊢
        unfold c12Tail c12T2 c12T3
        simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, cr_bat_dol, hq1, bind,
          StateT.bind, h7, hcode, hD1, cr_past_arm, hpa, hp1, eq2, eq, e3]
      | some r' =>
        obtain ⟨nexS, g4⟩ := r'
        rw [eq2] at hp1
        simp only [Option.map_some, cr_next_nounL] at hp1
        have hcpy := comp_copy_all h7 x2 g4 nexS nexF'.laz (hcp nexF g2 nexF' g3 nexS g4 eq e3 eq2)
        simp only [compCore, cr_next_nounL] at hcpy
        generalize comp.door = Dr at hq1 hD1 hD2 hpa hp1 hcpy ⊢
        unfold c12Tail c12T2 c12T3
        simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfr_at, ct_lfr_arm, ct_lfr_gate, cr_bat_dol, hq1, bind,
          StateT.bind, h7, hcode, hD1, cr_past_arm, hpa, hp1, eq2, hD2, cr_cp_arm, hcpy, eq, e3, cr_next_nounL,
          Function.comp_def]

/-! ## From `+kerf` on -/

/-- **From `+kerf` on, on a lazy `next`**: `+kerf` (`comp_kerf_all`), the
two registers, the `%spy` block and `c12_tail`. -/
theorem c12_kf (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (hYk : YOk X Y)
    (P : PartRTR env msup ctx X Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup))
    (x : GenRest) (hx : x.NoSoft) (mono goalN sup : Noun) (nex0 : NextL CSet)
    (g1 : Gen (TreapMap mugF)) (hd : g1.drop = false) (hlok : LAll CrLok nex0.laz) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex0.goal.toNoun
      (crSubj mono (Nomm.n12 p q).toNoun goalN (listNoun A region) sup (compCore g1 x ctx))) c12Kf
      = (c12KfM env snd mo msup p q region nex0 g1).map fun p => C p.1.goal.toNoun (genNoun p.2 x') := by
  obtain ⟨hc, hl, hm⟩ := comp_ctx_pill ctx h7
  have hpn := P.past
  have hk := comp_kerf_all hc hl hm x g1 nex0 (walk_mdP hx g1.bo hlok)
  have hD1 := comp_kerf_at
  have hD2 := comp_re_at
  have hD3 := comp_emit_at
  rw [cr_next_nounL]
  simp only [compCore] at hk ⊢
  cases ek : kerf nex0 g1 with
  | none =>
    refine ⟨x, hYk.refl x, ?_⟩
    rw [ek] at hk
    generalize comp.door = Dr at hk hD1 hD2 hD3 ⊢
    nock_open c12Kf
    simp [nock_exec, crSubj, hD1, comp_kerf_arm, hk, c12KfM, bind, StateT.bind, ek]
  | some r =>
    obtain ⟨⟨out, pro⟩, g2⟩ := r
    rw [ek] at hk
    simp only [Option.map_some] at hk
    obtain ⟨-, -, d2⟩ := UpM.off (up_kerf _) ek hd
    have hre0 := comp_re' ctx x g2
    have hre1 := comp_re' ctx x { g2 with re := g2.re + 1 }
    have he := cf_emit (x := x) hc { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 }
      ⟨[], [Pole.spy (g2.re + 1) g2.re pro], Termin.hop (jmp0 out)⟩
    rw [cr_blob_spy_hop] at he
    generalize hg5 : cfEmitG ⟨[], [Pole.spy (g2.re + 1) g2.re pro], Termin.hop (jmp0 out)⟩
      { { g2 with re := g2.re + 1 } with re := g2.re + 1 + 1 } = g5 at he
    have r5 : g5.re = g2.re + 1 + 1 := by rw [← hg5, cf_emitG_re]
    have d5 : g5.drop = false := by rw [← hg5, cf_emitG_drop]; exact d2
    have iq : GInv g5 (CGoal.toL (CGoal.next (lazyReg (S := CSet) g2.re) (jmp0 g2.bo))) :=
      ginv_reg g2.bo (by omega) d5
    have lp : LInv g5.re g5.bo (Lazy.ofSure (lazyReg (S := CSet) (g2.re + 1))) := linv_reg (by omega)
    have ap : (lregs (Lazy.ofSure (lazyReg (S := CSet) (g2.re + 1))) ++
        lregs (Lazy.ofSure (lazyReg (S := CSet) g2.re))).Nodup := by simp [lregs_reg]
    obtain ⟨x1, hy1, ht⟩ := c12_tail h7 hcode env msup p q hpn hYk region x hx mono goalN sup
      (C (A 0x7478656e) (C nex0.laz.toNoun nex0.th.toNoun)) out pro g2.re (g2.re + 1) g2.bo g5 (Q.link _ _ iq)
      (fun nexF g6 nexF' g7 e e3 => P.link _ _ (tail_pgoal iq lp (Q.res _ _ _ _ iq e) e3).1)
      (fun nexF g6 nexF' g7 nexS g8 e e3 e4 => by
        have R2 := Q.res _ _ _ _ iq e
        exact (tail_copyH iq lp ap R2 e3 (P.res _ _ _ _ (tail_pgoal iq lp R2 e3).1 e4)).1) hX
    refine ⟨x1, hy1, ?_⟩
    simp only [crSubj, compCore] at ht hre0 hre1
    generalize comp.door = Dr at hk hD1 hD2 hD3 hre0 hre1 he ht ⊢
    nock_open c12Kf
    simp [nock_exec, crSubj, hD1, comp_kerf_arm, hk, hD2, hre0, hre1, hD3, comp_emit_arm, he, ht, c12KfM, bind,
      StateT.bind, ek, re, cf_emit_g, hg5]

/-! ## The case -/

/-- **The case `%12` of `+run` on every goal with `GInv`**, against `runLCHR
env snd mo msup` at a rest predicate, threaded (any `Y` with `YOk`, K12), `p` and `q` as threaded
parts. -/
theorem comp_run_n12H (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) (msup : Option Nomm) (p q : Nomm) (hYk : YOk X Y)
    (P : PartRTR env msup ctx X Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup))
    (goal : CGoalL CSet) (g : Gen (TreapMap mugF)) (hinv : GInv g goal) :
    CompRunAtXT (runLCHR env snd mo msup) ctx X Y (Nomm.n12 p q) goal region g :=
  linkT_ind true (yOkM_T hYk) h7 hcode env.cod (runLCHR env snd mo msup) p q region
    (fun goal => by
      simp only [indNomm, runLCHR_n12, c12KfM, indM, indKfM, indCallM, fiveTailM, indPole, indRp, indRq, lift_T]
      rfl)
    (.ofT P.link P.res P.past) (.ofT Q.link Q.res Q.past) goal g hinv

/-- What `%12` returns (`GRes`). -/
theorem res_n12H {env : CallEnv} {msup : Option Nomm} {p q : Nomm}
    (ihp : ResForR (runLCHR env snd mo msup) p region) (ihq : ResForR (runLCHR env snd mo msup) q region) :
    ResForR (runLCHR env snd mo msup) (Nomm.n12 p q) region :=
  resT_ind true env.cod (runLCHR env snd mo msup) p q region
    (fun goal => by
      simp only [indNomm, runLCHR_n12, c12KfM, indM, indKfM, indCallM, fiveTailM, indPole, indRp, indRq, lift_T]
      rfl) ihp ihq

/-- **`%12` from the threaded parts of its parts** (against `runLCHR env snd mo msup`, any `Y` with
`YOk`, K12; `PartH` by `partH_iff` at `Y = (· = ·)`). -/
theorem partH_n12 (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {msup : Option Nomm} {p q : Nomm} (hYk : YOk X Y)
    (P : PartRTR env msup ctx X Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup)) (hpa : PastAt ctx env.cod (Nomm.n12 p q)) :
    PartRTR env msup ctx X Y (Nomm.n12 p q) region (runLCHR env snd mo msup) :=
  ⟨fun goal g hi => comp_run_n12H h7 hcode env msup p q hYk P Q goal g hi, res_n12H P.res Q.res, hpa⟩

end Compiler
end Formalization
