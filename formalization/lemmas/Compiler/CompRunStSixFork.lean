import lemmas.Compiler.CompRunStSixNext

/-! # The fork branch of `%6` under `%next` on a run state `M : RunSt` (track K42, 2026-12-05)

The branch of `+run` where `+leap` gave `~`, the need with the bunt sure is not `+none-equivalent`
and the test of `+kerf` failed (`desk/lib/nock-compilation.hoon`, lines 4211 to 4231): `+re`,
`+fork`, `+id`, the two runs, `+sect`, `+past-fork`, the `%brn` block, `+lazy-shut`, the run of `p`
on `[%next (lazy-from-need this+r-cond) ~ o]`, `+copy`.  `+lazy-shut` reads `soft.gen`
(`+soft-less`, `+kern`), so its model `ls` is a parameter with its link (`LazyShutAt`) and its
result (`LazyShutRes`), as the tail `tl` is in `sixM`.

* `cr6_f03_step`: `cr6F0` ... `cr6F3` as a step of Nock to ANY continuation from `cr6F4`
  (`cr6f_s03` is the instance at a `CM` continuation);
* `linkM_sixForkMid`: the two runs (`cr6F4` ... `cr6F7`), `sixRunsM`;
* `sixForkCondM`, `linkM_sixForkCond`: from `+past-fork` on (`cr6F9` ... `cr6F14`);
* `sixForkSectM`, `linkM_sixForkSect`: `+sect` (`cr6F8`);
* `sixNextForkM`, **`linkM_sixNextFork`**: the branch from `cr6F0`;
* `sixNextForkCS_eq`: the soft model's `sixNextForkCS` is `sixNextForkM` at `MS` with `lazyShutS`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- **The link of `+lazy-shut`** for a model `ls` on `M` (`comp_lazy_shut` at `MT`,
`comp_lazy_shutS` at `MS`). -/
def LazyShutAt (M : RunSt) (ls : Nat → Lazy CSet → M.M (Lazy CSet)) (ctx : Noun) : Prop :=
  ∀ (x : GenRest) (s : M.σ) (o : Nat) (laz : Lazy CSet), M.pre s x → LAll CrLok laz →
    nock (C lshBat (C (C (A o) laz.toNoun) (compCore (M.g s) x ctx))) lshBat
      = (ls o laz s).map fun p => C p.1.toNoun (genNoun (M.g p.2) (M.out p.2 x))

/-- **What `+lazy-shut` returns** for a model `ls` on `M` (`lazyShut_inv` at `MT`). -/
def LazyShutRes (M : RunSt) (ls : Nat → Lazy CSet → M.M (Lazy CSet)) : Prop :=
  ∀ (s s' : M.σ) (o : Nat) (laz laz' : Lazy CSet), LInv (M.g s).re (M.g s).bo laz → ls o laz s = some (laz', s') →
    (M.g s).re ≤ (M.g s').re ∧ (M.g s).bo ≤ (M.g s').bo ∧ (M.g s').drop = (M.g s).drop ∧
      LInv (M.g s').re (M.g s').bo laz' ∧ ∀ y ∈ lregs laz', y ∈ lregs laz ∨ (M.g s).re ≤ y

/-- **The head of the fork branch, as a step of Nock** (`cr6F0` ... `cr6F3`): `+re` (the register
of the test), `+fork` of the goal on it, `+id` and the region `[region-id region]`, then whatever
`cr6F4` gives on that subject. -/
theorem cr6_f03_step (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (Kn : NextL CSet → NextL CSet → Gen (TreapMap mugF) → Option Noun)
    (hK : ∀ n0 n1 g3, forkL ⟨laz, th⟩ g.re (reG g) = some ((n0, n1), g3) →
      nock (C (listNoun A (g3.id :: region)) (C (A g3.id) (C (C n0.goal.toNoun n1.goal.toNoun)
          (C (A g.re) (C (A 0)
            (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
              (compCore (idG g3) x ctx))))))) cr6F4 = Kn n0 n1 g3) :
    nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun
        (listNoun A region) sup (compCore g x ctx))) cr6F0
      = (forkL ⟨laz, th⟩ g.re (reG g)).bind fun v => Kn v.1.1 v.1.2 v.2 := by
  have hfk := comp_fork_all h7 x (reG g) laz th g.re
  have hD1 := comp_re_at
  have hD2 := fk_at
  have hD3 := comp_id_at
  have hr := comp_re' ctx x g
  cases ef : forkL ⟨laz, th⟩ g.re (reG g) with
  | none =>
    rw [ef] at hfk
    simp only [Option.bind_none, Option.map_none]
    simp only [crSubj, compCore, reG] at hfk hr ⊢
    generalize comp.door = Dr at hD1 hD2 hD3 hfk hr ⊢
    unfold cr6F0 cr6F1
    simp [nock_exec, hD1, hr, hD2, fk_arm, hfk]
  | some v =>
    obtain ⟨⟨n0, n1⟩, g3⟩ := v
    rw [ef] at hfk
    have hk := hK n0 n1 g3 ef
    have hi := comp_id' (ctx := ctx) x g3
    simp only [Option.bind_some, Option.map_some] at hfk ⊢
    simp only [listNoun, crSubj, compCore, reG] at hk hfk hr ⊢
    generalize comp.door = Dr at hD1 hD2 hD3 hfk hk hr hi ⊢
    unfold cr6F0 cr6F1 cr6F2 cr6F3
    simp [nock_exec, hD1, hr, hD2, fk_arm, hfk, hD3, hi, hk]

/-- **The two runs of the fork branch** (`cr6F4` ... `cr6F7`), on any run state: as `linkM_sixMid`,
on the subject of the fork branch, which holds `region-id` and `r-cond` too (`cr6f_mid` with the
state threaded). -/
theorem linkM_sixForkMid (M : RunSt) (hYk : YOkM M X Y) (rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q r : Nomm) (rb : List Nat) (goal0 goal1 : CGoalL CSet) (x : GenRest) (s : M.σ) (hx : M.pre s x)
    (mono goalN regionN sup LEP : Noun) (rid rc : Nat) (hX : X x mono sup)
    (K : TreapMap mugF (Nat × List Nat) → TreapMap mugF (Nat × List Nat) → NextL CSet → NextL CSet →
      M.M (NextL CSet))
    (hr : LinkM M (fun _ => rr) ctx X Y r goal1 rb (M.up s (M.g s)))
    (hq : ∀ nex1 s1, rr goal1 rb (M.up s (M.g s)) = some (nex1, s1) →
      LinkM M (fun _ => rq) ctx X Y q goal0 rb (M.up s1 (M.g s1)))
    (hK : ∀ nex1 s1 nex0 s2, rr goal1 rb (M.up s (M.g s)) = some (nex1, s1) →
      rq goal0 rb (M.up s1 (M.g s1)) = some (nex0, s2) →
      ∀ x2, M.pre s2 x2 → X x2 mono sup → ∃ x', Y x2 x' ∧
        nock (C nex0.goal.toNoun (C (condN (M.g s1)) (C nex1.goal.toNoun (C (condN (M.g s)) (C (listNoun A rb)
          (C (A rid) (C (C goal0.toNoun goal1.toNoun) (C (A rc) (C LEP
            (crSubj mono (Nomm.n6 p q r).toNoun goalN regionN sup (compCore (M.g s2) x2 ctx))))))))))) cr6F8
          = (K (M.g s).cond (M.g s1).cond nex0 nex1 s2).map
              fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))) :
    ∃ x', Y x x' ∧ nock (C (listNoun A rb) (C (A rid) (C (C goal0.toNoun goal1.toNoun) (C (A rc) (C LEP
      (crSubj mono (Nomm.n6 p q r).toNoun goalN regionN sup (compCore (M.g s) x ctx))))))) cr6F4
      = (sixRunsM M rq rr K goal0 goal1 rb s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  have hxu : M.pre (M.up s (M.g s)) x := by rw [M.pre_up]; exact hx
  obtain ⟨x1, hy1, hr1⟩ := hr x mono sup hxu hX
  simp only [crSubj, compCore, genNoun, M.g_up] at hr1
  unfold sixRunsM
  cases e1 : rr goal1 rb (M.up s (M.g s)) with
  | none =>
    rw [e1] at hr1
    refine ⟨x1, hy1, ?_⟩
    unfold cr6F4 cr6F5
    simp [nock_exec, crSubj, compCore, Nomm.toNoun, cr_bat_dol, hr1, genNoun, bind, StateT.bind, e1,
      RunSt.lift_apply, getCond]
  | some v =>
    obtain ⟨nex1, s1⟩ := v
    rw [e1] at hr1
    simp only [Option.map_some] at hr1
    obtain ⟨hx1, hX1, hY1⟩ := hYk.step s1 hxu hX hy1
    have hxu1 : M.pre (M.up s1 (M.g s1)) (M.out s1 x1) := by rw [M.pre_up]; exact hx1
    obtain ⟨x2, hy2, hq1⟩ := hq nex1 s1 e1 (M.out s1 x1) mono sup hxu1 hX1
    simp only [crSubj, compCore, genNoun, M.g_up] at hq1
    cases e2 : rq goal0 rb (M.up s1 (M.g s1)) with
    | none =>
      rw [e2] at hq1
      refine ⟨x2, hYk.trans hY1 hy2, ?_⟩
      unfold cr6F4 cr6F5 cr6F6 cr6F7
      simp [nock_exec, crSubj, compCore, Nomm.toNoun, cr_bat_dol, hr1, hq1, genNoun, bind, StateT.bind, e1, e2,
        RunSt.lift_apply, getCond]
    | some v =>
      obtain ⟨nex0, s2⟩ := v
      rw [e2] at hq1
      simp only [Option.map_some] at hq1
      obtain ⟨hx2, hX2, hY2⟩ := hYk.step s2 hxu1 hX1 hy2
      obtain ⟨x3, hy3, hk⟩ := hK nex1 s1 nex0 s2 e1 e2 (M.out s2 x2) hx2 hX2
      simp only [crSubj, compCore, condN, genNoun, Nomm.toNoun] at hk
      refine ⟨x3, hYk.trans hY1 (hYk.trans hY2 hy3), ?_⟩
      unfold cr6F4 cr6F5 cr6F6 cr6F7
      simp [nock_exec, crSubj, compCore, Nomm.toNoun, cr_bat_dol, hr1, hq1, hk, genNoun, bind, StateT.bind, e1, e2,
        RunSt.lift_apply, getCond]

/-- The fork branch from `+past-fork` on. -/
noncomputable def sixForkCondM (M : RunSt) (cd : Bell → Option Bool) (rp : CGoalL CSet → List Nat → M.M (NextL CSet))
    (ls : Nat → Lazy CSet → M.M (Lazy CSet)) (p : Nomm) (region : List Nat) (rc : Nat) (lazy : Lazy CSet)
    (yes nuh : Nat) : M.M (NextL CSet) := do
  let lazy ← M.lift (liftO (Lazy.pastFork cd lazy p))
  let o ← M.lift (emit ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩)
  let lazy ← ls o lazy
  let nexCond ← rp (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region
  M.lift (copyL nexCond lazy)

/-- **The fork branch from `+past-fork` on** (`cr6F9` ... `cr6F14`), on any run state: `+past-fork`
over `p`, the `%brn` block on `r-cond`, `+lazy-shut` at it, the run of `p` on
`[%next (lazy-from-need this+r-cond) ~ o]`, `+copy` (`cr6f_p` with the state threaded). -/
theorem linkM_sixForkCond (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (ls : Nat → Lazy CSet → M.M (Lazy CSet))
    (hLs : LazyShutAt M ls ctx) (hLr : LazyShutRes M ls) (p q r : Nomm) (region : List Nat)
    (hpn : PastForkAt ctx cd p) (rc yes nuh : Nat)
    (hP : ∀ (o : Nat) (s' : M.σ), GInv (M.g s') (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region s')
    (hR : ∀ o, ResAt M rp region (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)))
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (hd : (M.g s).drop = false) (hrc : rc < (M.g s).re)
    (lazy : Lazy CSet) (hl : LInv (M.g s).re (M.g s).bo lazy) (hap : rc ∉ lregs lazy)
    (mono goalN sup V8 V7 V6 V5 V4 V3 V2 V1 : Noun) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (C lazy.toNoun (C (A yes) (A nuh))) (C V8 (C V7 (C V6 (C V5 (C V4 (C V3 (C V2 (C (A rc)
      (C V1 (crSubj mono (Nomm.n6 p q r).toNoun goalN (listNoun A region) sup (compCore (M.g s) x ctx)))))))))))) cr6F9
      = (sixForkCondM M cd rp ls p region rc lazy yes nuh s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  have hpf := hpn (genNoun (M.g s) x) lazy
  have hD1 := pf_at
  have hD2 := comp_cp_at
  have hD3 := comp_emit_at
  have hD4 := lsh_at
  unfold sixForkCondM
  simp only [compCore] at hpf ⊢
  cases e1 : Lazy.pastFork cd lazy p with
  | none =>
    rw [e1] at hpf
    generalize comp.door = Dr at hpf hD1 hD2 hD3 hD4 ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    unfold cr6F9
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, RunSt.lift_apply, e1]
  | some lazy' =>
  rw [e1] at hpf
  simp only [Option.map_some] at hpf
  have hl' : LInv (M.g s).re (M.g s).bo lazy' := linv_pastFork e1 hl
  have hap' : rc ∉ lregs lazy' := by rw [lregs_pastFork e1]; exact hap
  have he := cf_emit (x := x) hc (M.g s) ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩
  have hre := cf_emitG_re ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ (M.g s)
  have hbo := cf_emitG_bo ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ (M.g s)
  have hdr : (cfEmitG ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ (M.g s)).drop = false := by
    rw [cf_emitG_drop]; exact hd
  generalize hg1 : cfEmitG ⟨[], [], Termin.brn rc (jmp0 yes) (jmp0 nuh)⟩ (M.g s) = g1 at he hre hbo hdr
  simp only [Blob.toNoun, listNoun, Termin.toNoun, Tag.brn, cr_jmp0] at he
  have hxu : M.pre (M.up s g1) x := by rw [M.pre_up]; exact hx
  have hsh := hLs x (M.up s g1) (M.g s).bo lazy' hxu (lall_mono (fun _ h => h.1) hl'.1)
  simp only [compCore, M.g_up] at hsh
  cases e3 : ls (M.g s).bo lazy' (M.up s g1) with
  | none =>
    rw [e3] at hsh
    generalize comp.door = Dr at hpf hD1 hD2 hD3 hD4 he hsh ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    unfold cr6F9 cr6F10 cr6F11
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, hD3, comp_emit_arm, he,
      cf_emit_g, hg1, hD4, lsh_arm, hsh, e3, Blob.toNoun, listNoun, Termin.toNoun, Tag.brn, cr_jmp0,
      RunSt.lift_apply, e1, M.g_up, M.up_up]
  | some v3 =>
  obtain ⟨lazy'', s2⟩ := v3
  rw [e3] at hsh
  simp only [Option.map_some] at hsh
  have hres2 := hLr (M.up s g1) s2 (M.g s).bo lazy' lazy''
    (by rw [M.g_up]; exact linv_mono hl' (by omega) (by omega)) e3
  rw [M.g_up] at hres2
  obtain ⟨k2r, k2b, k2d, hl2, f2⟩ := hres2
  have hd2 : (M.g s2).drop = false := k2d.trans hdr
  obtain ⟨hx2, hX2, hY2⟩ := hYk.step s2 hxu hX (hYk.refl x)
  have gi2 : GInv (M.g s2) (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 (M.g s).bo)) :=
    ginv_rc (by omega) hd2
  obtain ⟨x3, hy3, hq1⟩ := hP (M.g s).bo s2 gi2 (M.out s2 x) mono sup hx2 hX2
  rw [goalK_noun] at hq1
  simp only [crSubj, compCore] at hq1
  cases e4 : rp (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 (M.g s).bo)) region s2 with
  | none =>
    rw [e4] at hq1
    generalize comp.door = Dr at hpf hD1 hD2 hD3 hD4 he hsh hq1 ⊢
    refine ⟨x3, hYk.trans hY2 hy3, ?_⟩
    unfold cr6F9 cr6F10 cr6F11 cr6F12
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, hD3, comp_emit_arm, he,
      cf_emit_g, hg1, hD4, lsh_arm, hsh, e3, hq1, e4, cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate,
      Blob.toNoun, listNoun, Termin.toNoun, Tag.brn, cr_jmp0, RunSt.lift_apply, e1, M.g_up, M.up_up]
  | some v4 =>
  obtain ⟨nexCond, s3⟩ := v4
  rw [e4] at hq1
  simp only [Option.map_some] at hq1
  obtain ⟨l3, -, gi3, fr3⟩ := hR (M.g s).bo s2 nexCond s3 gi2 e4
  have hf : ∀ y ∈ lregs nexCond.laz, y < (M.g s3).re := lnb_regs gi3.1.1
  have hs : ∀ y ∈ lregs lazy'', y < (M.g s3).re := fun y hy => by have := lnb_regs hl2.1 y hy; omega
  have ap : ∀ y ∈ lregs nexCond.laz, y ∉ lregs lazy'' := fun y hy hy' => by
    have := lnb_regs hl2.1 y hy'
    rcases fr3 y hy with e | e
    · omega
    · change y ∈ lregs (Lazy.ofSure (lazyReg rc : Sure CSet)) at e
      rw [lregs_reg, List.mem_singleton] at e
      subst e
      rcases f2 _ hy' with e' | e'
      · exact hap' e'
      · omega
  have hcp := comp_copy_all h7 (M.out s3 x3) (M.g s3) nexCond lazy'' (copyH_of_regs hf hs ap)
  simp only [compCore] at hcp
  refine ⟨x3, hYk.trans hY2 hy3, ?_⟩
  cases ec : copyL nexCond lazy'' (M.g s3) with
  | none =>
    rw [ec] at hcp
    generalize comp.door = Dr at hpf hD1 hD2 hD3 hD4 he hsh hq1 hcp ⊢
    unfold cr6F9 cr6F10 cr6F11 cr6F12 cr6F13 cr6F14
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, hD3, comp_emit_arm, he,
      cf_emit_g, hg1, hD4, lsh_arm, hsh, e3, hq1, e4, cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hD2,
      cr_cp_arm, hcp, Blob.toNoun, listNoun, Termin.toNoun, Tag.brn, cr_jmp0, RunSt.lift_apply, e1, M.g_up, M.up_up,
      ec]
  | some w =>
    rw [ec] at hcp
    generalize comp.door = Dr at hpf hD1 hD2 hD3 hD4 he hsh hq1 hcp ⊢
    unfold cr6F9 cr6F10 cr6F11 cr6F12 cr6F13 cr6F14
    simp [nock_exec, crSubj, Nomm.toNoun, hD1, pf_arm, hpf, liftO, bind, StateT.bind, hD3, comp_emit_arm, he,
      cf_emit_g, hg1, hD4, lsh_arm, hsh, e3, hq1, e4, cr_bat_dol, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, hD2,
      cr_cp_arm, hcp, Blob.toNoun, listNoun, Termin.toNoun, Tag.brn, cr_jmp0, RunSt.lift_apply, e1, M.g_up, M.up_up,
      ec, M.out_up]

/-- The fork branch from the two runs on: `+sect`, then `sixForkCondM`. -/
noncomputable def sixForkSectM (M : RunSt) (cd : Bell → Option Bool) (rp : CGoalL CSet → List Nat → M.M (NextL CSet))
    (ls : Nat → Lazy CSet → M.M (Lazy CSet)) (p : Nomm) (region rb : List Nat) (rc o0 o1 : Nat)
    (cb cbw : TreapMap mugF (Nat × List Nat)) (nex0 nex1 : NextL CSet) : M.M (NextL CSet) := do
  let (lazy, yes, nuh) ← M.lift (sect nex0 nex1 o0 o1 rb cb cbw)
  sixForkCondM M cd rp ls p region rc lazy yes nuh

/-- **`+sect` in the fork branch** (`cr6F8`), then the rest (`linkM_sixForkCond`), on any run state
(`cr6f_lyn` with the state threaded). -/
theorem linkM_sixForkSect (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (ls : Nat → Lazy CSet → M.M (Lazy CSet))
    (hLs : LazyShutAt M ls ctx) (hLr : LazyShutRes M ls) (p q r : Nomm) (region rb : List Nat)
    (hpn : PastForkAt ctx cd p) (rc : Nat)
    (hP : ∀ (o : Nat) (s' : M.σ), GInv (M.g s') (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region s')
    (hR : ∀ o, ResAt M rp region (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)))
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (hd : (M.g s).drop = false) (hrc : rc < (M.g s).re)
    (nex0 nex1 : NextL CSet) (h0 : LInv (M.g s).re (M.g s).bo nex0.laz) (h1 : LInv (M.g s).re (M.g s).bo nex1.laz)
    (ap01 : ∀ y ∈ lregs nex0.laz, y ∉ lregs nex1.laz) (a0 : rc ∉ lregs nex0.laz) (a1 : rc ∉ lregs nex1.laz)
    (l0 l1 : Lazy CSet) (o0 o1 rid : Nat) (cb cbw : TreapMap mugF (Nat × List Nat)) (mono goalN sup : Noun)
    (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex0.goal.toNoun (C (HoonMap.toNoun condValNoun cbw) (C nex1.goal.toNoun
      (C (HoonMap.toNoun condValNoun cb) (C (listNoun A rb) (C (A rid)
      (C (C (CGoalL.next l0 (jmp0 o0)).toNoun (CGoalL.next l1 (jmp0 o1)).toNoun) (C (A rc) (C (A 0)
      (crSubj mono (Nomm.n6 p q r).toNoun goalN (listNoun A region) sup (compCore (M.g s) x ctx))))))))))) cr6F8
      = (sixForkSectM M cd rp ls p region rb rc o0 o1 cb cbw nex0 nex1 s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hs := comp_sect (x := x) hc nex0 nex1 o0 o1 rb cb cbw (M.g s)
  have hD := sect_at
  simp only [scSmp] at hs
  unfold sixForkSectM
  rw [RunSt.lift_bind]
  cases e : sect nex0 nex1 o0 o1 rb cb cbw (M.g s) with
  | none =>
    rw [e] at hs
    simp only [Option.map_none, Option.bind_none]
    rw [next_jmp0_noun, next_jmp0_noun]
    simp only [crSubj, compCore] at hs ⊢
    generalize nex0.goal.toNoun = N0 at hs ⊢
    generalize nex1.goal.toNoun = N1 at hs ⊢
    generalize comp.door = Dr at hs hD ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    unfold cr6F8
    simp [nock_exec, hD, sect_arm, hs]
  | some v =>
    obtain ⟨⟨lazy, yes, nuh⟩, g'⟩ := v
    rw [e] at hs
    simp only [Option.map_some, Option.bind_some] at hs ⊢
    have hl := sect_lazy e
    obtain ⟨kr, kb, kd⟩ := (km_sect nex0 nex1 o0 o1 rb cb cbw).keep _ _ _ e
    obtain ⟨hy, hn⟩ := sect_labels e
    subst hl
    have lvF := lyn_linv (linv_mono h0 kr kb) (linv_mono h1 kr kb) ap01 hy hn
    have hap : rc ∉ lregs (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] : Lazy CSet) := by
      simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil,
        List.mem_append, not_or]
      exact ⟨a0, a1⟩
    obtain ⟨x', hy', hpm⟩ := linkM_sixForkCond M hYk h7 cd rp ls hLs hLr p q r region hpn rc yes nuh hP hR x
      (M.up s g') (by rw [M.pre_up]; exact hx) (by rw [M.g_up]; exact kd.trans hd) (by rw [M.g_up]; omega) _
      (by rw [M.g_up]; exact lvF) hap mono goalN sup nex0.goal.toNoun (HoonMap.toNoun condValNoun cbw)
      nex1.goal.toNoun (HoonMap.toNoun condValNoun cb) (listNoun A rb) (A rid)
      (C (CGoalL.next l0 (jmp0 o0)).toNoun (CGoalL.next l1 (jmp0 o1)).toNoun) (A 0) hX
    rw [next_jmp0_noun, next_jmp0_noun] at hpm ⊢
    simp only [crSubj, compCore, M.g_up] at hs hpm ⊢
    generalize nex0.goal.toNoun = N0 at hs hpm ⊢
    generalize nex1.goal.toNoun = N1 at hs hpm ⊢
    generalize (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] : Lazy CSet).toNoun = LZ at hs hpm ⊢
    generalize comp.door = Dr at hs hD hpm ⊢
    refine ⟨x', hy', ?_⟩
    unfold cr6F8
    simp [nock_exec, hD, sect_arm, hs, hpm]

/-- **The fork branch of `%6` under `%next` on `M`** (`sixNextForkCS` at `MS`). -/
noncomputable def sixNextForkM (M : RunSt) (cd : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (ls : Nat → Lazy CSet → M.M (Lazy CSet)) (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    M.M (NextL CSet) := do
  let rCond ← M.lift re
  let (g0, g1) ← M.lift (forkL ⟨laz, th⟩ rCond)
  let rid ← M.lift idM
  sixRunsM M rq rr (sixForkSectM M cd rp ls p region (rid :: region) rCond g0.th.there g1.th.there)
    (CGoalL.next g0.laz g0.th) (CGoalL.next g1.laz g1.th) (rid :: region)

/-- **The fork branch of `%6` under `%next`, on any run state** (from `cr6F0`, `lep` pushed):
`comp_run_n6_f` after its head, with the state threaded.  The branches are asked at every goal in
the regions `rid :: region`, the test at the goals `[%next (lazy-from-need this+rc) ~ o]`. -/
theorem linkM_sixNextFork (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)) (ls : Nat → Lazy CSet → M.M (Lazy CSet))
    (hLs : LazyShutAt M ls ctx) (hLr : LazyShutRes M ls) (p q r : Nomm) (region : List Nat)
    (hpn : PastForkAt ctx cd p)
    (hP : ∀ (rc o : Nat) (s' : M.σ),
      GInv (M.g s') (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)) region s')
    (hPr : ∀ rc o, ResAt M rp region (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)))
    (hQ : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal →
      LinkM M (fun _ => rq) ctx X Y q goal (rid :: region) s')
    (hQr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rq (rid :: region) goal)
    (hR : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal →
      LinkM M (fun _ => rr) ctx X Y r goal (rid :: region) s')
    (hRr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rr (rid :: region) goal)
    (laz : Lazy CSet) (th : Jmp) (s : M.σ) (hinv : GInv (M.g s) (CGoalL.next laz th))
    (x : GenRest) (mono sup : Noun) (hx : M.pre s x) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun
        (listNoun A region) sup (compCore (M.g s) x ctx))) cr6F0
      = (sixNextForkM M cd rp rq rr ls p laz th region s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  have hl : LAll CrLok laz := lall_mono (fun _ h => h.1) hinv.1.1
  rw [cr6_f03_step h7 p q r laz th region x (M.g s) mono sup _ (fun _ _ _ _ => rfl)]
  unfold sixNextForkM
  cases ef : forkL ⟨laz, th⟩ (M.g s).re (reG (M.g s)) with
  | none =>
    refine ⟨x, hYk.refl x, ?_⟩
    simp only [RunSt.lift_bind, re_ap, Option.bind_some, M.g_up, M.up_up, ef, Option.bind_none, Option.map_none]
  | some v =>
    obtain ⟨⟨n0, n1⟩, g3⟩ := v
    simp only [RunSt.lift_bind, re_ap, Option.bind_some, M.g_up, M.up_up, ef, idM_ap]
    have hRg : GInv (reG (M.g s)) (CGoalL.next laz th) := ginv_mono hinv (Nat.le_succ _) (Nat.le_refl _) rfl
    obtain ⟨gi0, gi1⟩ := ginv_forkL hRg ef
    have gi1' : GInv (idG g3) n1.goal := gi1
    obtain ⟨e0, e1', -, -, -, -⟩ := forkL_spec hl ef
    obtain ⟨l0, t0⟩ := n0
    obtain ⟨l1, t1⟩ := n1
    simp only at e0 e1'
    subst e0 e1'
    have key := linkM_sixForkMid M hYk rq rr p q r (g3.id :: region) (NextL.goal ⟨l0, jmp0 (reG (M.g s)).bo⟩)
      (NextL.goal ⟨l1, jmp0 ((reG (M.g s)).bo + 1)⟩) x (M.up s (idG g3)) (by rw [M.pre_up]; exact hx) mono
      (CGoalL.next laz th).toNoun (listNoun A region) sup (A 0) g3.id (M.g s).re hX
      (sixForkSectM M cd rp ls p region (g3.id :: region) (M.g s).re (reG (M.g s)).bo ((reG (M.g s)).bo + 1))
      (hR g3.id _ _ (by simp only [M.g_up]; exact gi1'))
      (fun nex1 sA e1 => hQ g3.id _ _ (by
        have hres := hRr g3.id _ _ nex1 sA (by simp only [M.g_up]; exact gi1') e1
        simp only [M.g_up] at hres ⊢
        obtain ⟨l1', b1', gj1, -⟩ := hres
        exact ginv_mono gi0 l1' b1' ((ginv_drop gj1).trans (ginv_drop gi1').symm)))
      (fun nex1 sA nex0 sB e1 e2 x2 hx2 hX2 => by
        have hres := hRr g3.id _ _ nex1 sA (by simp only [M.g_up]; exact gi1') e1
        simp only [M.g_up] at hres
        have hres2 : GInv (M.g sA) (NextL.goal ⟨l0, jmp0 (reG (M.g s)).bo⟩) →
            GRes (M.g sA) (NextL.goal ⟨l0, jmp0 (reG (M.g s)).bo⟩) (M.g sB) nex0 := fun hi0 => by
          have h := hQr g3.id _ _ nex0 sB (by simp only [M.g_up]; exact hi0) e2
          simp only [M.g_up] at h
          exact h
        obtain ⟨lt2, -, d2, h0, h1, ap01, fr⟩ := six_f_runs_res hinv ef hres hres2
        simp only [M.g_up, condN]
        exact linkM_sixForkSect M hYk h7 cd rp ls hLs hLr p q r region (g3.id :: region) hpn (M.g s).re
          (hP (M.g s).re) (hPr (M.g s).re) x2 sB hx2 d2 lt2 nex0 nex1 h0 h1 ap01
          (fun h => by have := fr _ (List.mem_append_left _ h); omega)
          (fun h => by have := fr _ (List.mem_append_right _ h); omega)
          l0 l1 _ _ g3.id (idG g3).cond (M.g sA).cond mono _ sup hX2)
    simp only [M.g_up, M.up_up] at key
    exact key

/-- **The fork branch of the soft model is `sixNextForkM` at `MS`** with `lazyShutS`. -/
theorem sixNextForkCS_eq (cod : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    sixNextForkCS cod rp rq rr p laz th region = sixNextForkM MS cod rp rq rr lazyShutS p laz th region := rfl

end Compiler
end Formalization

#check @Formalization.Compiler.cr6_f03_step
#check @Formalization.Compiler.linkM_sixForkMid
#check @Formalization.Compiler.linkM_sixForkCond
#check @Formalization.Compiler.linkM_sixForkSect
#check @Formalization.Compiler.linkM_sixNextFork
#check @Formalization.Compiler.sixNextForkCS_eq
#print axioms Formalization.Compiler.linkM_sixNextFork
