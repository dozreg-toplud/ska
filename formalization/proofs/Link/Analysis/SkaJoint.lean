import proofs.Link.Analysis.SkaAnalyze

/-!
# The joint induction on the depth of calls

`E j` runs every formula that `FFar` excludes (the batteries and loops of the
core of `+ska-callgraph` whose calls the induction follows) with
`nockW (E (j - 1))`, none at `j = 0`, the gate `+eval:ev` with a function `o`, and every other formula with `nock`.
So `E j` is `nock` on every formula with `FFar` (`E_far`), and it is below `nock` where `o` is below the run of
that gate (`E_le_nock`).  Every step theorem over an evaluator applies with `c := E (j - 1)`.

Why the gate `+eval:ev` is apart: the proof knows its runs on typed registrations only, and only where the model of
it returns (`EvLink`).  Under `o`, which returns there and nowhere else, its model is exact.

This file also gives the bunt of `identity` that `+cull` computes, over every
evaluator that is `nock` off `FFar` (`bunt_W`): arm `378` of the tail of `ana`
is the mold `identMoldArm`, which makes the core `[identMoldBat [identBunt anaTail]]`,
and both the arm and the battery `identMoldBat` are `FFar`.  `identMoldBat` has no name
in the generated nouns; `mold_arm_at` ties it to the pill.
-/

namespace Formalization
namespace Compiler

open Nock Pill SkaModel Hoon SkaModel.Ana

variable {R : Type}

set_option linter.unusedSimpArgs false

/-! ## The bunt of `identity` over an evaluator -/

/-- The battery of the mold core made by arm `378` of the tail of `ana`. -/
def identMoldBat : Noun :=
  (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 23) (C (A 0) (A 7)))))) (C (A 9) (C (A 2)
    (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 26)) (C (A 0) (A 27)))) (C (A 8)
    (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))

/-- Arm `186` of the tail of `ana`, the mold `identity`:
`[8 [1 identBunt] [[1 identMoldBat] [0 1]]]`. -/
def identMoldArm : Noun := C (A 8) (C (C (A 1) identBunt) (C (C (A 1) identMoldBat) (C (A 0) (A 1))))

theorem mold_arm_at : slot? 378 anaTail = some identMoldArm := by kernel_rfl

theorem identMoldArm_far : FFar identMoldArm := by ffar_disch

theorem identMoldBat_far : FFar identMoldBat := by ffar_disch

/-- The mold kicked with its default sample returns the bunt. -/
theorem mold_bat_bunt : nock (C identMoldBat (C identBunt anaTail)) identMoldBat = some identBunt :=
  nock_of_evalFuel (fuel := 300) (by kernel_rfl)

theorem mold_arm_run : nock anaTail identMoldArm = some (C identMoldBat (C identBunt anaTail)) := by
  unfold identMoldArm
  simp [nock_exec]

/-- **The bunt of `identity`** in `+cull`, over an evaluator `c` that is
`nock` off `FFar`: the `hbunt` of `cull_runW`. -/
theorem bunt_W (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f) (X : Noun)
    (h : slot? 2047 X = some anaTail) : nockW c X buntF = some identBunt := by
  unfold buntF
  rw [nockW_op7, nockW_op9, nockW_op0, h]
  simp only [Option.bind_some, mold_arm_at, hcf _ _ identMoldArm_far, mold_arm_run]
  rw [nockW_op9, nockW_op0]
  simp only [slot?_one, Option.bind_some]
  rw [show slot? 2 (C identMoldBat (C identBunt anaTail)) = some identMoldBat from rfl]
  simp only [Option.bind_some, hcf _ _ identMoldBat_far, mold_bat_bunt]

/-! ## The call function -/

/-- The formulas `FFar` excludes, nested at most `j` deep, the gate `+eval:ev` by `o`, every other formula by `nock`. -/
noncomputable def E (o : Noun → Option Noun) : Nat → Noun → Noun → Option Noun
  | 0 => fun s f => if FFar f then nock s f else if f = evEvalBat then o s else none
  | j + 1 => fun s f => if FFar f then nock s f else if f = evEvalBat then o s else nockW (E o j) s f

theorem evEvalBat_nf : ¬ FFar evEvalBat := fun h => h.ne_evEval rfl

section
variable (o : Noun → Option Noun)

theorem E_far (j : Nat) {s f : Noun} (h : FFar f) : E o j s f = nock s f := by
  cases j <;> simp only [E, ite_eq_left h]

theorem E_ev (j : Nat) (s : Noun) : E o j s evEvalBat = o s := by
  cases j <;> simp only [E, ite_eq_right evEvalBat_nf, if_true]

theorem E_zero {s f : Noun} (h : ¬ FFar f) (he : f ≠ evEvalBat) : E o 0 s f = none := by
  simp only [E, ite_eq_right h, ite_eq_right he]

theorem E_succ (j : Nat) {s f : Noun} (h : ¬ FFar f) (he : f ≠ evEvalBat) : E o (j + 1) s f = nockW (E o j) s f := by
  simp only [E, ite_eq_right h, ite_eq_right he]

/-- Where `o` is below the run of the gate `+eval:ev`, `E o j` is below `nock`. -/
theorem E_le_nock (ho : ∀ s, Below? (o s) (nock s evEvalBat)) :
    ∀ (j : Nat) (s f : Noun), Below? (E o j s f) (nock s f) := by
  intro j
  induction j with
  | zero =>
    intro s f
    by_cases h : FFar f
    · rw [E_far o 0 h]; exact Below?.refl _
    · by_cases he : f = evEvalBat
      · subst he; rw [E_ev]; exact ho s
      · rw [E_zero o h he]; exact fun _ e => by cases e
  | succ j ih =>
    intro s f
    by_cases h : FFar f
    · rw [E_far o _ h]; exact Below?.refl _
    · by_cases he : f = evEvalBat
      · subst he; rw [E_ev]; exact ho s
      · rw [E_succ o j h he, nock_eq_nockW]; exact nockW_mono ih s f

theorem E_hcf (j : Nat) : ∀ s f, FFar f → E o j s f = nock s f := fun _ _ h => E_far o j h

end

/-! ## The formulas the induction follows are not `FFar` -/

theorem nf_fol : ¬ FFar fol_loop.battery := fun h => h.1 rfl
theorem nf_res : ¬ FFar fol_loop.resolve := fun h => h.2.1 rfl
theorem nf_dir : ¬ FFar fol_loop.direct := fun h => h.2.2.1 rfl
theorem nf_ana : ¬ FFar ska_analyze.battery := fun h => h.2.2.2.1 rfl
theorem nf_run : ¬ FFar ska_run.battery := fun h => h.2.2.2.2.1 rfl
theorem nf_loop0 : ¬ FFar ska_analyze.loop0 := fun h => h.2.2.2.2.2.1 rfl
theorem nf_loop1 : ¬ FFar ska_analyze.loop1 := fun h => h.2.2.2.2.2.2.1 rfl
theorem nf_swl : ¬ FFar ska_cg.sweep.loop := fun h => h.2.2.2.2.2.2.2.1 rfl
theorem nf_live : ¬ FFar ska_cg.cull.loop := fun h => h.2.2.2.2.2.2.2.2.1 rfl
theorem nf_swb : ¬ FFar ska_cg.sweep.battery := fun h => h.2.2.2.2.2.2.2.2.2.1 rfl
theorem nf_cub : ¬ FFar ska_cg.cull.battery := fun h => h.2.2.2.2.2.2.2.2.2.2.1 rfl

/-- Nor is any of them the gate `+eval:ev`. -/
theorem ne_evEval_of {f : Noun} (h : ftrunc 8 f ≠ evEvalCut) : f ≠ evEvalBat := fun e => h (e ▸ evEvalBat_cut)

theorem ne_fol : fol_loop.battery ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_res : fol_loop.resolve ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_dir : fol_loop.direct ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_ana : ska_analyze.battery ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_run : ska_run.battery ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_loop0 : ska_analyze.loop0 ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_loop1 : ska_analyze.loop1 ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_swl : ska_cg.sweep.loop ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_live : ska_cg.cull.loop ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_swb : ska_cg.sweep.battery ≠ evEvalBat := ne_evEval_of (by decide)
theorem ne_cub : ska_cg.cull.battery ≠ evEvalBat := ne_evEval_of (by decide)

/-! ## `+cull` over `E (j + 1)` -/

theorem slot_K92 {K : Noun} (h : slot? 2 K = some ska_cg.k_bat) : slot? 92 K = some ska_analyze.arm := by
  cases K with
  | atom n => simp [nock_exec] at h
  | cell b t =>
    have hb : b = ska_cg.k_bat := by simpa [nock_exec] using h
    subst hb
    exact runRest_Ka kc_analyze_at t

/-- The battery of `+cull` over an evaluator crashes when `id` is not on the
stack. -/
theorem cull_run_noneW (c : Noun → Noun → Option Noun) (hcf : ∀ s f, FFar f → c s f = nock s f)
    (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana)
    (hKb : slot? 2 K = some ska_cg.k_bat) (id : Ident) (st : SkaState FinMap R)
    (hab : Ana.above id st.stk = none) :
    nockW c (cullS0 regsNoun K id st) ska_cg.cull.battery = none := by
  have hl2 := K_layer2 hK
  have hK22 := slot_K22 hKb
  have habv := above_gate K id st.stk
  rw [hab] at habv
  obtain ⟨g, done, order, stk, fam, kith, next, moved, tick, ticks, regs, sta, eva, bud, faz, caps, kons, stats⟩ := st
  simp only [Option.map_none] at habv
  unfold cullS0
  nockW_open ska_cg.cull.battery
  simp (disch := ffar_disch) [nock_exec, hcf, SkaState.toNoun, hK22, habv, hl2, silt_arm_at]

/-- The gate `+cull` under `E (j + 1)` is `Ana.cull j`, given the loop `live`
under `E j`. -/
theorem cull_E (o : Noun → Option Noun) (j : Nat) (regsNoun : R → Noun) (K : Noun) (hK : slot? 31 K = some ana)
    (hKb : slot? 2 K = some ska_cg.k_bat) (id : Ident) (st : SkaState FinMap R)
    (hl : ∀ members q live, E o j (liveSubj regsNoun K id st members q live) ska_cg.cull.loop
      = (liveLoop st members j q live).map Treap.setNoun) :
    E o (j + 1) (cullS0 regsNoun K id st) ska_cg.cull.battery = (Ana.cull j id st).map (SkaState.toNoun regsNoun) := by
  rw [E_succ o j nf_cub ne_cub, cull_eq]
  cases hab : Ana.above id st.stk with
  | none => exact cull_run_noneW (E o j) (E_hcf o j) regsNoun K hK hKb id st hab
  | some ab =>
    simp only [Option.bind_some]
    exact cull_runW (E o j) (E_hcf o j) regsNoun K hK hKb id st ab hab _ (bunt_W (E o j) (E_hcf o j)) (hl _ _ _)

/-! ## The models at each level -/

/-- The arms the induction follows, as models: the trap `fol-loop`, the
trap `nock-2-direct-non-inlined` (`rt`, the loop `resolve` begun at the call's
identity through `+fold-dark`: `Ana.resolveR`), the loop `resolve` for each `orig`, the gate `+analyze`, the gate
`+run`, the member loop and the pass loop. -/
structure Lv (R : Type) where
  fol : RunCtx → FolGoS FinMap R
  rt : RunCtx → Cape → ResGo FinMap R
  res : RunCtx → Cape → Ident → ResGo FinMap R
  ana : AnaGo FinMap R
  run : RunGo FinMap R
  mem : MemGo FinMap R
  pass : PassGo FinMap R

/-- The gate `+sweep` at level `j`: its loop runs at level `j - 1`. -/
noncomputable def swAt : Nat → Ident → FinMap Ident Unit → SkaState FinMap R → Option (List Ident)
  | 0 => fun _ _ _ => none
  | j + 1 => fun i was st => Ana.sweep j i was st

/-- The gate `+cull` at level `j`: its loop runs at level `j - 1`. -/
noncomputable def cuAt : Nat → Ident → SkaState FinMap R → Option (SkaState FinMap R)
  | 0 => fun _ _ => none
  | j + 1 => Ana.cull j

/-- What the arms compute under `E j`: each level is the model's step with
the level below for the calls. -/
noncomputable def lv (env : Env R) (memoF : Memo FinMap) : Nat → Lv R
  | 0 => ⟨fun _ _ _ _ _ _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ _ => none, fun _ _ => none,
      fun _ _ _ => none, fun _ _ _ _ => none, fun _ _ _ _ => none⟩
  | j + 1 =>
    let p := lv env memoF j
    { fol := fun cx => Ana.folStep env cx (p.rt cx) (p.fol cx)
      rt := fun cx kok i gen => (foldDark i.1).bind fun s => p.res cx kok i (s, i.2) gen
      res := fun cx kok orig => Ana.resolveStep env cx kok (p.res cx kok orig) p.ana orig
      ana := analyzeStepH (cuAt j) memoF p.run p.pass
      run := Ana.runStep p.fol
      mem := memberStep p.run p.mem
      pass := passStepH (swAt j) (cuAt j) p.mem p.pass }

/-- Under `E j`, every arm the induction follows computes its model at
level `j`, exactly. -/
structure LvIs (o : Noun → Option Noun) (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (K : Noun) (j : Nat) : Prop where
  fol : ∀ cx rest, slot? 1023 rest = some ana → slot? 63 rest = some K → RestIs cx rest →
    GoIsW (E o j) regsNoun rest ((lv env memoF j).fol cx)
  dir : ∀ cx rest, slot? 1023 rest = some ana → slot? 63 rest = some K → RestIs cx rest →
    DirIsW (E o j) regsNoun rest ((lv env memoF j).rt cx)
  res : ∀ cx rest, slot? 1023 rest = some ana → slot? 63 rest = some K → RestIs cx rest →
    ∀ fol sub seat mk bc df gen x fa fb f s m idT,
    E o j (resSubj regsNoun rest fol sub seat mk bc df gen x fa fb f s m idT) fol_loop.resolve
      = ((lv env memoF j).res cx x.kok (s.prod.sock, C fa fb) idT gen).map (resOutNoun regsNoun)
  ana : AnaIsW (E o j) regsNoun K (lv env memoF j).ana
  run : RunIsW (E o j) regsNoun K (lv env memoF j).run
  mem : ∀ nb pl lbc hit gb id index pass ms st,
    E o j (memSubj regsNoun K nb pl lbc hit gb id index pass ms st) ska_analyze.loop0
      = ((lv env memoF j).mem index pass ms st).map (memNoun regsNoun)
  pass : ∀ lbc hit gb id index pass st,
    E o j (passSubj regsNoun K lbc hit gb id index pass st) ska_analyze.loop1
      = ((lv env memoF j).pass id index pass st).map (anaNoun regsNoun)
  sw : ∀ id was st, E o j (sweepS0 regsNoun K id was st) ska_cg.sweep.battery
      = (swAt j id was st).map (listNoun identNoun)
  cu : ∀ id st, E o j (cullS0 regsNoun K id st) ska_cg.cull.battery
      = (cuAt j id st).map (SkaState.toNoun regsNoun)
  swl : ∀ id was st seen stack out, E o j (sweepSubj regsNoun K id was st seen stack out) ska_cg.sweep.loop
      = (sweepLoop st was j seen stack out).map (listNoun identNoun)
  live : ∀ id st members q live, E o j (liveSubj regsNoun K id st members q live) ska_cg.cull.loop
      = (liveLoop st members j q live).map Treap.setNoun

section
variable (o : Noun → Option Noun) (regsNoun : R → Noun) (env : Env R) (memoF : Memo FinMap) (K : Noun)
  (hK : slot? 31 K = some ana) (hKb : slot? 2 K = some ska_cg.k_bat)
  (hmemo : slot? 122 K = some (memoNoun memoF))
  (hmug : env.mug = mugF) (hhe : env.he = heSock) (hth : env.threshold = 32) (hsoft : env.softSpot = softSpotF)
  (hreg : RegisterFastIs regsNoun env) (hev : EvRuns (fun s _ => o s) regsNoun env.ev)
include hK hKb hmemo hmug hhe hth hsoft hreg hev

/-- **The joint induction**: under `E j` every arm the induction follows
computes its model at level `j`. -/
theorem lvIs : ∀ j, LvIs o regsNoun env memoF K j
  | 0 => {
      fol := fun _ _ _ _ _ _ _ _ _ _ _ _ => by rw [E_zero o nf_fol ne_fol]; rfl
      dir := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [E_zero o nf_dir ne_dir]; rfl
      res := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => by rw [E_zero o nf_res ne_res]; rfl
      ana := fun _ _ => by rw [E_zero o nf_ana ne_ana]; rfl
      run := fun _ _ _ => by rw [E_zero o nf_run ne_run]; rfl
      mem := fun _ _ _ _ _ _ _ _ _ _ => by rw [E_zero o nf_loop0 ne_loop0]; rfl
      pass := fun _ _ _ _ _ _ _ => by rw [E_zero o nf_loop1 ne_loop1]; rfl
      sw := fun _ _ _ => by rw [E_zero o nf_swb ne_swb]; rfl
      cu := fun _ _ => by rw [E_zero o nf_cub ne_cub]; rfl
      swl := fun _ _ _ _ _ _ => by rw [E_zero o nf_swl ne_swl]; simp [sweepLoop]
      live := fun _ _ _ _ _ => by rw [E_zero o nf_live ne_live]; simp [liveLoop] }
  | j + 1 =>
    have ih := lvIs j
    have hKa := slot_K92 hKb
    { fol := fun cx rest hana hKr hr fol sub seat mk bc df gen => by
        rw [E_succ o j nf_fol ne_fol]
        exact fol_loop_step_allW' (E o j) (E_hcf o j) regsNoun env hsoft cx _ _ rest hr (ih.fol cx rest hana hKr hr) hana hreg
          (fun q => (E_ev o j _).trans (hev q))
          (ih.dir cx rest hana hKr hr) fol sub seat mk bc df gen
      dir := fun cx rest hana hKr hr =>
        dirIsW_of (E o (j + 1)) (E o j) (fun _ => E_succ o j nf_dir ne_dir) (E_hcf o j) regsNoun ((lv env memoF j).res cx) rest hana
          (fun s f fa fb fol sub seat mk bc df gen x m idT =>
            ih.res cx rest hana hKr hr fol sub seat mk bc df gen x fa fb f s m idT)
          calleePutIs
      res := fun cx rest hana hKr hr fol sub seat mk bc df gen x fa fb f s m idT => by
        rw [E_succ o j nf_res ne_res]
        exact resolve_stepW (E o j) (E_hcf o j) regsNoun env cx hmug hhe hth rest K hana hr.2 hKr hKa _ ih.ana fol sub seat mk bc df
          gen x fa fb f s _ m idT (fun i _ _ _ => ih.res cx rest hana hKr hr fol sub seat mk bc df gen x fa fb f s m i)
      ana := fun id st => by
        rw [E_succ o j nf_ana ne_ana]
        exact analyze_stepW (E o j) (E_hcf o j) regsNoun K hK hKb id memoF hmemo _ ih.run _ (fun st => ih.cu id st) _
          (fun lbc index st => ih.pass lbc (A 0) ska_analyze.battery id index 1 st) st
      run := fun m w st => by
        rw [E_succ o j nf_run ne_run]
        exact run_stepW (E o j) (E_hcf o j) regsNoun K hK m w st _
          (ih.fol _ _ (runTrapRest_ana regsNoun K hK m w st).1 (runTrapRest_ana regsNoun K hK m w st).2.1
            (runTrapRest_ana regsNoun K hK m w st).2.2)
      mem := fun nb pl lbc hit gb id index pass ms st => by
        rw [E_succ o j nf_loop0 ne_loop0]
        exact member_stepW (E o j) (E_hcf o j) regsNoun K hK hKb nb pl lbc hit gb id index pass _ ih.run _
          (fun ms st => ih.mem nb pl lbc hit gb id index pass ms st) ms st
      pass := fun lbc hit gb id index pass st => by
        rw [E_succ o j nf_loop1 ne_loop1]
        exact pass_stepW (E o j) (E_hcf o j) regsNoun K hK hKb lbc hit gb id index pass _ (fun was st => ih.sw id was st)
          _ (fun st => ih.cu id st) _ (fun nb ms st => ih.mem (A nb) ska_analyze.loop1 lbc hit gb id index pass ms st)
          _ (fun st => ih.pass lbc hit gb id index (pass + 1) st) st
      sw := fun id was st => by
        rw [E_succ o j nf_swb ne_swb, sweep_batteryW (E o j) (E_hcf o j) regsNoun K hK id was st, ih.swl]
        rfl
      cu := fun id st => cull_E o j regsNoun K hK hKb id st (ih.live id st)
      swl := fun id was st seen stack out => by
        rw [E_succ o j nf_swl ne_swl, sweep_stepW (E o j) (E_hcf o j) regsNoun K hK id was st _ (ih.swl id was st) seen stack out,
          sweepLoop_succ]
      live := fun id st members q live => by
        rw [E_succ o j nf_live ne_live, live_stepW (E o j) (E_hcf o j) regsNoun K hK id st members _ (ih.live id st members) q live,
          liveLoop_succ] }

end

end Compiler
end Formalization
