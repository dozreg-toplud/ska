import lemmas.Compiler.CompRunStSixFork

/-! # The case `%6` under `%next` on a run state `M : RunSt`, assembled (track K42, 2026-12-05)

* `res_sixNextSimpleM`, `res_sixNextForkM`: what the simple branch and the fork branch return
  (`res_n6_nf` / `res_n6_ne` and `res_n6_f` with the state threaded);
* `KerfRes`, `KerfTestAt`: what `+kerf` returns, and the link of the test of `+kerf`, for models on `M`;
* `sixNextM`: the text of the case (`sixNextLCS` at `MS`), the parts that read `soft.gen` as
  parameters: the tail `tl`, the test `tst`, `+kerf` `kf`, `+lazy-shut` `ls`;
* `SixNextH`: the hypotheses of the case; `SixNextOk`: the link and the result at one state;
* `sixNext_nl`: where `+leap` gave `~` (the simple branch, the `+kerf` branch with the case again
  on a fork-free goal, the fork branch);
* **`linkM_sixNext`**: the case at the fuel `n + 3` on every `%next` goal with the invariant: the
  link AND `GRes` (`comp_run_n6_next`, `res_n6_next` with the state threaded);
* at `MS`: `kerfS_at`, `kerfS_res`, `lazyShutS_at`, `lazyShutS_res`, `kerfTestS`, and
  **`sixNextLCS_eq`**: the soft model's `sixNextLCS` is `sixNextM` at `MS`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## What the branches return -/

/-- **What the simple branch returns, on any run state.** -/
theorem res_sixNextSimpleM {M : RunSt} {cd : Bell → Option Bool} {rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {tl : NextL CSet → Lazy CSet → M.M (NextL CSet)} {p : Nomm} {region : List Nat}
    (ihp : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh))) (hT : SixTailRes M tl)
    (ihq : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rq (rid :: region) goal)
    (ihr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rr (rid :: region) goal)
    (laz : Lazy CSet) (th : Jmp) (s s' : M.σ) (nex : NextL CSet) (hi : GInv (M.g s) (CGoalL.next laz th))
    (h : sixNextSimpleM M cd rp rq rr tl p laz th region s = some (nex, s')) :
    GRes (M.g s) (CGoalL.next laz th) (M.g s') nex := by
  have hd := ginv_drop hi
  have hl0 : CrLok laz.sure := (ginv_sureOnly hi).1.1.1.1
  unfold sixNextSimpleM at h
  obtain ⟨o0, sa, ea, h⟩ := RunSt.bind_some h
  have ea' := RunSt.lift_some ea
  rw [oo_ap] at ea'
  simp only [Option.some.injEq, Prod.mk.injEq] at ea'
  obtain ⟨rfl, hGa⟩ := ea'
  obtain ⟨o1, sb, eb, h⟩ := RunSt.bind_some h
  have eb' := RunSt.lift_some eb
  rw [oo_ap] at eb'
  simp only [Option.some.injEq, Prod.mk.injEq] at eb'
  obtain ⟨rfl, hGb⟩ := eb'
  obtain ⟨⟨s0, s1⟩, sc, ec, h⟩ := RunSt.bind_some h
  have ef := RunSt.lift_some ec
  obtain ⟨rid, sd, ed, h⟩ := RunSt.bind_some h
  have ed' := RunSt.lift_some ed
  rw [idM_ap] at ed'
  simp only [Option.some.injEq, Prod.mk.injEq] at ed'
  obtain ⟨rfl, hGd⟩ := ed'
  have ra : (M.g sa).re = (M.g s).re := by rw [← hGa]; rfl
  have ba : (M.g sa).bo = (M.g s).bo + 1 := by rw [← hGa]; rfl
  have da : (M.g sa).drop = (M.g s).drop := by rw [← hGa]; rfl
  have rb : (M.g sb).re = (M.g s).re := by rw [← hGb]; exact ra
  have bb : (M.g sb).bo = (M.g s).bo + 2 := by rw [← hGb]; show (M.g sa).bo + 1 = _; omega
  have db : (M.g sb).drop = (M.g s).drop := by rw [← hGb]; exact da
  have rd : (M.g sd).re = (M.g sc).re := by rw [← hGd]; rfl
  have bd : (M.g sd).bo = (M.g sc).bo := by rw [← hGd]; rfl
  have dd : (M.g sd).drop = (M.g sc).drop := by rw [← hGd]; rfl
  obtain ⟨r3, b3, d3, lk0, lk1, D0, D1, aps, fr⟩ := forkSure_inv ef
  have dI : (M.g sd).drop = false := by rw [dd, d3, db]; exact hd
  have gi1 : GInv (M.g sd) (CGoalL.next (Lazy.ofSure s1) (jmp0 (M.g sa).bo)) :=
    ginv_ofSure (fun y hy => hl0 y (lk1 ▸ hy)) (fun y hy => by have := (fr y (Or.inr hy)).2; omega) D1 dI
  have gi0 : GInv (M.g sd) (CGoalL.next (Lazy.ofSure s0) (jmp0 (M.g s).bo)) :=
    ginv_ofSure (fun y hy => hl0 y (lk0 ▸ hy)) (fun y hy => by have := (fr y (Or.inl hy)).2; omega) D0 dI
  unfold sixRunsM at h
  obtain ⟨c0, se, ee, h⟩ := RunSt.bind_some h
  have ee' := RunSt.lift_some ee
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at ee'
  obtain ⟨-, hGe⟩ := ee'
  obtain ⟨nex1, sA, e1, h⟩ := RunSt.bind_some h
  obtain ⟨c1, sf, ef', h⟩ := RunSt.bind_some h
  have ef'' := RunSt.lift_some ef'
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at ef''
  obtain ⟨-, hGf⟩ := ef''
  obtain ⟨nex0, sB, e2, h⟩ := RunSt.bind_some h
  obtain ⟨l1, b1, gj1, s1r⟩ := ihr _ _ se nex1 sA (by rw [← hGe]; exact gi1) e1
  rw [← hGe] at l1 b1 s1r
  have hi0 : GInv (M.g sA) (CGoalL.next (Lazy.ofSure s0) (jmp0 (M.g s).bo)) :=
    ginv_mono gi0 l1 b1 ((ginv_drop gj1).trans dI.symm)
  obtain ⟨l2, b2, gj2, s2r⟩ := ihq _ _ sf nex0 sB (by rw [← hGf]; exact hi0) e2
  rw [← hGf] at l2 b2 s2r
  have d2 : (M.g sB).drop = false := ginv_drop gj2
  unfold sixSectM at h
  obtain ⟨⟨lz, yes, nuh⟩, s4, e3m, h⟩ := RunSt.bind_some h
  have e3 := RunSt.lift_some e3m
  have hlz := sect_lazy e3
  obtain ⟨k4r, k4b, k4d⟩ := (km_sect nex0 nex1 _ _ _ _ _).keep _ _ _ e3
  obtain ⟨hy, hn⟩ := sect_labels e3
  subst hlz
  have d4 : (M.g s4).drop = false := k4d.trans d2
  unfold sixCondM at h
  obtain ⟨lazy, s7, e7, h⟩ := RunSt.bind_some h
  have e7' := RunSt.lift_some e7
  simp only [liftO] at e7'
  cases epf : Lazy.pastFork cd (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p with
  | none => rw [epf] at e7'; cases e7'
  | some lz' =>
  rw [epf] at e7'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e7'
  obtain ⟨hlz, hG7⟩ := e7'
  subst hlz
  obtain ⟨nexC, s8, e8, h⟩ := RunSt.bind_some h
  have hi7 : GInv (M.g s7) (CGoalL.pick (jmp0 yes) (jmp0 nuh)) := by
    rw [← hG7]; exact ⟨d4, jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩
  obtain ⟨l8, b8, gi8, s8r⟩ := ihp _ _ s7 nexC s8 hi7 e8
  rw [← hG7] at l8 b8 s8r
  have f0 : ∀ y ∈ lregs nex0.laz, (M.g sA).re ≤ y ∨ NMem s0.ned y := fun y hy => by
    rcases s2r y hy with e | e
    · exact Or.inl e
    · simp only [gregs, lregs_ofSure] at e
      exact Or.inr ((mem_flatten _ _).1 e)
  have f1 : ∀ y ∈ lregs nex1.laz, (M.g sd).re ≤ y ∨ NMem s1.ned y := fun y hy => by
    rcases s1r y hy with e | e
    · exact Or.inl e
    · simp only [gregs, lregs_ofSure] at e
      exact Or.inr ((mem_flatten _ _).1 e)
  have lv0 : LInv (M.g s4).re (M.g s4).bo nex0.laz := linv_mono gj2.1 k4r k4b
  have lv1 : LInv (M.g s4).re (M.g s4).bo nex1.laz := linv_mono gj1.1 (by omega) (by omega)
  have ap01 : ∀ y ∈ lregs nex0.laz, y ∉ lregs nex1.laz := fun y hy hy' => by
    have hb1 := lnb_regs gj1.1.1 y hy'
    rcases f0 y hy with e | e
    · omega
    · have := (fr y (Or.inl e)).2
      rcases f1 y hy' with e' | e'
      · omega
      · exact aps y e e'
  have lvF := lyn_linv lv0 lv1 ap01 hy hn
  have lvP : LInv (M.g s4).re (M.g s4).bo lz' := linv_pastFork epf lvF
  have hC : LInv (M.g s8).re (M.g s8).bo nexC.laz := gi8.1
  have hP8 : LInv (M.g s8).re (M.g s8).bo lz' := linv_mono lvP l8 b8
  have ap8 : (lregs nexC.laz ++ lregs lz').Nodup := by
    refine List.nodup_append.2 ⟨gi8.1.2.1, lvP.2.1, fun a ha b hb e => ?_⟩
    subst e
    have := lnb_regs lvP.1 a hb
    rcases s8r a ha with e | e
    · omega
    · simp [gregs] at e
  obtain ⟨l9, b9, gi9, s9⟩ := hT s8 s' nexC lz' nex hC hP8 ap8 (ginv_drop gi8) h
  refine ⟨by omega, by omega, gi9, fun y hy => Or.inl ?_⟩
  rcases s9 y hy with e | e
  · rcases List.mem_append.1 e with e | e
    · rcases s8r y e with e' | e'
      · omega
      · simp [gregs] at e'
    · rw [lregs_pastFork epf] at e
      simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil,
        List.mem_append] at e
      rcases e with e | e
      · rcases f0 y e with e' | e'
        · omega
        · have := (fr y (Or.inl e')).1; omega
      · rcases f1 y e with e' | e'
        · omega
        · have := (fr y (Or.inr e')).1; omega
  · omega

/-- **What the fork branch returns, on any run state.** -/
theorem res_sixNextForkM {M : RunSt} {cd : Bell → Option Bool} {rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)}
    {ls : Nat → Lazy CSet → M.M (Lazy CSet)} {p : Nomm} {region : List Nat}
    (ihp : ∀ rc o, ResAt M rp region (CGoalL.next (Lazy.ofSure ⟨Need.this rc, HoonSet.empty⟩) (jmp0 o)))
    (hLr : LazyShutRes M ls)
    (ihq : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rq (rid :: region) goal)
    (ihr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rr (rid :: region) goal)
    (laz : Lazy CSet) (th : Jmp) (s s' : M.σ) (nex : NextL CSet) (hi : GInv (M.g s) (CGoalL.next laz th))
    (h : sixNextForkM M cd rp rq rr ls p laz th region s = some (nex, s')) :
    GRes (M.g s) (CGoalL.next laz th) (M.g s') nex := by
  unfold sixNextForkM at h
  obtain ⟨rc, sa, ea, h⟩ := RunSt.bind_some h
  have ea' := RunSt.lift_some ea
  rw [re_ap] at ea'
  simp only [Option.some.injEq, Prod.mk.injEq] at ea'
  obtain ⟨rfl, hGa⟩ := ea'
  obtain ⟨⟨n0, n1⟩, sc, ec, h⟩ := RunSt.bind_some h
  have ef := RunSt.lift_some ec
  rw [← hGa] at ef
  obtain ⟨rid, sd, ed, h⟩ := RunSt.bind_some h
  have ed' := RunSt.lift_some ed
  rw [idM_ap] at ed'
  simp only [Option.some.injEq, Prod.mk.injEq] at ed'
  obtain ⟨rfl, hGd⟩ := ed'
  unfold sixRunsM at h
  obtain ⟨c0, se, ee, h⟩ := RunSt.bind_some h
  have ee' := RunSt.lift_some ee
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at ee'
  obtain ⟨-, hGe⟩ := ee'
  obtain ⟨nex1, sA, e1, h⟩ := RunSt.bind_some h
  obtain ⟨c1, sf, ef', h⟩ := RunSt.bind_some h
  have ef'' := RunSt.lift_some ef'
  simp only [getCond, Option.some.injEq, Prod.mk.injEq] at ef''
  obtain ⟨-, hGf⟩ := ef''
  obtain ⟨nex0, sB, e2, h⟩ := RunSt.bind_some h
  have hRg : GInv (reG (M.g s)) (CGoalL.next laz th) := ginv_mono hi (Nat.le_succ _) (Nat.le_refl _) rfl
  have gi1' : GInv (idG (M.g sc)) n1.goal := (ginv_forkL hRg ef).2
  have hres1 : GRes (idG (M.g sc)) n1.goal (M.g sA) nex1 := by
    have h1 := ihr _ _ se nex1 sA (by rw [← hGe, ← hGd]; exact gi1') e1
    rw [← hGe, ← hGd] at h1
    exact h1
  have hres2 : GInv (M.g sA) n0.goal → GRes (M.g sA) n0.goal (M.g sB) nex0 := fun hi0 => by
    have h2 := ihq _ _ sf nex0 sB (by rw [← hGf]; exact hi0) e2
    rw [← hGf] at h2
    exact h2
  obtain ⟨lt2, bt2, d2, h0, h1, ap01, fr⟩ := six_f_runs_res hi ef hres1 hres2
  unfold sixForkSectM at h
  obtain ⟨⟨lz, yes, nuh⟩, s4, e3m, h⟩ := RunSt.bind_some h
  have e3 := RunSt.lift_some e3m
  have hlz := sect_lazy e3
  obtain ⟨k4r, k4b, k4d⟩ := (km_sect nex0 nex1 _ _ _ _ _).keep _ _ _ e3
  obtain ⟨hy, hn⟩ := sect_labels e3
  subst hlz
  have d4 : (M.g s4).drop = false := k4d.trans d2
  have lvF := lyn_linv (linv_mono h0 k4r k4b) (linv_mono h1 k4r k4b) ap01 hy hn
  unfold sixForkCondM at h
  obtain ⟨lazy, s5, e5, h⟩ := RunSt.bind_some h
  have e5' := RunSt.lift_some e5
  simp only [liftO] at e5'
  cases epf : Lazy.pastFork cd (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] []) p with
  | none => rw [epf] at e5'; cases e5'
  | some lz' =>
  rw [epf] at e5'
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e5'
  obtain ⟨hlz, hG5⟩ := e5'
  subst hlz
  have lvP : LInv (M.g s4).re (M.g s4).bo lz' := linv_pastFork epf lvF
  have rP : ∀ y ∈ lregs lz', (M.g s).re < y := fun y hy => by
    rw [lregs_pastFork epf] at hy
    simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil] at hy
    exact fr y hy
  obtain ⟨o, s6, e6, h⟩ := RunSt.bind_some h
  have e6' := RunSt.lift_some e6
  rw [emit_apply] at e6'
  simp only [Option.some.injEq, Prod.mk.injEq] at e6'
  obtain ⟨rfl, hG6⟩ := e6'
  obtain ⟨lz'', s7, e7, h⟩ := RunSt.bind_some h
  have r6 : (M.g s6).re = (M.g s4).re := by rw [← hG6, emitted_re, ← hG5]
  have b6 : (M.g s6).bo = (M.g s4).bo + 1 := by rw [← hG6, emitted_bo, ← hG5]
  have d6 : (M.g s6).drop = false := by rw [← hG6, emitted_drop, ← hG5]; exact d4
  obtain ⟨k7r, k7b, k7d, lv7, f7⟩ := hLr s6 s7 _ lz' lz'' (linv_mono lvP (by omega) (by omega)) e7
  have d7 : (M.g s7).drop = false := k7d.trans d6
  obtain ⟨nexC, s8, e8, h⟩ := RunSt.bind_some h
  obtain ⟨l8, b8, gi8, s8r⟩ := ihp _ _ s7 nexC s8 (ginv_rc (by omega) d7) e8
  have hC : LInv (M.g s8).re (M.g s8).bo nexC.laz := gi8.1
  have hP8 : LInv (M.g s8).re (M.g s8).bo lz'' := linv_mono lv7 l8 b8
  have sC : ∀ y ∈ lregs nexC.laz, (M.g s7).re ≤ y ∨ y = (M.g s).re := fun y hy => by
    rcases s8r y hy with e | e
    · exact Or.inl e
    · change y ∈ lregs (Lazy.ofSure (lazyReg (M.g s).re : Sure CSet)) at e
      rw [lregs_reg, List.mem_singleton] at e
      exact Or.inr e
  have sL : ∀ y ∈ lregs lz'', (M.g s).re < y := fun y hy => by
    rcases f7 y hy with e | e
    · exact rP y e
    · omega
  have ap8 : (lregs nexC.laz ++ lregs lz'').Nodup := by
    refine List.nodup_append.2 ⟨gi8.1.2.1, lv7.2.1, fun a ha b hb e => ?_⟩
    subst e
    have := lnb_regs lv7.1 a hb
    have := sL a hb
    rcases sC a ha with e | e
    · omega
    · omega
  have e9 := RunSt.lift_some h
  obtain ⟨l9, b9, gi9, s9⟩ := copyL_inv hC hP8 ap8 (ginv_drop gi8) e9
  refine ⟨by omega, by omega, gi9, fun y hy => Or.inl ?_⟩
  rcases s9 y hy with e | e
  · rcases List.mem_append.1 e with e | e
    · rcases sC y e with e' | e'
      · omega
      · omega
    · have := sL y e; omega
  · omega

/-! ## The case -/

/-- **What `+kerf` returns** for a model `kf` on `M` (`kerf_inv` at `MT`). -/
def KerfRes (M : RunSt) (kf : NextL CSet → M.M (Nat × Nat)) : Prop :=
  ∀ (s s' : M.σ) (n : NextL CSet) (out pro : Nat), kf n s = some ((out, pro), s') →
    out = (M.g s).bo ∧ (M.g s).re ≤ pro ∧ pro < (M.g s').re ∧ (M.g s).bo < (M.g s').bo ∧
      (M.g s').drop = (M.g s).drop

/-- **The link of the test of `+kerf`** (`cr6TK`) for a test `tst` that reads the state. -/
def KerfTestAt (M : RunSt) (tst : Lazy CSet → M.σ → Bool) (ctx : Noun) (p q r : Nomm) : Prop :=
  ∀ (x : GenRest) (s : M.σ) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (mono sup LEP : Noun), M.pre s x →
    nock (C LEP (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx))) cr6TK = some (loob (tst laz s))

/-- **The case `%6` under `%next` on `M`** (`sixNextLCS` at `MS`, `sixNextLCS_eq`). -/
noncomputable def sixNextM (M : RunSt) (cd : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (tst : Lazy CSet → M.σ → Bool)
    (kf : NextL CSet → M.M (Nat × Nat)) (ls : Nat → Lazy CSet → M.M (Lazy CSet)) (p q r : Nomm) :
    Nat → Lazy CSet → Jmp → List Nat → M.M (NextL CSet)
  | 0, _, _, _ => fun _ => Option.none
  | fuel + 1, laz, th, region =>
    match leap laz q r with
    | Option.none => fun _ => Option.none
    | some (some (rest, bys)) => do
      let nex ← sixNextM M cd rp rq rr tl tst kf ls p q r fuel rest th region
      M.lift (copyAll nex bys)
    | some Option.none =>
      if !(Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond)) then
        fun s => if tst laz s then
          (do let (out, pro) ← kf ⟨laz, th⟩
              sixNextM M cd rp rq rr tl tst kf ls p q r fuel (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)
                region : M.M (NextL CSet)) s
        else sixNextForkM M cd rp rq rr ls p laz th region s
      else sixNextSimpleM M cd rp rq rr tl p laz th region

/-- **The hypotheses of the case `%6` under `%next` on `M`**: the links and results of the models
of the parts that read `soft.gen`, `+past-fork` over `p`, no `%10` at axis `0` in the branches
(for `+leap`), and the links and results of the three runs (`p` in the region of the case, the
branches in the regions `rid :: region`). -/
structure SixNextH (M : RunSt) (ctx : Noun) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop)
    (cd : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (tst : Lazy CSet → M.σ → Bool)
    (kf : NextL CSet → M.M (Nat × Nat)) (ls : Nat → Lazy CSet → M.M (Lazy CSet)) (p q r : Nomm)
    (region : List Nat) : Prop where
  hYk : YOkM M X Y
  h7 : slot? 7 ctx = some compK
  hT : SixTailAt M tl ctx
  hTr : SixTailRes M tl
  hTst : KerfTestAt M tst ctx p q r
  hKf : KerfAt M kf ctx
  hKr : KerfRes M kf
  hLs : LazyShutAt M ls ctx
  hLr : LazyShutRes M ls
  hpn : PastForkAt ctx cd p
  hq : Bake.NoAx0 q
  hr : Bake.NoAx0 r
  hP : ∀ (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal → LinkM M (fun _ => rp) ctx X Y p goal region s'
  hPr : ∀ goal : CGoalL CSet, ResAt M rp region goal
  hQ : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal →
    LinkM M (fun _ => rq) ctx X Y q goal (rid :: region) s'
  hQr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rq (rid :: region) goal
  hR : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal →
    LinkM M (fun _ => rr) ctx X Y r goal (rid :: region) s'
  hRr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rr (rid :: region) goal

/-- The link and the result of the case at one state, for the outcome `o` of its model there. -/
def SixNextOk (M : RunSt) (ctx : Noun) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop)
    (p q r : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) (s : M.σ)
    (o : Option (NextL CSet × M.σ)) : Prop :=
  (∀ (x : GenRest) (mono sup : Noun), M.pre s x → X x mono sup → ∃ x', Y x x' ∧
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx)) crDol
      = o.map fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))) ∧
  ∀ nex s', o = some (nex, s') → GRes (M.g s) (CGoalL.next laz th) (M.g s') nex

section
variable {M : RunSt} {cd : Bell → Option Bool} {rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)}
  {tl : NextL CSet → Lazy CSet → M.M (NextL CSet)} {tst : Lazy CSet → M.σ → Bool}
  {kf : NextL CSet → M.M (Nat × Nat)} {ls : Nat → Lazy CSet → M.M (Lazy CSet)} {p q r : Nomm} {region : List Nat}

local notation "SN" => sixNextM M cd rp rq rr tl tst kf ls p q r

/-- **Where `+leap` gave `~`**: the simple branch, the `+kerf` branch (then the case again on the
goal of the register, `hA`, asked only where the need with the bunt sure is not
`+none-equivalent`), or the fork branch. -/
theorem sixNext_nl (H : SixNextH M ctx X Y cd rp rq rr tl tst kf ls p q r region) (n : Nat) (laz : Lazy CSet)
    (th : Jmp) (s : M.σ) (hinv : GInv (M.g s) (CGoalL.next laz th)) (hlp : leap laz q r = some Option.none)
    (hA : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false → ∀ (pro out : Nat) (s' : M.σ),
      GInv (M.g s') (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) →
      SixNextOk M ctx X Y p q r (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s'
        (SN n (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s')) :
    SixNextOk M ctx X Y p q r laz th region s (SN (n + 1) laz th region s) := by
  have hd := ginv_drop hinv
  have hl : LAll CrLok laz := lall_mono (fun _ h => h.1) hinv.1.1
  have hLp : ∀ x : GenRest,
      nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore (M.g s) x ctx))) lp6Bat = some (A 0) :=
    fun x => by rw [lp6_leap H.h7 laz q r hl H.hq H.hr (M.g s) x, hlp]; rfl
  cases hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) with
  | true =>
    have hm : SN (n + 1) laz th region s = sixNextSimpleM M cd rp rq rr tl p laz th region s := by
      simp only [sixNextM, hlp, hne, Bool.not_true, Bool.false_eq_true, if_false]
    rw [hm]
    refine ⟨fun x mono sup hx hX => ?_, fun nex s' h =>
      res_sixNextSimpleM (fun yes nuh => H.hPr _) H.hTr H.hQr H.hRr laz th s s' nex hinv h⟩
    rw [cr6s_head_ne H.h7 p q r laz th region x (M.g s) mono sup (hLp x) hne]
    exact linkM_sixNextSimple M H.hYk H.h7 cd rp rq rr tl H.hT p q r region H.hpn
      (fun yes nuh s' hd' => H.hP _ s' ⟨hd', jmpIn_jmp0 _ _, jmpIn_jmp0 _ _⟩) (fun yes nuh => H.hPr _)
      H.hQ H.hQr H.hR H.hRr laz th s hinv x mono sup hx hX
  | false =>
    cases htk : tst laz s with
    | true =>
      have hm : SN (n + 1) laz th region s
          = (do let (out, pro) ← kf ⟨laz, th⟩
                SN n (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region : M.M (NextL CSet)) s := by
        simp only [sixNextM, hlp, hne, Bool.not_false, if_true, htk]
      rw [hm]
      have hgK : ∀ out pro s1, kf ⟨laz, th⟩ s = some ((out, pro), s1) →
          GInv (M.g s1) (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) :=
        fun out pro s1 ek => by
          obtain ⟨-, hp1, hp2, -, kd⟩ := H.hKr s s1 ⟨laz, th⟩ out pro ek
          exact ginv_ofSure (fun y hy => absurd hy (HoonSet.mem_empty y))
            (fun y hy => by simp only [NMem] at hy; omega) trivial (kd.trans hd)
      refine ⟨fun x mono sup hx hX => ?_, fun nex s' h => ?_⟩
      · have htk' := H.hTst x s laz th region mono sup (A 0) hx
        rw [htk] at htk'
        rw [cr6_head_kf H.h7 p q r laz th region x (M.g s) mono sup (hLp x) hne true htk', if_pos rfl]
        exact linkM_sixKerf M H.hYk H.h7 kf H.hKf p q r laz th region x s hx mono sup (A 0) hX hl
          (fun l t => SN n l t region)
          (fun out pro s1 ek x1 hx1 hX1 => (hA hne pro out s1 (hgK out pro s1 ek)).1 x1 mono sup hx1 hX1)
      · obtain ⟨⟨out, pro⟩, s1, ek, h⟩ := RunSt.bind_some h
        obtain ⟨-, hp1, hp2, hb, kd⟩ := H.hKr s s1 ⟨laz, th⟩ out pro ek
        obtain ⟨l1, b1, gi1, f1⟩ := (hA hne pro out s1 (hgK out pro s1 ek)).2 nex s' h
        refine ⟨by omega, by omega, gi1, fun y hy => Or.inl ?_⟩
        rcases f1 y hy with e | e
        · omega
        · change y ∈ lregs (Lazy.ofSure (lazyReg pro : Sure CSet)) at e
          rw [lregs_reg, List.mem_singleton] at e
          omega
    | false =>
      have hm : SN (n + 1) laz th region s = sixNextForkM M cd rp rq rr ls p laz th region s := by
        simp only [sixNextM, hlp, hne, Bool.not_false, if_true, htk, Bool.false_eq_true, if_false]
      rw [hm]
      refine ⟨fun x mono sup hx hX => ?_, fun nex s' h =>
        res_sixNextForkM (fun rc o => H.hPr _) H.hLr H.hQr H.hRr laz th s s' nex hinv h⟩
      have htk' := H.hTst x s laz th region mono sup (A 0) hx
      rw [htk] at htk'
      rw [cr6_head_kf H.h7 p q r laz th region x (M.g s) mono sup (hLp x) hne false htk',
        if_neg Bool.false_ne_true]
      exact linkM_sixNextFork M H.hYk H.h7 cd rp rq rr ls H.hLs H.hLr p q r region H.hpn
        (fun rc o s' hi => H.hP _ s' hi) (fun rc o => H.hPr _) H.hQ H.hQr H.hR H.hRr laz th s hinv x mono sup hx hX

/-- **The case `%6` of `+run` under `%next`, on any run state**, at the fuel `n + 3`, on every
`%next` goal with the invariant: the link and what it returns (`comp_run_n6_next` and
`res_n6_next` with the state threaded).  After `+leap` the rest has no second leap
(`leapTwice_noAx0`), and after `+kerf` the goal is fork-free, so three levels are enough. -/
theorem linkM_sixNext (H : SixNextH M ctx X Y cd rp rq rr tl tst kf ls p q r region) (n : Nat) (laz : Lazy CSet)
    (th : Jmp) (s : M.σ) (hinv : GInv (M.g s) (CGoalL.next laz th)) :
    SixNextOk M ctx X Y p q r laz th region s (SN (n + 3) laz th region s) := by
  have hA : ∀ (m pro out : Nat) (s' : M.σ),
      GInv (M.g s') (CGoalL.next (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out)) →
      SixNextOk M ctx X Y p q r (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s'
        (SN (m + 1) (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) region s') :=
    fun m pro out s' hi => sixNext_nl H m _ _ s' hi (by simp [leap, Lazy.ofSure])
      (fun hne => by
        rw [show Lazy.noneEquivalentL (Lazy.mk Sure.bunt
          (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)).fork
          (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)).bond) = true from noneEquivalentL_bunt] at hne
        cases hne)
  have hB : ∀ (m : Nat) (laz' : Lazy CSet) (s' : M.σ), GInv (M.g s') (CGoalL.next laz' th) →
      leap laz' q r = some Option.none →
      SixNextOk M ctx X Y p q r laz' th region s' (SN (m + 2) laz' th region s') :=
    fun m laz' s' hi hlp => sixNext_nl H (m + 1) laz' th s' hi hlp (fun _ => hA m)
  have hl : LAll CrLok laz := lall_mono (fun _ h => h.1) hinv.1.1
  cases hlp : leap laz q r with
  | none =>
    have hm : SN (n + 3) laz th region s = Option.none := by simp only [sixNextM, hlp]
    rw [hm]
    refine ⟨fun x mono sup hx hX => ⟨x, H.hYk.refl x, ?_⟩, fun nex s' h => by cases h⟩
    have hLp := lp6_leap H.h7 laz q r hl H.hq H.hr (M.g s) x
    rw [hlp, Option.map_none] at hLp
    rw [cr6_head_crash p q r laz th region x (M.g s) mono sup hLp]
    rfl
  | some l =>
    cases l with
    | none => exact hB (n + 1) laz s hinv hlp
    | some v =>
      obtain ⟨rest, bys⟩ := v
      have hli := leapInv hinv.1 H.hq H.hr
      have hi := ginv_rest hinv hli hlp
      have h2 := leapTwice_noAx0 (laz := laz) H.hq H.hr rest bys hlp
      obtain ⟨hlk, hrs⟩ := hB n rest s hi h2
      have hm : SN (n + 3) laz th region s
          = (do let nex ← SN (n + 2) rest th region
                M.lift (copyAll nex bys) : M.M (NextL CSet)) s := by
        simp only [sixNextM, hlp]
      rw [hm]
      refine ⟨fun x mono sup hx hX => ?_, fun nex s' h => ?_⟩
      · have hLp := lp6_leap H.h7 laz q r hl H.hq H.hr (M.g s) x
        rw [hlp, Option.map_some] at hLp
        rw [cr6l_head p q r laz rest th bys region x (M.g s) mono sup hLp]
        exact linkM_sixLeap M H.hYk H.h7 x s mono _ _ _ sup _ bys _ (hlk x mono sup hx hX)
          (fun nex s' e => (chain_l hli hlp (hrs nex s' e)).1)
      · obtain ⟨n1, s1, e1, e2⟩ := RunSt.bind_some h
        exact (chain_l hli hlp (hrs n1 s1 e1)).2 nex _ (RunSt.lift_some e2)

end

/-! ## The instance at the soft state `MS` -/

/-- **`+kerf` at the noun of ANY model soft map is `kerfS`** (`comp_kerfS`). -/
theorem kerfS_at (h7 : slot? 7 ctx = some compK) : KerfAt MS kerfS ctx := by
  intro x gs n hx hl
  obtain ⟨hc, hl', hm⟩ := comp_ctx_pill ctx h7
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have h := comp_kerfS hc hl' hm x gs n ((walkP_lok0_lall _ _).2 hl)
  rw [hxe] at h
  exact h

/-- **What `kerfS` returns.** -/
theorem kerfS_res : KerfRes MS kerfS := by
  intro s s' n out pro h
  change out = s.g.bo ∧ s.g.re ≤ pro ∧ pro < s'.g.re ∧ s.g.bo < s'.g.bo ∧ s'.g.drop = s.g.drop
  unfold kerfS at h
  obtain ⟨o, s1, e1, h⟩ := st_bind h
  obtain ⟨g1, e1', rfl⟩ := liftS_some e1
  rw [emit_apply] at e1'
  simp only [Option.some.injEq, Prod.mk.injEq] at e1'
  obtain ⟨rfl, rfl⟩ := e1'
  obtain ⟨rk, s2, e2, h⟩ := st_bind h
  cases st_pure h
  obtain ⟨er, lr⟩ := kernS_reg e2
  obtain ⟨-, d2⟩ := (boUpS_kernS _ _).keep _ _ _ e2
  have b2 := ((boUpS_kernS _ _).le _ _ _ e2).bo
  simp only [emitted_re, emitted_bo, emitted_drop] at er lr b2 d2
  exact ⟨rfl, by omega, by omega, by omega, d2⟩

/-- **`+lazy-shut` at the noun of ANY model soft map is `lazyShutS`** (`comp_lazy_shutS`). -/
theorem lazyShutS_at (h7 : slot? 7 ctx = some compK) : LazyShutAt MS lazyShutS ctx := by
  intro x gs o laz hx hl
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have h := comp_lazy_shutS h7 x gs o laz ((walkP_lok0_lall _ _).2 hl)
  rw [hxe] at h
  exact h

/-- **What `lazyShutS` returns** (`lazyShut_inv` at a soft map). -/
theorem lazyShutS_res : LazyShutRes MS lazyShutS := by
  intro s s' o laz laz' hl h
  change LInv s.g.re s.g.bo laz at hl
  change s.g.re ≤ s'.g.re ∧ s.g.bo ≤ s'.g.bo ∧ s'.g.drop = s.g.drop ∧ LInv s'.g.re s'.g.bo laz' ∧
    ∀ y ∈ lregs laz', y ∈ lregs laz ∨ s.g.re ≤ y
  unfold lazyShutS withSoft at h
  cases eb : Lazy.lazyBig (Lazy.softLess s.isSoft laz)
  · simp only [eb, Bool.not_false, if_true] at h
    cases st_pure h
    exact ⟨Nat.le_refl _, Nat.le_refl _, rfl, hl, fun y hy => Or.inl hy⟩
  · simp only [eb, Bool.not_true, Bool.false_eq_true, if_false] at h
    obtain ⟨rk, s3, e3, e4⟩ := st_bind h
    cases st_pure e4
    obtain ⟨er, lr⟩ := kernS_reg e3
    obtain ⟨-, d3⟩ := (boUpS_kernS _ _).keep _ _ _ e3
    have b3 := ((boUpS_kernS _ _).le _ _ _ e3).bo
    refine ⟨by omega, b3, d3, linv_reg (by omega), fun y hy => Or.inr ?_⟩
    change y ∈ lregs (Lazy.ofSure (lazyReg rk : Sure CSet)) at hy
    rw [lregs_reg, List.mem_singleton] at hy
    omega

/-- The test of `+kerf` in the soft model: it reads `soft.gen` of the state. -/
noncomputable def kerfTestS (snd : Nomm → NeedOrd → Bool) (q r : Nomm) (laz : Lazy CSet) (gs : GenSf (TreapMap mugF)) : Bool :=
  (whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess gs.isSoft laz) ||
    softFork gs.isSoft (unsoundQR snd q r) laz

/-- **The test of `+kerf` at the noun of ANY model soft map is `kerfTestS`** (`cr6tkS`), where
`+sound` on the two branches is `snd`. -/
theorem kerfTestS_at (h7 : slot? 7 ctx = some compK) (snd : Nomm → NeedOrd → Bool) (p q r : Nomm)
    (hq : SoundAt ctx snd q) (hr : SoundAt ctx snd r) : KerfTestAt MS (kerfTestS snd q r) ctx p q r := by
  intro x gs laz th region mono sup LEP hx
  have hxe : czSx x gs.soft = x := by unfold czSx; rw [← (show x.soft = softMapNoun gs.soft from hx)]
  have h := cr6tkS h7 snd p q r hq hr laz th region x gs mono sup LEP
  rw [hxe] at h
  exact h

/-- **The case `%6` under `%next` of the soft model is `sixNextM` at `MS`**, with the tail
`sixTailS`, the test `kerfTestS`, `kerfS` and `lazyShutS`. -/
theorem sixNextLCS_eq (cod : Bell → Option Bool) (snd : Nomm → NeedOrd → Bool)
    (rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet)) (p q r : Nomm) :
    ∀ (fuel : Nat) (laz : Lazy CSet) (th : Jmp) (region : List Nat),
      sixNextLCS cod snd rp rq rr p q r fuel laz th region
        = sixNextM MS cod rp rq rr sixTailS (kerfTestS snd q r) kerfS lazyShutS p q r fuel laz th region := by
  intro fuel
  induction fuel with
  | zero => intro laz th region; rfl
  | succ n ih =>
    intro laz th region
    simp only [sixNextLCS, sixNextM, ih, sixNextSimpleCS_eq, sixNextForkCS_eq]
    cases leap laz q r with
    | none => rfl
    | some l =>
      cases l with
      | some v => rfl
      | none =>
        dsimp only
        split
        · funext gs
          simp only [withSoft, kerfTestS]
          by_cases hT : ((whole q && whole r) || thisOnly laz || Lazy.lazyBig (Lazy.softLess gs.isSoft laz) ||
              softFork gs.isSoft (unsoundQR snd q r) laz) = true
          · simp only [hT, if_true]
          · simp only [hT, Bool.false_eq_true, if_false]
        · rfl

/-- **The case `%6` of `runLCS2` under `%next`, at a soft map**: the link and `GRes` on every
`%next` goal with the invariant, from the links and results of the three parts (the test at every
goal in the region of the case, the branches at every goal in the regions `rid :: region`),
`+sound` on the two branches (`SoundAt`: the test of `+kerf` runs `+soft-fork`), no `%10` at axis
`0` in the branches (`+leap`) and `+past-fork` over the test.  This is `linkM_sixNext` at `MS`, the
statement the case `%6` of the soft class calls at the flag `false`. -/
theorem linkS_sixNext (hYk : YOkM MS X Y) (h7 : slot? 7 ctx = some compK) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (p q r : Nomm) (region : List Nat)
    (hpn : PastForkAt ctx env.cod p) (hsq : SoundAt ctx snd q) (hsr : SoundAt ctx snd r)
    (hq : Bake.NoAx0 q) (hr : Bake.NoAx0 r)
    (hP : ∀ (goal : CGoalL CSet) (s' : MS.σ), GInv (MS.g s') goal →
      LinkM MS (fun _ => runLCS2 env snd sup p) ctx X Y p goal region s')
    (hPr : ∀ goal : CGoalL CSet, ResAt MS (runLCS2 env snd sup p) region goal)
    (hQ : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : MS.σ), GInv (MS.g s') goal →
      LinkM MS (fun _ => runLCS2 env snd sup q) ctx X Y q goal (rid :: region) s')
    (hQr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt MS (runLCS2 env snd sup q) (rid :: region) goal)
    (hR : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : MS.σ), GInv (MS.g s') goal →
      LinkM MS (fun _ => runLCS2 env snd sup r) ctx X Y r goal (rid :: region) s')
    (hRr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt MS (runLCS2 env snd sup r) (rid :: region) goal)
    (laz : Lazy CSet) (th : Jmp) (gs : GenSf (TreapMap mugF)) (hinv : GInv gs.g (CGoalL.next laz th)) :
    SixNextOk MS ctx X Y p q r laz th region gs
      (runLCS2 env snd sup (Nomm.n6 p q r) (CGoalL.next laz th) region gs) := by
  have e : runLCS2 (S := CSet) (Map := TreapMap mugF) env snd sup (Nomm.n6 p q r) (CGoalL.next laz th) region
      = sixNextM MS env.cod (runLCS2 env snd sup p) (runLCS2 env snd sup q) (runLCS2 env snd sup r) sixTailS
          (kerfTestS snd q r) kerfS lazyShutS p q r 3 laz th region := by
    rw [← sixNextLCS_eq]; simp only [runLCS2]
  rw [e]
  exact linkM_sixNext ⟨hYk, h7, linkS_sixTail h7, sixTailS_res, kerfTestS_at h7 snd p q r hsq hsr, kerfS_at h7,
    kerfS_res, lazyShutS_at h7, lazyShutS_res, hpn, hq, hr, hP, hPr, hQ, hQr, hR, hRr⟩ 0 laz th gs hinv

end Compiler
end Formalization

#check @Formalization.Compiler.res_sixNextSimpleM
#check @Formalization.Compiler.res_sixNextForkM
#check @Formalization.Compiler.sixNext_nl
#check @Formalization.Compiler.linkM_sixNext
#check @Formalization.Compiler.kerfS_at
#check @Formalization.Compiler.kerfS_res
#check @Formalization.Compiler.lazyShutS_at
#check @Formalization.Compiler.lazyShutS_res
#check @Formalization.Compiler.kerfTestS_at
#check @Formalization.Compiler.sixNextLCS_eq
#print axioms Formalization.Compiler.linkM_sixNext
#print axioms Formalization.Compiler.sixNextLCS_eq
#check @Formalization.Compiler.linkS_sixNext
#print axioms Formalization.Compiler.linkS_sixNext
