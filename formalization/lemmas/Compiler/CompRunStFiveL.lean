import lemmas.Compiler.CompRunConsL

/-! # `%5` of `+run` stated once, under its first copy (track M15)

The case `%5` of `+run` was proved once per model (`CompRunFiveL.lean` against `runLC`, then the
copies in `CompRunRFive`, `CompRunRNFive`, `CompRunTFive`, `CompRunTNFive`, `CompRunTNGFive`,
`CompRunHintFive` and the `%5` of `CompRunTGCase`, each with its own tail `cr5_tail*`).  Track K38
had stated it on any run state (`CompRunStFive.lean`), with the head a parameter; here that
statement sits under `CompRunFiveL.lean`, so that every copy is an instance (`linkT_five`, in
`CompRunFiveL.lean` after the head's link `cr5_brL`).

Moved here unchanged (track M15) from `CompRunStFive.lean`:

* `fiveTailM`, **`linkM_fiveTail`**: the tail (`q` into the comparison block, `+past`, `p`,
  `+copy`) on any run state;
* `fiveM`, `fiveM_eq`: the case on `M` with the head `hd` a parameter;
* `FiveHeadAt`, `FiveHeadRes`: the pill link of the head at one goal, and what the head keeps;
* **`linkM_five`**: the case on any run state, the parts as `PartM`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-! ## `%5` on `M` (moved here by track M15) -/

/-- The tail of `%5` on `M`: `q` into the comparison block `o`, `+past` over `p`, `p` with the
`then` of that `+past`, `+copy`. -/
noncomputable def fiveTailM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p : Nomm) (region : List Nat) (r_p r_q o : Nat) : M.M (NextL CSet) := do
  let nexq ← rq (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region
  let nexq ← M.lift (pastL cd nexq p region)
  let nexp ← rp (CGoalL.next (Lazy.ofSure (lazyReg r_p)) nexq.th) region
  M.lift (copyL nexp nexq.laz)

/-- **The tail of `%5`, on any run state** (the proof of `cr5_tailL`, the state threaded as in
`linkM_consTail`). -/
theorem linkM_fiveTail (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (hpn : PastAt ctx cd p) (region : List Nat) (x : GenRest) (s1 : M.σ)
    (hx : M.pre s1 x) (mono goalN sup : Noun) (r_p r_q o : Nat) (hX : X x mono sup)
    (hq : LinkM M (fun _ => rq) ctx X Y q (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1)
    (hp : ∀ n2 s3 n2' g4, rq (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1 = some (n2, s3) →
      pastL cd n2 p region (M.g s3) = some (n2', g4) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next (Lazy.ofSure (lazyReg r_p)) n2'.th) region (M.up s3 g4))
    (hcp : ∀ n2 s3 n2' g4 n1 s5, rq (CGoalL.next (Lazy.ofSure (lazyReg r_q)) (jmp0 o)) region s1 = some (n2, s3) →
      pastL cd n2 p region (M.g s3) = some (n2', g4) →
      rp (CGoalL.next (Lazy.ofSure (lazyReg r_p)) n2'.th) region (M.up s3 g4) = some (n1, s5) →
      CopyH (M.g s5).re n1.laz n2'.laz) :
    ∃ x', Y x x' ∧ nock (C (A o) (C (A r_q) (C (A r_p) (crSubj mono (Nomm.n5 p q).toNoun goalN
      (listNoun A region) sup (compCore (M.g s1) x ctx))))) cr5Tail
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
    nock_open cr5Tail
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
      unfold cr5Tail cr5T2 cr5T3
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
        unfold cr5Tail cr5T2 cr5T3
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
           unfold cr5Tail cr5T2 cr5T3
           refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
           simp [nock_exec, crSubj, Nomm.toNoun, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hq1, fiveTailM,
             bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1, cr_past_arm, hpa2, hp1, hD2, cr_cp_arm, hcpy, e2, e3,
             e4, e5, cr_next_nounL, M.g_up, M.out_up])

/-- **The case `%5` on `M`**: two registers, the head `hd` (the comparison block, by the goal),
the tail. -/
noncomputable def fiveM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (hd : Nat → Nat → CGoalL CSet → M.M Nat) (p : Nomm) (goal : CGoalL CSet) (region : List Nat) :
    M.M (NextL CSet) := do
  let r_p ← M.lift re
  let r_q ← M.lift re
  let o ← hd r_p r_q goal
  fiveTailM M cd rp rq p region r_p r_q o

/-- **The pill link of the head of `%5` at one goal**: the pill's `cr5Br` (the `?-` on the goal of
lines 4148 to 4168) gives the model's block and state; the rest keeps its cache (the head calls no
`+callee-need`).  `g0` is any `Gen` at which the goal has its invariant (the `%next` head asks it
of `+collapse-lazy-atom`). -/
def FiveHeadAt (M : RunSt) (hd : Nat → Nat → CGoalL CSet → M.M Nat) (ctx : Noun) (goal : CGoalL CSet) : Prop :=
  ∀ (x : GenRest) (s : M.σ) (g0 : Gen (TreapMap mugF)), M.pre s x → GInv g0 goal →
    ∀ (mono nomm region sup : Noun) (r_p r_q : Nat),
      nock (C (A r_q) (C (A r_p) (crSubj mono nomm goal.toNoun region sup (compCore (M.g s) x ctx)))) cr5Br
        = (hd r_p r_q goal s).map fun p => C (A p.1) (genNoun (M.g p.2) (M.out p.2 x))

/-- **What the head of `%5` keeps** (a fact of the model): the counters do not go down and `drop`
stays off. -/
def FiveHeadRes (M : RunSt) (hd : Nat → Nat → CGoalL CSet → M.M Nat) (goal : CGoalL CSet) : Prop :=
  ∀ (r_p r_q : Nat) (s s' : M.σ) (o : Nat), (M.g s).drop = false → hd r_p r_q goal s = some (o, s') →
    (M.g s).re ≤ (M.g s').re ∧ (M.g s).bo ≤ (M.g s').bo ∧ (M.g s').drop = false

/-- The two `+re` of the case on `M`. -/
theorem fiveM_eq (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (hd : Nat → Nat → CGoalL CSet → M.M Nat) (p : Nomm) (goal : CGoalL CSet) (region : List Nat) (s : M.σ) :
    fiveM M cd rp rq hd p goal region s
      = (hd (M.g s).re ((M.g s).re + 1) goal >>= fun o =>
          fiveTailM M cd rp rq p region (M.g s).re ((M.g s).re + 1) o)
          (M.up s { M.g s with re := (M.g s).re + 1 + 1 }) := by
  simp only [fiveM, bind, StateT.bind, RunSt.lift_apply, re_apply, Option.map_some, Option.bind_some, M.g_up, M.up_up]
  all_goals rfl

/-- **The case `%5` of `+run` on any run state**, at a goal with the invariant where the head is
linked (`FiveHeadAt`, `FiveHeadRes`), for parts given as `PartM`: the proof of `comp_run_n5L` with
the state threaded. -/
theorem linkM_five (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (hd : Nat → Nat → CGoalL CSet → M.M Nat) (p q : Nomm) (region : List Nat)
    (P : PartM M rp ctx cd X Y p region) (Q : PartM M rq ctx cd X Y q region) (goal : CGoalL CSet)
    (hH : FiveHeadAt M hd ctx goal) (hR : FiveHeadRes M hd goal) (s : M.σ) (hinv : GInv (M.g s) goal) :
    LinkM M (fun _ => fiveM M cd rp rq hd p) ctx X Y (Nomm.n5 p q) goal region s := by
  have hpn := P.past
  have hd0 := ginv_drop hinv
  intro x mono sup hx hX
  have hre0 := comp_re' ctx x (M.g s)
  have hre1 := comp_re' ctx x { M.g s with re := (M.g s).re + 1 }
  have hbr := hH x (M.up s { M.g s with re := (M.g s).re + 1 + 1 }) (M.g s) (by rw [M.pre_up]; exact hx) hinv mono
    (Nomm.n5 p q).toNoun (listNoun A region) sup (M.g s).re ((M.g s).re + 1)
  rw [M.g_up] at hbr
  have hD1 := comp_re_at
  have hnn : (Nomm.n5 p q).toNoun = C (A 5) (C p.toNoun q.toNoun) := rfl
  show ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.n5 p q).toNoun goal.toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx)) crDol = (fiveM M cd rp rq hd p goal region s).map _
  rw [fiveM_eq, hnn, cr_disp_n5, cr5_eq]
  rw [hnn] at hbr
  cases eb : hd (M.g s).re ((M.g s).re + 1) goal (M.up s { M.g s with re := (M.g s).re + 1 + 1 }) with
  | none =>
    rw [eb] at hbr
    simp only [crSubj, compCore, Option.map_none] at hbr hre0 hre1 ⊢
    generalize goal.toNoun = GN at hbr ⊢
    generalize C (A 5) (C p.toNoun q.toNoun) = NN at hbr ⊢
    generalize comp.door = Dr at hD1 hre0 hre1 hbr ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open cr5Head
    simp [nock_exec, hre0, hre1, hD1, hbr, bind, StateT.bind, eb]
  | some r =>
    obtain ⟨o, s3⟩ := r
    rw [eb] at hbr
    obtain ⟨l1, b1, d1⟩ := hR _ _ _ _ _ (by rw [M.g_up]; exact hd0) eb
    simp only [M.g_up] at l1 b1
    have iq : GInv (M.g s3) (CGoalL.next (Lazy.ofSure (lazyReg (S := CSet) ((M.g s).re + 1))) (jmp0 o)) :=
      ginv_reg o (by omega) d1
    have lp : LInv (M.g s3).re (M.g s3).bo (Lazy.ofSure (lazyReg (S := CSet) (M.g s).re)) := linv_reg (by omega)
    have ap : (lregs (Lazy.ofSure (lazyReg (S := CSet) (M.g s).re))
        ++ lregs (Lazy.ofSure (lazyReg (S := CSet) ((M.g s).re + 1)))).Nodup := by
      simp [lregs_reg]
    obtain ⟨hx3, hX3, hY3⟩ := hYk.step s3 (s := M.up s { M.g s with re := (M.g s).re + 1 + 1 })
      (by rw [M.pre_up]; exact hx) hX (hYk.refl x)
    obtain ⟨x1, hy1, ht⟩ := linkM_fiveTail M hYk h7 hcode cd rp rq p q hpn region (M.out s3 x) s3 hx3 mono goal.toNoun
      sup (M.g s).re ((M.g s).re + 1) o hX3 (Q.link _ _ iq)
      (fun n2 s4 n2' g5 e e3 => P.link _ _ (by
        rw [M.g_up]; exact (tail_pgoal iq lp (Q.res _ _ _ _ iq e) e3).1))
      (fun n2 s4 n2' g5 n1 s6 e e3 e4 => by
        have R2 := Q.res _ _ _ _ iq e
        have R1 := P.res _ _ _ _ (by rw [M.g_up]; exact (tail_pgoal iq lp R2 e3).1) e4
        rw [M.g_up] at R1
        exact (tail_copyH iq lp ap R2 e3 R1).1)
    rw [hnn] at ht
    simp only [crSubj, compCore, Option.map_some] at hbr hre0 hre1 ht ⊢
    generalize goal.toNoun = GN at hbr ht ⊢
    generalize C (A 5) (C p.toNoun q.toNoun) = NN at hbr ht ⊢
    generalize comp.door = Dr at hD1 hre0 hre1 hbr ht ⊢
    refine ⟨x1, hYk.trans hY3 hy1, ?_⟩
    nock_open cr5Head
    simp [nock_exec, hre0, hre1, hD1, hbr, ht, bind, StateT.bind, eb]

end Compiler
end Formalization
