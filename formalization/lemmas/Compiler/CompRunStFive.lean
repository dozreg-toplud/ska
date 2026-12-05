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
  soft map. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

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
