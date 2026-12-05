import lemmas.Compiler.CompRunStSix
import lemmas.Compiler.CompRunSixAll
import lemmas.Compiler.CompRunSixL

/-! # `%6` under `%next` on a run state `M : RunSt` (track K42, 2026-12-05)

The case of `+run` (`desk/lib/nock-compilation.hoon`, lines 4179 to 4262, the goal `%next`), branch
by branch, each stated ONCE on `M : RunSt` (`CompRunStSix.lean` has the case under `%done` and
`%pick`).  The parts of the text that read `soft.gen` are parameters, as the tail `tl` of `sixM` is.

The simple branch (`+leap` gave `~`, the need with the bunt sure is `+none-equivalent`):
* `RunSt.lift_bind`: a lifted step followed by a continuation, at a state;
* `cr6_s01_step`: `+oo` twice, `+fork-sure`, the goals, `+id` (`cr6S0`, `cr6S1`) as a step of Nock
  to ANY continuation from `cr6S2` (`cr6s_s01_g` is the instance at a `CM` continuation);
* `sixRunsM`, `linkM_sixMid`: the two runs in the region of the fork, with `cond` read before each;
* `sixSectM`, `linkM_sixSect`: `+sect`, then `sixCondM` (`linkM_sixCond`);
* `sixNextSimpleM`, **`linkM_sixNextSimple`**: the branch from `cr6S0`;
* `sixNextSimpleCS_eq`: the soft model's `sixNextSimpleCS` is `sixNextSimpleM` at `MS` with the
  tail `sixTailS`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- A lifted step, then a continuation, at a state. -/
theorem RunSt.lift_bind (M : RunSt) {α β : Type} (n : CM (TreapMap mugF) α) (k : α → M.M β) (s : M.σ) :
    (M.lift n >>= k) s = (n (M.g s)).bind fun p => k p.1 (M.up s p.2) := by
  simp only [bind, StateT.bind, RunSt.lift_apply]
  cases n (M.g s) <;> rfl

/-! ## The simple branch -/

/-- **The goals of the branches under `%next`, as a step of Nock** (`cr6S0` and `cr6S1`, their
`%next` branches): `+oo` twice, `+fork-sure` of the goal's sure need at `there.then.goal`, the goals
`[%next [sur-i ~ ~] ~ o-i]`, `+id` and the region `[region-id region]`, then whatever `cr6S2` gives
on that subject. -/
theorem cr6_s01_step (hc : CompIn ctx) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat)
    (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (Kn : Sure CSet → Sure CSet → Gen (TreapMap mugF) → Option Noun)
    (hK : ∀ s0 s1 g3, forkSure laz.sure th.there g.bo (g.bo + 1) (ooG (ooG g)) = some ((s0, s1), g3) →
      nock (C (listNoun A (g3.id :: region)) (C (C (CGoalL.next (Lazy.ofSure s0) (jmp0 g.bo)).toNoun
          (CGoalL.next (Lazy.ofSure s1) (jmp0 (g.bo + 1))).toNoun) (C (A 0)
          (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
            (compCore (idG g3) x ctx))))) cr6S2 = Kn s0 s1 g3) :
    nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun
        (listNoun A region) sup (compCore g x ctx))) cr6S0
      = (forkSure laz.sure th.there g.bo (g.bo + 1) (ooG (ooG g))).bind fun v => Kn v.1.1 v.1.2 v.2 := by
  obtain ⟨s, fk, bd⟩ := laz
  obtain ⟨args, there⟩ := th
  have hfs := comp_fork_sure hc x (ooG (ooG g)) s there g.bo (g.bo + 1)
  have hD1 := comp_oo_at
  have hD2 := fks_at
  have hD3 := comp_id_at
  have ho1 := comp_oo' (ctx := ctx) x g
  have ho2 := comp_oo' (ctx := ctx) x (ooG g)
  rw [ooG_bo] at ho2
  rw [next_mkg_noun] at hK ⊢
  simp only [Lazy.sure] at hK ⊢
  generalize listN (fk.map forkE) = FK at hK ⊢
  generalize listN (bd.map bondE) = BD at hK ⊢
  cases ef : forkSure s there g.bo (g.bo + 1) (ooG (ooG g)) with
  | none =>
    rw [ef] at hfs
    simp only [Option.bind_none, Option.map_none]
    simp only [crSubj, compCore] at hfs ⊢
    generalize comp.door = Dr at hD1 hD2 hD3 hfs ho1 ho2 ⊢
    unfold cr6S0 cr6SA0
    simp [nock_exec, hD1, ho1, ho2, hD2, fks_arm, hfs]
  | some v =>
    obtain ⟨⟨s0, s1⟩, g3⟩ := v
    rw [ef] at hfs
    have hk := hK s0 s1 g3 ef
    have hi := comp_id' (ctx := ctx) x g3
    simp only [Option.bind_some, Option.map_some] at hfs ⊢
    rw [next_jmp0_noun, next_jmp0_noun, Lazy.toNoun_ofSure, Lazy.toNoun_ofSure] at hk
    simp only [listNoun, lazyNoun, crSubj, compCore] at hk hfs ⊢
    generalize comp.door = Dr at hD1 hD2 hD3 hfs hk ho1 ho2 hi ⊢
    unfold cr6S0 cr6SA0 cr6S1 cr6SA1
    simp [nock_exec, hD1, ho1, ho2, hD2, fks_arm, hfs, hD3, hi, hk]

/-- The two runs of the branches of a `%6` under `%next`, `cond.gen` read before each, then a
continuation `K` (`+sect` and the rest: it differs between the simple branch and the fork branch). -/
noncomputable def sixRunsM (M : RunSt) (rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (K : TreapMap mugF (Nat × List Nat) → TreapMap mugF (Nat × List Nat) → NextL CSet → NextL CSet →
      M.M (NextL CSet)) (goal0 goal1 : CGoalL CSet) (rb : List Nat) : M.M (NextL CSet) := do
  let condBefore ← M.lift getCond
  let nex1 ← rr goal1 rb
  let condBetween ← M.lift getCond
  let nex0 ← rq goal0 rb
  K condBefore condBetween nex0 nex1

/-- **The two runs of the simple branch** (`cr6S2` to `cr6S5`), on any run state: `cond-before`, the
run of `r` for `goal-1` in `region-branch`, `cond-between`, the run of `q` for `goal-0`, then a
continuation `K` from `cr6S6` on (`cr6s_mid` with the state threaded). -/
theorem linkM_sixMid (M : RunSt) (hYk : YOkM M X Y) (rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q r : Nomm) (rb : List Nat) (goal0 goal1 : CGoalL CSet) (x : GenRest) (s : M.σ) (hx : M.pre s x)
    (mono goalN regionN sup LEP : Noun) (hX : X x mono sup)
    (K : TreapMap mugF (Nat × List Nat) → TreapMap mugF (Nat × List Nat) → NextL CSet → NextL CSet →
      M.M (NextL CSet))
    (hr : LinkM M (fun _ => rr) ctx X Y r goal1 rb (M.up s (M.g s)))
    (hq : ∀ nex1 s1, rr goal1 rb (M.up s (M.g s)) = some (nex1, s1) →
      LinkM M (fun _ => rq) ctx X Y q goal0 rb (M.up s1 (M.g s1)))
    (hK : ∀ nex1 s1 nex0 s2, rr goal1 rb (M.up s (M.g s)) = some (nex1, s1) →
      rq goal0 rb (M.up s1 (M.g s1)) = some (nex0, s2) →
      ∀ x2, M.pre s2 x2 → X x2 mono sup → ∃ x', Y x2 x' ∧
        nock (C nex0.goal.toNoun (C (condN (M.g s1)) (C nex1.goal.toNoun (C (condN (M.g s)) (C (listNoun A rb)
          (C (C goal0.toNoun goal1.toNoun) (C LEP
            (crSubj mono (Nomm.n6 p q r).toNoun goalN regionN sup (compCore (M.g s2) x2 ctx))))))))) cr6S6
          = (K (M.g s).cond (M.g s1).cond nex0 nex1 s2).map
              fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))) :
    ∃ x', Y x x' ∧ nock (C (listNoun A rb) (C (C goal0.toNoun goal1.toNoun) (C LEP
      (crSubj mono (Nomm.n6 p q r).toNoun goalN regionN sup (compCore (M.g s) x ctx))))) cr6S2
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
    unfold cr6S2 cr6S3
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
      unfold cr6S2 cr6S3 cr6S4 cr6S5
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
      unfold cr6S2 cr6S3 cr6S4 cr6S5
      simp [nock_exec, crSubj, compCore, Nomm.toNoun, cr_bat_dol, hr1, hq1, hk, genNoun, bind, StateT.bind, e1, e2,
        RunSt.lift_apply, getCond]

/-- The simple branch from the two runs on: `+sect`, then `sixCondM`. -/
noncomputable def sixSectM (M : RunSt) (cd : Bell → Option Bool) (rp : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (p : Nomm) (region rb : List Nat) (o0 o1 : Nat)
    (cb cbw : TreapMap mugF (Nat × List Nat)) (nex0 nex1 : NextL CSet) : M.M (NextL CSet) := do
  let (lazy, yes, nuh) ← M.lift (sect nex0 nex1 o0 o1 rb cb cbw)
  sixCondM M cd rp tl p region lazy yes nuh

/-- **The `%next` branch of `cr6S6`, then `cr6S7`**, on any run state: the asserts that both branch
goals are `%next`, `+sect`, and the rest from `+past-fork` on (`cr6s_lyn_n` with the state
threaded; `linkM_sixCond`). -/
theorem linkM_sixSect (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp : CGoalL CSet → List Nat → M.M (NextL CSet)) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet))
    (hT : SixTailAt M tl ctx) (p q r : Nomm) (region rb : List Nat) (hpn : PastForkAt ctx cd p)
    (hP : ∀ (yes nuh : Nat) (s' : M.σ), (M.g s').drop = false →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s')
    (hR : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh)))
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (hd : (M.g s).drop = false)
    (nex0 nex1 : NextL CSet) (h0 : LAll (LNB (M.g s).re) nex0.laz) (h1 : LAll (LNB (M.g s).re) nex1.laz)
    (l0 l1 : Lazy CSet) (o0 o1 : Nat) (cb cbw : TreapMap mugF (Nat × List Nat))
    (mono grest sup LEP : Noun) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C nex0.goal.toNoun (C (HoonMap.toNoun condValNoun cbw) (C nex1.goal.toNoun
      (C (HoonMap.toNoun condValNoun cb) (C (listNoun A rb)
      (C (C (CGoalL.next l0 (jmp0 o0)).toNoun (CGoalL.next l1 (jmp0 o1)).toNoun) (C LEP
      (crSubj mono (Nomm.n6 p q r).toNoun (C (A 0x7478656e) grest) (listNoun A region) sup
        (compCore (M.g s) x ctx))))))))) cr6S6
      = (sixSectM M cd rp tl p region rb o0 o1 cb cbw nex0 nex1 s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hs := comp_sect (x := x) hc nex0 nex1 o0 o1 rb cb cbw (M.g s)
  have hD := sect_at
  simp only [scSmp] at hs
  unfold sixSectM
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
    unfold cr6S6 cr6SA6
    simp [nock_exec, hD, sect_arm, hs]
  | some v =>
    obtain ⟨⟨lazy, yes, nuh⟩, g'⟩ := v
    rw [e] at hs
    simp only [Option.map_some, Option.bind_some] at hs ⊢
    have hl := sect_lazy e
    obtain ⟨kr, -, kd⟩ := (km_sect nex0 nex1 o0 o1 rb cb cbw).keep _ _ _ e
    subst hl
    have hlz : ∀ y ∈ lregs (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] : Lazy CSet),
        y < (M.g (M.up s g')).re := by
      intro y hy
      rw [M.g_up]
      simp only [lregs, fregs, bregs, flattenNeed, Sure.bunt, List.nil_append, List.append_nil,
        List.mem_append] at hy
      rcases hy with hy | hy
      · exact Nat.lt_of_lt_of_le (lnb_regs h0 y hy) kr
      · exact Nat.lt_of_lt_of_le (lnb_regs h1 y hy) kr
    have hlok : LAll CrLok (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] : Lazy CSet) :=
      ⟨fun y hy => by simp [Sure.bunt] at hy; exact absurd hy (HoonSet.mem_empty y),
        ⟨by rw [walkP_irrel]; exact lall_mono (fun _ h => h.1) h0,
         by rw [walkP_irrel]; exact lall_mono (fun _ h => h.1) h1, trivial⟩, trivial⟩
    obtain ⟨x', hy', hpm⟩ := linkM_sixCond M hYk h7 cd rp tl hT p q r region hpn yes nuh (hP yes nuh) hR x
      (M.up s g') (by rw [M.pre_up]; exact hx) (by rw [M.g_up]; exact kd.trans hd) _ hlz hlok mono
      (C (A 0x7478656e) grest) sup nex0.goal.toNoun (HoonMap.toNoun condValNoun cbw)
      nex1.goal.toNoun (HoonMap.toNoun condValNoun cb) (listNoun A rb)
      (C (CGoalL.next l0 (jmp0 o0)).toNoun (CGoalL.next l1 (jmp0 o1)).toNoun) LEP hX
    rw [next_jmp0_noun, next_jmp0_noun] at hpm ⊢
    simp only [crSubj, compCore, M.g_up] at hs hpm ⊢
    generalize nex0.goal.toNoun = N0 at hs hpm ⊢
    generalize nex1.goal.toNoun = N1 at hs hpm ⊢
    generalize (Lazy.mk Sure.bunt [((yes, nex0.laz), (nuh, nex1.laz))] [] : Lazy CSet).toNoun = LZ at hs hpm ⊢
    generalize comp.door = Dr at hs hD hpm ⊢
    refine ⟨x', hy', ?_⟩
    unfold cr6S6 cr6SA6
    simp [nock_exec, hD, sect_arm, hs, hpm]

/-- **The simple branch of `%6` under `%next` on `M`** (`sixNextSimpleCS` at `MS`): the forks and
bonds of the goal ask nothing, so the branches are compiled against `+fork-sure` of its sure need. -/
noncomputable def sixNextSimpleM (M : RunSt) (cd : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet))
    (tl : NextL CSet → Lazy CSet → M.M (NextL CSet)) (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    M.M (NextL CSet) := do
  let o0 ← M.lift oo
  let o1 ← M.lift oo
  let (s0, s1) ← M.lift (forkSure laz.sure th.there o0 o1)
  let rid ← M.lift idM
  sixRunsM M rq rr (sixSectM M cd rp tl p region (rid :: region) o0 o1)
    (CGoalL.next (Lazy.ofSure s0) (jmp0 o0)) (CGoalL.next (Lazy.ofSure s1) (jmp0 o1)) (rid :: region)

/-- **The simple branch of `%6` under `%next`, on any run state** (from `cr6S0`, `lep` pushed):
`comp_run_n6_ne` after its head, with the state threaded.  The branches are asked at the goals
`[%next [sur ~ ~] ~ o]` in the regions `rid :: region`, the test at the `%pick` goals. -/
theorem linkM_sixNextSimple (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (cd : Bell → Option Bool)
    (rp rq rr : CGoalL CSet → List Nat → M.M (NextL CSet)) (tl : NextL CSet → Lazy CSet → M.M (NextL CSet))
    (hT : SixTailAt M tl ctx) (p q r : Nomm) (region : List Nat) (hpn : PastForkAt ctx cd p)
    (hP : ∀ (yes nuh : Nat) (s' : M.σ), (M.g s').drop = false →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.pick (jmp0 yes) (jmp0 nuh)) region s')
    (hPr : ∀ yes nuh, ResAt M rp region (CGoalL.pick (jmp0 yes) (jmp0 nuh)))
    (hQ : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal →
      LinkM M (fun _ => rq) ctx X Y q goal (rid :: region) s')
    (hQr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rq (rid :: region) goal)
    (hR : ∀ (rid : Nat) (goal : CGoalL CSet) (s' : M.σ), GInv (M.g s') goal →
      LinkM M (fun _ => rr) ctx X Y r goal (rid :: region) s')
    (hRr : ∀ (rid : Nat) (goal : CGoalL CSet), ResAt M rr (rid :: region) goal)
    (laz : Lazy CSet) (th : Jmp) (s : M.σ) (hinv : GInv (M.g s) (CGoalL.next laz th))
    (x : GenRest) (mono sup : Noun) (hx : M.pre s x) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun
        (listNoun A region) sup (compCore (M.g s) x ctx))) cr6S0
      = (sixNextSimpleM M cd rp rq rr tl p laz th region s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hd : (M.g s).drop = false := ginv_drop hinv
  have hl0 : CrLok laz.sure := (ginv_sureOnly hinv).1.1.1.1
  rw [cr6_s01_step hc p q r laz th region x (M.g s) mono sup _ (fun _ _ _ _ => rfl)]
  unfold sixNextSimpleM
  cases ef : forkSure laz.sure th.there (M.g s).bo ((M.g s).bo + 1) (ooG (ooG (M.g s))) with
  | none =>
    refine ⟨x, hYk.refl x, ?_⟩
    simp only [RunSt.lift_bind, oo_ap, Option.bind_some, M.g_up, M.up_up, ooG_bo, ef, Option.bind_none,
      Option.map_none]
  | some v =>
    obtain ⟨⟨s0, s1⟩, g3⟩ := v
    simp only [RunSt.lift_bind, oo_ap, Option.bind_some, M.g_up, M.up_up, ooG_bo, ef, idM_ap]
    obtain ⟨-, -, d3, lk0, lk1, D0, D1, -, fr⟩ := forkSure_inv ef
    have dI : (idG g3).drop = false := d3.trans hd
    have gi1 : GInv (idG g3) (CGoalL.next (Lazy.ofSure s1) (jmp0 ((M.g s).bo + 1))) :=
      ginv_ofSure (fun y hy => hl0 y (lk1 ▸ hy)) (fun y hy => (fr y (Or.inr hy)).2) D1 dI
    have gi0 : GInv (idG g3) (CGoalL.next (Lazy.ofSure s0) (jmp0 (M.g s).bo)) :=
      ginv_ofSure (fun y hy => hl0 y (lk0 ▸ hy)) (fun y hy => (fr y (Or.inl hy)).2) D0 dI
    have key := linkM_sixMid M hYk rq rr p q r (g3.id :: region) (CGoalL.next (Lazy.ofSure s0) (jmp0 (M.g s).bo))
      (CGoalL.next (Lazy.ofSure s1) (jmp0 ((M.g s).bo + 1))) x (M.up s (idG g3)) (by rw [M.pre_up]; exact hx) mono
      (CGoalL.next laz th).toNoun (listNoun A region) sup (A 0) hX
      (sixSectM M cd rp tl p region (g3.id :: region) (M.g s).bo ((M.g s).bo + 1))
      (hR g3.id _ _ (by simp only [M.g_up]; exact gi1))
      (fun nex1 sA e1 => hQ g3.id _ _ (by
        have hres := hRr g3.id _ _ nex1 sA (by simp only [M.g_up]; exact gi1) e1
        simp only [M.g_up] at hres ⊢
        obtain ⟨l1, b1, gi1', -⟩ := hres
        exact ginv_mono gi0 l1 b1 ((ginv_drop gi1').trans dI.symm)))
      (fun nex1 sA nex0 sB e1 e2 x2 hx2 hX2 => by
        have hres := hRr g3.id _ _ nex1 sA (by simp only [M.g_up]; exact gi1) e1
        simp only [M.g_up] at hres
        obtain ⟨l1, b1, gi1', -⟩ := hres
        have hi0 := ginv_mono gi0 l1 b1 ((ginv_drop gi1').trans dI.symm)
        have hres2 := hQr g3.id _ _ nex0 sB (by simp only [M.g_up]; exact hi0) e2
        simp only [M.g_up] at hres2
        obtain ⟨l2, -, gi2, -⟩ := hres2
        simp only [M.g_up]
        exact linkM_sixSect M hYk h7 cd rp tl hT p q r region (g3.id :: region) hpn hP hPr x2 sB hx2
          (ginv_drop gi2) nex0 nex1 gi2.1.1 (lnb_mono l2 0 gi1'.1.1) (Lazy.ofSure s0) (Lazy.ofSure s1) (M.g s).bo
          ((M.g s).bo + 1) (idG g3).cond (M.g sA).cond mono (C laz.toNoun th.toNoun) sup (A 0) hX2)
    simp only [M.g_up, M.up_up] at key
    exact key

/-- **The simple branch of the soft model is `sixNextSimpleM` at `MS`** with the tail `sixTailS`. -/
theorem sixNextSimpleCS_eq (cod : Bell → Option Bool) (rp rq rr : CGoalL CSet → List Nat → CMS (TreapMap mugF) (NextL CSet))
    (p : Nomm) (laz : Lazy CSet) (th : Jmp) (region : List Nat) :
    sixNextSimpleCS cod rp rq rr p laz th region = sixNextSimpleM MS cod rp rq rr sixTailS p laz th region := rfl

/-! ## The head on the way to `+kerf` or to the fork branch -/

/-- **The head of `%6` when `+leap` gave `~` and the need with the bunt sure is not
`+none-equivalent`**, at ANY answer `b` of the test of `+kerf` (`cr6TK`: at a soft map it reads
`soft.gen`): `cr6K0` runs when it holds, `cr6F0` when it fails, `lep` pushed.  (`cr6k_head` and
`cr6f_head` are this at `kerfTest` and a rest with no soft key.) -/
theorem cr6_head_kf (h7 : slot? 7 ctx = some compK) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (g : Gen (TreapMap mugF)) (mono sup : Noun)
    (hLp : nock (C lp6Bat (C (C laz.toNoun (C q.toNoun r.toNoun)) (compCore g x ctx))) lp6Bat = some (A 0))
    (hne : Lazy.noneEquivalentL (Lazy.mk Sure.bunt laz.fork laz.bond) = false) (b : Bool)
    (htk : nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx))) cr6TK = some (loob b)) :
    nock (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore g x ctx)) crDol
      = nock (C (A 0) (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
          (compCore g x ctx))) (if b then cr6K0 else cr6F0) := by
  have hD := lp6_at
  obtain ⟨s, fk, bd⟩ := laz
  have hn := ne_all (Lazy.mk Sure.bunt fk bd)
  simp only [Lazy.fork, Lazy.bond] at hne
  rw [hne] at hn
  simp only [CGoalL.toNoun, lazy_toNoun_mk] at hn hLp htk ⊢
  simp only [Sure.toNoun, Sure.bunt, Need.toNoun, Tag.none, HoonSet.toNoun_empty] at hn
  rw [Nomm.toNoun, cr_disp_n6, cr6_eq]
  simp only [crSubj, compCore, Nomm.toNoun] at hLp htk ⊢
  generalize comp.door = Dr at hD hLp htk ⊢
  generalize s.toNoun = SN at hLp htk ⊢
  cases b
  · unfold cr6Head cr6NoLep cr6Lep cr6T2 cr6KF
    simp [nock_exec, hD, lp6_arm, hLp, h7, compK_ne, ne_arm, hn, htk, loob]
  · unfold cr6Head cr6NoLep cr6Lep cr6T2 cr6KF
    simp [nock_exec, hD, lp6_arm, hLp, h7, compK_ne, ne_arm, hn, htk, loob]

/-! ## The `+kerf` branch -/

/-- **The link of `+kerf`** for a model `kf` on `M` (`comp_kerf_all` at `MT`, `comp_kerfS` at `MS`). -/
def KerfAt (M : RunSt) (kf : NextL CSet → M.M (Nat × Nat)) (ctx : Noun) : Prop :=
  ∀ (x : GenRest) (s : M.σ) (n : NextL CSet), M.pre s x → LAll CrLok n.laz →
    nock (C kerfBat (C (C (A 0x7478656e) (C n.laz.toNoun n.th.toNoun)) (compCore (M.g s) x ctx))) kerfBat
      = (kf n s).map fun p => C (C (A p.1.1) (A p.1.2)) (genNoun (M.g p.2) (M.out p.2 x))

/-- **The `+kerf` branch** (`cr6K0`, `cr6K1`), on any run state: `+kerf` of the goal, the state put
back, then `$` again on the goal `[%next (lazy-from-need this+pro) ~ out]`, given the link of that
run (`cr6k_eq` with the state threaded; `R` is the case itself with less fuel). -/
theorem linkM_sixKerf (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK)
    (kf : NextL CSet → M.M (Nat × Nat)) (hKf : KerfAt M kf ctx) (p q r : Nomm) (laz : Lazy CSet) (th : Jmp)
    (region : List Nat) (x : GenRest) (s : M.σ) (hx : M.pre s x) (mono sup LEP : Noun) (hX : X x mono sup)
    (hl : LAll CrLok laz) (R : Lazy CSet → Jmp → M.M (NextL CSet))
    (hK : ∀ out pro s', kf ⟨laz, th⟩ s = some ((out, pro), s') → ∀ x1, M.pre s' x1 → X x1 mono sup →
      ∃ x', Y x1 x' ∧ nock (crSubj mono (Nomm.n6 p q r).toNoun
        (CGoalL.next (Lazy.ofSure (⟨Need.this pro, HoonSet.empty⟩ : Sure CSet)) (jmp0 out)).toNoun
          (listNoun A region) sup (compCore (M.g s') x1 ctx)) crDol
      = (R (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) s').map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))) :
    ∃ x', Y x x' ∧ nock (C LEP (crSubj mono (Nomm.n6 p q r).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx))) cr6K0
      = ((do let (out, pro) ← kf ⟨laz, th⟩
             R (Lazy.ofSure ⟨Need.this pro, HoonSet.empty⟩) (jmp0 out) : M.M (NextL CSet)) s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨hc, hl', hm⟩ := comp_ctx_pill ctx h7
  have h15 := cr_ctx15 h7
  have hkf := hKf x s ⟨laz, th⟩ hx hl
  have hD := comp_kerf_at
  simp only [compCore] at hkf
  cases ek : kf ⟨laz, th⟩ s with
  | none =>
    rw [ek] at hkf
    refine ⟨x, hYk.refl x, ?_⟩
    simp only [crSubj, compCore, CGoalL.toNoun, Option.map_none] at hkf ⊢
    generalize comp.door = Dr at hD hkf ⊢
    unfold cr6K0
    simp [nock_exec, hD, comp_kerf_arm, hkf, bind, StateT.bind, ek]
  | some v =>
    obtain ⟨⟨out, pro⟩, s'⟩ := v
    rw [ek] at hkf
    obtain ⟨hx1, hX1, hY1⟩ := hYk.step s' hx hX (hYk.refl x)
    obtain ⟨x', hy', hr⟩ := hK out pro s' ek (M.out s' x) hx1 hX1
    rw [goalK_noun] at hr
    simp only [Option.map_some] at hkf
    simp only [crSubj, compCore, CGoalL.toNoun] at hkf hr ⊢
    generalize comp.door = Dr at hD hkf hr ⊢
    refine ⟨x', hYk.trans hY1 hy', ?_⟩
    unfold cr6K0 cr6K1
    simp [nock_exec, hD, comp_kerf_arm, hkf, h15, ct_lfn_at, ct_lfn_arm, ct_lfn_gate, cr_bat_dol, hr, bind,
      StateT.bind, ek]

/-! ## The branch after `+leap` -/

/-- **The branch after `+leap`** (`cr6L0` ... `cr6L3`), on any run state: `$` on the goal
`gol.u.lep` (given its link, a model `R` of that run: the case itself with less fuel), the state
put back, then the loop of `+copy` over `bys` (`cr6l_loop`, a step on the `Gen` alone), given the
side conditions of the copies after every result of `R` (`cr6l_eq` with the state threaded). -/
theorem linkM_sixLeap (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) (x : GenRest) (s : M.σ)
    (mono nomm goal region sup GR : Noun) (bys : List (Lazy CSet)) (R : M.M (NextL CSet))
    (hRe : ∃ x1, Y x x1 ∧ nock (crSubj mono nomm GR region sup (compCore (M.g s) x ctx)) crDol
      = (R s).map fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x1)))
    (hC : ∀ nex s', R s = some (nex, s') → CopyChain (M.g s') nex bys) :
    ∃ x', Y x x' ∧ nock (C (C (A 0) (C GR (listN (bys.map Lazy.toNoun))))
        (crSubj mono nomm goal region sup (compCore (M.g s) x ctx))) cr6L0
      = ((do let nex ← R; M.lift (copyAll nex bys) : M.M (NextL CSet)) s).map
          fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x')) := by
  obtain ⟨x1, hy1, hRe⟩ := hRe
  refine ⟨x1, hy1, ?_⟩
  cases eR : R s with
  | none =>
    rw [eR] at hRe
    simp only [crSubj, compCore, Option.map_none] at hRe ⊢
    generalize comp.door = Dr at hRe ⊢
    unfold cr6L0
    simp [nock_exec, cr_bat_dol, hRe, bind, StateT.bind, eR]
  | some v =>
    obtain ⟨nex, s'⟩ := v
    rw [eR] at hRe
    have hl := cr6l_loop h7 (M.out s' x1) mono nomm goal region sup (C (A 0) (C GR (listN (bys.map Lazy.toNoun))))
      bys nex (M.g s') (hC nex s' eR)
    simp only [Option.map_some] at hRe
    simp only [crSubj, compCore] at hRe hl ⊢
    generalize comp.door = Dr at hRe hl ⊢
    generalize listN (bys.map Lazy.toNoun) = BN at hl ⊢
    unfold cr6L0 cr6L1 cr6L2 cr6L3
    rw [cr6la2_eq]
    cases ec : copyAll nex bys (M.g s') with
    | none =>
      rw [ec] at hl
      simp [nock_exec, cr_bat_dol, hRe, hl, bind, StateT.bind, eR, RunSt.lift_apply, ec]
    | some w =>
      rw [ec] at hl
      simp [nock_exec, cr_bat_dol, hRe, hl, bind, StateT.bind, eR, RunSt.lift_apply, ec, M.g_up, M.out_up]

end Compiler
end Formalization

#check @Formalization.Compiler.RunSt.lift_bind
#check @Formalization.Compiler.cr6_s01_step
#check @Formalization.Compiler.linkM_sixMid
#check @Formalization.Compiler.linkM_sixSect
#check @Formalization.Compiler.linkM_sixNextSimple
#check @Formalization.Compiler.sixNextSimpleCS_eq
#print axioms Formalization.Compiler.linkM_sixNextSimple
#check @Formalization.Compiler.cr6_head_kf
#check @Formalization.Compiler.linkM_sixKerf
#check @Formalization.Compiler.linkM_sixLeap
#print axioms Formalization.Compiler.linkM_sixKerf
#print axioms Formalization.Compiler.linkM_sixLeap
