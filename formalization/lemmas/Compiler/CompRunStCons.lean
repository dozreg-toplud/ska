import lemmas.Compiler.CompRunSt
import lemmas.Compiler.CompRunTNCons

/-! # The cons case of `+run` on any run state `M : RunSt` (track K23, first part)

The cons case reads nothing of `soft.gen`: it threads the rest to the runs of its parts.  So it is
stated ONCE on `M : RunSt` (`CompRunSt.lean`), for sub-runs that may change the state (at `MS`:
the soft map), against the model text with every `CM` step under `M.lift`.

* `consTailM`: the model of the tail of the `%next` branch, from `+split` on;
* **`linkM_consTail`**: the pill's tail (`crcNTail`) is `consTailM`, from the links of `q` and `p`
  as run functions (`LinkM M (fun _ => r)`), `+past` over both and the `+copy` hypothesis.

* `PartM`: a part as a run function `r` (link under `GInv`, result `GRes`, `+past`);
* `consNextM`, **`linkM_consNext`**: the `%next` branch, `+split` then the tail.

NOT here yet (the plan is in `reports-2026-12-04/track-K23.md`, section 7): the `%pick` branch,
the `%done` step (`crc_done_step`, then `linkM_consNext`), the case itself as a `PartM`, its
result (`res_consRNG`'s proof on `M`), and `%10`. -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

/-- The tail of the cons case for a `%next` goal on `M`: `+past` of `[%next hed ~ o]` over `q`,
`q` into `tel`, `+past` over `p`, `p` into the first `+past`'s need, `+copy`. -/
noncomputable def consTailM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm)
    (region : List Nat) (hed tel : Lazy CSet) (o : Nat) : M.M (NextL CSet) := do
  let nexh ← M.lift (pastL cd ⟨hed, jmp0 o⟩ q region)
  let nex2 ← rq (CGoalL.next tel nexh.th) region
  let nex2 ← M.lift (pastL cd nex2 p region)
  let nex1 ← rp (CGoalL.next nexh.laz nex2.th) region
  M.lift (copyL nex1 nex2.laz)

/-- **The tail of the cons case for a `%next` goal, on any run state.** -/
theorem linkM_consTail (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (hpn : PastAt ctx cd p) (hqn : PastAt ctx cd q) (region : List Nat) (x : GenRest) (s1 : M.σ)
    (hx : M.pre s1 x) (mono goalN sup : Noun) (hed tel : Lazy CSet) (o : Nat) (hX : X x mono sup)
    (hq : ∀ nexh g2, pastL cd ⟨hed, jmp0 o⟩ q region (M.g s1) = some (nexh, g2) →
      LinkM M (fun _ => rq) ctx X Y q (CGoalL.next tel nexh.th) region (M.up s1 g2))
    (hp : ∀ nexh g2 n2 s3 n2' g4, pastL cd ⟨hed, jmp0 o⟩ q region (M.g s1) = some (nexh, g2) →
      rq (CGoalL.next tel nexh.th) region (M.up s1 g2) = some (n2, s3) →
      pastL cd n2 p region (M.g s3) = some (n2', g4) →
      LinkM M (fun _ => rp) ctx X Y p (CGoalL.next nexh.laz n2'.th) region (M.up s3 g4))
    (hcp : ∀ nexh g2 n2 s3 n2' g4 n1 s5, pastL cd ⟨hed, jmp0 o⟩ q region (M.g s1) = some (nexh, g2) →
      rq (CGoalL.next tel nexh.th) region (M.up s1 g2) = some (n2, s3) →
      pastL cd n2 p region (M.g s3) = some (n2', g4) →
      rp (CGoalL.next nexh.laz n2'.th) region (M.up s3 g4) = some (n1, s5) → CopyH (M.g s5).re n1.laz n2'.laz) :
    ∃ x', Y x x' ∧ nock (C (C hed.toNoun (C tel.toNoun (A o))) (crSubj mono (Nomm.cons p q).toNoun goalN
      (listNoun A region) sup (compCore (M.g s1) x ctx))) crcNTail
      = (consTailM M cd rp rq p q region hed tel o s1).map
          fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  have hpa1 := hqn x (M.g s1) ⟨hed, jmp0 o⟩ region
  simp only [cr_next_nounL, cr_jmp0, compCore] at hpa1
  have hD1 := cr_past_at
  have hD2 := comp_cp_at
  simp only [compCore]
  cases e1 : pastL (S := CSet) (Map := TreapMap mugF) cd ⟨hed, jmp0 o⟩ q region (M.g s1) with
  | none =>
    rw [e1] at hpa1
    generalize comp.door = Dr at hpa1 hD1 hD2 ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open crcNTail
    simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
      cr_past_arm, hpa1, e1]
  | some r1 =>
    obtain ⟨nexh, g2⟩ := r1
    rw [e1] at hpa1
    simp only [Option.map_some, cr_next_nounL] at hpa1
    obtain ⟨x1, hy1, hq1⟩ := hq nexh g2 e1 x mono sup (by rw [M.pre_up]; exact hx) hX
    simp only [crSubj, compCore, cgl_next_noun, M.g_up] at hq1
    cases e2 : rq (CGoalL.next tel nexh.th) region (M.up s1 g2) with
    | none =>
      rw [e2] at hq1
      generalize comp.door = Dr at hpa1 hD1 hD2 hq1 ⊢
      refine ⟨x1, hy1, ?_⟩
      nock_open crcNTail
      simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
        cr_past_arm, hpa1, e1, hq1, e2, cgl_next_noun]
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
        generalize comp.door = Dr at hpa1 hD1 hD2 hq1 hpa2 ⊢
        refine ⟨x1, hy1, ?_⟩
        nock_open crcNTail
        simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode,
          hD1, cr_past_arm, hpa1, e1, hq1, e2, hpa2, e3, cgl_next_noun]
      | some r3 =>
        obtain ⟨n2', g4⟩ := r3
        rw [e3] at hpa2
        simp only [Option.map_some, cr_next_nounL] at hpa2
        obtain ⟨x2, hy2, hp1⟩ := hp nexh g2 n2 s3 n2' g4 e1 e2 e3 (M.out s3 x1) mono sup
          (by rw [M.pre_up]; exact hx3) hX3
        simp only [crSubj, compCore, cgl_next_noun, M.g_up] at hp1
        cases e4 : rp (CGoalL.next nexh.laz n2'.th) region (M.up s3 g4) with
        | none =>
          rw [e4] at hp1
          generalize comp.door = Dr at hpa1 hD1 hD2 hq1 hpa2 hp1 ⊢
          refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
          nock_open crcNTail
          simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode,
            hD1, cr_past_arm, hpa1, e1, hq1, e2, hpa2, e3, hp1, e4, cgl_next_noun]
        | some r4 =>
          obtain ⟨n1, s5⟩ := r4
          rw [e4] at hp1
          simp only [Option.map_some, cr_next_nounL] at hp1
          have hcpy := comp_copy_all h7 (M.out s5 x2) (M.g s5) n1 n2'.laz (hcp nexh g2 n2 s3 n2' g4 n1 s5 e1 e2 e3 e4)
          simp only [compCore, cr_next_nounL] at hcpy
          cases e5 : copyL (S := CSet) (Map := TreapMap mugF) n1 n2'.laz (M.g s5) <;>
            (rw [e5] at hcpy
             generalize comp.door = Dr at hpa1 hD1 hD2 hq1 hpa2 hp1 hcpy ⊢
             refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
             nock_open crcNTail
             simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7,
               hcode, hD1, cr_past_arm, hpa1, e1, hq1, e2, hpa2, e3, hp1, e4, hD2, cr_cp_arm, hcpy, e5, cgl_next_noun,
               cr_next_nounL, M.g_up, M.out_up])

/-- **A part on a run state**: the link of the run function `r` of `n` on every goal with the
invariant, what it returns (`GRes`), and `+past` over `n`. -/
structure PartM (M : RunSt) (r : CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun) (cd : Bell → Option Bool)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (region : List Nat) : Prop where
  link : ∀ goal s, GInv (M.g s) goal → LinkM M (fun _ => r) ctx X Y n goal region s
  res : ∀ goal s nex s', GInv (M.g s) goal → r goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex
  past : PastAt ctx cd n

/-- The `%next` branch of the cons case on `M`: `+split`, then the tail. -/
noncomputable def consNextM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (region : List Nat) (laz : Lazy CSet) (th : Jmp) : M.M (NextL CSet) := do
  let (hed, tel, o) ← M.lift (splitL ⟨laz, th⟩)
  consTailM M cd rp rq p q region hed tel o

/-- **The `%next` branch of the cons case on a lazy goal, on any run state**: `+split`
(`comp_split_all`), then `linkM_consTail`, the goals of the parts from `splitL_inv`, `pastL_inv`,
`tail_pgoal`, `tail_copyH`. -/
theorem linkM_consNext (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (region : List Nat) (P : PartM M rp ctx cd X Y p region) (Q : PartM M rq ctx cd X Y q region)
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (mono sup : Noun) (laz : Lazy CSet) (th : Jmp)
    (hinv : GInv (M.g s) (CGoalL.next laz th)) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.cons p q).toNoun (CGoalL.next laz th).toNoun (listNoun A region) sup
      (compCore (M.g s) x ctx)) crKc
      = (consNextM M cd rp rq p q region laz th s).map
          fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  have hsp := comp_split_all h7 x (M.g s) ⟨laz, th⟩ (crInvL_lok (crInvL_of_gInv hinv) 0)
  simp only [cr_next_nounL, compCore] at hsp
  have hDs := cr_split_at
  rw [crc_eq, cgl_next_noun]
  cases es : splitL (Map := TreapMap mugF) ⟨laz, th⟩ (M.g s) with
  | none =>
    rw [es] at hsp
    simp only [crSubj, compCore, Option.map_none] at hsp ⊢
    generalize comp.door = Dr at hDs hsp ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open crcHead
    simp [nock_exec, hDs, crc_split_arm, hsp, consNextM, bind, StateT.bind, RunSt.lift_apply, es]
  | some r =>
    obtain ⟨⟨hed, tel, o⟩, g1⟩ := r
    rw [es] at hsp
    obtain ⟨l1, b1, d1, ih, it, nd, -⟩ := splitL_inv hinv es
    obtain ⟨x', hy1, ht⟩ := linkM_consTail M hYk h7 hcode cd rp rq p q P.past Q.past region x (M.up s g1)
      (by rw [M.pre_up]; exact hx) mono (C (A 0x7478656e) (C laz.toNoun th.toNoun)) sup hed tel o hX
      (fun nexh g2 e1 => by
        rw [M.g_up] at e1
        obtain ⟨r2, b2, d2, i2, j2, rg2⟩ := pastL_inv ih (jmpIn_jmp0 _ _) e1
        exact Q.link _ _ (by rw [M.g_up]; exact ⟨linv_mono it (by omega) b2, d2.trans d1, j2⟩))
      (fun nexh g2 n2 s3 n2' g4 e1 e2 e3 => by
        rw [M.g_up] at e1
        obtain ⟨r2, b2, d2, i2, j2, rg2⟩ := pastL_inv ih (jmpIn_jmp0 _ _) e1
        have hq : GInv g2 (CGoalL.next tel nexh.th) := ⟨linv_mono it (by omega) b2, d2.trans d1, j2⟩
        have R2 := Q.res _ _ _ _ (by rw [M.g_up]; exact hq) e2
        rw [M.g_up] at R2
        exact P.link _ _ (by rw [M.g_up]; exact (tail_pgoal hq i2 R2 e3).1))
      (fun nexh g2 n2 s3 n2' g4 n1 s5 e1 e2 e3 e4 => by
        rw [M.g_up] at e1
        obtain ⟨r2, b2, d2, i2, j2, rg2⟩ := pastL_inv ih (jmpIn_jmp0 _ _) e1
        have hq : GInv g2 (CGoalL.next tel nexh.th) := ⟨linv_mono it (by omega) b2, d2.trans d1, j2⟩
        have R2 := Q.res _ _ _ _ (by rw [M.g_up]; exact hq) e2
        rw [M.g_up] at R2
        have R1 := P.res _ _ _ _ (by rw [M.g_up]; exact (tail_pgoal hq i2 R2 e3).1) e4
        rw [M.g_up] at R1
        exact (tail_copyH hq i2 (by rw [rg2]; exact nd) R2 e3 R1).1)
    simp only [crSubj, compCore, Option.map_some, M.g_up] at hsp ht ⊢
    generalize (Nomm.cons p q).toNoun = NN at ht ⊢
    generalize comp.door = Dr at hDs hsp ht ⊢
    refine ⟨x', hy1, ?_⟩
    nock_open crcHead
    simp [nock_exec, hDs, crc_split_arm, hsp, ht, consNextM, bind, StateT.bind, RunSt.lift_apply, es]

end Compiler
end Formalization
