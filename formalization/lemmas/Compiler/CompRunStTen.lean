import lemmas.Compiler.CompRunResAll

/-! # The run link on a run state, and the cons and `%10` of `+run` stated once (track M15)

The cons and `%10` of `+run` were proved once per model (`CompRunConsL.lean`, `CompRunTenL.lean`
against `runLC`, then the copies `CompRunR*`, `CompRunRN*`, `CompRunT*`, `CompRunTN*`,
`CompRunTNG*`, `CompRunHint*` and the parts of `CompRunTGCase`, each with its own proof).  Here each
is stated ONCE, on any run state `M : RunSt` (`CompRunStDef.lean`), and every copy is an instance
of `linkT_cons` / `linkT_ten` (the model in `CM`, `MT`) under its own model equation.  This file
sits under `CompRunLeafL.lean` (`CompRunStLeaf.lean`) and `CompRunConsL.lean`, so the first copies are
instances too.

Moved here unchanged (track M15) from `CompRunSt.lean` (`LinkM`, `linkM_congr`, `YOkM`,
`YOkM.step`), `CompRunStCons.lean` (`consTailM`, `PartM`, `linkM_consTail`, `consNextM`,
`linkM_consNext`, `consPickM`, `linkM_consPick`, `consM`, `consM_done`, `linkM_cons`,
`linkM_tenTail`, `tenM`, `linkM_ten`), `CompRunConsL.lean` (`cr_next_nounL`, `cgl_next_noun`) and
`CompRunDirectMonoB.lean` (`PastAt`):

* `PastAt`: `+past` over `n` is `pastL cod`;
* `LinkM`: the run link against a model with the state `M`; `linkM_congr`;
* `YOkM`: what the threading asks of `X` and `Y`; `YOkM.step`;
* `PartM`: a part as a run function (link under `GInv`, result `GRes`, `+past`);
* `consTailM`: the model tail shared by cons and `%10`; **`linkM_consTail`**;
* `consNextM`, **`linkM_consNext`**: `+split`, then the tail;
* `consPickM`, **`linkM_consPick`**: the `%pick` branch;
* `consM`, `consM_done`, **`linkM_cons`**: the cons on every goal with `GInv` (under `%done` the
  `=>` step `crc_done_step`, then the `%next` branch);
* `tenM`, **`linkM_tenTail`**, **`linkM_ten`**: `%10` at an axis not `0` on any run state.

New (track M15), for the models in `CM`:

* `PartM.ofT`: a part of a model in `CM` from its link, result and `+past`;
* `yOkM_eq`: the threading at `Y = (· = ·)` asks nothing;
* **`linkT_cons`**, **`linkT_ten`**: the case against any `R` in `CM` whose case is `consM MT cd`
  / `tenM MT cd` of its runs of the parts (the model equation is the only hypothesis on `R`). -/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {ctx : Noun} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}

theorem cr_next_nounL (n : NextL CSet) : n.goal.toNoun = C (A 0x7478656e) (C n.laz.toNoun n.th.toNoun) := rfl

theorem cgl_next_noun (laz : Lazy CSet) (th : Jmp) :
    (CGoalL.next laz th).toNoun = C (A 0x7478656e) (C laz.toNoun th.toNoun) := rfl

/-- A bind that succeeds, at a state (moved here from `CompRunStCons.lean` by track M19). -/
theorem RunSt.bind_some {M : RunSt} {α β : Type} {m : M.M α} {f : α → M.M β} {s : M.σ} {r : β × M.σ}
    (h : (m >>= f) s = some r) : ∃ a s', m s = some (a, s') ∧ f a s' = some r := by
  obtain ⟨⟨a, s'⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s', h1, h2⟩

/-- A lifted step that succeeds, on the `Gen`s of its two states. -/
theorem RunSt.lift_some {M : RunSt} {α : Type} {n : CM (TreapMap mugF) α} {s s' : M.σ} {a : α}
    (h : M.lift n s = some (a, s')) : n (M.g s) = some (a, M.g s') := by
  rw [RunSt.lift_apply] at h
  obtain ⟨⟨a', g⟩, e2, e3⟩ := Option.map_eq_some_iff.1 h
  cases e3
  rw [M.g_up]
  exact e2

/-- **`+past` over `n` is `pastL cod`.** -/
def PastAt (ctx : Noun) (cod : Bell → Option Bool) (n : Nomm) : Prop :=
  ∀ (x : GenRest) (g : Gen (TreapMap mugF)) (nex : NextL CSet) (region : List Nat),
    nock (C paBat (C (C nex.goal.toNoun (C n.toNoun (listNoun A region))) (compCore g x ctx))) paBat
      = (pastL cod nex n region g).map fun p => C p.1.goal.toNoun (genNoun p.2 x)

/-- **The run link against a model with the state `M`.** -/
def LinkM (M : RunSt) (R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (goal : CGoalL CSet)
    (region : List Nat) (s : M.σ) : Prop :=
  ∀ (x : GenRest) (mono sup : Noun), M.pre s x → X x mono sup → ∃ x', Y x x' ∧
    nock (crSubj mono n.toNoun goal.toNoun (listNoun A region) sup (compCore (M.g s) x ctx)) crDol
      = (R n goal region s).map fun p => C p.1.goal.toNoun (genNoun (M.g p.2) (M.out p.2 x'))

/-- The link depends on the model only at its state. -/
theorem linkM_congr {M : RunSt} {ctx : Noun} {R R' : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} {n : Nomm} {goal : CGoalL CSet}
    {region : List Nat} {s : M.σ} (he : R n goal region s = R' n goal region s)
    (h : LinkM M R ctx X Y n goal region s) : LinkM M R' ctx X Y n goal region s := by
  intro x mono sup hs hX
  obtain ⟨x', hy, hr⟩ := h x mono sup hs hX
  exact ⟨x', hy, by rw [hr, he]⟩

/-- **What the threading asks of `X` and `Y` at the state `M`**: `YOk` at `MT`, `YOkS` at `MS`. -/
structure YOkM (M : RunSt) (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) : Prop where
  refl : ∀ x, Y x x
  trans : ∀ {x y z : GenRest}, Y x y → Y y z → Y x z
  pres : ∀ {x y : GenRest} {mono sup : Noun}, X x mono sup → Y x y → X y mono sup
  keep : ∀ {s : M.σ} {x y : GenRest} (s' : M.σ), M.pre s x → Y x y → M.pre s' (M.out s' y)
  outY : ∀ {x y : GenRest} (s : M.σ), Y x y → Y x (M.out s y)
  outX : ∀ {x : GenRest} {mono sup : Noun} (s : M.σ), X x mono sup → X (M.out s x) mono sup

/-- After a sub-run that left the state `s'` and the rest `y`: the rest the next step starts from
is `M.out s' y`, which `pre` and `X` admit and `Y` relates to the start. -/
theorem YOkM.step {M : RunSt} {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop} (h : YOkM M X Y)
    {s : M.σ} {x y : GenRest} {mono sup : Noun} (s' : M.σ) (hx : M.pre s x) (hX : X x mono sup) (hy : Y x y) :
    M.pre s' (M.out s' y) ∧ X (M.out s' y) mono sup ∧ Y x (M.out s' y) :=
  ⟨h.keep s' hx hy, h.outX s' (h.pres hX hy), h.outY s' hy⟩

/-- **A part on a run state**: the link of the run function `r` of `n` on every goal with the
invariant, what it returns (`GRes`), and `+past` over `n`. -/
structure PartM (M : RunSt) (r : CGoalL CSet → List Nat → M.M (NextL CSet)) (ctx : Noun) (cd : Bell → Option Bool)
    (X : GenRest → Noun → Noun → Prop) (Y : GenRest → GenRest → Prop) (n : Nomm) (region : List Nat) : Prop where
  link : ∀ goal s, GInv (M.g s) goal → LinkM M (fun _ => r) ctx X Y n goal region s
  res : ∀ goal s nex s', GInv (M.g s) goal → r goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex
  past : PastAt ctx cd n

/-- What the run function of a part returns from a goal with the invariant (`PartM.res`; moved here from
`CompRunStCons.lean` by track M19). -/
def ResM (M : RunSt) (r : CGoalL CSet → List Nat → M.M (NextL CSet)) (region : List Nat) : Prop :=
  ∀ goal s nex s', GInv (M.g s) goal → r goal region s = some (nex, s') → GRes (M.g s) goal (M.g s') nex

/-- The tail of the cons case for a `%next` goal on `M`: `+past` of `[%next hed ~ o]` over `q`,
`q` into `tel`, `+past` over `p`, `p` into the first `+past`'s need, `+copy`. -/
noncomputable def consTailM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet)) (p q : Nomm)
    (region : List Nat) (hed tel : Lazy CSet) (o : Nat) : M.M (NextL CSet) := do
  let nexh ← M.lift (pastL cd ⟨hed, jmp0 o⟩ q region)
  let nex2 ← rq (CGoalL.next tel nexh.th) region
  let nex2 ← M.lift (pastL cd nex2 p region)
  let nex1 ← rp (CGoalL.next nexh.laz nex2.th) region
  M.lift (copyL nex1 nex2.laz)

/-! ## The cons case on `M` (moved here from `CompRunStCons.lean` by track M15) -/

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

/-- The `%pick` branch of the cons case on `M`: the `[%bom ~]` block `o`, `q` for
`[%next *need-lazy ~ o]`, `+past` over `p`, `p` for `[%next *need-lazy then]`, `+copy`. -/
noncomputable def consPickM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (region : List Nat) : M.M (NextL CSet) := do
  let o ← M.lift (emit ⟨[], [], Termin.bom Option.none⟩)
  let nex2 ← rq (CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 o)) region
  let nex2 ← M.lift (pastL cd nex2 p region)
  let nex1 ← rp (CGoalL.next (Lazy.ofSure Sure.bunt) nex2.th) region
  M.lift (copyL nex1 nex2.laz)

/-- **The `%pick` branch of the cons case, on any run state.** -/
theorem linkM_consPick (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (region : List Nat) (P : PartM M rp ctx cd X Y p region) (Q : PartM M rq ctx cd X Y q region)
    (x : GenRest) (s : M.σ) (hx : M.pre s x) (mono goalN sup : Noun) (hd : (M.g s).drop = false) (hX : X x mono sup) :
    ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.cons p q).toNoun goalN (listNoun A region) sup (compCore (M.g s) x ctx)) crcPick
      = (consPickM M cd rp rq p q region s).map
          fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hpn := P.past
  have he := cf_emit (x := x) hc (M.g s) ⟨[], [], Termin.bom Option.none⟩
  rw [crc_blob_bom] at he
  have hq0 : GInv (cfEmitG ⟨[], [], Termin.bom Option.none⟩ (M.g s))
      (CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 (M.g s).bo)) :=
    ginv_bunt_j (by rw [cf_emitG_drop]; exact hd) (jmpIn_jmp0 _ _)
  obtain ⟨x1, hy1, hv1⟩ := Q.link _ (M.up s (cfEmitG ⟨[], [], Termin.bom Option.none⟩ (M.g s)))
    (by rw [M.g_up]; exact hq0) x mono sup (by rw [M.pre_up]; exact hx) hX
  rw [cgl_next_noun, Lazy.toNoun_ofSure, cr_bunt_lazy, cr_jmp0] at hv1
  simp only [crSubj, compCore, M.g_up] at hv1
  have hD0 := comp_emit_at
  have hD1 := cr_past_at
  have hD2 := comp_cp_at
  simp only [compCore]
  cases eq : rq (CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 (M.g s).bo)) region
      (M.up s (cfEmitG ⟨[], [], Termin.bom Option.none⟩ (M.g s))) with
  | none =>
    rw [eq] at hv1
    generalize comp.door = Dr at hv1 hD0 hD1 hD2 he ⊢
    refine ⟨x1, hy1, ?_⟩
    nock_open crcPick
    simp [nock_exec, crSubj, Nomm.toNoun, hD0, comp_emit_arm, he, cr_bat_dol, hv1, consPickM, bind, StateT.bind,
      RunSt.lift_apply, cf_emit_g, eq]
  | some r =>
    obtain ⟨nex2, s2⟩ := r
    rw [eq] at hv1
    simp only [Option.map_some, cr_next_nounL] at hv1
    obtain ⟨hx3, hX3, hY3⟩ := hYk.step s2 hx hX hy1
    have hpa2 := hpn (M.out s2 x1) (M.g s2) nex2 region
    simp only [cr_next_nounL, compCore] at hpa2
    have R2 := Q.res _ _ _ _ (by rw [M.g_up]; exact hq0) eq
    rw [M.g_up] at R2
    cases e3 : pastL (S := CSet) (Map := TreapMap mugF) cd nex2 p region (M.g s2) with
    | none =>
      rw [e3] at hpa2
      generalize comp.door = Dr at hv1 hD0 hD1 hD2 he hpa2 ⊢
      refine ⟨x1, hy1, ?_⟩
      nock_open crcPick
      simp [nock_exec, crSubj, Nomm.toNoun, hD0, comp_emit_arm, he, cr_bat_dol, hv1, consPickM, bind, StateT.bind,
        RunSt.lift_apply, cf_emit_g, eq, h7, hcode, hD1, cr_past_arm, hpa2, e3]
    | some r3 =>
      obtain ⟨n2', g3⟩ := r3
      rw [e3] at hpa2
      simp only [Option.map_some, cr_next_nounL] at hpa2
      have pg := tail_pgoal hq0 (linv_bunt _ _) R2 e3
      obtain ⟨x2, hy2, hq1⟩ := P.link _ (M.up s2 g3) (by rw [M.g_up]; exact pg.1) (M.out s2 x1) mono sup
        (by rw [M.pre_up]; exact hx3) hX3
      rw [cgl_next_noun, Lazy.toNoun_ofSure, cr_bunt_lazy] at hq1
      simp only [crSubj, compCore, M.g_up] at hq1
      cases eq2 : rp (CGoalL.next (Lazy.ofSure Sure.bunt) n2'.th) region (M.up s2 g3) with
      | none =>
        rw [eq2] at hq1
        generalize comp.door = Dr at hv1 hD0 hD1 hD2 he hpa2 hq1 ⊢
        refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
        nock_open crcPick
        simp [nock_exec, crSubj, Nomm.toNoun, hD0, comp_emit_arm, he, cr_bat_dol, hv1, consPickM, bind, StateT.bind,
          RunSt.lift_apply, cf_emit_g, eq, h7, hcode, hD1, cr_past_arm, hpa2, e3, hq1, eq2]
      | some r' =>
        obtain ⟨nex1, s4⟩ := r'
        rw [eq2] at hq1
        simp only [Option.map_some, cr_next_nounL] at hq1
        have R1 := P.res _ _ _ _ (by rw [M.g_up]; exact pg.1) eq2
        rw [M.g_up] at R1
        have hcpy := comp_copy_all h7 (M.out s4 x2) (M.g s4) nex1 n2'.laz
          (tail_copyH hq0 (linv_bunt _ _) (by simp [lregs_bunt]) R2 e3 R1).1
        simp only [compCore, cr_next_nounL] at hcpy
        cases e5 : copyL (S := CSet) (Map := TreapMap mugF) nex1 n2'.laz (M.g s4) <;>
          (rw [e5] at hcpy
           generalize comp.door = Dr at hv1 hD0 hD1 hD2 he hpa2 hq1 hcpy ⊢
           refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
           nock_open crcPick
           simp [nock_exec, crSubj, Nomm.toNoun, hD0, comp_emit_arm, he, cr_bat_dol, hv1, consPickM, bind, StateT.bind,
             RunSt.lift_apply, cf_emit_g, eq, h7, hcode, hD1, cr_past_arm, hpa2, e3, hq1, eq2, hD2, cr_cp_arm, hcpy,
             e5, cr_next_nounL, M.g_up, M.out_up])

/-- **The cons case of `+run` on `M`**: the model text of the case (the cons case of `runLCM`,
`runLCS2`) with every `CM` step under `M.lift`, over the run functions `rp`, `rq` of the parts.
Under `%done` a fresh register and the block `[%don r]`, then the `%next` branch. -/
noncomputable def consM (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) : CGoalL CSet → List Nat → M.M (NextL CSet)
  | CGoalL.next laz th, region => consNextM M cd rp rq p q region laz th
  | CGoalL.pick _ _, region => consPickM M cd rp rq p q region
  | CGoalL.done, region => do
      let r ← M.lift re
      let o ← M.lift (emit ⟨[], [], Termin.don r⟩)
      consNextM M cd rp rq p q region (Lazy.ofSure (lazyReg r)) (jmp0 o)

theorem consM_done (M : RunSt) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (region : List Nat) (s : M.σ) :
    consM M cd rp rq p q CGoalL.done region s
      = consNextM M cd rp rq p q region (Lazy.ofSure (lazyReg (M.g s).re)) (jmp0 (M.g s).bo)
          (M.up s (cfEmitG ⟨[], [], Termin.don (M.g s).re⟩ { M.g s with re := (M.g s).re + 1 })) := by
  simp [consM, bind, StateT.bind, RunSt.lift_apply, re_apply, cf_emit_g, M.g_up, M.up_up]

/-- **The cons case of `+run` on every goal with the invariant, on any run state**: the link of
the pill's case against `consM`, from the parts as `PartM` (their links may change the state: at
`MS` the soft map). -/
theorem linkM_cons (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rp rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (p q : Nomm) (region : List Nat) (P : PartM M rp ctx cd X Y p region) (Q : PartM M rq ctx cd X Y q region)
    (goal : CGoalL CSet) (s : M.σ) (hinv : GInv (M.g s) goal) :
    LinkM M (fun _ => consM M cd rp rq p q) ctx X Y (Nomm.cons p q) goal region s := by
  intro x mono sup hx hX
  show ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.cons p q).toNoun goal.toNoun (listNoun A region) sup
    (compCore (M.g s) x ctx)) crDol
      = (consM M cd rp rq p q goal region s).map fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x'))
  obtain ⟨a, b, hab⟩ := crc_nomm_cell p
  have hnn : (Nomm.cons p q).toNoun = C (C a b) q.toNoun := by
    rw [show (Nomm.cons p q).toNoun = C p.toNoun q.toNoun from rfl, hab]
  rw [hnn, cr_disp_cons, ← hnn]
  cases goal with
  | next laz th => exact linkM_consNext M hYk h7 hcode cd rp rq p q region P Q x s hx mono sup laz th hinv hX
  | done =>
    have e : (CGoalL.done : CGoalL CSet).toNoun = (CGoal.toL CGoal.done).toNoun := rfl
    rw [e, crc_eq, crc_done_step h7, ← crc_eq, consM_done]
    have h := linkM_consNext M hYk h7 hcode cd rp rq p q region P Q x
      (M.up s (cfEmitG ⟨[], [], Termin.don (M.g s).re⟩ { M.g s with re := (M.g s).re + 1 }))
      (by rw [M.pre_up]; exact hx) mono sup (Lazy.ofSure (lazyReg (M.g s).re)) (jmp0 (M.g s).bo)
      (by rw [M.g_up]; exact ginv_reg _ (by rw [cf_emitG_re]; simp) (by rw [cf_emitG_drop]; exact hinv)) hX
    rw [M.g_up] at h
    exact h
  | pick z o =>
    obtain ⟨x1, hy2, hpk⟩ := linkM_consPick M hYk h7 hcode cd rp rq p q region P Q x s hx mono
      (CGoalL.pick (S := CSet) z o).toNoun sup hinv.1 hX
    rw [crc_eq]
    simp only [crSubj, compCore, CGoalL.toNoun] at hpk ⊢
    generalize (Nomm.cons p q).toNoun = NN at hpk ⊢
    generalize comp.door = Dr at hpk ⊢
    refine ⟨x1, hy2, ?_⟩
    nock_open crcHead
    simp [nock_exec, CGoalL.toNoun, hpk, consM]

/-! ## `%10` on `M`: the same tail (`consTailM` over `v` for the part `don`, then `q` for `rec`) -/

/-- **The tail of `%10`, on any run state**: the pill's tail (`cr10Tail`) is `consTailM` with
`q`, `v` for `p`, `q` and the needs `rec`, `don` of `+into` for `hed`, `tel`. -/
theorem linkM_tenTail (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rv rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (a : Nat) (v q : Nomm) (hvn : PastAt ctx cd v) (hqn : PastAt ctx cd q) (region : List Nat) (x : GenRest) (s1 : M.σ)
    (hx : M.pre s1 x) (mono goalN sup nextN : Noun) (don rec : Lazy CSet) (o : Nat) (hX : X x mono sup)
    (hv : ∀ nexR g2, pastL cd ⟨rec, jmp0 o⟩ v region (M.g s1) = some (nexR, g2) →
      LinkM M (fun _ => rv) ctx X Y v (CGoalL.next don nexR.th) region (M.up s1 g2))
    (hq : ∀ nexR g2 n2 s3 n2' g4, pastL cd ⟨rec, jmp0 o⟩ v region (M.g s1) = some (nexR, g2) →
      rv (CGoalL.next don nexR.th) region (M.up s1 g2) = some (n2, s3) →
      pastL cd n2 q region (M.g s3) = some (n2', g4) →
      LinkM M (fun _ => rq) ctx X Y q (CGoalL.next nexR.laz n2'.th) region (M.up s3 g4))
    (hcp : ∀ nexR g2 n2 s3 n2' g4 n1 s5, pastL cd ⟨rec, jmp0 o⟩ v region (M.g s1) = some (nexR, g2) →
      rv (CGoalL.next don nexR.th) region (M.up s1 g2) = some (n2, s3) →
      pastL cd n2 q region (M.g s3) = some (n2', g4) →
      rq (CGoalL.next nexR.laz n2'.th) region (M.up s3 g4) = some (n1, s5) → CopyH (M.g s5).re n1.laz n2'.laz) :
    ∃ x', Y x x' ∧ nock (C (C don.toNoun (C rec.toNoun (A o))) (C nextN (crSubj mono (Nomm.n10 a v q).toNoun goalN
      (listNoun A region) sup (compCore (M.g s1) x ctx)))) cr10Tail
      = (consTailM M cd rq rv q v region rec don o s1).map
          fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x')) := by
  have hpa1 := hvn x (M.g s1) ⟨rec, jmp0 o⟩ region
  simp only [cr_next_nounL, cr_jmp0, compCore] at hpa1
  have hD1 := cr_past_at
  have hD2 := comp_cp_at
  simp only [compCore]
  cases e1 : pastL (S := CSet) (Map := TreapMap mugF) cd ⟨rec, jmp0 o⟩ v region (M.g s1) with
  | none =>
    rw [e1] at hpa1
    generalize comp.door = Dr at hpa1 hD1 hD2 ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open cr10Tail
    simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
      cr_past_arm, hpa1, e1]
  | some r1 =>
    obtain ⟨nexR, g2⟩ := r1
    rw [e1] at hpa1
    simp only [Option.map_some, cr_next_nounL] at hpa1
    obtain ⟨x1, hy1, hv1⟩ := hv nexR g2 e1 x mono sup (by rw [M.pre_up]; exact hx) hX
    simp only [crSubj, compCore, cgl_next_noun, M.g_up] at hv1
    cases e2 : rv (CGoalL.next don nexR.th) region (M.up s1 g2) with
    | none =>
      rw [e2] at hv1
      generalize comp.door = Dr at hpa1 hD1 hD2 hv1 ⊢
      refine ⟨x1, hy1, ?_⟩
      nock_open cr10Tail
      simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode, hD1,
        cr_past_arm, hpa1, e1, hv1, e2, cgl_next_noun]
    | some r2 =>
      obtain ⟨n2, s3⟩ := r2
      rw [e2] at hv1
      simp only [Option.map_some, cr_next_nounL] at hv1
      obtain ⟨hx3, hX3, hY3⟩ := hYk.step s3 hx hX hy1
      have hpa2 := hqn (M.out s3 x1) (M.g s3) n2 region
      simp only [cr_next_nounL, compCore] at hpa2
      cases e3 : pastL (S := CSet) (Map := TreapMap mugF) cd n2 q region (M.g s3) with
      | none =>
        rw [e3] at hpa2
        generalize comp.door = Dr at hpa1 hD1 hD2 hv1 hpa2 ⊢
        refine ⟨x1, hy1, ?_⟩
        nock_open cr10Tail
        simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode,
          hD1, cr_past_arm, hpa1, e1, hv1, e2, hpa2, e3, cgl_next_noun]
      | some r3 =>
        obtain ⟨n2', g4⟩ := r3
        rw [e3] at hpa2
        simp only [Option.map_some, cr_next_nounL] at hpa2
        obtain ⟨x2, hy2, hq1⟩ := hq nexR g2 n2 s3 n2' g4 e1 e2 e3 (M.out s3 x1) mono sup
          (by rw [M.pre_up]; exact hx3) hX3
        simp only [crSubj, compCore, cgl_next_noun, M.g_up] at hq1
        cases e4 : rq (CGoalL.next nexR.laz n2'.th) region (M.up s3 g4) with
        | none =>
          rw [e4] at hq1
          generalize comp.door = Dr at hpa1 hD1 hD2 hv1 hpa2 hq1 ⊢
          refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
          nock_open cr10Tail
          simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7, hcode,
            hD1, cr_past_arm, hpa1, e1, hv1, e2, hpa2, e3, hq1, e4, cgl_next_noun]
        | some r4 =>
          obtain ⟨n1, s5⟩ := r4
          rw [e4] at hq1
          simp only [Option.map_some, cr_next_nounL] at hq1
          have hcpy := comp_copy_all h7 (M.out s5 x2) (M.g s5) n1 n2'.laz (hcp nexR g2 n2 s3 n2' g4 n1 s5 e1 e2 e3 e4)
          simp only [compCore, cr_next_nounL] at hcpy
          cases e5 : copyL (S := CSet) (Map := TreapMap mugF) n1 n2'.laz (M.g s5) <;>
            (rw [e5] at hcpy
             generalize comp.door = Dr at hpa1 hD1 hD2 hv1 hpa2 hq1 hcpy ⊢
             refine ⟨x2, hYk.trans hY3 hy2, ?_⟩
             nock_open cr10Tail
             simp [nock_exec, crSubj, Nomm.toNoun, cr_bat_dol, consTailM, bind, StateT.bind, RunSt.lift_apply, h7,
               hcode, hD1, cr_past_arm, hpa1, e1, hv1, e2, hpa2, e3, hq1, e4, hD2, cr_cp_arm, hcpy, e5, cgl_next_noun,
               cr_next_nounL, M.g_up, M.out_up])

/-- **The case `%10` of `+run` on `M`**: `simple-next`, `+into`, then the tail. -/
noncomputable def tenM (M : RunSt) (cd : Bell → Option Bool) (rv rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (a : Nat) (v q : Nomm) (goal : CGoalL CSet) (region : List Nat) : M.M (NextL CSet) := do
  let next ← M.lift (simpleNextL goal)
  let (don, rec, o) ← M.lift (intoL next a)
  consTailM M cd rq rv q v region rec don o

/-- **The case `%10` of `+run` on every goal with the invariant, on any run state**, for an axis
not `0`: the link of the pill's case against `tenM`, from the parts as `PartM`. -/
theorem linkM_ten (M : RunSt) (hYk : YOkM M X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun}
    (hcode : slot? 52 ctx = some cod) (cd : Bell → Option Bool) (rv rq : CGoalL CSet → List Nat → M.M (NextL CSet))
    (a : Nat) (ha : a ≠ 0) (v q : Nomm) (region : List Nat) (V : PartM M rv ctx cd X Y v region)
    (Q : PartM M rq ctx cd X Y q region) (goal : CGoalL CSet) (s : M.σ) (hinv : GInv (M.g s) goal) :
    LinkM M (fun _ => tenM M cd rv rq a v q) ctx X Y (Nomm.n10 a v q) goal region s := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  have hvn := V.past
  have hqn := Q.past
  intro x mono sup hx hX
  show ∃ x', Y x x' ∧ nock (crSubj mono (Nomm.n10 a v q).toNoun goal.toNoun (listNoun A region) sup
    (compCore (M.g s) x ctx)) crDol
      = (tenM M cd rv rq a v q goal region s).map fun r => C r.1.goal.toNoun (genNoun (M.g r.2) (M.out r.2 x'))
  have hnn : (Nomm.n10 a v q).toNoun = C (A 10) (C (C (A a) v.toNoun) q.toNoun) := rfl
  have hsn := comp_simple_next hc x (M.g s) goal mono (Nomm.n10 a v q).toNoun (listNoun A region) sup
  have hD := comp_int_at
  rw [hnn, cr_disp_n10, cr10_eq]
  rw [hnn] at hsn
  cases es : simpleNextL (S := CSet) (Map := TreapMap mugF) goal (M.g s) with
  | none =>
    rw [es] at hsn
    simp only [crSubj, compCore, Option.map_none] at hsn ⊢
    generalize goal.toNoun = GN at hsn ⊢
    generalize comp.door = Dr at hD hsn ⊢
    refine ⟨x, hYk.refl x, ?_⟩
    nock_open cr10Head
    simp [nock_exec, cr_bat_sn, hsn, tenM, bind, StateT.bind, RunSt.lift_apply, es]
  | some r =>
    obtain ⟨nex, g1⟩ := r
    rw [es] at hsn
    simp only [crSubj, compCore, Option.map_some, cr_next_nounL] at hsn
    have S := simpleNextL_res hinv es
    obtain ⟨-, -, si, -⟩ := S
    have hin := comp_into_all h7 x g1 nex a ha (crInvL_lok (crInvL_of_gInv si) 0)
    simp only [cr_next_nounL, compCore] at hin
    cases ei : intoL (Map := TreapMap mugF) nex a g1 with
    | none =>
      rw [ei] at hin
      simp only [crSubj, compCore, Option.map_none] at hin ⊢
      generalize goal.toNoun = GN at hsn ⊢
      generalize comp.door = Dr at hD hsn hin ⊢
      refine ⟨x, hYk.refl x, ?_⟩
      nock_open cr10Head
      simp [nock_exec, cr_bat_sn, hsn, tenM, bind, StateT.bind, RunSt.lift_apply, hD, cr_int_arm, hin, es, ei, M.g_up]
    | some r' =>
      obtain ⟨⟨don, rec, o⟩, g2⟩ := r'
      rw [ei] at hin
      simp only [Option.map_some] at hin
      obtain ⟨l2, b2, d2, id, ir, nd, -⟩ := intoL_inv ha si ei
      have nd' : (lregs rec ++ lregs don).Nodup := by
        rw [List.nodup_append]
        obtain ⟨a1, a2, a3⟩ := List.nodup_append.1 nd
        exact ⟨a2, a1, fun x hx y hy e => a3 y hy x hx e.symm⟩
      have hvg : ∀ nexR g3, pastL cd ⟨rec, jmp0 o⟩ v region g2 = some (nexR, g3) →
          GInv g3 (CGoalL.next don nexR.th) ∧ LInv g3.re g3.bo nexR.laz ∧ lregs nexR.laz = lregs rec := by
        intro nexR g3 e1
        obtain ⟨r3, b3, d3, i3, j3, rg3⟩ := pastL_inv ir (jmpIn_jmp0 _ _) e1
        exact ⟨⟨linv_mono id (by omega) b3, d3.trans d2, j3⟩, i3, rg3⟩
      obtain ⟨x1, hy1, ht⟩ := linkM_tenTail M hYk h7 hcode cd rv rq a v q hvn hqn region x (M.up s g2)
        (by rw [M.pre_up]; exact hx) mono goal.toNoun sup
        (C (A 0x7478656e) (C nex.laz.toNoun nex.th.toNoun)) don rec o hX
        (fun nexR g3 e1 => by
          rw [M.g_up] at e1
          exact V.link _ _ (by rw [M.g_up]; exact (hvg nexR g3 e1).1))
        (fun nexR g3 n2 s4 n2' g5 e1 e2 e3 => by
          rw [M.g_up] at e1
          obtain ⟨hq, il, -⟩ := hvg nexR g3 e1
          have R2 := V.res _ _ _ _ (by rw [M.g_up]; exact hq) e2
          rw [M.g_up] at R2
          exact Q.link _ _ (by rw [M.g_up]; exact (tail_pgoal hq il R2 e3).1))
        (fun nexR g3 n2 s4 n2' g5 n1 s6 e1 e2 e3 e4 => by
          rw [M.g_up] at e1
          obtain ⟨hq, il, rg⟩ := hvg nexR g3 e1
          have R2 := V.res _ _ _ _ (by rw [M.g_up]; exact hq) e2
          rw [M.g_up] at R2
          have R1 := Q.res _ _ _ _ (by rw [M.g_up]; exact (tail_pgoal hq il R2 e3).1) e4
          rw [M.g_up] at R1
          exact (tail_copyH hq il (by rw [rg]; exact nd') R2 e3 R1).1)
      rw [hnn] at ht
      simp only [crSubj, compCore, M.g_up] at ht ⊢
      generalize goal.toNoun = GN at hsn ht ⊢
      generalize comp.door = Dr at hD hsn hin ht ⊢
      refine ⟨x1, hy1, ?_⟩
      nock_open cr10Head
      simp [nock_exec, cr_bat_sn, hsn, tenM, bind, StateT.bind, RunSt.lift_apply, hD, cr_int_arm, hin, es, ei, ht,
        M.g_up, M.up_up]

/-! ## Models in `CM` (`MT`) -/

/-- **A part of a model in `CM`** (the state is the `Gen`): from its link, its result (in the
argument order of `ResForR`) and `+past`. -/
theorem PartM.ofT {r : CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)} {cd : Bell → Option Bool}
    {n : Nomm} {region : List Nat} (link : ∀ goal g, GInv g goal → LinkM MT (fun _ => r) ctx X Y n goal region g)
    (res : ∀ goal g g' nex, GInv g goal → r goal region g = some (nex, g') → GRes g goal g' nex)
    (past : PastAt ctx cd n) : PartM MT r ctx cd X Y n region :=
  ⟨link, fun goal g nex g' hi h => res goal g g' nex hi h, past⟩

/-- With the rest unchanged (`Y` is `=`) the threading asks nothing at `MT`. -/
theorem yOkM_eq : YOkM MT X (· = ·) := by
  refine ⟨fun _ => rfl, fun h h' => h.trans h', fun hX h => h ▸ hX, ?_, fun _ h => h, fun _ hX => hX⟩
  intro _ _ _ _ hx h
  subst h
  exact hx

/-- **The case `%10` of `+run` on every goal with the invariant, against a model in `CM`**, for an
axis not `0`: any `R` whose case `%10` is `tenM MT cd` of its runs of `v` and `q` (`hR`, the model
equation), from the parts as `PartM`.  Every copy of the case is this lemma at its model. -/
theorem linkT_ten (hYk : YOkM MT X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (cd : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (a : Nat)
    (ha : a ≠ 0) (v q : Nomm) (region : List Nat)
    (hR : ∀ goal, R (Nomm.n10 a v q) goal region = tenM MT cd (R v) (R q) a v q goal region)
    (V : PartM MT (R v) ctx cd X Y v region) (Q : PartM MT (R q) ctx cd X Y q region) (goal : CGoalL CSet)
    (g : Gen (TreapMap mugF)) (hinv : GInv g goal) : LinkM MT R ctx X Y (Nomm.n10 a v q) goal region g :=
  linkM_congr (by rw [hR]) (linkM_ten MT hYk h7 hcode cd (R v) (R q) a ha v q region V Q goal g hinv)

/-- **The cons case of `+run` on every goal with the invariant, against a model in `CM`**: any `R`
whose cons case is `consM MT cd` of its runs of `p` and `q` (`hR`, the model equation), from the parts
as `PartM`.  Every copy of the case is this lemma at its model. -/
theorem linkT_cons (hYk : YOkM MT X Y) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (cd : Bell → Option Bool) (R : Nomm → CGoalL CSet → List Nat → CM (TreapMap mugF) (NextL CSet)) (p q : Nomm)
    (region : List Nat) (hR : ∀ goal, R (Nomm.cons p q) goal region = consM MT cd (R p) (R q) p q goal region)
    (P : PartM MT (R p) ctx cd X Y p region) (Q : PartM MT (R q) ctx cd X Y q region) (goal : CGoalL CSet)
    (g : Gen (TreapMap mugF)) (hinv : GInv g goal) : LinkM MT R ctx X Y (Nomm.cons p q) goal region g :=
  linkM_congr (by rw [hR]) (linkM_cons MT hYk h7 hcode cd (R p) (R q) p q region P Q goal g hinv)

end Compiler
end Formalization
