import lemmas.Compiler.CompRunHintMeanNo
import lemmas.Compiler.CompRunHintKP

/-!
# The case `%mean` of `+run` on every goal, as a part (README Gaps 25)

* `runLCHR_mean_konst`: on a constant `n` (and `snd p [%none ~]`) the model
  at either `mono` is `+simple-next`, then `cmFrom`.
* **`comp_run_mean_no`**: the case on a constant, on every goal, at either `mono`, against any
  model `R` at any run state `M : RunSt` (K16: the soft shape is its instance at `MS`), from
  `SoundAt` of `p` and `q`, `snd p [%none ~]`, the code entry of `b`, and
  what the part from the run of `q` takes (`CmRest`).
* `cm_steps`: the goals of `q` and `p` meet `GInv` and the `+copy` meets
  `CopyH` (the proof of `cd_steps` with no `+re`, the trap's goal
  `[%next [[%none ~] ~] ~ prol]`).
* **`partH_mean_no`** (either `mono`), **`partH_mean`** (`mono` `&`): `PartH` of `p` and `q`, `SoundAt`
  of both, `snd p [%none ~]` on a constant, the code entry of `b` when `k`
  is `some`: `PartH` of `[%mean p b q body k]`, constant or not.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

variable {ctx : Noun}

theorem cmGoal_bunt (prol : Nat) : cmGoal Need.none prol = CGoalL.next (Lazy.ofSure Sure.bunt) (jmp0 prol) := rfl

/-- On a constant the model at either `mono` is `cmCase` at the constant (`b-ned` `[%none ~]`). -/
theorem runLCHR_mean_konst (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (mo : Bool) (msup : Option Nomm) {p q : Nomm}
    {b : Bell} {body : Noun} {k : Option Noun} {n : Noun} (hk : meanKonst env b k = some n)
    (hsp : snd p NeedOrd.none = true) (goal : CGoalL CSet) (region : List Nat) :
    (runLCHR env snd mo msup (Nomm.mean p b q body k) goal region : CM (TreapMap mugF) (NextL CSet)) =
      cmCase MT (runLCHR env snd mo msup) snd p q b body (some n) NeedOrd.none
        (fun ned _ _ prol => pure (cmArg0 ned prol)) goal region := by
  simp only [runLCHR, runLCHG, runLCX, hk, hsp, cmCase, cmOp, needOrdAllocRegs, Bool.not_true, Bool.false_eq_true, if_false, lift_T,
    pure_bind]
  refine congrArg (simpleNextL goal >>= ·) (funext fun nex => ?_)
  simp only [cmFrom, cmTail7, cmTail11, lift_T, cmEpil, cmProl, cmGoal, cmArg0, NextL.goal, pure_bind]

/-- **The case `%mean` with `konst` or at `mono` `|`**, on every goal, at either answer of `+sound`
(track K46: against the step `arg` of the push of `nex-arg` with `CmArgOk`; it was the branch
`+sound` yes, the instance `cmArgOk_yes`).  Track K45: over the head; it was
on a constant, the instance `konst := some n`, `bned := [%none ~]`, the rest unmoved): `konst` is
what `+mean-konst` gives; with a constant at either `mono` (`hXm`: the flag is a loobean; the test
`&(mono ?=(~ konst))` is `|` at both), with none at `mono` `|` only (`hmo`); the head's need and
the rest after it (`hne`: `CmNeed` at a rest `x0` that `Y` reaches and the state still fits);
against any model `R` that runs the case as `cmCase` does (`hR`), at any state of the model. -/
theorem comp_run_mean_no (M : RunSt) (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    (env : CallEnv) {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} (snd : Nomm → NeedOrd → Bool)
    {X : GenRest → Noun → Noun → Prop} (hXm : ∀ {x mono sup}, X x mono sup → mono = A 0 ∨ mono = A 1)
    (p q : Nomm) (b : Bell) (body : Noun) (k konst : Option Noun) (bned : NeedOrd)
    (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) (goal : CGoalL CSet)
    (region : List Nat) (g : M.σ) (hk : meanKonst env b k = konst) (hcd : k.isSome = true → CodePure cod env b)
    (hmo : konst = Option.none → ∀ {x mono sup}, X x mono sup → mono = A 1)
    {Y : GenRest → GenRest → Prop}
    (hne : ∀ x mono sup, M.pre g x → X x mono sup → ∃ x0, Y x x0 ∧ M.pre g x0 ∧ CmNeed ctx konst b bned (M.g g) x x0)
    (hR : R (Nomm.mean p b q body k) goal region g = cmCase M R snd p q b body konst bned arg goal region g)
    (hsq : SoundAt ctx snd q)
    (hYk : YOkM M X Y) (hA : CmArgOk M ctx X Y (Nomm.mean p b q body k).toNoun bned.toNoun region arg)
    (hC : ∀ subNed g0 nex4 g1 nex5 g2, needOrdAllocRegs bned (M.g g) = some (subNed, g0) →
      simpleNextL goal g0 = some (nex4, g1) → pastIfL snd nex4 q region g1 = some (nex5, g2) →
      CmRest M R ctx X Y p q (cmOp true konst b (flattenNeed subNed) body) arg region subNed nex5.laz g2.bo
        (M.up g (cfEmitG (cmEpil (cmOp false konst b (flattenNeed subNed) body) nex5.th) g2))) :
    LinkM M R ctx X Y (Nomm.mean p b q body k) goal region g := by
  obtain ⟨hc, -, -⟩ := comp_ctx_pill ctx h7
  intro x mono sup hx hX
  obtain ⟨x0, hy0, hx0, hn⟩ := hne x mono sup hx hX
  rw [hR]
  obtain ⟨x', hy, hno⟩ := cm_no M h7 p q b body k konst bned arg goal region x x0 g hx0 mono sup hn hsq hYk hA hC
    (hYk.pres hX hy0)
  refine ⟨x', hYk.trans hy0 hy, ?_⟩
  rw [← hno]
  have hmk : nock (C mkBat (C (C b.toNoun (unitNoun id k)) (compCore (M.g g) x ctx))) mkBat
      = some (unitNoun id konst) := by
    rw [comp_mean_konst hc hcode env b k (M.g g) x hcd, hk]
  simp only [Nomm.toNoun]
  rw [cr_disp_mean, cm_eq]
  have hD1 := mk_at
  simp only [crSubj, compCore] at hmk hno ⊢
  generalize comp.door = Dr at hmk hD1 hno ⊢
  unfold cmHead cmKonst cmTest
  cases konst with
  | some n =>
    rw [show unitNoun id (some n) = C (A 0) n from rfl] at hmk ⊢
    rcases hXm hX with rfl | rfl <;> simp [nock_exec, hD1, mk_arm, hmk, Tag.mean]
  | none =>
    rw [show unitNoun id (Option.none : Option Noun) = A 0 from rfl] at hmk ⊢
    obtain rfl := hmo rfl hX
    simp [nock_exec, hD1, mk_arm, hmk, Tag.mean]

/-- **What the steps take of the push of `nex-arg`** (track K46): from a state with the invariant
at the trap's goal `[%next (lazy-from-need sub-ned) ~ prol]`, the step `arg` leaves the two counters
not lower and returns a goal with the invariant whose registers are those of `sub-ned`.  At `+sound`
yes it is trivial (`cmArgRes_pure`); at `+sound` no it is `softNew_g` and `softBond_res`. -/
def CmArgRes (M : RunSt) (arg : Need → Nat → Nat → Nat → M.M (NextL CSet)) : Prop :=
  ∀ ned epil there prol t na t', GInv (M.g t) (cmGoal ned prol) → arg ned epil there prol t = some (na, t') →
    (M.g t).re ≤ (M.g t').re ∧ (M.g t).bo ≤ (M.g t').bo ∧ GInv (M.g t') na.goal ∧
      lregs na.laz = lregs (Lazy.ofSure (S := CSet) ⟨ned, HoonSet.empty⟩)

theorem cmArgRes_pure (M : RunSt) : CmArgRes M (fun ned _ _ prol => pure (cmArg0 ned prol)) := by
  intro ned epil there prol t na t' hi e
  simp only [pure, StateT.pure, Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨Nat.le_refl _, Nat.le_refl _, hi, rfl⟩

/-- **The steps of the case** from a goal with `GInv`, on any run state `M` (track K31, as
`cd_steps`: the inner states are given by their `Gen`).  Track K45: AT ANY `sub-ned` that
`+need-ord-alloc-regs` makes (it was at `[%none ~]`): its registers are fresh, so they are below the
counter at the trap's goal, and apart from the registers of `q`'s need, which are the goal's or
younger than the allocation.  Track K46: the trap runs under the goal the step `arg` returns, at
the state it leaves (`CmArgRes`). -/
theorem cm_steps {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {p q : Nomm} {pop eop : Pole} {arg : Need → Nat → Nat → Nat → M.M (NextL CSet)} {region : List Nat}
    (Qr : ResM M (R q) region) (Pr : ResM M (R p) region) (hAr : CmArgRes M arg) {goal : CGoalL CSet}
    {bned : NeedOrd} {subNed : Need}
    {g ga g1 g2 : Gen (TreapMap mugF)} {nex0 nex1 : NextL CSet} (hi : GInv g goal)
    (ea : needOrdAllocRegs bned g = some (subNed, ga))
    (e0 : simpleNextL goal ga = some (nex0, g1)) (e1 : pastIfL snd nex0 q region g1 = some (nex1, g2)) :
    ∀ t4, M.g t4 = cfEmitG (cmEpil eop nex1.th) g2 →
    GInv (M.g t4) (CGoalL.next nex1.laz (jmp0 g2.bo)) ∧
    ∀ n1 t5 n2 g6, R q (CGoalL.next nex1.laz (jmp0 g2.bo)) region t4 = some (n1, t5) →
      lazyBound n1 region (M.g t5) = some (n2, g6) →
      ∀ t7, M.g t7 = cfEmitG (cmProl pop n2.th) g6 →
      ∀ na t7', arg subNed g2.bo n2.th.there g6.bo t7 = some (na, t7') →
      GInv (M.g t7') na.goal ∧
      ∀ n3 t8, R p na.goal region t7' = some (n3, t8) →
        CopyH (M.g t8).re n3.laz n2.laz ∧ LInv (M.g t8).re (M.g t8).bo n3.laz ∧
        LInv (M.g t8).re (M.g t8).bo n2.laz ∧
        (lregs n3.laz ++ lregs n2.laz).Nodup ∧ (M.g t8).drop = false ∧ g.re ≤ (M.g t8).re ∧ g.bo ≤ (M.g t8).bo ∧
        ∀ r ∈ lregs n3.laz ++ lregs n2.laz, g.re ≤ r ∨ r ∈ gregs goal := by
  intro t4 ht4
  obtain ⟨⟨ka, hka⟩, hra, hdist, hmem⟩ := needOrdAllocRegs_spec bned g ga subNed ea
  have hbo : ga.bo = g.bo := by rw [hka]
  have hia : GInv ga goal := ginv_mono hi hra (by omega) (by rw [hka])
  have hgr : ∀ r ∈ gregs goal, r < g.re := fun r hr => by
    cases goal with
    | next laz th => exact lnb_regs hi.1.1 r hr
    | pick z o => simp [gregs] at hr
    | done => simp [gregs] at hr
  obtain ⟨l0, b0, ⟨i0, d0, j0⟩, s0⟩ := simpleNextL_res hia e0
  obtain ⟨r1, b1, d1, i1, j1, m1⟩ := pastIfL_inv i0 j0 e1
  have rr : (cfEmitG (cmEpil eop nex1.th) g2).re = g2.re := cf_emitG_re _ _
  have bb : (cfEmitG (cmEpil eop nex1.th) g2).bo = g2.bo + 1 := cf_emitG_bo _ _
  have dd : (cfEmitG (cmEpil eop nex1.th) g2).drop = g2.drop := cf_emitG_drop _ _
  have iq : GInv (M.g t4) (CGoalL.next nex1.laz (jmp0 g2.bo)) := by
    rw [ht4]
    exact ⟨linv_mono i1 (by omega) (by omega), by rw [dd, d1, d0], jmpIn_jmp0 _ _⟩
  refine ⟨iq, fun n1 t5 n2 g6 e3 e4 t7 ht7 na t7' eA => ?_⟩
  obtain ⟨l3, b3, i3, s3⟩ := Qr _ _ _ _ iq e3
  rw [ht4] at l3 b3 s3
  generalize M.g t5 = g5 at l3 b3 i3 s3 e4
  obtain ⟨rfl, r4, b4, d4⟩ := lazyBound_eq e4
  obtain ⟨i3l, d3, -⟩ := i3
  obtain ⟨L4, M4⟩ := linv_bound i3l
  have ih : GInv (M.g t7) (cmGoal subNed g6.bo) := by
    rw [ht7]
    exact ⟨linv_need (fun r hr => by have := (hmem r hr).2; rw [cf_emitG_re]; omega) hdist,
      by rw [cf_emitG_drop, d4, d3], jmpIn_jmp0 _ _⟩
  obtain ⟨lA, bA, iA, rA⟩ := hAr _ _ _ _ _ _ _ ih eA
  refine ⟨iA, fun n3 t8 e5 => ?_⟩
  obtain ⟨l5, b5, ⟨i5, d5, -⟩, s5⟩ := Pr _ _ _ _ iA e5
  rw [ht7] at lA bA
  generalize M.g t8 = g8 at l5 b5 i5 d5 s5 ⊢
  rw [cf_emitG_re] at lA
  rw [cf_emitG_bo] at bA
  simp only at M4 L4 ⊢
  have hn2 : ∀ r ∈ lregs n1.laz, r < g5.re := lnb_regs i3l.1
  have hn1 : ∀ r ∈ lregs n1.laz, ga.re ≤ r ∨ r ∈ gregs goal := fun r hr => by
    rcases s3 r hr with e' | e'
    · left; rw [rr] at e'; omega
    · simp only [gregs] at e'
      exact s0 r ((m1 r).1 e')
  have hn3 : ∀ r ∈ lregs n3.laz, g6.re ≤ r ∨ NMem subNed r := fun r hr => by
    rcases s5 r hr with e | e
    · left; omega
    · right
      simp only [NextL.goal, gregs, rA, lregs_ofSure] at e
      exact (mem_flat _ _).1 e
  have apart : ∀ r ∈ lregs n3.laz, r ∉ lregs n1.laz := fun r h3 h2 => by
    have a2 := hn2 r h2
    rcases hn3 r h3 with c | c
    · omega
    · have c2 := hmem r c
      rcases hn1 r h2 with d | d
      · omega
      · have := hgr r d; omega
  refine ⟨copyH_of_regs (lnb_regs i5.1) (fun r hr => by rw [M4] at hr; have := hn2 r hr; omega)
      (fun r hr hr' => apart r hr (M4 ▸ hr')), i5, linv_mono L4 (by omega) (by omega),
    ?_, d5, by omega, by omega, fun r hr => ?_⟩
  · rw [List.nodup_append, M4]
    exact ⟨i5.2.1, M4 ▸ L4.2.1, fun a ha b hb e => apart a ha (e ▸ hb)⟩
  · rcases List.mem_append.1 hr with hr | hr
    · rcases hn3 r hr with c | c
      · left; omega
      · left; exact (hmem r c).1
    · rw [M4] at hr
      rcases hn1 r hr with d | d
      · left; omega
      · right; exact d

/-! ## From parts, on any run state (K43; moved here from `CompRunStHintD.lean` by K45, so that
the T part below is their instance at `MT` and not a second copy of the two proofs) -/

/-- **What the part from the run of `q` takes, from parts on `M`**: the links of `q` and of the
trap `p` on every goal with the invariant and what they return give `CmRest` at the state after
the allocation of `sub-ned`, `+past-if` and the epilogue (`cm_steps`). -/
theorem cmRest_of {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {X : GenRest → Noun → Noun → Prop} {Y : GenRest → GenRest → Prop}
    {p q : Nomm} {pop eop : Pole} {arg : Need → Nat → Nat → Nat → M.M (NextL CSet)} {region : List Nat}
    (Ql : ∀ goal s, GInv (M.g s) goal → LinkM M R ctx X Y q goal region s) (Qr : ResM M (R q) region)
    (Pl : ∀ goal s, GInv (M.g s) goal → LinkM M R ctx X Y p goal region s) (Pr : ResM M (R p) region)
    (hAr : CmArgRes M arg)
    {goal : CGoalL CSet} {s : M.σ} {bned : NeedOrd} {subNed : Need} {ga g1 g2 : Gen (TreapMap mugF)}
    {nex0 nex1 : NextL CSet} (hi : GInv (M.g s) goal) (ea : needOrdAllocRegs bned (M.g s) = some (subNed, ga))
    (e0 : simpleNextL goal ga = some (nex0, g1)) (e1 : pastIfL snd nex0 q region g1 = some (nex1, g2)) :
    CmRest M R ctx X Y p q pop arg region subNed nex1.laz g2.bo (M.up s (cfEmitG (cmEpil eop nex1.th) g2)) := by
  obtain ⟨iq, K⟩ := cm_steps (pop := pop) (eop := eop) Qr Pr hAr hi ea e0 e1 _ (M.g_up _ _)
  exact ⟨Ql _ _ iq, fun n1 t5 n2 g6 na t7' e3 e4 eA => Pl _ _ (K n1 t5 n2 g6 e3 e4 _ (M.g_up _ _) na t7' eA).1,
    fun n1 t5 n2 g6 na t7' n3 t8 e3 e4 eA e5 => ((K n1 t5 n2 g6 e3 e4 _ (M.g_up _ _) na t7' eA).2 n3 t8 e5).1⟩

/-- **What the case returns, on any run state**: the text of the case (`cmCase`) over run functions
`R q`, `R p` that return `GRes` returns `GRes` on every goal with the invariant. -/
theorem res_cmFrom {M : RunSt} {R : Nomm → CGoalL CSet → List Nat → M.M (NextL CSet)} {snd : Nomm → NeedOrd → Bool}
    {p q : Nomm} {b : Bell} {body : Noun} {konst : Option Noun} {bned : NeedOrd}
    {arg : Need → Nat → Nat → Nat → M.M (NextL CSet)} {region : List Nat}
    (Qr : ResM M (R q) region) (Pr : ResM M (R p) region) (hAr : CmArgRes M arg) :
    ResM M (fun goal region => cmCase M R snd p q b body konst bned arg goal region) region := by
  intro goal s nex s' hi he
  simp only [cmCase] at he
  obtain ⟨subNed, t0, ea, he⟩ := RunSt.bind_some he
  replace ea := RunSt.lift_some ea
  obtain ⟨nex0, t1, e0, he⟩ := RunSt.bind_some he
  replace e0 := RunSt.lift_some e0
  simp only [cmFrom] at he
  obtain ⟨nex1, t2, e1, he⟩ := RunSt.bind_some he
  replace e1 := RunSt.lift_some e1
  obtain ⟨epil, t4, e3, he⟩ := RunSt.bind_some he
  replace e3 := RunSt.lift_some e3
  rw [cf_emit_g] at e3
  simp only [Option.some.injEq, Prod.mk.injEq] at e3
  obtain ⟨rfl, e3⟩ := e3
  simp only [cmTail7] at he
  obtain ⟨n1, t5, e4, he⟩ := RunSt.bind_some he
  obtain ⟨n2, t6, e5, he⟩ := RunSt.bind_some he
  replace e5 := RunSt.lift_some e5
  obtain ⟨prol, t7, e6, he⟩ := RunSt.bind_some he
  replace e6 := RunSt.lift_some e6
  rw [cf_emit_g] at e6
  simp only [Option.some.injEq, Prod.mk.injEq] at e6
  obtain ⟨rfl, e6⟩ := e6
  obtain ⟨na, t7', eA, he⟩ := RunSt.bind_some he
  simp only [cmTail11] at he
  obtain ⟨n3, t8, e7, e8⟩ := RunSt.bind_some he
  replace e8 := RunSt.lift_some e8
  obtain ⟨-, K⟩ := cm_steps (pop := cmOp true konst b (flattenNeed subNed) body)
    (eop := cmOp false konst b (flattenNeed subNed) body) Qr Pr hAr hi ea e0 e1 t4 e3.symm
  obtain ⟨-, K2⟩ := K n1 t5 n2 (M.g t6) e4 e5 t7 e6.symm na t7' eA
  obtain ⟨-, i3, i2, nd, d8, l8, b8, rg⟩ := K2 n3 t8 e7
  obtain ⟨l, b', gi, rs⟩ := copyL_inv i3 i2 nd d8 e8
  exact ⟨by omega, by omega, gi, fun r hr => by
    rcases rs r hr with e | e
    · exact rg r e
    · left; omega⟩

/-! ## As a part -/

/-- **No constant, as a part**: through `partH_n11d_kept`. -/
theorem partH_mean_yes (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {msup : Option Nomm} {E : GenRest → Prop} {p q : Nomm}
    {Y : GenRest → GenRest → Prop} (hYk : YOk (XM E msup) Y)
    (b : Bell) (body : Noun) (k : Option Noun) {region : List Nat} (hk : meanKonst env b k = Option.none)
    (hcd : k.isSome = true → CodePure cod env b)
    (P : PartRTR env msup ctx (XM E msup) Y p region (runLCHR env snd true msup))
    (Q : PartRTR env msup ctx (XM E msup) Y q region (runLCHR env snd true msup))
    (hsq : SoundAt ctx snd q) (hcp : CallCode cod env p) (hcq : CallCode cod env q) :
    PartRTR env msup ctx (XM E msup) Y (Nomm.mean p b q body k) region (runLCHR env snd true msup) := by
  have hdy : hintDynamic Tag.mean = true := by decide
  have K := partH_n11d_kept h7 hYk hdy body Q P hsq (pastAt_code h7 hcode env ⟨hcp, hcq⟩)
  refine ⟨fun goal g hi => comp_run_mean_yes h7 hcode env snd msup p q b body k goal region g hk hcd (K.link goal g hi),
    fun goal g g' nex hi he => K.res goal g g' nex hi (by rwa [runLCHR_mean_none env snd msup hk] at he),
    pastAt_code h7 hcode env trivial⟩

/-- **A constant, as a part**, at either `mono` (`hXm`: the flag `mono` of the rest is a loobean). -/
theorem partH_mean_no (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {msup : Option Nomm}
    {X : GenRest → Noun → Noun → Prop} (hXm : ∀ {x mono sup}, X x mono sup → mono = A 0 ∨ mono = A 1) {p q : Nomm}
    (b : Bell) (body : Noun) (k : Option Noun) (n : Noun) {region : List Nat} (hk : meanKonst env b k = some n)
    (hcd : CodePure cod env b) {Y : GenRest → GenRest → Prop} (hYk : YOk X Y)
    (P : PartRTR env msup ctx X Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx X Y q region (runLCHR env snd mo msup))
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p) (hsp : snd p NeedOrd.none = true) :
    PartRTR env msup ctx X Y (Nomm.mean p b q body k) region (runLCHR env snd mo msup) := by
  have Qr : ResM MT (runLCHR env snd mo msup q) region := fun goal g nex g' hi e => Q.res goal g g' nex hi e
  have Pr : ResM MT (runLCHR env snd mo msup p) region := fun goal g nex g' hi e => P.res goal g g' nex hi e
  refine ⟨fun goal g hi => ?_, fun goal g g' nex hi he => ?_, pastAt_code h7 hcode env trivial⟩
  · exact comp_run_mean_no MT h7 hcode env snd hXm p q b body k (some n) NeedOrd.none
      (fun ned _ _ prol => pure (cmArg0 ned prol)) goal region g hk (fun _ => hcd)
      (fun h => by cases h) (fun x _ _ hx _ => ⟨x, hYk.refl x, hx, rfl, rfl⟩)
      (by rw [runLCHR_mean_konst env snd mo msup hk hsp]) hsq (yOkM_T hYk)
      (cmArgOk_yes MT h7 (yOkM_T hYk) p q b body k region NeedOrd.none hs hsp)
      (fun subNed ga nex4 g1 nex5 g2 ea e0 e1 => cmRest_of (M := MT) (fun goal' g' hi' => Q.link goal' g' hi') Qr
        (fun goal' g' hi' => P.link goal' g' hi') Pr (cmArgRes_pure MT) hi ea e0 e1)
  · rw [runLCHR_mean_konst env snd mo msup hk hsp] at he
    exact res_cmFrom (M := MT) Qr Pr (cmArgRes_pure MT) goal g nex g' hi he

/-- **The case `%mean` as a threaded part**, at either `mono` (K18: one statement over `mo`), any
`Y` with `YOk` (K12; `PartH` by `partH_iff` at `Y = (· = ·)` and `&`): the threaded parts of `p` and
`q`, `SoundAt` of both, `snd p [%none ~]` on a constant, the code entry of `b` when `k` is `some`,
the code of the calls in `p`, `q`.  At `&` constant or not; at `|` ONLY with a constant (`hcd.2`:
with no constant `+run` at `mono` `|` defers the `%mean` through `soft.gen`, and `runLCHR` is
`none` there). -/
theorem partH_mean (h7 : slot? 7 ctx = some compK) {cod : Noun} (hcode : slot? 52 ctx = some cod)
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {mo : Bool} {msup : Option Nomm} {E : GenRest → Prop} {p q : Nomm}
    {Y : GenRest → GenRest → Prop} (hYk : YOk (XMo mo E msup) Y)
    (b : Bell) (body : Noun) (k : Option Noun) {region : List Nat}
    (hcd : (k.isSome = true → CodePure cod env b) ∧ (mo = false → (meanKonst env b k).isSome = true))
    (P : PartRTR env msup ctx (XMo mo E msup) Y p region (runLCHR env snd mo msup))
    (Q : PartRTR env msup ctx (XMo mo E msup) Y q region (runLCHR env snd mo msup))
    (hsq : SoundAt ctx snd q) (hs : SoundAt ctx snd p)
    (hsp : (meanKonst env b k).isSome = true → snd p NeedOrd.none = true)
    (hcp : CallCode cod env p) (hcq : CallCode cod env q) :
    PartRTR env msup ctx (XMo mo E msup) Y (Nomm.mean p b q body k) region (runLCHR env snd mo msup) := by
  have hXm : ∀ {x : GenRest} {mono sup : Noun}, XMo mo E msup x mono sup → mono = A 0 ∨ mono = A 1 := fun h => by
    have hm := (xMo_iff.1 h).2.1
    cases mo
    · exact Or.inr hm
    · exact Or.inl hm
  cases hk : meanKonst env b k with
  | none =>
    cases mo with
    | true => exact partH_mean_yes h7 hcode hYk b body k hk hcd.1 P Q hsq hcp hcq
    | false => have h := hcd.2 rfl; rw [hk] at h; cases h
  | some n =>
    have hks : k.isSome = true := by
      cases k with
      | none => simp [meanKonst] at hk
      | some _ => rfl
    exact partH_mean_no h7 hcode hXm b body k n hk (hcd.1 hks) hYk P Q hsq hs (hsp (by rw [hk]; rfl))

end Compiler
end Formalization

#check @Formalization.Compiler.comp_run_mean_no
#check @Formalization.Compiler.runLCHR_mean_konst
#check @Formalization.Compiler.cm_steps
#check @Formalization.Compiler.cmRest_of
#check @Formalization.Compiler.res_cmFrom
#check @Formalization.Compiler.CmArgRes
#check @Formalization.Compiler.cmArgRes_pure
#print axioms Formalization.Compiler.cmRest_of
#print axioms Formalization.Compiler.res_cmFrom
#print axioms Formalization.Compiler.partH_mean
