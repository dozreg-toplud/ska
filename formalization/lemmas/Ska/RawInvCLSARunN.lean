import lemmas.Ska.RawInvCLSARunD

/-!
# Single assignment with direct calls, `mono` `|`: the count on `runLCM env false` over `PlainD`

README Gaps 14 (b), track D (fork `kxs`).  The definition count `HRS` for the
runs of `runLCM env false` (`runLC`, the n-ary runs of `finishLFC`) on
`PlainD`, whose `%2` with a bell is `callL`'s direct branch: the drop path,
else (no memo key, no ring, `sof` false) `+need-ord-alloc-regs`, the call
block (`%done`: `[jmp b sub-v]`; otherwise `+simple-next`, `+kerf`, `[cal b
sub-v pro]` hopping to `out`), and the chain with the goal "`sub-ned` at the
call block".  The other arms are those of `sarRunMb` (`RawInvCLSARunD.lean`)
at `mono` false.

* `kxs_callBlockDone`, `kxs_callBlockRest`: the call block.
* `kxs_calPath`, **`kxs_callL`**: the direct branch of `callL`.
* **`sarRunF_plainD`**: `HRS (runLCM env false sup nm)` on `PlainD` (`sarRunMb` at
  `mono` false).
* **`topSAR_plainDF`**: `TopSAR` (the `runLC` form of `RawInvCLTopN.lean`) on
  `PlainD`.
* **`sarRun_plainOf`**: `HRS (runLC env sup nm)` on `PlainN` (`sarRunMb` at
  `mono` false, `runLCM_false`); **`topSAR_plain_of`** (`topSAR_plainDF`),
  **`topSAU_plain_of`**, **`topSAR_plainW`**, **`topSAU_plainW`**: the open
  facts `TopSAR` (`RawInvCLTopN.lean`) and `TopSAU` (`RawInvCLTopU.lean`) on
  `PlainN`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map] [MapKeys Map]

/-! ## The call block -/

/-- **The call block under `%done`**: `[jmp b sub-v]`, which defines nothing. -/
theorem kxs_callBlockDone (b : Bell) (subNed : Need) :
    HC (fun g => GFL (Map := Map) (CGoalL.done : CGoalL S) g ∧ LG (CGoalL.done : CGoalL S) g)
      (sarG (CGoalL.done : CGoalL S) ++ flattenNeed subNed)
      (emit ⟨[], [], Termin.jmp b (flattenNeed subNed)⟩ : CM Map Nat) (fun x g => Fresh g (jmp0 x))
      (fun _ => flattenNeed subNed) := by
  refine HC.weak (P := fun _ => True) ?_ (fun _ _ => trivial)
  exact HC.conseq (hc_emit (P := fun _ => True) (ro := flattenNeed subNed) rfl (js_nil rfl) stab_true (by simp)
    (fun y => by simp [blockDefs, sarG])) (fun _ h => h) (fun _ _ h => h.2) (fun _ => Nat.le_refl _)
    (fun _ _ => Nat.le_refl _)

/-- **The call block otherwise**: `+simple-next`, `+kerf`, `callOp` (`%cal`, or the memo
`%cam` / `%csm`) hopping to `out` (it defines `pro`). -/
theorem kxs_callBlockRest (St : SarSteps S Map) (b : Bell) (key : Option Noun) (subNed : Need) (goal : CGoalL S) :
    HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal ++ flattenNeed subNed) (do
      let nex ← simpleNextL goal
      let (out, pro) ← kerf nex
      emit ⟨[], [callOp b key Option.none (flattenNeed subNed) pro], Termin.hop (jmp0 out)⟩ : CM Map Nat)
      (fun x g => Fresh g (jmp0 x)) (fun _ => flattenNeed subNed) := by
  rcases key with _ | (a | ⟨h, t⟩) <;> simp only [callOp]
  all_goals
    refine HC.bind' (HC.weak (HC.frame (hcl_simpleNextL goal) stab_true (flattenNeed subNed))
      fun g h => ⟨h, trivial⟩) fun nex => ?_
    refine HC.bind' (HC.frame (HC.ofC (HT.weak (ht_kerf nex) fun _ h => h.1) (fun _ h => fresh_args h.1)
      (St.kerf nex)) stab_true (flattenNeed subNed)) fun a => ?_
    rcases a with ⟨out, pro⟩
    exact HC.conseq (hc_emit (P := fun g => Fresh g (jmp0 out) ∧ True) (ro := flattenNeed subNed) rfl
      (js_hop fun g h => h.1) (stab_and (stab_fresh _) stab_true) (by simp [trOp])
      (cnt_app_le (by simp [blockDefs, aliasDst])))
      (fun _ h => h) (fun _ _ h => h.2) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

/-! ## The direct branch -/

/-- **The direct branch of `callL` past the `sof` test**, for any call block
`m` that defines nothing of the callee's need. -/
theorem kxs_calPath (St : SarSteps S Map) (env : CallEnv) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (p q : Nomm) (b : Bell) (key : Option Noun) (bNed : NeedOrd) (hp : HRS (Map := Map) rp)
    (hq : HRS (Map := Map) rq) (goal : CGoalL S) (region : List Nat) :
    HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal) (callPathL env rp rq p q b key bNed goal region)
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) := by
  have hm : ∀ subNed, HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal ++ flattenNeed subNed)
      (callBlockL b key (flattenNeed subNed) goal) (fun x g => Fresh g (jmp0 x)) (fun _ => flattenNeed subNed) := by
    intro subNed
    rcases key with _ | k <;> cases goal
    all_goals first
      | exact kxs_callBlockDone b subNed
      | exact kxs_callBlockRest St b _ subNed _
  unfold callPathL
  refine HC.bind' (ksd_needOrd (stab_and (stab_gfl goal) (stab_lg goal)) bNed (sarG goal)) fun subNed => ?_
  refine HC.bind' (hm subNed) fun callBlock => ?_
  exact HC.conseq (ksd_bin St env.cod p hp (ksd_fol hq q (jmp0 callBlock) region)
    (ofSure ⟨subNed, HoonSet.empty⟩) region)
    (fun g h => ⟨h, ll_ofSure _ _⟩) (fun _ _ h => h)
    (fun y => by simp [sarR_ofSure]) (fun _ _ => Nat.le_refl _)

/-- **The direct call with `mono` `|`** (`callL` with a bell): the drop path
and the `%cal` / `%jmp` path. -/
theorem kxs_callL (St : SarSteps S Map) (env : CallEnv) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (p q : Nomm) (sup : Option Nomm) (b : Bell) (key : Option Noun) (hp : HRS (Map := Map) rp)
    (hq : HRS (Map := Map) rq) (goal : CGoalL S) (region : List Nat) :
    HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal)
      (callL env rp rq p q (some (b, key)) sup goal region : CM Map (NextL S))
      (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) := by
  have hdir : ∀ (goal : CGoalL S), (∀ laz th, goal = CGoalL.next laz th →
      (env.pure b && noneEquivalentL laz) = false) →
      HC (fun g => GFL (Map := Map) goal g ∧ LG goal g) (sarG goal)
        (callL env rp rq p q (some (b, key)) sup goal region : CM Map (NextL S))
        (fun nex g => Fresh g nex.th ∧ LG nex.goal g) (fun nex => sarR nex.laz) := fun goal hnd =>
    HC.ofRuns (fun g x g' h => (callL_direct hnd h).imp fun _ h => h.2) fun bNed => kxs_calPath St env p q b key bNed hp hq goal region
  by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
  · obtain ⟨laz, th, rfl, hd⟩ := hd
    unfold callL
    dsimp only
    simp only [hd, if_true]
    exact HC.conseq (ksd_bin St env.cod p hp (ksd_fol hq q th region) (ofSure Sure.bunt) region)
      (fun g h => ⟨h.1, ll_ofSure _ _⟩) (fun _ _ h => h)
      (fun y => by simp [sarR_ofSure, Sure.bunt, flattenNeed]) (fun _ _ => Nat.le_refl _)
  · exact hdir goal fun laz th e => Bool.eq_false_iff.mpr fun h' => hd ⟨laz, th, e, h'⟩

/-! ## The induction -/

/-- **The direct call with `mono` `|`, for `runLCM env false`** (`kxs_callL`
through `callLM_false`): the hypothesis `hdm` of `sarRunMb` at `mono` false. -/
theorem kxs_hdm (St : SarSteps S Map) (env : CallEnv) (sup : Option Nomm) (p q : Nomm) (b : Bell) (key : Option Noun)
    (hp : HRS (Map := Map) (runLCM (S := S) env false sup p)) (hq : HRS (Map := Map) (runLCM (S := S) env false sup q)) :
    HRS (Map := Map) (runLCM (S := S) env false sup (Nomm.n2 p q (some (b, key)))) := fun goal region => by
  unfold runLCM runLCG runLCX
  rw [callLM_false]
  exact kxs_callL St env p q sup b key hp hq goal region

/-- **Single assignment at run level with direct calls, `mono` `|`**: `HRS`
of every run of `runLCM env false` on `PlainD`. -/
theorem sarRunF_plainD (env : CallEnv) : ∀ (nm : Nomm), PlainD nm → ∀ (sup : Option Nomm),
    HRS (Map := Map) (runLCM (S := S) env false sup nm) :=
  sarRunMb env false ksd_steps (kxs_hdm ksd_steps env)

/-- **Single assignment at run level on `PlainN`** (`runLC env`): `sarRunMb`
at `mono` false (`runLCM_false`, `plainN_plainD`). -/
theorem sarRun_plainOf (env : CallEnv) (St : SarSteps S Map) : ∀ (nm : Nomm), PlainN nm → ∀ (sup : Option Nomm),
    HRS (Map := Map) (runLC (S := S) env sup nm) := fun nm h sup => by
  have e : runLC (S := S) (Map := Map) env sup nm = runLCM env false sup nm :=
    funext fun goal => funext fun region => (runLCM_false env nm sup goal region).symm
  rw [e]
  exact sarRunMb env false St (kxs_hdm St env) nm (plainN_plainD nm h) sup

/-- **`TopSAR` on `PlainD`** (the n-ary top run, `runLC`). -/
theorem topSAR_plainDF {env : CallEnv} {nm : Nomm} (hp : PlainD nm) : TopSAR S Map env nm := by
  unfold TopSAR
  intro nex g1 h
  rw [← runLCM_false env nm Option.none CGoalL.done []] at h
  obtain ⟨s1, -, c1⟩ := (sarRunF_plainD env nm hp Option.none CGoalL.done []).sc gen0 nex g1 ats_gen0
    ⟨trivial, trivial⟩ sarSt_gen0 h
  refine sar_sab s1 fun y => ?_
  have h1 := c1 y
  have h2 := fr_le_one (gen0 : Comp.Gen Map).re g1.re y
  rw [sarDc_gen0] at h1
  simp only [sarG, List.count_nil] at h1
  omega

/-! ## The top on `PlainN` -/

/-- **`TopSAR` on `PlainN`** (`topSAR_plainDF`, `plainN_plainD`). -/
theorem topSAR_plain_of (St : SarSteps S Map) {env : CallEnv} {nm : Nomm} (hp : PlainN nm) :
    TopSAR S Map env nm :=
  topSAR_plainDF (plainN_plainD nm hp)

/-- **`TopSAU` on `PlainN`**, from the walks' counts. -/
theorem topSAU_plain_of (St : SarSteps S Map) {env : CallEnv} {nm : Nomm} (hp : PlainN nm) :
    TopSAU S Map env nm := by
  unfold TopSAU
  intro nex g1 g2 o sub h hk
  have R := sarRun_plainOf env St nm hp Option.none CGoalL.done []
  obtain ⟨-, -, F1, -⟩ := R.ht.run gen0 nex g1 ats_gen0 ⟨trivial, trivial⟩ h
  obtain ⟨s1, l1, c1⟩ := R.sc gen0 nex g1 ats_gen0 ⟨trivial, trivial⟩ sarSt_gen0 h
  obtain ⟨s2, l2, c2⟩ := St.kerf nex (fresh_args F1) g1 (o, sub) g2 s1 hk
  refine sar_sab s2 fun y => ?_
  have := c1 y
  have := c2 y
  have := fr_add l1 l2 y
  have := fr_le_one (gen0 : Comp.Gen Map).re g2.re y
  rw [sarDc_gen0] at *
  simp only [sarG, List.count_nil] at *
  omega

/-- **`TopSAR` on `PlainN`** from the five open walk counts. -/
theorem topSAR_plainW (W : SarStepsW S Map) {env : CallEnv} {nm : Nomm} (hp : PlainN nm) : TopSAR S Map env nm :=
  topSAR_plain_of (sarSteps_of W) hp

/-- **`TopSAU` on `PlainN`** from the five open walk counts. -/
theorem topSAU_plainW (W : SarStepsW S Map) {env : CallEnv} {nm : Nomm} (hp : PlainN nm) : TopSAU S Map env nm :=
  topSAU_plain_of (sarSteps_of W) hp

end Raw
end SkaModel
end Formalization
