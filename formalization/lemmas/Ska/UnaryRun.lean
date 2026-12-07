import lemmas.Ska.UnaryRunSteps

/-!
# The whole-subject run in the run calculus: the count over `keyDK` (track U2, 2026-12-07)

`runLCH env snd true` (`+compile-unary`'s run, no ring) as the SECOND instance of the run calculus
(`kurs_run` is the first, over `runLCS2`): **`kur_runH`**, by induction on the nomm over a measure
family `Df` (`DFam`), at the identity lift and the constant invariant.  The shared cases are the
generic texts (`runLCH_eq_consG`, ...) and their count lemmas (`kur_consG`, ..., `kur_n12G`) at
`kuLift_id`, `gFam_const`, `kgId`; the run's own cases:

* `%2` (`callLM .. true`): `kur_callLMH`: the indirect call, the drop path and the paths of `mono` `|`
  are `callL`, counted by the soft call through its simulation (`kurs_callLS`, `callLS_sim`,
  `callLR_eq`); the direct call past the drop is `kur_callPathDM`;
* `%6` under `%next` (`sixNextLC`): `kur_sixNextLC`, the soft case `kurs_sixNext` through
  `sixNextLCS_sim`; the `%6` tail `finM`: `kur_finM`;
* `%mean` with no constant (`mono` `&`): the dynamic hint's text `n11dG` at `%mean` (`kur_n11dG`); with a
  constant: `kur_meanKH`, the soft case `kurs_meanS` through `meanS_simH`;
* `%3`, `%4`, `%5`: `kur_collapseForl`; `%12`: `kur_kerfReg`; `%0`, `%1`: `kur_runN0`, `kur_runN1`.

**`keyDK_runLCH`**: `GXD (keyDK _)` at the end of every run from `gen0` toward `%done`, at
`kur_runH dFam_keyDK`, as `keyDK_runLCS2` on the soft side.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-! ## The frame of the instance -/

/-- **`RunJ NoA` of the whole-subject run** with no ring (`runLCHR_args` at `runLCHR_noRing`). -/
theorem runJ_runLCH (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool) (mono : Bool)
    (nm : Nomm) (sup : Option Nomm) : RunJ NoA (runLCH (S := S) (Map := Map) env snd mono sup nm) := by
  have e : (runLCHR (S := S) (Map := Map) env snd mono sup nm) = runLCH env snd mono sup nm :=
    funext fun goal => funext fun region => runLCHR_noRing env hr snd mono nm sup goal region
  exact e ▸ runJ_noA (runLCHR_args env snd mono nm sup)

/-- **A `CM` run lifted into the soft run** keeps its count, over every stack at the constant invariant. -/
theorem kurRG_liftS {Γ : Type} {rp : CGoalL S → List Nat → CM Map (NextL S)} {D : Comp.Gen Map → Nat → Nat}
    (h : kurR (Map := Map) id (fun _ => True) rp D NoA) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    kurRG (Map := Map) GenSf.g (fun _ _ => True) R γ Gs (fun goal region => liftS (rp goal region)) D NoA
      (softX (Map := Map) fun _ => []) :=
  fun goal region hj => kuLift_liftS (h goal region hj)

theorem runJ_liftS {rp : CGoalL S → List Nat → CM Map (NextL S)} (h : RunJ NoA rp) :
    RunJ NoA (fun goal region => (liftS (rp goal region) : CMS Map (NextL S))) :=
  fun goal region s x s' hg e => h goal region s.g x s'.g hg (liftS_run e).1

/-- **The steps of the run at the identity lift and the constant invariant** (the count alone). -/
theorem kgId (Γ : Type) : KUStepsG (Γ := Γ) S Map id (fun m => m) (fun _ _ => True) where
  toKUBinI := kuBinI_true
  same _ := ⟨fun _ _ => keepI_true, fun _ _ _ => keepI_true⟩
  forl := by intros; exact keepI_true
  split := by intros; exact keepI_true
  into := by intros; exact keepI_true
  simpleNext := by intros; exact keepI_true
  pastIf := by intros; exact keepI_true
  lazyBound := by intros; exact keepI_true
  copyAll := by intros; exact keepI_true
  leaf := by intros; exact keepI_true
  hop := by intros; exact keepI_true
  fork := by intros; exact keepI_true
  forkSure := by intros; exact keepI_true
  sect := by intros; exact keepI_true
  hopJoin := by intros; trivial
  pastFork := by intros; exact keepI_true
  rst {_ _ γ _} _ h := ⟨γ, h, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩

/-! ## The run's own cases -/

/-- **The case `%2` of the whole-subject run at every measure** (`callLM .. true`, no ring): `callL`
(the indirect call, the drop path) through the soft call's simulation, `callPathDM` past the drop. -/
theorem kur_callLMH {D : Comp.Gen Map → Nat → Nat} (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (env : CallEnv)
    (hr : ∀ b, env.ring b = Option.none) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : kurR (Map := Map) id (fun _ => True) rp D NoA) (hq : kurR (Map := Map) id (fun _ => True) rq D NoA)
    (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (p q : Nomm) (info : Option (Bell × Option Noun)) (sup : Option Nomm)
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) :
    kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal) (callLM env true rp rq p q info sup goal region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D := by
  have hL : ∀ info', kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal) (callL env rp rq p q info' sup goal region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D := fun info' => by
    rw [← callLR_eq env rp rq p q (fun b _ _ => hr b) sup goal region]
    exact kurT_ofSimS (kurs_callLS Dx St (gFam_const _) (kgTrue (S := S) (Map := Map) Unit) env (kurRG_liftS hp)
      (kurRG_liftS hq) (runJ_liftS hpa) (runJ_liftS hqa) p q info' sup goal region hgj [] () [])
      (callLS_sim (le := true) env (fun _ _ => simS_liftS _) (fun _ _ => simS_liftS _) p q info' sup goal region
        (fun _ _ _ _ => trivial))
  rcases info with _ | ⟨b, key⟩
  · exact hL Option.none
  · show kurT (Map := Map) id (fun _ => True) (LG goal) (sarG goal) (callDM env rp rq p q b key goal region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D
    by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
    · obtain ⟨laz, th, rfl, hb⟩ := hd
      have e : (callDM env rp rq p q b key (CGoalL.next laz th) region : CM Map (NextL S)) =
          callL env rp rq p q (some (b, key)) sup (CGoalL.next laz th) region := by
        simp only [callDM, callL, hb, if_true]
      rw [e]; exact hL _
    · intro g x g' pg e
      obtain ⟨bNed, -, e'⟩ := callDM_direct (fun laz th hg => Bool.eq_false_iff.mpr fun h => hd ⟨laz, th, hg, h⟩) e
      exact kur_callPathDM Dx St env p q b key bNed hp hq hpa hqa goal hgj region g x g' pg e'

/-- **The case `%6` under `%next` of the whole-subject run at every measure** (`sixNextLC`): the soft
case `kurs_sixNext` through `sixNextLCS_sim`. -/
theorem kur_sixNextLC {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)} (hp : kurR (Map := Map) id (fun _ => True) rp (Df K) NoA)
    (hq : ∀ K, kurR (Map := Map) id (fun _ => True) rq (Df K) NoA) (hr : kurR (Map := Map) id (fun _ => True) rr (Df K) NoA)
    (hpa : RunJ NoA rp) (p q r : Nomm) (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (hth : NoA th) :
    kurT (Map := Map) id (fun _ => True) (fun g => LL laz g) (sarR laz) (sixNextLC cod rp rq rr p q r fuel laz th region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) (Df K) :=
  kurT_ofSimS (kurs_sixNext Fm Dx St Ss (gFam_const _) (kgTrue (S := S) (Map := Map) Unit) cod (fun _ _ => false)
      (kurRG_liftS hp) (fun K => kurRG_liftS (hq K)) (kurRG_liftS hr) (runJ_liftS hpa) p q r fuel laz th region hth [] () [])
    (sixNextLCS_sim (le := false) cod (fun _ _ => false) (fun _ _ => simS_liftS _) (fun _ _ => simS_liftS _)
      (fun _ _ => simS_liftS _) p q r fuel laz th region)

/-- **`%mean` with a constant: `meanS` simulates the whole-subject run's case** where the latter answers
(it crashes where `snd p ~` is `|`, where `meanS` makes a soft entry). -/
theorem meanS_simH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (region : List Nat)
    (p : Nomm) (b : Bell) (q : Nomm) (body : Noun) (k : Option Noun) (n : Noun) (hk : meanKonst env b k = some n)
    (goal : CGoalL S) :
    SimS (meanS env snd region (fun goal region => liftS (runLCH (Map := Map) env snd true sup p goal region))
      (fun goal region => liftS (runLCH env snd true sup q goal region)) p b q body k goal)
      (runLCH env snd true sup (Nomm.mean p b q body k) goal region) true := by
  simp only [meanS, meanBNed, runLCH, hk]
  refine simS_bind (simS_liftS _) fun subNed => simS_bind (simS_liftS _) fun nex => simS_bind (simS_liftS _) fun nex =>
    simS_bind (simS_liftS _) fun epil => simS_bind (simS_liftS _) fun nexFol1 => simS_bind (simS_liftS _) fun nexFol2 =>
    simS_bind (simS_liftS _) fun prol => ?_
  cases hs : snd p NeedOrd.none
  · simp only [Bool.not_false, if_true]; exact simS_le_none
  · simp only [Bool.not_true, Bool.false_eq_true, if_false, if_true, pure_bind]
    exact simS_bind (simS_liftS _) fun _ => simS_liftS _

/-! ## The induction -/

/-- **Every run of the whole-subject run** (`runLCH env snd true`, no ring) from an `LG` goal whose jumps
pass nothing returns an `LG` result, grows `re` and `bo`, and has the count from the goal's tree to the
result's at every measure of the family `Df` (the second instance of the calculus; `kurs_run` is the
first). -/
theorem kur_runH {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) (Dx : ∀ K, DAx (Map := Map) (Df K))
    (St : ∀ K, KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (env : CallEnv) (hr : ∀ b, env.ring b = Option.none)
    (snd : Nomm → NeedOrd → Bool) :
    ∀ (K : Nat → Bool) (nm : Nomm) (sup : Option Nomm),
      kurR (Map := Map) id (fun _ => True) (runLCH (S := S) env snd true sup nm) (Df K) NoA
  | K, Nomm.cons p q, sup, goal, region, hgj => by
    rw [runLCH_eq_consG]
    exact kur_consG (Dx K) kuLift_id (gFam_const _) (kgId Unit) (St K) env.cod
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p q goal region hgj [] () []
  | K, Nomm.n0 ax, sup, goal, region, hgj => kur_runN0 (Dx K) env sup ax goal region
  | K, Nomm.n1 k, sup, goal, region, hgj => kur_runN1 (Dx K) (St K) env sup k goal region
  | K, Nomm.n2 p q info, sup, goal, region, hgj =>
    kur_callLMH (Dx K) (St K) env hr (kur_runH Fm Dx St Ss env hr snd K p sup) (kur_runH Fm Dx St Ss env hr snd K q sup)
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p q info sup goal region hgj
  | K, Nomm.n3 p, sup, goal, region, hgj => by
    rw [runLCH_eq_n3G]
    exact kur_n3G (Dx K) kuLift_id (kgId Unit) (St K) (fun nex _ _ _ => kur_collapseForl (Dx K) nex)
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) goal region hgj [] () []
  | K, Nomm.n4 p, sup, goal, region, hgj => by
    rw [runLCH_eq_n4G]
    exact kur_n4G (Dx K) kuLift_id (kgId Unit) (fun nex _ _ _ => kur_collapseForl (Dx K) nex)
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) goal region hgj [] () []
  | K, Nomm.n5 p q, sup, goal, region, hgj => by
    rw [runLCH_eq_n5G]
    exact kur_n5G (Dx K) kuLift_id (gFam_const _) (kgId Unit) (St K) env.cod (fun nex _ _ _ => kur_collapseForl (Dx K) nex)
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p goal region hgj [] () []
  | K, Nomm.n6 p q r, sup, goal, region, hgj => by
    cases goal with
    | next laz th =>
      exact kur_sixNextLC Fm (Dx K) (St K) Ss env.cod (kur_runH Fm Dx St Ss env hr snd K p sup)
        (fun K' => kur_runH Fm Dx St Ss env hr snd K' q sup) (kur_runH Fm Dx St Ss env hr snd K r sup)
        (runJ_runLCH env hr snd true p sup) p q r 3 laz th region hgj.th
    | pick z o =>
      rw [runLCH_eq_n6G env snd sup region true p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G (Dx K) kuLift_id (gFam_const _) (kgId Unit) (Ss K) env.cod
        (fun nexCond lazy _ _ _ hj => kur_finM (Dx K) (St K) nexCond lazy hj)
        (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
        (kurRG_const (kur_runH Fm Dx St Ss env hr snd K r sup)) (runJ_runLCH env hr snd true p sup)
        (runJ_runLCH env hr snd true q sup) (runJ_runLCH env hr snd true r sup) p _ rfl (fun _ _ h => by cases h) region hgj
        [] () []
    | done =>
      rw [runLCH_eq_n6G env snd sup region true p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G (Dx K) kuLift_id (gFam_const _) (kgId Unit) (Ss K) env.cod
        (fun nexCond lazy _ _ _ hj => kur_finM (Dx K) (St K) nexCond lazy hj)
        (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
        (kurRG_const (kur_runH Fm Dx St Ss env hr snd K r sup)) (runJ_runLCH env hr snd true p sup)
        (runJ_runLCH env hr snd true q sup) (runJ_runLCH env hr snd true r sup) p _ rfl (fun _ _ h => by cases h) region hgj
        [] () []
  | K, Nomm.n7 p q, sup, goal, region, hgj =>
    kur_bindE (kur_runH Fm Dx St Ss env hr snd K q (some p) goal region hgj)
      ((runJ_runLCH env hr snd true q (some p)).ends region hgj)
      fun nex hn => kur_conseq (kur_runH Fm Dx St Ss env hr snd K p sup nex.goal region (goalJ_next hn))
        (fun _ h => h) (fun _ _ h => h) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  | K, Nomm.n10 a v q, sup, goal, region, hgj => by
    rw [runLCH_eq_n10G]
    exact kur_n10G (Dx K) kuLift_id (gFam_const _) (kgId Unit) (St K) env.cod
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K v sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
      (runJ_runLCH env hr snd true v sup) (runJ_runLCH env hr snd true q sup) a v q goal region hgj [] () []
  | K, Nomm.n11s tag q body, sup, goal, region, hgj => by
    rw [runLCH_eq_n11sG]
    exact kur_n11sG (Dx K) kuLift_id (kgId Unit) snd (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
      (runJ_runLCH env hr snd true q sup) tag q body goal region hgj [] () []
  | K, Nomm.n11d tag h q body, sup, goal, region, hgj => by
    rw [runLCH_eq_n11dG]
    exact kur_n11dG (Dx K) kuLift_id (gFam_const _) (kgId Unit) (St K) env.cod snd
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K h sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
      (runJ_runLCH env hr snd true h sup) (runJ_runLCH env hr snd true q sup) tag h q body goal region hgj [] () []
  | K, Nomm.mean p b q body k, sup, goal, region, hgj => by
    cases hk : meanKonst env b k with
    | none =>
      have e : (runLCH (S := S) (Map := Map) env snd true sup (Nomm.mean p b q body k) goal region) =
          n11dG (fun m => m) env.cod snd (runLCH env snd true sup p) (runLCH env snd true sup q) Tag.mean p q body goal
            region := by
        have hd : hintDynamic Tag.mean = true := by decide
        simp only [runLCH, hk, n11dG, hd, if_true, Bool.not_true, Bool.false_eq_true, if_false]
      rw [e]
      exact kur_n11dG (Dx K) kuLift_id (gFam_const _) (kgId Unit) (St K) env.cod snd
        (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
        (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) Tag.mean p q body goal region hgj [] () []
    | some n =>
      exact kurT_ofSimS (kurs_meanS (Dx K) (St K) (gFam_const _) (kgTrue (S := S) (Map := Map) Unit) env snd region
        (kurRG_liftS (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_liftS (kur_runH Fm Dx St Ss env hr snd K q sup))
        (runJ_liftS (runJ_runLCH env hr snd true p sup)) (runJ_liftS (runJ_runLCH env hr snd true q sup)) p b q body k goal
        hgj [] () []) (meanS_simH env snd sup region p b q body k n hk goal)
  | K, Nomm.n12 p q, sup, goal, region, hgj => by
    rw [runLCH_eq_n12G]
    exact kur_n12G (Dx K) kuLift_id (gFam_const _) (kgId Unit) (St K) env.cod
      (fun nex _ _ _ hn => kur_kerfReg (Dx K) nex hn)
      (kurRG_const (kur_runH Fm Dx St Ss env hr snd K p sup)) (kurRG_const (kur_runH Fm Dx St Ss env hr snd K q sup))
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p goal region hgj [] () []

/-! ## The count at the end of the whole-subject run -/

/-- **`GXD keyDK` at the end of every whole-subject run from `gen0` toward `%done`** (no ring):
`kur_runH` over the family `keyDK`, as `keyDK_runLCS2` on the soft side. -/
theorem keyDK_runLCH [MapKeys Map] (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) {nex : NextL S} {g1 : Comp.Gen Map}
    (h : runLCH (S := S) (Map := Map) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1)) :
    GXD (keyDK fun _ => false) g1 (sarR nex.laz) := by
  have G := gxd_of_kurT (kur_runH dFam_keyDK dAx_keyDK kuSteps_keyDK (fun K => kuStepsS (dAx_keyDK K)) env hr snd
    (fun _ => false) nm Option.none CGoalL.done [] goalJ_done) trivial h
    (by show GXD (keyDK fun _ => false) gen0 ([] ++ []); exact gxd_keyDK_gen0)
  exact gxd_sub G fun y => by simp

#check @runJ_runLCH
#check @kurRG_liftS
#check @runJ_liftS
#check @kgId
#check @kur_callLMH
#check @kur_sixNextLC
#check @meanS_simH
#check @kur_runH
#check @keyDK_runLCH
#print axioms kur_runH
#print axioms keyDK_runLCH

end Raw
end SkaModel
end Formalization
