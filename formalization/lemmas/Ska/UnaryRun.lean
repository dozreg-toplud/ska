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

/-- **A `CM` run lifted into the soft run** keeps its count, and (track U3) a stack family at
`SoftNE ∨ IG`: from an empty soft map the lifted run is the `CM` run at `IG` read at the empty map, and a
non-empty map stays (`liftS` does not touch it).  At the constant family it is the count alone.  Track C14: under
the stack tie of the switch `Sm` (`KRT`; the old form at `false`). -/
theorem kurRG_liftS {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {rp : CGoalL S → List Nat → CM Map (NextL S)}
    {D : Comp.Gen Map → Nat → Nat} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)} {Sm : Bool}
    (h : KRT Dl Sm R Gs D (kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs rp D NoA)) :
    KRT Dl Sm R Gs D (kurRG (Map := Map) GenSf.g (fun Gs s => SoftNE s ∨ IG Gs s) R γ Gs
      (fun goal region => liftS (rp goal region)) D NoA (softX (Map := Map) fun _ => [])) :=
  KRT.mk fun hT goal region hj s x s' p e => by
    obtain ⟨e', hs⟩ := liftS_run e
    obtain ⟨l, b, c, q, i⟩ := KRT.app h hT goal region hj s.g x s'.g p e'
    refine ⟨l, b, fun y => by simpa [softX] using c y, q, fun hi gx => ?_⟩
    by_cases hn : SoftNE s
    · exact Or.inl (by unfold SoftNE at hn ⊢; rw [hs]; exact hn)
    · have e1 := ofGen_of_not_softNE hn
      have hn' : ¬ SoftNE s' := by unfold SoftNE at hn ⊢; rw [hs]; exact hn
      have e2 := ofGen_of_not_softNE hn'
      refine Or.inr ?_
      rw [e2]
      rw [e1] at hi
      exact i (hi.resolve_left fun h => h rfl) (by simpa [softX] using gx)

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
  hopJoin := by intros; trivial
  pastFork := by intros; exact keepI_true
  rst {_ _ γ _} _ h := ⟨γ, h, trivial⟩
  ckAny _ _ γ := ⟨γ, trivial⟩

/-! ## The run's own cases -/

section Fam
variable {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
  {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
  {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool}
  {Dl : Option (Comp.Gen Map → Nat → Nat)} {Fl : Option (Γ → Γ → Prop)} {Fk : Bool} {Cs : Bool}
  {Ml : Option (Comp.Gen Map → Nat → Nat)}

/-- **The case `%2` of the whole-subject run at every measure** (`callLM .. true`, no ring): `callL`
(the indirect call, the drop path) through the soft call's simulation, `callPathDM` past the drop.
Track U3: over the goal stack of a family `IG` read at the empty soft map (the soft call at
`SoftNE ∨ IG`, `kur_ofOr`), the call blocks by `MonoKeep`.  Track C14: at the bundle's switch `Sm` (sub-runs under
`KRT`, the tie `hT`; `kur_sixNextLC` and `kur_callPathDM` alike).  Track C16: at every `Op`, `Hg`, `Ac`, `Nr`, `Dl`, `Fl`
(`kur_sixNextLC` alike). -/
theorem kur_callLMH [OpBase true Op] {Fr : Option (FrP Γ)} [FlInh Fr Fl] (Fg : GFam IG Fr Fl)
    (Kg : KUStepsGS S Map IG (fun _ => []) Ck True runKH false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs))
    (Mk : MonoKeep (fun Gs (g : Comp.Gen Map) => IG Gs (GenSf.ofGen g)) Ml) {D : Comp.Gen Map → Nat → Nat}
    (Dx : DAx (Map := Map) D) (St : KUSteps S Map D) (env : CallEnv)
    (hr : ∀ b, env.ring b = Option.none) {rp rq : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs rp (addD D F) NoA))
    (hq : ∀ F R γ Gs, KRT Dl Sm R Gs (addD D F) (kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs rq (addD D F) NoA))
    (hpa : RunJ NoA rp) (hqa : RunJ NoA rq) (p q : Nomm) (info : Option (Bell × Option Noun)) (sup : Option Nomm)
    (goal : CGoalL S) (region : List Nat) (hgj : GoalJ NoA goal) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (hT : TieD Dl Sm R Gs D := by exact trivial)
    (hMl : ∀ f, Ml = some f → ∀ g y, f g y ≤ D g y := by exact fun _ e => nomatch e) :
    kurT (Map := Map) id (fun g => IG ((goal, R, γ) :: Gs) (GenSf.ofGen g)) (LG goal) (sarG goal)
      (callLM env true rp rq p q info sup goal region) (fun x g => LG x.goal g) (fun x => sarR x.laz) D (fun _ => [])
      (fun x g => IG ((x.goal, R, γ) :: Gs) (GenSf.ofGen g)) := by
  have hL : ∀ info', kurT (Map := Map) id (fun g => IG ((goal, R, γ) :: Gs) (GenSf.ofGen g)) (LG goal) (sarG goal)
      (callL env rp rq p q info' sup goal region) (fun x g => LG x.goal g) (fun x => sarR x.laz) D (fun _ => [])
      (fun x g => IG ((x.goal, R, γ) :: Gs) (GenSf.ofGen g)) := fun info' => by
    rw [← callLR_eq env rp rq p q (fun b _ _ => hr b) sup goal region]
    exact kur_ofOr (kur_ofSimS (kurs_callLS Dx St (Fg.or _) ((kgNE Γ).or Kg softNE_sixHistH softNE_ofBranch (hgOn_of fun _ _ _ _ _ _ _ e h => softNE_tailBondS e h)
      (hgOn_of fun _ _ _ h hn => epilHist_orNE h hn)) env (fun F R γ Gs => kurRG_liftS (hp F R γ Gs))
      (fun F R γ Gs => kurRG_liftS (hq F R γ Gs)) (runJ_liftS hpa) (runJ_liftS hqa) p q info' sup goal region hgj R γ Gs hT)
      (callLS_sim (le := true) env (fun _ _ => simS_liftS _) (fun _ _ => simS_liftS _) p q info' sup goal region
        (fun _ _ _ _ => trivial)))
  rcases info with _ | ⟨b, key⟩
  · exact hL Option.none
  · show kurT (Map := Map) id _ (LG goal) (sarG goal) (callDM env rp rq p q b key goal region)
      (fun x g => LG x.goal g) (fun x => sarR x.laz) D (fun _ => []) _
    by_cases hd : ∃ laz th, goal = CGoalL.next laz th ∧ (env.pure b && noneEquivalentL laz) = true
    · obtain ⟨laz, th, rfl, hb⟩ := hd
      have e : (callDM env rp rq p q b key (CGoalL.next laz th) region : CM Map (NextL S)) =
          callL env rp rq p q (some (b, key)) sup (CGoalL.next laz th) region := by
        simp only [callDM, callL, hb, if_true]
      rw [e]; exact hL _
    · intro g x g' pg e
      obtain ⟨bNed, -, e'⟩ := callDM_direct (fun laz th hg => Bool.eq_false_iff.mpr fun h => hd ⟨laz, th, hg, h⟩) e
      exact kur_callPathDM (Fg.ofGen) (Kg.toKUStepsG.ofLiftS) Mk Dx St env p q b key bNed hp hq hpa hqa goal hgj region
        R γ Gs hT hMl g x g' pg e'

/-- **The case `%6` under `%next` of the whole-subject run at every measure** (`sixNextLC`): the soft
case `kurs_sixNext` through `sixNextLCS_sim`; track U3: over the goal stack of a family (at `SoftNE ∨ IG`);
track U4: at a bundle reading the arm's history (`True`, `runKH`), whose branch runs are whole-subject runs
(`hrun`). -/
theorem kur_sixNextLC [OpBase true Op] {Fr : Option (FrP Γ)} [FlInh Fr Fl] (Fg : GFam IG Fr Fl)
    (Kg : KUStepsGS S Map IG (fun _ => []) Ck True runKH false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs))
    {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} [DLo Dl Df] (Fm : DFam Df) {K : Nat → Bool}
    (Dx : DAx (Map := Map) (Df K)) (St : KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (cod : Bell → Option Bool)
    {rp rq rr : CGoalL S → List Nat → CM Map (NextL S)}
    (hp : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs rp (addD (Df K) F) NoA))
    (hq : ∀ K F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs rq (addD (Df K) F) NoA))
    (hr : ∀ F R γ Gs, KRT Dl Sm R Gs (addD (Df K) F) (kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs rr (addD (Df K) F) NoA))
    (hpa : RunJ NoA rp)
    (hrun : SixRuns (fun goal region => liftS (rq goal region)) (fun goal region => liftS (rr goal region)) runKH)
    (p q r : Nomm) (fuel : Nat) (laz : Lazy S) (th : Jmp) (region : List Nat) (hth : NoA th)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (hT : TieD Dl Sm R Gs (Df K) := by exact trivial) :
    kurT (Map := Map) id (fun g => IG ((CGoalL.next laz th, R, γ) :: Gs) (GenSf.ofGen g)) (fun g => LL laz g) (sarR laz)
      (sixNextLC cod rp rq rr p q r fuel laz th region) (fun x g => LG x.goal g) (fun x => sarR x.laz) (Df K) (fun _ => [])
      (fun x g => IG ((x.goal, R, γ) :: Gs) (GenSf.ofGen g)) :=
  kur_ofOr (kur_ofSimS (kurs_sixNext Fm Dx St Ss (Fg.or _) ((kgNE Γ).or Kg softNE_sixHistH softNE_ofBranch (hgOn_of fun _ _ _ _ _ _ _ e h => softNE_tailBondS e h)
      (hgOn_of fun _ _ _ h hn => epilHist_orNE h hn)) cod (fun _ _ => false)
      (fun F R γ Gs => kurRG_liftS (hp F R γ Gs)) (fun K F R γ Gs => kurRG_liftS (hq K F R γ Gs))
      (fun F R γ Gs => kurRG_liftS (hr F R γ Gs)) (runJ_liftS hpa) p q r fuel laz th region hth R γ Gs (fun _ => hrun) hT)
    (sixNextLCS_sim (le := false) cod (fun _ _ => false) (fun _ _ => simS_liftS _) (fun _ _ => simS_liftS _)
      (fun _ _ => simS_liftS _) p q r fuel laz th region))

end Fam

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
first).  Track U3: over the goal stack of a family `IG` of the soft run's steps (`Fg`, `Kg`) read at the
empty soft map, with `MonoKeep` for the call blocks of `mono` `&`; at the constant family it is the count
alone (`keyDK_runLCH`).  Track C9x: at every measure `addD (Df K) F` of registers `F` held outside (as
`kurs_runCn`): every sub-run is framed by `kur_frameX`, so it reads the registers its callers hold; `kur_runH`
is the instance at `F = []`.  Track C14 (C9y 7.2 step 4): at the bundle's switch `Sm`, from the stack tie
`TieD Dl Sm R Gs` (C9y), each sub-run by `kurRG_sub` (framed, under `KRT` at every further `F'`), as `kurs_runCn`;
`kur_runH` is the instance at `F = []`, `Sm = false`.  Track C16 (C11 3, C15 3): at every op class `Op`, ghost laws `Hg`, `Ac`,
narrowing switch `Nr`, floor `Dl` and frame law `Fl` of the bundle, under `[OpBase true Op] [HintOk Op Hg] [DLo Dl Df]
[FlInh Fr Fl]` (instances at the defaults), as `kurs_runCn`; the soft cases read `KUStepsGS.or` there. -/
theorem kur_runHAdd {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Pd : Option (Γ → Nat → Γ)} {Sm : Bool}
    {Op : Option (Pole → Prop)} {Hg : Option (Γ → Pole → Γ)} {Ac : Option (Γ → Nat → Γ)} {Nr : Bool} {Ns : Bool} {Fk : Bool} {Cs : Bool}
    {Dl : Option (Comp.Gen Map → Nat → Nat)} {Fl : Option (Γ → Γ → Prop)} [OpBase true Op] [HintOk Op Hg]
    {Fr : Option (FrP Γ)} [FlInh Fr Fl] (Fg : GFam IG Fr Fl)
    (Kg : KUStepsGS S Map IG (fun _ => []) Ck True runKH false true Pd Sm Op Hg Ac Nr Dl (Ns := Ns) (Fk := Fk) (Cs := Cs))
    {Ml : Option (Comp.Gen Map → Nat → Nat)} (Mk : MonoKeep (fun Gs (g : Comp.Gen Map) => IG Gs (GenSf.ofGen g)) Ml)
    {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} [DLo Dl Df] [DLo Ml Df] (Fm : DFam Df) (Dx : ∀ K, DAx (Map := Map) (Df K))
    (St : ∀ K, KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (env : CallEnv) (hr : ∀ b, env.ring b = Option.none)
    (snd : Nomm → NeedOrd → Bool) :
    ∀ (K : Nat → Bool) (nm : Nomm) (sup : Option Nomm) (F : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      TieD Dl Sm R Gs (addD (Df K) F) →
      kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs (runLCH (S := S) env snd true sup nm) (addD (Df K) F) NoA
  | K, Nomm.cons p q, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_consG]
    exact kur_consG ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((St K).addD F) env.cod (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p q goal region hgj R γ Gs hT
  | K, Nomm.n0 ax, sup, F, R, γ, Gs, hT, goal, region, hgj =>
    kur_addI (kur_runN0 ((Dx K).addD F) env sup ax goal region)
      (keepI_ofNoD (Kg.toKUStepsG.ofLiftS.leaf env sup (Nomm.n0 ax) goal region R γ Gs (Or.inl ⟨ax, rfl⟩) hgj))
  | K, Nomm.n1 k, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    cases goal with
    | next laz th =>
      show kurT id _ _ _ (do let o ← medeL th k laz; pure (⟨ofSure Sure.bunt, jmp0 o⟩ : NextL S)) _ _ _ _ _
      refine kur_bind (kur_conseq (kur_addI (kur_conseq (((St K).addD F).mede th k laz) (P' := fun _ => True) (fun _ _ => trivial)
        (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _))
        (keepI_ofNoD (keepI_ofSimS (P := fun _ => True) (Kg.mede th k laz R γ Gs hgj.th) (le := false) fun g =>
          medeLS_lifts HoonMap.empty th k laz
            (fun o => Compiler.lazyAll_of (fun o' _ => Or.inl (HoonMap.get_empty _)) o _) g)))
        (fun _ _ => trivial) (fun _ _ h => h) (fun _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)) fun o => ?_
      exact kur_pure (fun _ _ => lg_ofSure _ _ _) fun y => by rw [kur_sarR_bunt]; exact Nat.le_refl _
    | pick z o =>
      exact kur_addI (kur_runN1 ((Dx K).addD F) ((St K).addD F) env sup k _ region)
        (keepI_ofNoD (Kg.toKUStepsG.ofLiftS.leaf env sup (Nomm.n1 k) (CGoalL.pick z o) region R γ Gs
          (Or.inr ⟨k, rfl, fun _ _ h => by cases h⟩) hgj))
    | done =>
      exact kur_addI (kur_runN1 ((Dx K).addD F) ((St K).addD F) env sup k _ region)
        (keepI_ofNoD (Kg.toKUStepsG.ofLiftS.leaf env sup (Nomm.n1 k) CGoalL.done region R γ Gs
          (Or.inr ⟨k, rfl, fun _ _ h => by cases h⟩) hgj))
  | K, Nomm.n2 p q info, sup, F, R, γ, Gs, hT, goal, region, hgj =>
    kur_callLMH Fg Kg Mk ((Dx K).addD F) ((St K).addD F) env hr (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p q info sup goal region hgj R γ Gs hT
      (DLo.at (Dl := Ml) K F)
  | K, Nomm.n3 p, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n3G]
    exact kur_n3G ((Dx K).addD F) kuLift_id Kg.toKUStepsG.ofLiftS ((St K).addD F) (fun nex R' γ' Gs' E => kur_collapseForl Kg ((Dx K).addD F) nex R' γ' Gs' E) (kur_colForlU Kg _)
      (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) goal region hgj R γ Gs hT
  | K, Nomm.n4 p, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n4G]
    exact kur_n4G ((Dx K).addD F) kuLift_id Kg.toKUStepsG.ofLiftS (fun nex R' γ' Gs' E => kur_collapseForl Kg ((Dx K).addD F) nex R' γ' Gs' E) (kur_colIncU Kg _)
      (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) goal region hgj R γ Gs hT
  | K, Nomm.n5 p q, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n5G]
    exact kur_n5G ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((St K).addD F) env.cod
      (fun nex R' γ' Gs' E => kur_collapseForl Kg ((Dx K).addD F) nex R' γ' Gs' E) (kur_colForlU Kg _) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p goal region hgj R γ Gs hT
  | K, Nomm.n6 p q r, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    cases goal with
    | next laz th =>
      exact kur_sixNextLC Fg Kg (Fm.addD F) ((Dx K).addD F) ((St K).addD F) (fun K => (Ss K).addD F) env.cod (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (fun K' => kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K' q sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K r sup) F)
        (runJ_runLCH env hr snd true p sup) ⟨env, snd, sup, q, r, runKH_eq hr snd sup q, runKH_eq hr snd sup r⟩ p q r 3 laz th region
        hgj.th R γ Gs hT
    | pick z o =>
      rw [runLCH_eq_n6G env snd sup region true p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((Ss K).addD F) env.cod
        (fun nexCond lazy R' γ' Gs' hj => kur_finM Kg ((Dx K).addD F) ((St K).addD F) nexCond lazy hj R' γ' Gs')
        (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K r sup) F) (runJ_runLCH env hr snd true p sup)
        (runJ_runLCH env hr snd true q sup) (runJ_runLCH env hr snd true r sup) p _ rfl (fun _ _ h => by cases h) region hgj
        R γ Gs (fun _ _ _ _ _ _ _ => trivial) hT
    | done =>
      rw [runLCH_eq_n6G env snd sup region true p q r _ (fun _ _ h => by cases h)]
      exact kur_n6G ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((Ss K).addD F) env.cod
        (fun nexCond lazy R' γ' Gs' hj => kur_finM Kg ((Dx K).addD F) ((St K).addD F) nexCond lazy hj R' γ' Gs')
        (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K r sup) F) (runJ_runLCH env hr snd true p sup)
        (runJ_runLCH env hr snd true q sup) (runJ_runLCH env hr snd true r sup) p _ rfl (fun _ _ h => by cases h) region hgj
        R γ Gs (fun _ _ _ _ _ _ _ => trivial) hT
  | K, Nomm.n7 p q, sup, F, R, γ, Gs, hT, goal, region, hgj =>
    kur_bindE (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q (some p) F R γ Gs hT goal region hgj)
      ((runJ_runLCH env hr snd true q (some p)).ends region hgj)
      fun nex hn => kur_conseq (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup F R γ Gs hT nex.goal region (goalJ_next hn))
        (fun _ h => h) (fun _ _ h => h) (fun y => Nat.le_refl _) (fun _ _ => Nat.le_refl _)
  | K, Nomm.n10 a v q, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n10G]
    exact kur_n10G ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((St K).addD F) env.cod (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K v sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true v sup) (runJ_runLCH env hr snd true q sup) a v q goal region hgj R γ Gs hT
  | K, Nomm.n11s tag q body, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n11sG]
    exact kur_n11sG ((Dx K).addD F) kuLift_id Kg.toKUStepsG.ofLiftS snd (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true q sup) tag q body goal region hgj R γ Gs hT
  | K, Nomm.n11d tag h q body, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n11dG]
    exact kur_n11dG ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((St K).addD F) env.cod snd (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K h sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true h sup) (runJ_runLCH env hr snd true q sup) tag h q body goal region hgj R γ Gs hT
  | K, Nomm.mean p b q body k, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    cases hk : meanKonst env b k with
    | none =>
      have e : (runLCH (S := S) (Map := Map) env snd true sup (Nomm.mean p b q body k) goal region) =
          n11dG (fun m => m) env.cod snd (runLCH env snd true sup p) (runLCH env snd true sup q) Tag.mean p q body goal
            region := by
        have hd : hintDynamic Tag.mean = true := by decide
        simp only [runLCH, hk, n11dG, hd, if_true, Bool.not_true, Bool.false_eq_true, if_false]
      rw [e]
      exact kur_n11dG ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((St K).addD F) env.cod snd (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
        (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) Tag.mean p q body goal region hgj R γ Gs hT
    | some n =>
      exact kur_ofOr (kur_ofSimS (kurs_meanS ((Dx K).addD F) ((St K).addD F) (Fg.or _) ((kgNE Γ).or Kg softNE_sixHistH softNE_ofBranch (hgOn_of fun _ _ _ _ _ _ _ e h => softNE_tailBondS e h)
      (hgOn_of fun _ _ _ h hn => epilHist_orNE h hn)) env snd region
        (fun F' R' γ' Gs' => kurRG_liftS (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F F' R' γ' Gs')) (fun F' R' γ' Gs' => kurRG_liftS (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F F' R' γ' Gs'))
        (runJ_liftS (runJ_runLCH env hr snd true p sup)) (runJ_liftS (runJ_runLCH env hr snd true q sup)) p b q body k goal
        hgj R γ Gs (fun _ => ⟨env, snd, sup, runKH_eq hr snd sup q⟩) hT) (meanS_simH env snd sup region p b q body k n hk
        goal))
  | K, Nomm.n12 p q, sup, F, R, γ, Gs, hT, goal, region, hgj => by
    rw [runLCH_eq_n12G]
    exact kur_n12G ((Dx K).addD F) kuLift_id Fg.ofGen Kg.toKUStepsG.ofLiftS ((St K).addD F) env.cod
      (fun nex R' γ' Gs' hn => kur_kerfReg Kg ((Dx K).addD F) nex hn (fun _ h => h) R' γ' Gs') (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K p sup) F) (kurRG_sub Fg.ofGen (kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K q sup) F)
      (runJ_runLCH env hr snd true p sup) (runJ_runLCH env hr snd true q sup) p goal region hgj R γ Gs hT


/-- **The whole-subject run over every nomm** (`kur_runHAdd` at no register added): the statement before track
C9x, kept because `RawInvCLKIMidH` (track H's, running now) calls it positionally. -/
theorem kur_runH {Γ : Type} {IG : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Pd : Option (Γ → Nat → Γ)}
    {Fr : Option (FrP Γ)} (Fg : GFam IG Fr) (Kg : KUStepsGS S Map IG (fun _ => []) Ck True runKH (Pd := Pd))
    (Mk : MonoKeep (fun Gs (g : Comp.Gen Map) => IG Gs (GenSf.ofGen g)))
    {Df : (Nat → Bool) → Comp.Gen Map → Nat → Nat} (Fm : DFam Df) (Dx : ∀ K, DAx (Map := Map) (Df K))
    (St : ∀ K, KUSteps S Map (Df K)) (Ss : ∀ K, KUStepsS S Map (Df K)) (env : CallEnv) (hr : ∀ b, env.ring b = Option.none)
    (snd : Nomm → NeedOrd → Bool) :
    ∀ (K : Nat → Bool) (nm : Nomm) (sup : Option Nomm) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      kurRG (Map := Map) id (fun Gs g => IG Gs (GenSf.ofGen g)) R γ Gs (runLCH (S := S) env snd true sup nm) (Df K) NoA :=
  fun K nm sup R γ Gs => kur_runHAdd Fg Kg Mk Fm Dx St Ss env hr snd K nm sup [] R γ Gs trivial

/-! ## The count at the end of the whole-subject run -/

/-- **`GXD keyDK` at the end of every whole-subject run from `gen0` toward `%done`** (no ring):
`kur_runH` over the family `keyDK`, as `keyDK_runLCS2` on the soft side. -/
theorem keyDK_runLCH [MapKeys Map] (env : CallEnv) (hr : ∀ b, env.ring b = Option.none) (snd : Nomm → NeedOrd → Bool)
    (nm : Nomm) {nex : NextL S} {g1 : Comp.Gen Map}
    (h : runLCH (S := S) (Map := Map) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1)) :
    GXD (keyDK fun _ => false) g1 (sarR nex.laz) := by
  have G := gxd_of_kurT (kur_runH (gFam_const _) (kgTrue Unit).toHr monoKeep_true dFam_keyDK dAx_keyDK kuSteps_keyDK
    (fun K => kuStepsS (dAx_keyDK K)) env hr snd (fun _ => false) nm Option.none [] () [] CGoalL.done [] goalJ_done) trivial h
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
#check @kur_runHAdd
#check @keyDK_runLCH
#print axioms kur_runHAdd
#print axioms kur_runH
#print axioms keyDK_runLCH

end Raw
end SkaModel
end Formalization
