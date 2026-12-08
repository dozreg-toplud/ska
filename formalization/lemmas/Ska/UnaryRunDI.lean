import lemmas.Ska.UnaryRunMono
import lemmas.Ska.RawStRunLCH
import lemmas.Ska.BodyKeepRun
import lemmas.Ska.DownParVSoftProd

/-!
# `DownPar` of the whole-subject straight from the steps at `DI` (track U3, 2026-12-07)

`Raw.LUEnd` (`Ska/TotInvUnary.lean`) asked `DownPar` of the state `+kerf` hands to `+to-straight` at the
end of the whole-subject run (`LUFin`: the run, then `+kerf`).  It is a theorem from the steps at `DI`
(`DownParVRun.lean`), as `runEndDPV_at` gives `RunEndDPV` for the n-ary run: `kur_runH`
(`UnaryRun.lean`) over the goal stack at `DI` read at the empty soft map, from `di_gen0`, then `+kerf`
(`kur_kerfReg`), and `DPV` forgets its virtual parameters (`downPar_of_downParV`).  Track U4: plugged into
`totParts_finishLUCH` (the field `LUEnd.downPar` is gone).

Track U4: the steps at `DI` read the `%6` arm's run at `+sect` (`SixHist`, track C9j); on this side its branch
runs are the whole-subject run lifted into the soft run (the run kind `runKH`), not `runLCS2`.  So the
n-ary side's premises of `+sect` (`DISoftAt`, `RunCondAt`, `BodyKeepAt`, `DISectCount`: facts of `runLCS2`
runs, `runOK_runLCS2`) do not apply here; what is open is `DISectF` at `runKH` (the run facts `SectFacts` at
every `+sect` of the whole-subject run), at the cond ghost (`CondCk`: `DIRst` and `hck` are theorems).

* **`kuStepsGS_DI`**: the steps at `DI` with every proved `di_*` plugged in (the assembly of
  `runEndDPV_at`) at the run kind `runKH`; it asks only `DISect` there, `DIRst` and a ghost for each `cond`.
* **`di_luFin`**: `DI` at the `LUFin` state (stated by its run and `+kerf`; the kerned register's tree at
  `+kerf`'s hop), from a bundle at `DI` and `MonoKeep` at `DI`.
* **`downPar_luFin`**: `DownPar` of the `LUFin` state from `UnaryDIOpen`; `MonoKeep` at `DI` is the theorem
  `monoKeep_DI` (`UnaryRunMono.lean`, track U5).

Track U5: `DISectF` at `runKH` is reduced as on the n-ary side (`diSectF_of`, `diSectCond_of`, now over the run
kind `Rk`), from `RunOK` of the branch runs (`runOKK_runKH`: `runOK_runLCH` lifted, `runOK_liftS`), so
`UnaryDIOpen` asks the n-ary side's premises: `DISoftAt` (the SAME premise) and `RunCondAt`, `BodyKeepAt`,
`DISectCount` at `runKH` (track U9: `BodyKeepAt` is the theorem `bodyKeepAt_runKH`, no longer asked).

Track U6: the three `runKH` premises are EXECUTED on the whole-subject runs (`checks/Ska/SectCountCheck.lean`,
a stack-aware copy of the run with the calculus' goal stack): `RunCondAt` and `BodyKeepAt` hold at every
sub-run of the 346 runs of `checks/Ska/UnaryEndCheck.lean`, `DISectCount` (no drop case any more: `RG.drop`)
at every `+sect` where its antecedent holds (28 runs reach one).  `DISectCond` itself holds there and is
vacuous on these runs (no `+sect` of them threads a definition).

Track C14 (MAP1's finding: `DISoftAt` is FALSE, `not_diSoftAt`, so `UnaryDIOpen` was vacuous): the run is at the
family `DISoftU` (the soft map not empty, or `DI` with `SoftSt`, as C9p's product on the n-ary side), whose steps
are `kuStepsGS_DI`; the soft clause at a `%6` arm's start comes off `SoftSt` (`softAt_of`).  `UnaryDIOpen` has no
field `soft`: it asks `RunCondAt` and `DISectCount` at `runKH` only.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **A lifted `CM` run meets its post at every soft map** (track U5) from its `RunOK` at the empty one: the
soft map rides along (`SoftI.keep`: the run keeps every block off the goal's entries, which no `plain` / `last`
is), and the result's entries are new or the goal's, so no `plain` / `last`. -/
theorem runOK_liftS {r : CGoalL S → List Nat → CM Map (NextL S)} (h : RunOK id (fun _ => softNil) r) :
    RunOK (fun s : GenSf Map => s.g) (fun s => s.soft) (fun goal region => liftS (r goal region)) := by
  intro goal region s nex s' e R pre
  obtain ⟨e', hs⟩ := liftS_run e
  have P := h goal region s.g nex s'.g e' R
    ⟨pre.fit, pre.args, pre.ent, softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  show RunPost goal s.g s'.g nex s.soft s'.soft
  rw [hs]
  exact { P with
    soft := pre.soft.keep R P.keep P.fr.bo pre.sep
    grow := fun x hx => Or.inl hx
    sep := fun x hx hp => by
      rcases (P.ent x hx).2.2 with h1 | h1
      · exact absurd (pre.soft.pl hp) (Nat.not_lt.mpr h1)
      · exact pre.sep x hp h1 }

/-- **The whole-subject run's `%6` branch runs meet their post** (track U5): `runOK_runLCH` lifted. -/
theorem runOKK_runKH : RunOKK (S := S) (Map := Map) runKH :=
  fun env snd sup q => runOK_liftS (runOK_runLCH (noRing env) snd true q sup)

/-- **The count of the whole-subject run's `%6` branch runs at the definitions** (track CU2; `RunCntAt` at `runKH`):
`kur_runH` at the measure `defD`; the lifted run keeps the soft map, so its req potential. -/
theorem runCntAt_runKH [MapKeys Map] : RunCntAt (S := S) (Map := Map) runKH :=
  fun env snd sup q laz th rb s s' nex e hth hl => by
    obtain ⟨e1, hsf⟩ := liftS_run (m := runLCH (noRing env) snd true sup q (CGoalL.next laz th) rb) e
    obtain ⟨hre, -, hc, -, -⟩ := kur_runH (S := S) (Map := Map) (gFam_const _) (kgTrue Unit).toHr monoKeep_true
      (dFam_blind fun _ _ => rfl) (fun _ => dAx_defD) (fun _ => kuSteps_defD) (fun _ => kuStepsS dAx_defD) (noRing env)
      (fun _ => rfl) snd (fun _ => false) q sup [] () [] (CGoalL.next laz th) rb (goalJ_next hth) s.g nex s'.g hl e1
    refine ⟨hre, fun y => ?_⟩
    have h1 : defD s'.g y + ([] : List Nat).count y + (sarR nex.laz).count y ≤
        defD s.g y + ([] : List Nat).count y + (sarR laz).count y + fr s.g.re s'.g.re y := hc y
    rw [hsf]
    simp only [List.count_nil, Nat.add_zero] at h1
    omega

/-! ## The unary product (track C14, aim 1b)

`DISoftAt` is FALSE (`not_diSoftAt`), so `UnaryDIOpen` may not ask it.  As track C9p did on the n-ary side, the
unary run carries `SoftSt` beside `DI`.  The whole-subject run is lifted, so its soft map stays empty; but the soft
lemmas the calculus reads it through (`kurs_callLS`, `kurs_sixNext`, `kurs_meanS`) step through soft states, and
at `Nw = false` their `+soft-bond` (`softBond`, `meanBondS`) puts an entry `SoftSt` does not hold of.  So the
family is `DISoftU`: the soft map not empty, or `DI` with `SoftSt`.  A `+soft-bond` lands in the first case
(`softNE_softBond`); `+sect` reads the product at the arm's start, where the soft map is the one at `+sect`
(`soft_sixHistH`). -/

/-- **The unary family** (track C14): the soft map not empty, or `DI` with the soft clause `SoftSt`. -/
abbrev DISoftU {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop := SoftNE s ∨ AndI DI SoftSt Gs s

theorem gFam_DISoftU {Γ : Type} : GFam (S := S) (Γ := Γ) (DISoftU (Map := Map)) :=
  GFam.or _ (gFam_and gFam_DI gFam_softSt gBlind_softSt)

/-- **`+soft-bond` leaves a soft map that is not empty** (it puts the moved entry). -/
theorem softNE_softBond {nex : NextL S} {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : Comp.softBond nex region s = some (x, s')) : SoftNE s' := by
  unfold Comp.softBond at e
  obtain ⟨_, _, _, e⟩ := sbind_some e
  obtain ⟨_, _, _, e⟩ := sbind_some e
  obtain ⟨_, _, _, e⟩ := sbind_some e
  obtain ⟨_, _, _, e⟩ := sbind_some e
  obtain ⟨c, -, he⟩ := Option.map_eq_some_iff.mp e
  cases he
  exact softNE_put _ _ _ _

theorem softNE_meanBond {prol : Nat} {b : Bell} {subNed : Need} {t : Nat} {aux : Option (Nat × Noun)}
    {region : List Nat} {s s' : GenSf Map} {x : NextL S}
    (e : meanBondS (S := S) (Map := Map) prol b subNed t aux region s = some (x, s')) : SoftNE s' := by
  unfold meanBondS at e
  obtain ⟨_, _, _, e⟩ := sbind_some e
  exact softNE_softBond e

/-- **The state bundle at `SoftNE ∨ I`**: the neutral steps case by case, `+soft-new` lands in `SoftNE`. -/
theorem kuStepsIS_orNE {I : GenSf Map → Prop} {Rq : Map SoftCall → List Nat} {C : ∀ α : Type, CM Map α → Prop}
    {Nw Nw' : Bool} (Ki : KUStepsIS S Map I Rq C False Nw') :
    KUStepsIS S Map (fun s => SoftNE s ∨ I s) Rq C False Nw :=
  { neutral := fun hc hr s x s' p e i gx => i.imp (softNE_liftS e) fun h => Ki.neutral hc hr s x s' p e h gx,
    forl := fun h => h.elim, ask := fun h => h.elim,
    new := fun s o c _ _ _ => Or.inl (softNE_put _ _ _ _),
    move := fun h => h.elim, pot := Ki.pot }

/-- **The steps at `DISoftU`** (track C14; was the steps at `DI` from the open `DISect`): `kuStepsGS_of` at the run
kind `runKH`, each field case by case: at `SoftNE` the steps of `kgNE`, at the product the proved `di_*` and
`softSt_*` (as `kuStepsGS_prod`), `+soft-bond` into `SoftNE`.  `+sect`: at the product at the arm's start and at
`+sect` (else the soft map is not empty at `+sect`, `softNE_sixHistH`), the cond fact by `diSectCond_at` from the
run clause `RunCondAt runKH`, the body frame (`bodyKeepAt_runKH`) and `SectCnt`, the soft clause of the arm's start
off `SoftSt` (`softAt_of`).  Track C14 (C9y 7.2 step 4): at the switch `Sm = true`, as `kuStepsGS_prod`: `SectCnt` is
`sectCnt_at` from the run's count; the soft map is empty there, so the req potential `reqPot` the
count asks is `[]` (`mapPot_empty`) and the run's potential `fun _ => []` serves.  Track CU7: at the floor `Dl = some
(keyDK fun _ => false)`, as `kuStepsGS_prod`; the definitions at `+sect` (`DISectDefs`, C14's premise `hdf`) are NO
LONGER ASKED: the count above the floor gives them (`sectCnt_at`, CALC-TIE), and its source clause is vacuous at the
empty soft map. -/
theorem kuStepsGS_DI [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (hrc : RunCondAt (S := S) (Map := Map) runKH)
    (hrst : DIRst (S := S) Ck) (hck : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c) :
    KUStepsGS S Map (DISoftU (Γ := Γ) (Map := Map)) (fun _ => []) Ck True runKH (Sm := true)
      (Dl := some (keyDK fun _ => false)) :=
  kuStepsGS_of (DI := DISoftU) (Rq := fun _ => []) (Ck := Ck) (Rk := runKH) (Nw := false) (Sm := true)
    (Dl := some (keyDK fun _ => false))
    (hsame := fun Gs => kuStepsIS_orNE (kuStepsIS_prod softPot_nil Gs))
    (hforl := forlTest_of_parts (fun r o laz th R γ Gs hn' s x s' ho e D gx => D.imp (softNE_liftS e) fun D =>
        ⟨di_forl hn' ho e D.1 gx, softSt_forl r o laz th R γ Gs s x s' e D⟩)
      (fun Gs => (kuStepsIS_orNE (Nw := false) (kuStepsIS_prod softPot_nil Gs)).neutral (P := fun _ => True) ncr_re
        fun g x g' _ e => rb_re g x g' e)
      (fun b sur rs G R γ Gs hb hj s o s' ht hr e D => D.imp (softNE_liftS e) fun D =>
        andI_then (di_tail b sur rs G R γ Gs hb hj s o s' ht hr e D.1)
          (softSt_tail b sur rs G R γ Gs [] (P := fun _ => True) hj s o s' trivial e D gxd_nil)))
    (hcollapse := fun nex R γ Gs s x s' hll e D gx =>
      D.imp (fun h => (kgNE Γ).collapse nex R γ Gs s x s' hll e h (gxd_of_gxl gx)) fun D =>
        ⟨di_collapse nex R γ Gs s x s' hll e D.1, softSt_collapse nex R γ Gs s x s' e D⟩)
    (hpast := fun cod nex nom region R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_past cod nex nom region R γ Gs hj s x s' p e D.1 gx)
        (softSt_past cod nex nom region R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hcopy := fun first second R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_copy first second R γ Gs hj s x s' p e D.1 gx)
        (softSt_copy first second R γ Gs hj (ri := []) s x s' p e D gxd_nil))
    (htail := fun b sur rs G R γ Gs hb hj s o s' ht hr e D => D.imp (softNE_liftS e) fun D =>
      andI_then (di_tail b sur rs G R γ Gs hb hj s o s' ht hr e D.1)
        (softSt_tail b sur rs G R γ Gs [] (P := fun _ => True) hj s o s' trivial e D gxd_nil))
    (hsplit := fun nex R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_split nex R γ Gs hj s x s' p e D.1 gx) (softSt_split nex R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hinto := fun nex axe R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_into nex axe R γ Gs hj s x s' p e D.1 gx) (softSt_into nex axe R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hsimpleNext := fun goal R γ Gs hg s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_simpleNext goal R γ Gs hg s x s' p e D.1 gx)
        (softSt_simpleNext goal R γ Gs hg s x s' p e D (gxd_of_gxl gx)))
    (hpastIf := fun snd nex nom region R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_pastIf snd nex nom region R γ Gs hj s x s' p e D.1 gx)
        (softSt_pastIf snd nex nom region R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hlazyBound := fun nex region R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_lazyBound nex region R γ Gs hj s x s' p e D.1 gx)
        (softSt_lazyBound nex region R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hcopyAll := fun nex bys R γ Gs hj s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      ⟨di_copyAll nex bys R γ Gs hj s x s' p e D.1 gx, softSt_copyAll R γ Gs bys nex s x s' hj p.1 p.2 e D⟩)
    (hleaf := fun env sup nm goal region R γ Gs hn' hg s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      andI_then (di_leaf env sup nm goal region R γ Gs hn' hg s x s' p e D.1 gx)
        (softSt_leaf env sup nm goal region R γ Gs hn' hg s x s' p e D (gxd_of_gxl gx)))
    (hhop := fun b laz th R γ Gs hb hj hf s o s' e D => D.imp (softNE_liftS e) fun D =>
      andI_then (di_hop b laz th R γ Gs hb hj hf s o s' e D.1)
        (softSt_hop b laz th R γ Gs hj s o s' trivial e D gxd_nil))
    (hfork := fun nex rc R γ Gs s x s' p e D gx => D.imp (softNE_liftS e) fun D =>
      ⟨di_fork nex rc R γ Gs s x s' p e D.1 gx, softSt_fork nex rc R γ Gs s x s' p e D⟩)
    (hforkSure := fun laz th R γ Gs hth hn' s x s' e D gx =>
      D.imp (fun h => (kgNE Γ).forkSure laz th R γ Gs hth hn' s x s' trivial e h (gxd_of_gxl gx)) fun D =>
        ⟨di_forkSure laz th R γ Gs hth s x s' e D.1 gx, softSt_forkSure laz th R γ Gs s x s' e D⟩)
    (hsect := fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs Dm hT hfl s x s' c1 c0 d0 hh e D gx => by
      by_cases hne : SoftNE s
      · exact Or.inl (softNE_liftS e hne)
      -- `DI` at the two branch starts (the soft map is empty there too, else it is not at `+sect`)
      have hhB : SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s runKH
          (some (SectBD (some (keyDK fun _ => false)) reqPot DI l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs)) := by
        obtain ⟨s3, s4, hb, k⟩ := hh.split
        by_cases h34 : SoftNE s3 ∨ SoftNE s4
        · exact absurd (softNE_ofBranch laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s (k _ h34)) hne
        · obtain ⟨⟨⟨γa, h3⟩, h4⟩, G3, G4⟩ := hb
          -- the soft map is empty at both branch starts, so the req potential there is `[]`
          have e3 : reqPot s3.soft = ([] : List Nat) := by
            rw [Classical.not_not.mp fun h => h34 (Or.inl h)]; exact mapPot_empty _
          have e4 : reqPot s4.soft = ([] : List Nat) := by
            rw [Classical.not_not.mp fun h => h34 (Or.inr h)]; exact mapPot_empty _
          exact k _ ⟨⟨⟨γa, (h3.resolve_left fun h => h34 (Or.inl h)).1⟩, (h4.resolve_left fun h => h34 (Or.inr h)).1⟩,
            by show GXD _ s3.g (reqPot s3.soft ++ _); rw [e3]; exact G3,
            by show GXD _ s4.g (reqPot s4.soft ++ _); rw [e4]; exact G4⟩
      have hh := hh.drop
      have D := D.resolve_left hne
      have d0 := d0.resolve_left fun h0 =>
        hne (softNE_sixHistH laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s (fun _ => hh) h0)
      have gx' : GXD Dm s.g (softX reqPot s ++ (sarR nex0.laz ++ sarR nex1.laz)) := by
        show GXD Dm s.g (reqPot s.soft ++ _)
        rw [Classical.not_not.mp hne, show reqPot (HoonMap.empty : Map SoftCall) = ([] : List Nat) from mapPot_empty _]
        exact gx
      have hsrc : ∀ k c, HoonMap.get s.soft k = some c → ∀ p ∈ c.req, p.1 ∉ flattenNeed p.2 := fun k c hc => by
        rw [Classical.not_not.mp hne, HoonMap.get_empty] at hc; cases hc
      exact Or.inr ⟨di_sect nex0 nex1 _ _ rb cb cw th γ0 γ1 R γ Gs s x s'
          (sectFacts_of_hist d0.1 (softAt_of d0.2) hh e
            (diSectCond_at hrc bodyKeepAt_runKH runOKK_runKH runCntAt_runKH laz s0 nex0 nex1 l0 l1 th0 th1
              rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0.1 (softAt_of d0.2) hhB e D.1
              (sectCnt_at (fun g y => Nat.le_add_right _ _) laz s0 nex0 nex1 th γ0 γ1 R γ Gs hT s d0.1 hsrc gx')
              hsrc)
            runOKK_runKH) e D.1,
        softSt_sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' d0 hh e D runOKK_runKH⟩)
    (hhopJoin := fun b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf _ _ _ s y s1 n s' e0 e _ D =>
      D.imp (fun h => softNE_liftS e (softNE_liftS e0 h)) fun D =>
        ⟨di_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf s y s1 n s' e0 e D.1,
          softSt_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hj0 hj s y s1 n s' e0 e D⟩)
    (hpastFork := fun cod laz nom G R γ Gs s x s' e D => D.imp (softNE_liftS e) fun D =>
      ⟨di_pastFork cod laz nom G R γ Gs s x s' e D.1, softSt_pastFork e D.2⟩)
    (hlazyShut := fun o laz l0 R γ Gs s x s' hll e D gx =>
      D.imp (fun h => kur_keepI (kurs_lazyShutS kuStepsIS_ne dAx_noD o laz) s x s' hll e h (gxd_of_gxl gx)) fun D =>
        ⟨di_lazyShut o laz l0 R γ Gs s x s' hll e D.1, softSt_lazyShut o laz l0 R γ Gs s x s' e D⟩)
    (hkerf := fun nex R γ Gs hth s x s' hll e D gx =>
      D.imp (fun h => (kgNE Γ).kerf nex R γ Gs hth s x s' hll e h (gxd_of_gxl gx)) fun D =>
        ⟨di_kerf nex R γ Gs hth s x s' hll e D.1, softSt_kerf nex R γ Gs s x s' e D⟩)
    (hsoftBond := fun nex region R γ Gs hn' s x s' e D gx => Or.inl (softNE_softBond e))
    (hmeanBond := fun prol b subNed t aux region R γ Gs s x s' e D gx => Or.inl (softNE_meanBond e))
    (hmede := fun th som laz R γ Gs hth s o s' e D gx =>
      D.imp (fun h => (kgNE Γ).mede th som laz R γ Gs hth s o s' trivial e h (gxd_of_gxl gx)) fun D =>
        ⟨di_mede th som laz R γ Gs hth s o s' e D.1, softSt_mede th som laz R γ Gs s o s' e D⟩)
    (hleap := fun laz rest q r bys th R γ Gs s hl D => D.imp id fun D =>
      ⟨di_leap laz rest q r bys th R γ Gs s hl D.1, softSt_leap hl D.2⟩)
    (hdrop := fun laz th R γ Gs s hn' D => D.imp id fun D => ⟨di_drop laz th R γ Gs s D.1, softSt_drop D.2⟩)
    (hrst := fun g R γ Gs s D => D.elim (fun h => (hck g s.g.cond γ).imp fun _ c => ⟨Or.inl h, c⟩)
      fun D => let ⟨γ', d, c⟩ := hrst g R γ Gs s D.1; ⟨γ', Or.inr ⟨d, gBlind_softSt s D.2⟩, c⟩)
    (hck := hck)

/-- **`MonoKeep` at `DISoftU`** (track C14): `DI` by `monoKeep_DI`; `SoftSt` at the empty soft map is every entry of
the stack at a label in `[1, bo)`, and the call blocks grow `bo` (`kur_monoBlocksD`) and leave the riders. -/
theorem monoKeep_DISoftU {Γ : Type} : MonoKeep (S := S) (Map := Map) (Γ := Γ) (fun Gs g => DISoftU Gs (GenSf.ofGen g)) := by
  intro b key subNed goal R γ Gs hgj g x g' hP e D gx
  have D' := D.resolve_left fun h => h rfl
  obtain ⟨-, hbo, -⟩ := kur_monoBlocksD (dAx_noD (Map := Map)) b key subNed goal hgj g x g' hP.1 e
  refine Or.inr ⟨monoKeep_DI b key subNed goal R γ Gs hgj g x g' hP e D'.1 gx, softI_empty _,
    ⟨fun k c hc => by simp [GenSf.ofGen, HoonMap.get_empty] at hc,
      fun k c hc => by simp [GenSf.ofGen, HoonMap.get_empty] at hc⟩, fun el he p hp => ?_⟩
  have hk : ∃ el' ∈ ((goal, R, γ) :: Gs : List (GEl S Γ)), p ∈ elEnt el' := by
    rcases List.mem_cons.mp he with rfl | he
    · simp only [elEnt, gEnt, entries_ofSure, List.nil_append] at hp
      exact ⟨_, List.mem_cons_self .., List.mem_append_right _ hp⟩
    · exact ⟨el, List.mem_cons_of_mem _ he, hp⟩
  obtain ⟨el', he', hp'⟩ := hk
  have h := D'.2.2.2 el' he' p hp'
  exact ⟨h.1, Nat.lt_of_lt_of_le h.2.1 hbo, h.2.2⟩

/-- **`DI` at the state the whole-subject finish hands to `+to-straight`** (no ring): `kur_runH` at `DISoftU`
(track C14; was at `DI`) from `di_gen0` and `softSt_gen0`, then `+kerf` (`kur_kerfReg`); the kerned register's tree
at `+kerf`'s hop is the stack; the soft map of a `CM` state is empty, so the product holds there, and `DI`.  Track
CU7: the run counts at `keyDK` (was the blind measure), at every floor `Dl` below it, as `fam_runEnd`. -/
theorem di_luFin [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Sm : Bool}
    {Dl : Option (Comp.Gen Map → Nat → Nat)} [DLo Dl keyDK]
    (Kd : KUStepsGS S Map (DISoftU (Γ := Γ) (Map := Map)) (fun _ => []) Ck True runKH (Sm := Sm) (Dl := Dl)) (γ : Γ)
    (Mk : MonoKeep (fun (Gs : List (GEl S Γ)) (g : Comp.Gen Map) => DISoftU Gs (GenSf.ofGen g))) {env : CallEnv}
    (hr : ∀ b, env.ring b = Option.none) {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL S} {g1 : Comp.Gen Map}
    {o sub : Nat} {g : Comp.Gen Map} (h1 : runLCH (S := S) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g)) :
    DI [(CGoalL.next (ofSure ⟨Need.this sub, HoonSet.empty⟩) (jmp0 o), ([] : List (Lazy S)), γ)] (GenSf.ofGen g) := by
  have K := kur_runHAdd gFam_DISoftU Kd Mk dFam_keyDK (fun K => dAx_keyDK K) (fun K => kuSteps_keyDK K)
    (fun K => kuStepsS (dAx_keyDK K)) env hr snd (fun _ => false) nm Option.none [] [] γ [] (tieD_nil fun f e g y => by have := DLo.le (Df := keyDK) f e (fun _ => false) g y; simp only [addD]; omega) CGoalL.done []
    goalJ_done
  obtain ⟨l, -, c, hq, hi⟩ := K gen0 nex g1 trivial h1
  have g0 : GXD (addD (keyDK fun _ => false) []) (gen0 : Comp.Gen Map) ([] ++ []) := fun y => by
    have := gxd_keyDK_gen0 (Map := Map) y; simpa [addD] using this
  have D1 := hi (Or.inr ⟨di_gen0 γ, softSt_gen0 γ⟩) g0
  have G : GXD (addD (keyDK fun _ => false) []) g1 ([] ++ sarR nex.laz) := gxd_of_countX g0 l c
  have hj : NoA nex.th := runJ_runLCH env hr snd true nm Option.none CGoalL.done [] gen0 nex g1 goalJ_done h1
  exact (((kur_kerfReg Kd ((dAx_keyDK fun _ => false).addD []) (P := LG nex.goal) nex hj (fun _ h => h) [] γ []
      (tieD_nil fun f e g y => by have := DLo.le (Df := keyDK) f e (fun _ => false) g y; simp only [addD]; omega)) g1 (o, sub) g hq h2).2.2.2.2 D1 G
    |>.resolve_left fun h => h rfl).1

/-- **What `DownPar` of the whole-subject straight asks** (track U3; track U4: at the cond ghost `CondCk`,
whose `DIRst` and `hck` are theorems, `diRst_cond`, `ckAny_cond`).  Track U5: its field `mono` (the call blocks
of `mono` `&` keep `DI`) is the theorem `monoKeep_DI`.  Track C14: no field `soft` (`DISoftAt`, FALSE,
`not_diSoftAt`): the run carries `SoftSt` (`DISoftU`, `kuStepsGS_DI`), whose `softAt_of` gives the soft clause at
each `%6` arm's start.  What is left:
* `rc`: the run clause of the branch runs (`RunCondAt` at `runKH`; OPEN, EXECUTED at every sub-run of the 346
  unary runs, track U6);
* (track U9) no `bk`: the body frame of the branch runs (`BodyKeepAt` at `runKH`) is the theorem `bodyKeepAt_runKH`;
* (track CU7) no `cnt`: the definitions at `+sect` (`DISectDefs` at `runKH`; track C14: was `DISectCount`) are a
  theorem of the run's count above the floor of the definitions (`sectCnt_at`, CALC-TIE); the soft map is empty at
  a `+sect` of the unary run, so the source clause is vacuous. -/
structure UnaryDIOpen (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] [MapKeys Map] :
    Prop where
  rc : RunCondAt (S := S) (Map := Map) runKH

/-- **`DownPar` of the `LUFin` state** (`Ska/TotInvUnary.lean`: the run, then `+kerf`; no ring) from the open
steps (`UnaryDIOpen`), through the unary product `DISoftU` (track C14). -/
theorem downPar_luFin [MapKeys Map] (hO : UnaryDIOpen S Map) {env : CallEnv} (hr : ∀ b, env.ring b = Option.none)
    {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL S} {g1 : Comp.Gen Map} {o sub : Nat} {g : Comp.Gen Map}
    (h1 : runLCH (S := S) env snd true Option.none nm CGoalL.done [] gen0 = some (nex, g1))
    (h2 : kerf nex g1 = some ((o, sub), g)) : Opt.DownPar g.blocks :=
  downPar_of_downParV (di_luFin (kuStepsGS_DI hO.rc diRst_cond ckAny_cond) (gen0, CGoalL.done)
    monoKeep_DISoftU hr h1 h2).dpv

#check @DISoftU
#check @gFam_DISoftU
#check @softNE_softBond
#check @softNE_meanBond
#check @kuStepsIS_orNE
#check @kuStepsGS_DI
#check @monoKeep_DISoftU
#check @di_luFin
#check @UnaryDIOpen
#check @runOK_liftS
#check @runOKK_runKH
#check @downPar_luFin
#print axioms downPar_luFin

end Raw
end SkaModel
end Formalization
