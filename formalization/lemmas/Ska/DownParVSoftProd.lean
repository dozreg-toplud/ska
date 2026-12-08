import lemmas.Ska.DownParVSoftStep

/-!
# The product `DI × SoftSt` over the run (track C9p)

`DISoftAt` (the soft clause at every `%6` arm's start of a `DI` state) is FALSE (`not_diSoftAt`): the soft clause
has to be carried by a family beside `DI`.  Here the product `AndI DI SoftSt` gets its bundle at `Nw = true`
(`kuStepsGS_prod`): `DI`'s fields are the proved `di_*`; the `SoftSt` halves (`kuStepsIS_prod`,
`softSt_copy`, `tail`, `split`, `into`, `hop`, `drop`, the combined call step `softSt_tailBond` with its `NewFree`
from the run, `newFree_of_epilHist` (track C9q: by `runOK_runLCS2`, no `PLFresh`), `softSt_leap`, `softSt_pastFork`, `softSt_copyAll`; track C9q,
`DownParVSoftStep.lean`: `forl`, `collapse`, `past`, `simpleNext`, `pastIf`, `lazyBound`, `leaf`, `fork`,
`forkSure`, `hopJoin`, `lazyShut`, `kerf`, `mede`; track C9r: `+sect`'s, `softSt_sect`) are plugged in, the
separate `+soft-bond` steps are not asked at `Nw = true`, `hrst` / `hck` at the cond ghost, and `+sect`'s `DI` half
reads the soft clause off the product at the arm's start (`softAt_of`, `diSectCond_at`).  Track C9r: every
`SoftSt` half is a lemma; C9p's premise `SoftStOpen` is gone.
`runEndDPV_prod` is `RunEndDPV` from it, with no `DISoftAt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- A field of the product from `DI`'s and the relative half. -/
theorem andI_then {Γ σ : Type} {I1 I2 : List (GEl S Γ) → σ → Prop} {Gs : List (GEl S Γ)} {s : σ} (d : I1 Gs s)
    (h : ThenI I1 I2 Gs s) : AndI I1 I2 Gs s := ⟨d, h d⟩

theorem gxd_nil {g : Comp.Gen Map} : GXD noD g ([] ++ []) := gxd_of_gxl (by simp [GXl])

/-- **`copyAll`'s `SoftSt` half** (track C9p): `+copy` of each rider in turn, `DI` after each by `di_copyL`
(as `di_copyAllAux`), `SoftSt` by `softSt_copy`. -/
theorem softSt_copyAll {Γ : Type} (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) :
    ∀ (bys : List (Lazy S)) (nex : NextL S) (s : GenSf Map) (x : NextL S) (s' : GenSf Map), NoA nex.th →
      LL nex.laz s.g → (∀ b ∈ bys, LL b s.g) → liftS (copyAll nex bys) s = some (x, s') →
      AndI DI SoftSt ((nex.goal, bys ++ R, γ) :: Gs) s → SoftSt ((x.goal, R, γ) :: Gs) s'
  | [], nex, s, x, s', hn, hL, hB, e, D => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll, pure_apply, Option.some.injEq, Prod.mk.injEq] at e'
    obtain ⟨rfl, rfl⟩ := e'
    exact D.2
  | b :: rest, nex, s, x, s', hn, hL, hB, e, D => by
    obtain ⟨g', e', rfl⟩ := liftS_some e
    simp only [copyAll] at e'
    obtain ⟨nex1, g1, e1, e2⟩ := bind_some e'
    have hbo : s.g.bo ≤ g1.bo := ((nc_copyL nex b hn).fnj s.g nex1 g1 D.1.rg.lab e1).1
    have hLb := hB b (List.mem_cons_self ..)
    have e1' : liftS (copyL nex b) s = some (nex1, ⟨g1, s.soft⟩) := by simp [liftS, e1]
    have D1 := di_copyL nex b (rest ++ R) γ Gs hn s nex1 ⟨g1, s.soft⟩ ⟨hL, hLb⟩ e1' D.1
    have S1 := softSt_copy (ri := []) nex b (rest ++ R) γ Gs hn s nex1 ⟨g1, s.soft⟩ ⟨hL, hLb⟩ e1' D gxd_nil D1
    have hL1 := lab_copyL (Q := fun k => k < g1.bo) e1 hL.1 hLb.1 (fun y hy => Nat.lt_of_lt_of_le (hL.2 y hy) hbo)
      (fun y hy => Nat.lt_of_lt_of_le (hLb.2 y hy) hbo)
    exact softSt_copyAll R γ Gs rest nex1 ⟨g1, s.soft⟩ x ⟨g', s.soft⟩ (noA_copyL e1) hL1
      (fun b' hb' => ⟨(hB b' (List.mem_cons_of_mem _ hb')).1,
        fun y hy => Nat.lt_of_lt_of_le ((hB b' (List.mem_cons_of_mem _ hb')).2 y hy) hbo⟩)
      (by simp [liftS, e2]) ⟨D1, S1⟩

/-- **The product's bundle at `Nw = true`** (track C9p): `kuStepsGS_of` at `AndI DI SoftSt`, each field `DI`'s
`di_*` paired with its `SoftSt` half; track C9r: `+sect`'s by `softSt_sect`; `+sect`'s `DI` half from the soft clause off the
product at the arm's start (`softAt_of`) and the cond fact `diSectCond_at` (the run facts `RunCondAt`,
`BodyKeepAt` and the count `DISectCount`); the combined call step's `NewFree` from the run since the epilogue
(`EpilHist`, `newFree_of_epilHist`; track C9q: no `PLFresh`).  Track C13: at the req potential `reqPot`
(`softPot_req`) and the switch `Sm = true` (C9y 7.2 steps 2 and 3): `+sect`'s field receives the run's count of the
stack below the arm, of the soft map's req registers and of the two branch trees, and `SectCnt` comes from that count
and `DISectDefs` (`sectCnt_at`).  The count `DISectCount` is no longer asked.  Track CU7: at the floor `Dl = some (keyDK
fun _ => false)` (the run of `fam_runEnd` counts at `keyDK`): `+sect`'s field receives a measure above the definitions
and the keys of `cond` (`hfl`), and its history the potential over them at both branch starts (`SectBD`). -/
theorem kuStepsGS_prod [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (hrc : RunCondAt (S := S) (Map := Map)) (hbk : BodyKeepAt (S := S) (Map := Map))
    (hdf : DISectDefs (S := S) (Map := Map) Ck) (hrst : DIRst (S := S) (Map := Map) Ck)
    (hck : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c) :
    KUStepsGS S Map (AndI DI SoftSt) reqPot Ck True runLCS2 true (Sm := true) (Dl := some (keyDK fun _ => false)) :=
  kuStepsGS_of (DI := AndI DI SoftSt) (Rq := reqPot) (Ck := Ck) (Nw := true) (Rk := runLCS2) (Sm := true)
    (Dl := some (keyDK fun _ => false))
    (hsame := kuStepsIS_prod softPot_req)
    (hforl := forlTest_of_parts (fun r o laz th R γ Gs hn s x s' ho e D gx =>
        ⟨di_forl hn ho e D.1 gx, softSt_forl r o laz th R γ Gs s x s' e D⟩)
      (fun Gs => (kuStepsIS_prod softPot_req Gs).neutral (P := fun _ => True) ncr_re fun g x g' _ e => rb_re g x g' e)
      (fun b sur rs G R γ Gs hb hj s o s' ht hr e D =>
        andI_then (di_tail b sur rs G R γ Gs hb hj s o s' ht hr e D.1)
          (softSt_tail b sur rs G R γ Gs [] (P := fun _ => True) hj s o s' trivial e D gxd_nil)))
    (hcollapse := fun nex R γ Gs s x s' hll e D gx =>
      ⟨di_collapse nex R γ Gs s x s' hll e D.1, softSt_collapse nex R γ Gs s x s' e D⟩)
    (hpast := fun cod nex nom region R γ Gs hj s x s' p e D gx =>
      andI_then (di_past cod nex nom region R γ Gs hj s x s' p e D.1 gx) (softSt_past cod nex nom region R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hcopy := fun first second R γ Gs hj s x s' p e D gx =>
      andI_then (di_copy first second R γ Gs hj s x s' p e D.1 gx)
        (softSt_copy first second R γ Gs hj (ri := []) s x s' p e D gxd_nil))
    (htail := fun b sur rs G R γ Gs hb hj s o s' ht hr e D =>
      andI_then (di_tail b sur rs G R γ Gs hb hj s o s' ht hr e D.1)
        (softSt_tail b sur rs G R γ Gs [] (P := fun _ => True) hj s o s' trivial e D gxd_nil))
    (hsplit := fun nex R γ Gs hj s x s' p e D gx =>
      andI_then (di_split nex R γ Gs hj s x s' p e D.1 gx) (softSt_split nex R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hinto := fun nex axe R γ Gs hj s x s' p e D gx =>
      andI_then (di_into nex axe R γ Gs hj s x s' p e D.1 gx) (softSt_into nex axe R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hsimpleNext := fun goal R γ Gs hg s x s' p e D gx =>
      andI_then (di_simpleNext goal R γ Gs hg s x s' p e D.1 gx) (softSt_simpleNext goal R γ Gs hg s x s' p e D (gxd_of_gxl gx)))
    (hpastIf := fun snd nex nom region R γ Gs hj s x s' p e D gx =>
      andI_then (di_pastIf snd nex nom region R γ Gs hj s x s' p e D.1 gx)
        (softSt_pastIf snd nex nom region R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hlazyBound := fun nex region R γ Gs hj s x s' p e D gx =>
      andI_then (di_lazyBound nex region R γ Gs hj s x s' p e D.1 gx) (softSt_lazyBound nex region R γ Gs hj s x s' p e D (gxd_of_gxl gx)))
    (hcopyAll := fun nex bys R γ Gs hj s x s' p e D gx =>
      ⟨di_copyAll nex bys R γ Gs hj s x s' p e D.1 gx, softSt_copyAll R γ Gs bys nex s x s' hj p.1 p.2 e D⟩)
    (hleaf := fun env sup nm goal region R γ Gs hn hg s x s' p e D gx =>
      andI_then (di_leaf env sup nm goal region R γ Gs hn hg s x s' p e D.1 gx)
        (softSt_leaf env sup nm goal region R γ Gs hn hg s x s' p e D (gxd_of_gxl gx)))
    (hhop := fun b laz th R γ Gs hb hj hf s o s' e D =>
      andI_then (di_hop b laz th R γ Gs hb hj hf s o s' e D.1)
        (softSt_hop b laz th R γ Gs hj s o s' trivial e D gxd_nil))
    (hfork := fun nex rc R γ Gs s x s' p e D gx =>
      ⟨di_fork nex rc R γ Gs s x s' p e D.1 gx, softSt_fork nex rc R γ Gs s x s' p e D⟩)
    (hforkSure := fun laz th R γ Gs hth hn s x s' e D gx =>
      ⟨di_forkSure laz th R γ Gs hth s x s' e D.1 gx, softSt_forkSure laz th R γ Gs s x s' e D⟩)
    (hsect := fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs Dm hT hfl s x s' c1 c0 d0 hh e D gx =>
      have hhB := hh.mapB (b' := SectB DI l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs) fun s3 s4 h =>
        ⟨let ⟨γa, h3⟩ := h.1.1; ⟨γa, h3.1⟩, h.1.2.1⟩
      have hh := hh.drop
      ⟨di_sect nex0 nex1 _ _ rb cb cw th γ0 γ1 R γ Gs s x s'
          (sectFacts_of_hist d0.1 (softAt_of d0.2) hh e
            (diSectCond_at hrc hbk runOKK_runLCS2 runCntAt_runLCS2 laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs
              s x s' c1 c0 d0.1 (softAt_of d0.2) hhB e D.1
              (sectCnt_at hdf laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs hT s x s' c1 c0 d0.1 hh e D.1 gx)
              (hdf laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0.1 hh e D.1).2.2.2)
            runOKK_runLCS2) e D.1,
        softSt_sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' d0 hh e D⟩)
    (hhopJoin := fun b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf _ _ _ s y s1 n s' e0 e _ D =>
      ⟨di_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf s y s1 n s' e0 e D.1,
        softSt_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hj0 hj s y s1 n s' e0 e D⟩)
    (hpastFork := fun cod laz nom G R γ Gs s x s' e D =>
      ⟨di_pastFork cod laz nom G R γ Gs s x s' e D.1, softSt_pastFork e D.2⟩)
    (hlazyShut := fun o laz l0 R γ Gs s x s' hll e D gx =>
      ⟨di_lazyShut o laz l0 R γ Gs s x s' hll e D.1, softSt_lazyShut o laz l0 R γ Gs s x s' e D⟩)
    (hkerf := fun nex R γ Gs hth s x s' hll e D gx =>
      ⟨di_kerf nex R γ Gs hth s x s' hll e D.1, softSt_kerf nex R γ Gs s x s' e D⟩)
    (hsoftBond := trivial) (hmeanBond := trivial)
    (hmede := fun th som laz R γ Gs hth s o s' e D gx =>
      ⟨di_mede th som laz R γ Gs hth s o s' e D.1, softSt_mede th som laz R γ Gs s o s' e D⟩)
    (hleap := fun laz rest q r bys th R γ Gs s hl D =>
      ⟨di_leap laz rest q r bys th R γ Gs s hl D.1, softSt_leap hl D.2⟩)
    (hdrop := fun laz th R γ Gs s hn D => ⟨di_drop laz th R γ Gs s D.1, softSt_drop D.2⟩)
    (hrst := fun g R γ Gs s D => let ⟨γ', d, c⟩ := hrst g R γ Gs s D.1; ⟨γ', ⟨d, gBlind_softSt s D.2⟩, c⟩)
    (hck := hck)
    (htailBond := fun b c sur region ri G R γ Gs hb hj hc s x s' ht hl hh e D gx =>
      andI_then (di_tailBond b c sur region G R γ Gs hb hj s x s' ht
          (fun q hq => gx.2 q (List.mem_append_right _ (List.mem_append_right _ (by rw [sarR_ofSure]; exact hq)))) e D.1)
        (softSt_tailBond (Rq := reqPot) b c sur region ri G R γ Gs hb hj hc s x s' ⟨hl, newFree_of_epilHist hh⟩ e D (gxd_of_gxl gx)))

/-- **`RunEndDPV` from the product** (track C9p): `runEndDPV_of` at `diFam_soft` and `kuStepsGS_prod` at the cond
ghost (`diRst_cond`, `ckAny_cond`).  It asks the run facts of `+sect` (`RunCondAt`, `BodyKeepAt`), the count
`DISectCount`; NOT `DISoftAt` (false).  Track C9q: no `PLFresh`; track C9r: no `SoftStOpen` (`softSt_sect`).  Track C13:
at `reqPot` and `Sm = true`, `DISectDefs` in place of `DISectCount`. -/
theorem runEndDPV_prod [MapKeys Map] (γ0 : Comp.Gen Map)
    (hrc : RunCondAt (S := S) (Map := Map))
    (hbk : BodyKeepAt (S := S) (Map := Map)) (hdf : DISectDefs (S := S) (Map := Map) (CondCk (S := S)))
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape} :
    RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_of (diFam_soft (γ0, CGoalL.done)) (kuStepsGS_prod hrc hbk hdf diRst_cond ckAny_cond) (mapPot_empty _)

#check @andI_then
#check @softSt_copyAll
#check @kuStepsGS_prod
#print axioms kuStepsGS_prod
#check @runEndDPV_prod
#print axioms runEndDPV_prod

end Raw
end SkaModel
end Formalization
