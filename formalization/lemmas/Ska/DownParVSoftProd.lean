import lemmas.Ska.DownParVSoftSt

/-!
# The product `DI × SoftSt` over the run (track C9p)

`DISoftAt` (the soft clause at every `%6` arm's start of a `DI` state) is FALSE (`not_diSoftAt`): the soft clause
has to be carried by a family beside `DI`.  Here the product `AndI DI SoftSt` gets its bundle at `Nw = true`
(`kuStepsGS_prod`): `DI`'s fields are the proved `di_*`; the `SoftSt` halves proved so far (`kuStepsIS_prod`,
`softSt_copy`, `tail`, `split`, `into`, `hop`, `drop`, the combined call step `softSt_tailBond` with its `NewFree`
from the run, `newFree_of_epilHist` at `PLFresh`, `softSt_leap`, `softSt_pastFork`, `softSt_copyAll`) are plugged in, the separate `+soft-bond` steps are not asked
at `Nw = true`, `hrst` / `hck` at the cond ghost, and `+sect`'s `DI` half reads the soft clause off the product at
the arm's start (`softAt_of`, `diSectCond_at`).  The `SoftSt` halves left are ONE named premise, `SoftStOpen`.
`runEndDPV_prod` is `RunEndDPV` from it, with no `DISoftAt`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The `SoftSt` halves not proved yet** (track C9p; OPEN, calculus halves, NOT executed): for each step of
`kuStepsGS_of` below, from the product before (and the step's pre), `SoftSt` after given `DI` after (the relative
form of `keepI_and`).  Each is `kuStepsGS_of`'s premise at the product with the `DI` conclusion moved in front.
The steps that keep the old blocks (`FreshNJ`) need only a label fact of the new trees' entries
(`softSt_keepLift`); `forl` is not `FreshNJ`, `sect` re-points old blocks (`jabBlock`). -/
structure SoftStOpen {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) (Rk : SixRunK S Map := runLCS2) :
    Prop where
  forl : ∀ (r o : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      ∀ (s : GenSf Map) x s', ForlAt o th s.g → liftS (Comp.forl r o) s = some (x, s') →
      AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re [r] → DI ((CGoalL.next laz th, R, γ) :: Gs) s' →
      SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s'
  collapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
      LL nex.laz s.g → collapseLazyAtomLS nex s = some (x, s') → AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((nex.goal, R, γ) :: Gs) s' →
      SoftSt ((nex.goal, R, γ) :: Gs) s'
  past : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastL cod nex nom region) s = some (x, s') →
      AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s' →
      SoftSt ((x.goal, R, γ) :: Gs) s'
  simpleNext : ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), GoalJ NoA goal → ∀ (s : GenSf Map) x s',
      LG goal s.g → liftS (simpleNextL goal) s = some (x, s') → AndI DI SoftSt ((goal, R, γ) :: Gs) s → GXl s.g.re (sarG goal) →
      DI ((x.goal, R, γ) :: Gs) s' →
      SoftSt ((x.goal, R, γ) :: Gs) s'
  pastIf : ∀ (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (pastIfL snd nex nom region) s = some (x, s') →
      AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s' →
      SoftSt ((x.goal, R, γ) :: Gs) s'
  lazyBound : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      ∀ (s : GenSf Map) x s', LL nex.laz s.g → liftS (Comp.lazyBound nex region) s = some (x, s') →
      AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) → DI ((x.goal, R, γ) :: Gs) s' →
      SoftSt ((x.goal, R, γ) :: Gs) s'
  leaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
      GoalJ NoA goal → ∀ (s : GenSf Map) x s', LG goal s.g → liftS (runLC env sup nm goal region) s = some (x, s') →
      AndI DI SoftSt ((goal, R, γ) :: Gs) s → GXl s.g.re (sarG goal) → DI ((x.goal, R, γ) :: Gs) s' →
      SoftSt ((x.goal, R, γ) :: Gs) s'
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s', LL nex.laz s.g →
      liftS (forkL nex rc) s = some (x, s') → AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) s' →
      SoftSt ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs) s'
  forkSure : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true → ∀ (s : GenSf Map) x s',
      forkSureO (fun m => liftS m) laz.sure th.there s = some (x, s') →
      AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re (flattenNeed laz.sure.ned) →
      DI ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s' →
      SoftSt ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) :: (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) ::
        (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s'
  sect : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
      (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
      Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw → AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s0 →
      SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s Rk →
      liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
      AndI DI SoftSt ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
      DI ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s' →
      SoftSt ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s'
  hopJoin : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), b0.par = [] → (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → b.par = [] →
      (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → ∀ (s : GenSf Map) y s1 n s',
      liftS (emit b0 : CM Map Nat) s = some (y, s1) → liftS (emit b : CM Map Nat) s1 = some (n, s') →
      AndI DI SoftSt ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s →
      DI ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s' →
      SoftSt ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s'
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
      LL laz s.g → lazyShutS o laz s = some (x, s') → AndI DI SoftSt ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s →
      GXl s.g.re (sarR laz) → DI ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s' →
      SoftSt ((CGoalL.next l0 (jmp0 o), x :: R, γ) :: Gs) s'
  kerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s',
      LL nex.laz s.g → kerfS nex s = some (x, s') → AndI DI SoftSt ((nex.goal, R, γ) :: Gs) s → GXl s.g.re (sarR nex.laz) →
      DI ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s' →
      SoftSt ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s'
  mede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      ∀ (s : GenSf Map) o s', medeLS th som laz s = some (o, s') → AndI DI SoftSt ((CGoalL.next laz th, R, γ) :: Gs) s →
      GXl s.g.re (sarR laz) → DI ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s' →
      SoftSt ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs) s'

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
`di_*` paired with its `SoftSt` half; the open halves from `O`; `+sect`'s `DI` half from the soft clause off the
product at the arm's start (`softAt_of`) and the cond fact `diSectCond_at` (the run facts `RunCondAt`,
`BodyKeepAt` and the count `DISectCount`); the combined call step's `NewFree` from the run since the epilogue
(`EpilHist`, `newFree_of_epilHist` at `PLFresh`). -/
theorem kuStepsGS_prod [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (hF : PLFresh S Map) (O : SoftStOpen (S := S) (Map := Map) Ck)
    (hrc : RunCondAt (S := S) (Map := Map)) (hbk : BodyKeepAt (S := S) (Map := Map))
    (hcnt : DISectCount (S := S) (Map := Map) Ck) (hrst : DIRst (S := S) (Map := Map) Ck)
    (hck : ∀ (g : CGoalL S) (c : Map (Nat × List Nat)) (γ : Γ), ∃ γ', Ck γ' g c) :
    KUStepsGS S Map (AndI DI SoftSt) (fun _ => []) Ck True runLCS2 true :=
  kuStepsGS_of (DI := AndI DI SoftSt) (Rq := fun _ => []) (Ck := Ck) (Nw := true) (Rk := runLCS2)
    (hsame := kuStepsIS_prod)
    (hforl := fun r o laz th R γ Gs hn s x s' ho e D gx =>
      andI_then (di_forl hn ho e D.1 gx) (O.forl r o laz th R γ Gs hn s x s' ho e D gx))
    (hcollapse := fun nex R γ Gs s x s' hll e D gx =>
      andI_then (di_collapse nex R γ Gs s x s' hll e D.1) (O.collapse nex R γ Gs s x s' hll e D gx))
    (hpast := fun cod nex nom region R γ Gs hj s x s' p e D gx =>
      andI_then (di_past cod nex nom region R γ Gs hj s x s' p e D.1 gx) (O.past cod nex nom region R γ Gs hj s x s' p e D gx))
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
      andI_then (di_simpleNext goal R γ Gs hg s x s' p e D.1 gx) (O.simpleNext goal R γ Gs hg s x s' p e D gx))
    (hpastIf := fun snd nex nom region R γ Gs hj s x s' p e D gx =>
      andI_then (di_pastIf snd nex nom region R γ Gs hj s x s' p e D.1 gx)
        (O.pastIf snd nex nom region R γ Gs hj s x s' p e D gx))
    (hlazyBound := fun nex region R γ Gs hj s x s' p e D gx =>
      andI_then (di_lazyBound nex region R γ Gs hj s x s' p e D.1 gx) (O.lazyBound nex region R γ Gs hj s x s' p e D gx))
    (hcopyAll := fun nex bys R γ Gs hj s x s' p e D gx =>
      ⟨di_copyAll nex bys R γ Gs hj s x s' p e D.1 gx, softSt_copyAll R γ Gs bys nex s x s' hj p.1 p.2 e D⟩)
    (hleaf := fun env sup nm goal region R γ Gs hn hg s x s' p e D gx =>
      andI_then (di_leaf env sup nm goal region R γ Gs hn hg s x s' p e D.1 gx)
        (O.leaf env sup nm goal region R γ Gs hn hg s x s' p e D gx))
    (hhop := fun b laz th R γ Gs hb hj hf s o s' e D =>
      andI_then (di_hop b laz th R γ Gs hb hj hf s o s' e D.1)
        (softSt_hop b laz th R γ Gs hj s o s' trivial e D gxd_nil))
    (hfork := fun nex rc R γ Gs s x s' p e D gx =>
      andI_then (di_fork nex rc R γ Gs s x s' p e D.1 gx) (O.fork nex rc R γ Gs s x s' p e D gx))
    (hforkSure := fun laz th R γ Gs hth hn s x s' e D gx =>
      andI_then (di_forkSure laz th R γ Gs hth s x s' e D.1 gx) (O.forkSure laz th R γ Gs hth hn s x s' e D gx))
    (hsect := fun laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D =>
      andI_then (di_sect nex0 nex1 _ _ rb cb cw th γ0 γ1 R γ Gs s x s'
          (sectFacts_of_hist d0.1 (softAt_of d0.2) hh e
            (diSectCond_at hrc hbk hcnt runOKK_runLCS2 laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0
              d0.1 (softAt_of d0.2) hh e D.1) runOKK_runLCS2) e D.1)
        (O.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs s x s' c1 c0 d0 hh e D))
    (hhopJoin := fun b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf s y s1 n s' e0 e D =>
      andI_then (di_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf s y s1 n s' e0 e D.1)
        (O.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hb0 hj0 hf0 hb hj hf s y s1 n s' e0 e D))
    (hpastFork := fun cod laz nom G R γ Gs s x s' e D =>
      ⟨di_pastFork cod laz nom G R γ Gs s x s' e D.1, softSt_pastFork e D.2⟩)
    (hlazyShut := fun o laz l0 R γ Gs s x s' hll e D gx =>
      andI_then (di_lazyShut o laz l0 R γ Gs s x s' hll e D.1) (O.lazyShut o laz l0 R γ Gs s x s' hll e D gx))
    (hkerf := fun nex R γ Gs hth s x s' hll e D gx =>
      andI_then (di_kerf nex R γ Gs hth s x s' hll e D.1) (O.kerf nex R γ Gs hth s x s' hll e D gx))
    (hsoftBond := trivial) (hmeanBond := trivial)
    (hmede := fun th som laz R γ Gs hth s o s' e D gx =>
      andI_then (di_mede th som laz R γ Gs hth s o s' e D.1) (O.mede th som laz R γ Gs hth s o s' e D gx))
    (hleap := fun laz rest q r bys th R γ Gs s hl D =>
      ⟨di_leap laz rest q r bys th R γ Gs s hl D.1, softSt_leap hl D.2⟩)
    (hdrop := fun laz th R γ Gs s hn D => ⟨di_drop laz th R γ Gs s D.1, softSt_drop D.2⟩)
    (hrst := fun g R γ Gs s D => let ⟨γ', d, c⟩ := hrst g R γ Gs s D.1; ⟨γ', ⟨d, gBlind_softSt s D.2⟩, c⟩)
    (hck := hck)
    (htailBond := fun b c sur region ri G R γ Gs hb hj hc s x s' ht hl hh e D gx =>
      andI_then (di_tailBond b c sur region G R γ Gs hb hj s x s' ht
          (fun q hq => gx.2 q (List.mem_append_right _ (List.mem_append_right _ (by rw [sarR_ofSure]; exact hq)))) e D.1)
        (softSt_tailBond (Rq := fun _ => []) b c sur region ri G R γ Gs hb hj hc s x s' ⟨hl, newFree_of_epilHist hF hh⟩ e D (gxd_of_gxl gx)))

/-- **`RunEndDPV` from the product** (track C9p): `runEndDPV_of` at `diFam_soft` and `kuStepsGS_prod` at the cond
ghost (`diRst_cond`, `ckAny_cond`).  It asks the run facts of `+sect` (`RunCondAt`, `BodyKeepAt`), the count
`DISectCount`, `PLFresh` and the open halves `SoftStOpen`; NOT `DISoftAt` (false). -/
theorem runEndDPV_prod [MapKeys Map] (γ0 : Comp.Gen Map) (hF : PLFresh S Map)
    (O : SoftStOpen (S := S) (Map := Map) (CondCk (S := S))) (hrc : RunCondAt (S := S) (Map := Map))
    (hbk : BodyKeepAt (S := S) (Map := Map)) (hcnt : DISectCount (S := S) (Map := Map) (CondCk (S := S)))
    {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {ord : NeedOrd} {less : Cape} :
    RunEndDPV (S := S) (Map := Map) env snd nm ord less :=
  runEndDPV_of (diFam_soft (γ0, CGoalL.done)) (kuStepsGS_prod hF O hrc hbk hcnt diRst_cond ckAny_cond)

#check @SoftStOpen
#check @andI_then
#check @softSt_copyAll
#check @kuStepsGS_prod
#print axioms kuStepsGS_prod
#check @runEndDPV_prod
#print axioms runEndDPV_prod

end Raw
end SkaModel
end Formalization
