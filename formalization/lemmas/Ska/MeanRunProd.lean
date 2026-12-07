import lemmas.Ska.RunFamProd
import lemmas.Ska.MeanRunOS

/-!
# `MI` with `DI` as one family (track W28n)

The coordinator's decision (report W28m, 7.1): `MI` runs WITH `DI`, as the product `AndI DI MI` of
`RunFamProd.lean`.  `MI` reads no ghost (`mi_blind`), so **`gFam_DIMI`** is `gFam_and`.
**`kuStepsGS_DIMI`**: `KUStepsGS` of the product from `DI`'s bundle (`Kd`, open: C-track's `RunEndDPV`)
and `MI`'s fields, each through `keepI_and`.  The fields of `MI` proved (W28k-W28n): `past`, `same`/`sameS`,
`forl`, **`split`** (`mi_split` at `DI`'s `drop = false`), `simpleNext`, `pastIf`, `lazyBound`, `hop`,
`pastFork`, `rst`/`ckAny`, `leap`, `drop`; **`copy`**, **`copyAll`** from ONE named fact, `CopyOneSide` of
the goal's tree and the riders a merge takes wherever the product holds there (`hCopy`, `mi_copy`, `mi_copyAll`;
EXECUTED at the gated copies, not a consequence of the product, and false at some abstract states of it: it
must become a clause of the run, report W28n).  The
others are premises of `kuStepsGS_DIMI`, each in the relative form (the product before the step, `DI` after
it, to `MI` after it).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`MI` does not read the top's ghost.** -/
theorem mi_blind {Γ : Type} : GBlind (S := S) (Γ := Γ) (MI (Map := Map)) := by
  intro g R γ γ' Gs s h
  refine h.subEl fun e' he' p hp => Or.inl ?_
  rcases List.mem_cons.mp he' with rfl | he'
  · exact ⟨_, List.mem_cons_self .., hp⟩
  · exact ⟨e', List.mem_cons_of_mem _ he', hp⟩

/-- **The laws of `DI` with `MI`.** -/
theorem gFam_DIMI {Γ : Type} : GFam (S := S) (Γ := Γ) (AndI (DI (Map := Map)) (MI (Map := Map))) :=
  gFam_and gFam_DI gFam_MI mi_blind

/-- **The triple product** (track W28o): `DI`, then `MI` with `OS` as one second family (`MI`'s merges read
`OS`, `OS`'s steps read `MI`'s `LabLt` and `klt`: neither can come first). -/
abbrev DMO {Γ : Type} : List (GEl S Γ) → GenSf Map → Prop := AndI (DI (Map := Map)) (AndI (MI (Map := Map)) OS)

/-- **The laws of the triple product.** -/
theorem gFam_DMO {Γ : Type} : GFam (S := S) (Γ := Γ) (DMO (Map := Map)) :=
  gFam_and gFam_DI (gFam_and gFam_MI gFam_OS os_blind) fun s h => ⟨mi_blind s h.1, os_blind s h.2⟩

/-- **The steps of `DI` with `MI` and `OS`** (track W28o; was W28n's `kuStepsGS_DIMI`, whose premise `hCopy` is
now `os_hCopy`): from `DI`'s bundle and the fields of `MI` and `OS`, each field through `keepI_and` (and
`keepI_then` where one of the two is open).  Proved: every field but the premises.  Open, in the relative form
(the triple before the step, `DI` after it): JOINT (`MI` and `OS` after) `into`, `leaf`, `fork`, `forkSure`,
`sect`, `hopJoin`, `collapse`, `lazyShut`, `kerf`, `softBond`, `meanBond`, `mede`; `MI` alone `tail`; `OS` alone
(given `DI` and `MI` after) `split`, `simpleNext`, `pastIf`, `lazyBound`, `past`, and the law `leap`. -/
theorem kuStepsGS_DMO {Γ : Type} {Ck : Γ → Map (Nat × List Nat) → Prop}
    (Kd : KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck)
    (htail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (ri : List Nat), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) →
      KeepI GenSf.g (DMO ((G, R, γ) :: Gs)) (fun s => TailJ G b s.g ∧ TailR sur rs ri s.g) ri
        (liftS (emit b : CM Map Nat)) noD (fun _ => [])
        (fun o => ThenI DI (MI (Map := Map)) ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)))
    (hinto : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (intoL nex axe))
        noD (fun _ => []) (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs)))
    (hleaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
      (γ : Γ) (Gs : List (GEl S Γ)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
      GoalJ NoA goal →
      KeepI GenSf.g (DMO ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal) (liftS (runLC env sup nm goal region))
        noD (fun _ => []) (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs)))
    (hfork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (forkL nex rc))
        noD (fun _ => []) (fun x => ThenI DI (AndI (MI (Map := Map)) OS)
          ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs)))
    (hforkSure : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true →
      KeepI GenSf.g (DMO ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (flattenNeed laz.sure.ned)
        (forkSureO (fun m => liftS m) laz.sure th.there) noD (fun _ => [])
        (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) ::
          (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs)))
    (hsect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), Ck γ1 cb → Ck γ0 cw →
      KeepI GenSf.g (DMO ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs))
        (fun _ => True) [] (liftS (sect nex0 nex1 o0 o1 rb cb cw)) noD (fun _ => [])
        (fun t => ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs)))
    (hhopJoin : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), b0.par = [] → (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → b.par = [] →
      (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → ∀ (s : GenSf Map) y s1 n s',
      liftS (emit b0 : CM Map Nat) s = some (y, s1) → liftS (emit b : CM Map Nat) s1 = some (n, s') →
      DMO ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s →
      ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s')
    (hcollapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun _ => True) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex)
        noD (softX fun _ => []) (fun _ => ThenI DI (AndI (MI (Map := Map)) OS) ((nex.goal, R, γ) :: Gs)))
    (hlazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (DMO ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz)
        (lazyShutS (Map := Map) o laz) noD (softX fun _ => [])
        (fun l => ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs)))
    (hkerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (kerfS (Map := Map) nex)
        noD (softX fun _ => [])
        (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)))
    (hsoftBond : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun _ => True) (sarR nex.laz)
        (Comp.softBond (Map := Map) nex region) noD (softX fun _ => [])
        (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs)))
    (hmeanBond : ∀ (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (DMO ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs)) (fun _ => True)
        (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region) noD
        (softX fun _ => []) (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs)))
    (hmede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      KeepI GenSf.g (DMO ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (sarR laz) (medeLS (Map := Map) th som laz)
        noD (softX fun _ => []) (fun o => ThenI DI (AndI (MI (Map := Map)) OS) ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs)))
    (hsplitO : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (splitL nex)) noD
        (fun _ => []) (fun x => ThenI (AndI DI (MI (Map := Map))) OS ((CGoalL.next x.1 (jmp0 x.2.2), x.2.1 :: R, γ) :: Gs)))
    (hsimpleNextO : ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), GoalJ NoA goal →
      KeepI GenSf.g (DMO ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal) (liftS (simpleNextL goal)) noD
        (fun _ => []) (fun x => ThenI (AndI DI (MI (Map := Map))) OS ((x.goal, R, γ) :: Gs)))
    (hpastIfO : ∀ (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (pastIfL snd nex nom region))
        noD (fun _ => []) (fun x => ThenI (AndI DI (MI (Map := Map))) OS ((x.goal, R, γ) :: Gs)))
    (hlazyBoundO : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (Comp.lazyBound nex region))
        noD (fun _ => []) (fun x => ThenI (AndI DI (MI (Map := Map))) OS ((x.goal, R, γ) :: Gs)))
    (hpastO : ∀ (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (pastL cod nex nom region))
        noD (fun _ => []) (fun x => ThenI (AndI DI (MI (Map := Map))) OS ((x.goal, R, γ) :: Gs)))
    (hleapO : ∀ (laz rest : Lazy S) (q r : Nomm) (bys : List (Lazy S)) (th : Jmp) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (s : GenSf Map), leap laz q r = some (some (rest, bys)) →
      DMO ((CGoalL.next laz th, R, γ) :: Gs) s → OS ((CGoalL.next rest th, bys ++ R, γ) :: Gs) s) :
    KUStepsGS S Map (DMO (Γ := Γ) (Map := Map)) (fun _ => []) Ck where
  past cod nex nom region R γ Gs hj := keepI_and (Kd.past cod nex nom region R γ Gs hj) (keepI_then
    (keepI_ofGXl fun s x s' p e i gx _ => mi_past cod nex nom region R γ Gs hj s x s' p e i.2.1 gx)
    (hpastO cod nex nom region R γ Gs hj))
  copy first second R γ Gs hj := keepI_and (Kd.copy first second R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => ⟨mi_copy first second R γ Gs hj s x s' e i.2.1
      (os_hCopy first [second] R γ Gs s i.2.2), os_copy first second R γ Gs hj s x s' e i.2.1 i.2.2⟩)
  tail b sur rs G R γ Gs ri hb hj := keepI_and (Kd.tail b sur rs G R γ Gs ri hb hj) (keepI_then
    (htail b sur rs G R γ Gs ri hb hj) fun s o s' _ e i _ _ => os_tail b sur rs G R γ Gs s o s' e i.2.1 i.2.2)
  same Gs := (KUStepsIS.and (Kd.sameS Gs) (mo_same Gs)).toKUStepsI
  forl r o laz th R γ Gs hn := keepI_and (Kd.forl r o laz th R γ Gs hn)
    (keepI_ofGXl fun s x s' p e i gx _ => ⟨mi_forl hn p e i.2.1 gx, os_forl e i.2.1 i.2.2⟩)
  split nex R γ Gs hj := keepI_and (Kd.split nex R γ Gs hj) (keepI_then
    (keepI_ofGXl fun s x s' p e i gx _ => mi_split nex R γ Gs hj s x s' i.1.rg.drop e i.2.1) (hsplitO nex R γ Gs hj))
  into nex axe R γ Gs hj := keepI_and (Kd.into nex axe R γ Gs hj) (hinto nex axe R γ Gs hj)
  simpleNext goal R γ Gs hg := keepI_and (Kd.simpleNext goal R γ Gs hg) (keepI_then
    (keepI_ofGXl fun s x s' p e i gx _ => mi_simpleNext goal R γ Gs hg s x s' p e i.2.1 gx) (hsimpleNextO goal R γ Gs hg))
  pastIf snd nex nom region R γ Gs hj := keepI_and (Kd.pastIf snd nex nom region R γ Gs hj) (keepI_then
    (keepI_ofGXl fun s x s' p e i gx _ => mi_pastIf snd nex nom region R γ Gs hj s x s' p e i.2.1 gx)
    (hpastIfO snd nex nom region R γ Gs hj))
  lazyBound nex region R γ Gs hj := keepI_and (Kd.lazyBound nex region R γ Gs hj) (keepI_then
    (keepI_ofGXl fun s x s' p e i gx _ => mi_lazyBound nex region R γ Gs hj s x s' p e i.2.1 gx)
    (hlazyBoundO nex region R γ Gs hj))
  copyAll nex bys R γ Gs hj := keepI_and (Kd.copyAll nex bys R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mo_copyAll R γ Gs bys nex s x s' hj e i.2.1 i.2.2)
  leaf env sup nm goal region R γ Gs hn hg := keepI_and (Kd.leaf env sup nm goal region R γ Gs hn hg)
    (hleaf env sup nm goal region R γ Gs hn hg)
  hop b laz th R γ Gs hb hj hf := keepI_and (Kd.hop b laz th R γ Gs hb hj hf)
    fun s o s' _ e i _ _ => ⟨mi_hop b laz th R γ Gs hb hj hf s o s' e i.2.1, os_hop b laz th R γ Gs s o s' e i.2.1 i.2.2⟩
  fork nex rc R γ Gs := keepI_and (Kd.fork nex rc R γ Gs) (hfork nex rc R γ Gs)
  forkSure laz th R γ Gs hth hn := keepI_and (Kd.forkSure laz th R γ Gs hth hn) (hforkSure laz th R γ Gs hth hn)
  sect nex0 nex1 o0 o1 rb cb cw th γ0 γ1 R γ Gs c1 c0 := keepI_and (Kd.sect nex0 nex1 o0 o1 rb cb cw th γ0 γ1 R γ Gs c1 c0)
    (hsect nex0 nex1 o0 o1 rb cb cw th γ0 γ1 R γ Gs c1 c0)
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i :=
    have d := Kd.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i.1
    ⟨d, hhopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i d⟩
  pastFork cod laz nom G R γ Gs := keepI_and (Kd.pastFork cod laz nom G R γ Gs)
    fun s x s' _ e i _ _ => ⟨mi_pastFork cod laz nom G R γ Gs s x s' e i.2.1, os_pastFork cod laz nom G R γ Gs s x s' e i.2.2⟩
  rst {g R γ Gs} s i := by
    obtain ⟨γ', d, c⟩ := Kd.rst s i.1
    exact ⟨γ', ⟨d, mi_blind s i.2.1, os_blind s i.2.2⟩, c⟩
  ckAny := Kd.ckAny
  sameS Gs := KUStepsIS.and (Kd.sameS Gs) (mo_same Gs)
  collapse nex R γ Gs := keepI_and (Kd.collapse nex R γ Gs) (hcollapse nex R γ Gs)
  lazyShut o laz l0 R γ Gs := keepI_and (Kd.lazyShut o laz l0 R γ Gs) (hlazyShut o laz l0 R γ Gs)
  kerf nex R γ Gs hj := keepI_and (Kd.kerf nex R γ Gs hj) (hkerf nex R γ Gs hj)
  softBond nex region R γ Gs hj := keepI_and (Kd.softBond nex region R γ Gs hj) (hsoftBond nex region R γ Gs hj)
  meanBond prol b subNed t aux region R γ Gs := keepI_and (Kd.meanBond prol b subNed t aux region R γ Gs)
    (hmeanBond prol b subNed t aux region R γ Gs)
  mede th som laz R γ Gs hj := keepI_and (Kd.mede th som laz R γ Gs hj) (hmede th som laz R γ Gs hj)
  leap laz rest q r bys th R γ Gs s h i := ⟨Kd.leap laz rest q r bys th R γ Gs s h i.1,
    mi_leap laz rest q r bys th R γ Gs s h i.2.1, hleapO laz rest q r bys th R γ Gs s h i⟩
  drop laz th R γ Gs s hn i := ⟨Kd.drop laz th R γ Gs s hn i.1, mi_drop laz th R γ Gs s hn i.2.1, os_drop laz th R γ Gs s i.2.2⟩

#check @mi_blind
#check @gFam_DIMI
#check @DMO
#check @gFam_DMO
#check @kuStepsGS_DMO

end Raw
end SkaModel
end Formalization
