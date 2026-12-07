import lemmas.Ska.RunFamProd
import lemmas.Ska.MeanRunCopy

/-!
# `MI` with `DI` as one family (track W28n)

The coordinator's decision (report W28m, 7.1): `MI` runs WITH `DI`, as the product `AndI DI MI` of
`RunFamProd.lean`.  `MI` reads no ghost (`mi_blind`), so **`gFam_DIMI`** is `gFam_and`.
**`kuStepsGS_DIMI`**: `KUStepsGS` of the product from `DI`'s bundle (`Kd`, open: C-track's `RunEndDPV`)
and `MI`'s fields, each through `keepI_and`.  The fields of `MI` proved (W28k-W28n): `past`, `same`/`sameS`,
`forl`, **`split`** (`mi_split` at `DI`'s `drop = false`), `simpleNext`, `pastIf`, `lazyBound`, `hop`,
`pastFork`, `rst`/`ckAny`, `leap`, `drop`; **`copy`** from ONE named fact, `CopyOneSide` of the goal's tree
and the first rider wherever the product holds at a `+copy` (`hCopy`, `mi_copy`; executed, not a consequence of
the product, and false at some abstract states of it: it must become a clause of the run, report W28n).  The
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

/-- **The steps of `DI` with `MI`** from `DI`'s bundle and `MI`'s fields: the proved ones are filled here,
the open ones are premises in the relative form (`AndI DI MI` before the step, `DI` after it implies `MI`
after it: `ThenI`). -/
theorem kuStepsGS_DIMI {Γ : Type} {Ck : Γ → Map (Nat × List Nat) → Prop}
    (Kd : KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck)
    (hCopy : ∀ (first : NextL S) (second : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
      NoA first.th → AndI DI MI ((first.goal, second :: R, γ) :: Gs) s → CopyOneSide s [first.laz, second])
    (htail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)) (ri : List Nat), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) →
      KeepI GenSf.g (AndI DI MI ((G, R, γ) :: Gs)) (fun s => TailJ G b s.g ∧ TailR sur rs ri s.g) ri
        (liftS (emit b : CM Map Nat)) noD (fun _ => [])
        (fun o => ThenI DI (MI (Map := Map)) ((CGoalL.next (ofSure (sur o)) (jmp0 o), (rs o).map ofSure ++ R, γ) :: Gs)))
    (hinto : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (AndI DI MI ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (intoL nex axe))
        noD (fun _ => []) (fun x => ThenI DI (MI (Map := Map)) ((CGoalL.next x.2.1 (jmp0 x.2.2), x.1 :: R, γ) :: Gs)))
    (hcopyAll : ∀ (nex : NextL S) (bys : List (Lazy S)) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (AndI DI MI ((nex.goal, bys ++ R, γ) :: Gs)) (fun s => LG nex.goal s.g ∧ ∀ b ∈ bys, LL b s.g)
        (sarR nex.laz ++ bys.flatMap sarR) (liftS (copyAll nex bys)) noD (fun _ => [])
        (fun x => ThenI DI (MI (Map := Map)) ((x.goal, R, γ) :: Gs)))
    (hleaf : ∀ (env : CallEnv) (sup : Option Nomm) (nm : Nomm) (goal : CGoalL S) (region : List Nat) (R : List (Lazy S))
      (γ : Γ) (Gs : List (GEl S Γ)), ((∃ ax, nm = Nomm.n0 ax) ∨ ∃ k, nm = Nomm.n1 k ∧ ∀ laz th, goal ≠ CGoalL.next laz th) →
      GoalJ NoA goal →
      KeepI GenSf.g (AndI DI MI ((goal, R, γ) :: Gs)) (fun s => LG goal s.g) (sarG goal) (liftS (runLC env sup nm goal region))
        noD (fun _ => []) (fun x => ThenI DI (MI (Map := Map)) ((x.goal, R, γ) :: Gs)))
    (hfork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (AndI DI MI ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (liftS (forkL nex rc))
        noD (fun _ => []) (fun x => ThenI DI (MI (Map := Map))
          ((x.1.goal, [], γ) :: (x.2.goal, [], γ) :: (CGoalL.next (ofSure Sure.bunt) nex.th, R, γ) :: Gs)))
    (hforkSure : ∀ (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      noneEquivalentL (mk Sure.bunt laz.fork laz.bond) = true →
      KeepI GenSf.g (AndI DI MI ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (flattenNeed laz.sure.ned)
        (forkSureO (fun m => liftS m) laz.sure th.there) noD (fun _ => [])
        (fun x => ThenI DI (MI (Map := Map)) ((CGoalL.next (ofSure x.2.1) (jmp0 x.1.1), [], γ) ::
          (CGoalL.next (ofSure x.2.2) (jmp0 x.1.2), [], γ) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs)))
    (hsect : ∀ (nex0 nex1 : NextL S) (o0 o1 : Nat) (rb : List Nat) (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), Ck γ1 cb → Ck γ0 cw →
      KeepI GenSf.g (AndI DI MI ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs))
        (fun _ => True) [] (liftS (sect nex0 nex1 o0 o1 rb cb cw)) noD (fun _ => [])
        (fun t => ThenI DI (MI (Map := Map)) ((CGoalL.pick (jmp0 t.2.1) (jmp0 t.2.2), t.1 :: R, γ) :: Gs)))
    (hhopJoin : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ)
      (Gs : List (GEl S Γ)), b0.par = [] → (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → b.par = [] →
      (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → ∀ (s : GenSf Map) y s1 n s',
      liftS (emit b0 : CM Map Nat) s = some (y, s1) → liftS (emit b : CM Map Nat) s1 = some (n, s') →
      AndI DI MI ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s →
      ThenI DI (MI (Map := Map)) ((CGoalL.pick (jmp0 y) (jmp0 n), mk Sure.bunt [((y, l0), (n, l1))] [] :: R, γ) :: Gs) s')
    (hcollapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (AndI DI MI ((nex.goal, R, γ) :: Gs)) (fun _ => True) (sarR nex.laz) (collapseLazyAtomLS (Map := Map) nex)
        noD (softX fun _ => []) (fun _ => ThenI DI (MI (Map := Map)) ((nex.goal, R, γ) :: Gs)))
    (hlazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (AndI DI MI ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs)) (fun s => LL laz s.g) (sarR laz)
        (lazyShutS (Map := Map) o laz) noD (softX fun _ => [])
        (fun l => ThenI DI (MI (Map := Map)) ((CGoalL.next l0 (jmp0 o), l :: R, γ) :: Gs)))
    (hkerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (AndI DI MI ((nex.goal, R, γ) :: Gs)) (fun s => LL nex.laz s.g) (sarR nex.laz) (kerfS (Map := Map) nex)
        noD (softX fun _ => [])
        (fun x => ThenI DI (MI (Map := Map)) ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs)))
    (hsoftBond : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (AndI DI MI ((nex.goal, R, γ) :: Gs)) (fun _ => True) (sarR nex.laz)
        (Comp.softBond (Map := Map) nex region) noD (softX fun _ => [])
        (fun x => ThenI DI (MI (Map := Map)) ((x.goal, R, γ) :: Gs)))
    (hmeanBond : ∀ (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (AndI DI MI ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs)) (fun _ => True)
        (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region) noD
        (softX fun _ => []) (fun x => ThenI DI (MI (Map := Map)) ((x.goal, R, γ) :: Gs)))
    (hmede : ∀ (th : Jmp) (som : Noun) (laz : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th →
      KeepI GenSf.g (AndI DI MI ((CGoalL.next laz th, R, γ) :: Gs)) (fun _ => True) (sarR laz) (medeLS (Map := Map) th som laz)
        noD (softX fun _ => []) (fun o => ThenI DI (MI (Map := Map)) ((CGoalL.next (ofSure Sure.bunt) (jmp0 o), R, γ) :: Gs))) :
    KUStepsGS S Map (AndI (DI (Γ := Γ) (Map := Map)) MI) (fun _ => []) Ck where
  past cod nex nom region R γ Gs hj := keepI_and (Kd.past cod nex nom region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_past cod nex nom region R γ Gs hj s x s' p e i.2 gx)
  copy first second R γ Gs hj := keepI_and (Kd.copy first second R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_copy first second R γ Gs hj s x s' e i.2 (hCopy first second R γ Gs s hj i))
  tail b sur rs G R γ Gs ri hb hj := keepI_and (Kd.tail b sur rs G R γ Gs ri hb hj) (htail b sur rs G R γ Gs ri hb hj)
  same Gs := (KUStepsIS.and (Kd.sameS Gs) (mi_same Gs)).toKUStepsI
  forl r o laz th R γ Gs hn := keepI_and (Kd.forl r o laz th R γ Gs hn)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_forl hn p e i.2 gx)
  split nex R γ Gs hj := keepI_and (Kd.split nex R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_split nex R γ Gs hj s x s' i.1.rg.drop e i.2)
  into nex axe R γ Gs hj := keepI_and (Kd.into nex axe R γ Gs hj) (hinto nex axe R γ Gs hj)
  simpleNext goal R γ Gs hg := keepI_and (Kd.simpleNext goal R γ Gs hg)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_simpleNext goal R γ Gs hg s x s' p e i.2 gx)
  pastIf snd nex nom region R γ Gs hj := keepI_and (Kd.pastIf snd nex nom region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_pastIf snd nex nom region R γ Gs hj s x s' p e i.2 gx)
  lazyBound nex region R γ Gs hj := keepI_and (Kd.lazyBound nex region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mi_lazyBound nex region R γ Gs hj s x s' p e i.2 gx)
  copyAll nex bys R γ Gs hj := keepI_and (Kd.copyAll nex bys R γ Gs hj) (hcopyAll nex bys R γ Gs hj)
  leaf env sup nm goal region R γ Gs hn hg := keepI_and (Kd.leaf env sup nm goal region R γ Gs hn hg)
    (hleaf env sup nm goal region R γ Gs hn hg)
  hop b laz th R γ Gs hb hj hf := keepI_and (Kd.hop b laz th R γ Gs hb hj hf)
    fun s o s' _ e i _ _ => mi_hop b laz th R γ Gs hb hj hf s o s' e i.2
  fork nex rc R γ Gs := keepI_and (Kd.fork nex rc R γ Gs) (hfork nex rc R γ Gs)
  forkSure laz th R γ Gs hth hn := keepI_and (Kd.forkSure laz th R γ Gs hth hn) (hforkSure laz th R γ Gs hth hn)
  sect nex0 nex1 o0 o1 rb cb cw th γ0 γ1 R γ Gs c1 c0 := keepI_and (Kd.sect nex0 nex1 o0 o1 rb cb cw th γ0 γ1 R γ Gs c1 c0)
    (hsect nex0 nex1 o0 o1 rb cb cw th γ0 γ1 R γ Gs c1 c0)
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i :=
    have d := Kd.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i.1
    ⟨d, hhopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i d⟩
  pastFork cod laz nom G R γ Gs := keepI_and (Kd.pastFork cod laz nom G R γ Gs)
    fun s x s' _ e i _ _ => mi_pastFork cod laz nom G R γ Gs s x s' e i.2
  rst {g R γ Gs} s i := by
    obtain ⟨γ', d, c⟩ := Kd.rst s i.1
    exact ⟨γ', ⟨d, mi_blind s i.2⟩, c⟩
  ckAny := Kd.ckAny
  sameS Gs := KUStepsIS.and (Kd.sameS Gs) (mi_same Gs)
  collapse nex R γ Gs := keepI_and (Kd.collapse nex R γ Gs) (hcollapse nex R γ Gs)
  lazyShut o laz l0 R γ Gs := keepI_and (Kd.lazyShut o laz l0 R γ Gs) (hlazyShut o laz l0 R γ Gs)
  kerf nex R γ Gs hj := keepI_and (Kd.kerf nex R γ Gs hj) (hkerf nex R γ Gs hj)
  softBond nex region R γ Gs hj := keepI_and (Kd.softBond nex region R γ Gs hj) (hsoftBond nex region R γ Gs hj)
  meanBond prol b subNed t aux region R γ Gs := keepI_and (Kd.meanBond prol b subNed t aux region R γ Gs)
    (hmeanBond prol b subNed t aux region R γ Gs)
  mede th som laz R γ Gs hj := keepI_and (Kd.mede th som laz R γ Gs hj) (hmede th som laz R γ Gs hj)
  leap laz rest q r bys th R γ Gs s h i := ⟨Kd.leap laz rest q r bys th R γ Gs s h i.1, mi_leap laz rest q r bys th R γ Gs s h i.2⟩
  drop laz th R γ Gs s hn i := ⟨Kd.drop laz th R γ Gs s hn i.1, mi_drop laz th R γ Gs s hn i.2⟩

#check @mi_blind
#check @gFam_DIMI
#check @kuStepsGS_DIMI

end Raw
end SkaModel
end Formalization
