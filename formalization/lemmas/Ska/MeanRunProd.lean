import lemmas.Ska.RunFamProd
import lemmas.Ska.MeanRunStep
import lemmas.Ska.TieKeepFork
import lemmas.Ska.MeanRunAsk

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

/-- **The target of a `%next` element at `DI`** (`DI.tgtLt`; track W28u: `MI.elt` at a fresh target reads `DI`
after the step). -/
theorem DI.nextLt {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (d : DI ((CGoalL.next laz th, R, γ) :: Gs) s) : th.there < s.g.bo :=
  d.tgtLt (List.mem_cons_self ..) (List.mem_singleton_self _)

/-- **The steps of `DI` with `MI` and `OS`** (track W28o; was W28n's `kuStepsGS_DIMI`, whose premise `hCopy` is
now `os_hCopy`): from `DI`'s bundle and the fields of `MI` and `OS`, each field through `keepI_and` (and
`keepI_then` where one of the two is open).  Proved: every field but the premises.  Track W28p: `tail` has no
premise (`mo_tail`); `into` and `leaf` are reduced to ONE state fact each at the triple before the step
(`hintoQ`: W28m's `IntoQuiet`, no entry of the goal's tree at a live `%mean` key; `hfromQ`: no QUIET one, at a
`%0` from axis 2 on), through `mo_into`, `mo_leaf`; `fork` and `forkSure` to ONE fact each of the state step
alone, no tree read (`+fork` keeps what `MI` reads, `TieKeep`; `forkSure` is C9k's
`forkSureO_tie` (the same with `LabLt` and `bo` up), through `mo_fork`, `mo_forkSure`; `hopJoin` has
no premise (`mo_hopJoin`); `sect` is reduced to the same state fact (`mo_sect`).  Track C9l: the two
state facts are theorems (`forkL_tie`, `sect_tie`, `TieKeepFork.lean`), so `fork` and `sect` have no premise.  Track W28q:
`split` and `leap` were reduced to the within-tree clause `OneSideIn` of the goal's tree (`hsplitW`, `hleapW`);
track W28r: `OS` carries it (`AllOneSide`), so `split` and `leap` have no premise (`os_split`, `os_leap`).  Open, in the relative
form (the triple before the step, `DI` after it): JOINT (`MI` and `OS` after) `softBond`, `meanBond`.
Track W28s: `kerf`, `lazyShut` and `collapse` have no step premise (`mo_kerf`, `mo_lazyShut`, `mo_collapse`:
`+kern`'s asks keep `MI` and `OS` through the node clause `MQ`); they read the state fact `hbond` (every
`%mean` entry is past its `+soft-bond`, `Bonded`; EXECUTED by scratch `w28s/BondTest.lean` before and after
every sub-run), and `lazyShut` also `hshutT` (no `%mean` entry at the kern's label: at both call sites it is
the label emitted just before, where `MI.noMeanAt` gives it; the field does not say so), and `collapse`
`hcolT` (no soft entry at the collapse's label, the goal's target or the fresh `bo`: its source there is the
collapsed register, a register of the asked need, so an ask there would break `SrcOut`).  Track W28t: `mede`
has no step premise (`mo_mede`: the loop of `+mede` keeps `MW` between its steps, because a kept `%mean` root is
at a PURE path of the looked-at need, `MedeP`); it reads `hbond`. -/
theorem kuStepsGS_DMO {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} {Hr : Prop}
    (Kd : KUStepsGS S Map (DI (Γ := Γ) (Map := Map)) (fun _ => []) Ck Hr)
    (hintoQ : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map), NoA nex.th →
      LL nex.laz s.g → DMO ((nex.goal, R, γ) :: Gs) s → LiveOnly (fun _ => False) s (entries nex.laz))
    (hfromQ : ∀ (ax : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
      2 ≤ ax → DMO ((CGoalL.next laz th, R, γ) :: Gs) s → LiveOnly (fun x => ¬ Quiet x) s (treeEs laz th.there))
    (hcolT : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
      DMO ((nex.goal, R, γ) :: Gs) s → ∀ k, k = nex.th.there ∨ s.g.bo ≤ k → HoonMap.get s.soft k = Option.none)
    (hshutT : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
      DMO ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s → ∀ c, HoonMap.get s.soft o = some c → c.kin ≠ 2)
    (hbond : ∀ (Gs : List (GEl S Γ)) (s : GenSf Map), DMO Gs s → ∀ k, Bonded s.soft k)
    (hsoftBond : ∀ (nex : NextL S) (region : List Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th →
      KeepI GenSf.g (DMO ((nex.goal, R, γ) :: Gs)) (fun _ => True) (sarR nex.laz)
        (Comp.softBond (Map := Map) nex region) noD (softX fun _ => [])
        (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs)))
    (hmeanBond : ∀ (prol : Nat) (b : Bell) (subNed : Need) (t : Nat) (aux : Option (Nat × Noun)) (region : List Nat)
      (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)),
      KeepI GenSf.g (DMO ((CGoalL.next (ofSure ⟨subNed, HoonSet.empty⟩) (jmp0 prol), R, γ) :: Gs)) (fun _ => True)
        (sarR (ofSure (⟨subNed, HoonSet.empty⟩ : Sure S))) (meanBondS (S := S) (Map := Map) prol b subNed t aux region) noD
        (softX fun _ => []) (fun x => ThenI DI (AndI (MI (Map := Map)) OS) ((x.goal, R, γ) :: Gs))) :
    KUStepsGS S Map (DMO (Γ := Γ) (Map := Map)) (fun _ => []) Ck Hr where
  past cod nex nom region R γ Gs hj := keepI_and (Kd.past cod nex nom region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_past cod nex nom region R γ Gs hj s x s' p e i.2.1 gx
      ⟨W.1, os_wrapKeep i.2.1 i.2.2 W.2⟩)
  copy first second R γ Gs hj := keepI_and (Kd.copy first second R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => ⟨mi_copy first second R γ Gs hj s x s' e i.2.1
      (os_hCopy first [second] R γ Gs s i.2.2) ⟨p.1.1, p.2.1⟩,
      os_copy first second R γ Gs hj ⟨p.1.1, p.2.1⟩ s x s' e i.2.1 i.2.2⟩)
  tail b sur rs G R γ Gs ri hb hj := keepI_and (Kd.tail b sur rs G R γ Gs ri hb hj)
    fun s o s' _ e i _ _ => mo_tail b sur rs G R γ Gs s o s' e i.2.1 i.2.2
  same Gs := (KUStepsIS.and (Kd.sameS Gs) (mo_same Gs)).toKUStepsI
  forl r o laz th R γ Gs hn := keepI_and (Kd.forl r o laz th R γ Gs hn)
    (keepI_ofGXl fun s x s' p e i gx _ => ⟨mi_forl hn p e i.2.1 gx, os_forl e i.2.1 i.2.2⟩)
  split nex R γ Gs hj := keepI_and (Kd.split nex R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx d => ⟨mi_split nex R γ Gs hj s x s' i.1.rg.drop e i.2.1 d.nextLt,
      os_split nex R γ Gs hj s x s' i.1.rg.drop e i.2.1 i.2.2⟩)
  into nex axe R γ Gs hj := keepI_and (Kd.into nex axe R γ Gs hj)
    fun s x s' p e i _ d => mo_into nex axe R γ Gs hj s x s' e i.2.1 i.2.2 (hintoQ nex axe R γ Gs s hj p i) d.nextLt
  simpleNext goal R γ Gs hg := keepI_and (Kd.simpleNext goal R γ Gs hg)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_simpleNext goal R γ Gs hg s x s' p e i.2.1 gx
      ⟨W.1, os_simpleNext i.2.2 W.2⟩)
  pastIf snd nex nom region R γ Gs hj := keepI_and (Kd.pastIf snd nex nom region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_pastIf snd nex nom region R γ Gs hj s x s' p e i.2.1 gx
      ⟨W.1, os_wrapKeep i.2.1 i.2.2 W.2⟩)
  lazyBound nex region R γ Gs hj := keepI_and (Kd.lazyBound nex region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_lazyBound nex region R γ Gs hj s x s' p e i.2.1 gx
      ⟨W.1, os_wrapKeep i.2.1 i.2.2 W.2⟩)
  copyAll nex bys R γ Gs hj := keepI_and (Kd.copyAll nex bys R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => mo_copyAll R γ Gs bys nex s x s' hj e i.2.1 i.2.2
      ⟨p.1.1, fun b hb => (p.2 b hb).1⟩)
  leaf env sup nm goal region R γ Gs hn hg := keepI_and (Kd.leaf env sup nm goal region R γ Gs hn hg)
    (keepI_ofGXl fun s x s' p e i gx d => mo_leaf env sup nm goal region R γ Gs hn hg s x s' p e i.2.1 i.2.2 gx
      (fun ax laz th _ h2 hgl => hfromQ ax laz th R γ Gs s h2 (by subst hgl; exact i)) d.nextLt)
  hop b laz th R γ Gs hb hj hf := keepI_and (Kd.hop b laz th R γ Gs hb hj hf)
    fun s o s' _ e i _ _ => ⟨mi_hop b laz th R γ Gs hb hj hf s o s' e i.2.1, os_hop b laz th R γ Gs s o s' e i.2.1 i.2.2⟩
  fork nex rc R γ Gs := keepI_and (Kd.fork nex rc R γ Gs)
    fun s x s' p e i _ d => mo_fork nex rc R γ Gs s x s' p e i.1 i.2.1 i.2.2 (forkL_tie i.2.1.lab p e).1
      d.nextLt (d.tgtLt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_singleton_self _))
  forkSure laz th R γ Gs hth hn := keepI_and (Kd.forkSure laz th R γ Gs hth hn)
    fun s x s' _ e i _ d => mo_forkSure laz th R γ Gs s x s' e i.2.1 i.2.2 (forkSureO_tie i.2.1.lab e)
      d.nextLt (d.tgtLt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_singleton_self _))
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i :=
    ⟨Kd.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 s y s1 n s' e0 e1 i.1,
      mo_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs s y s1 n s' e0 e1 i.2.1 i.2.2⟩
  pastFork cod laz nom G R γ Gs := keepI_and (Kd.pastFork cod laz nom G R γ Gs)
    fun s x s' _ e i _ _ => ⟨mi_pastFork cod laz nom G R γ Gs s x s' e i.2.1, os_pastFork cod laz nom G R γ Gs s x s' e i.2.2⟩
  rst {g R γ Gs} s i := by
    obtain ⟨γ', d, c⟩ := Kd.rst s i.1
    exact ⟨γ', ⟨d, mi_blind s i.2.1, os_blind s i.2.2⟩, c⟩
  ckAny := Kd.ckAny
  sameS Gs := KUStepsIS.and (Kd.sameS Gs) (mo_same Gs)
  collapse nex R γ Gs := keepI_and (Kd.collapse nex R γ Gs)
    (keepI_ofGXl fun s x s' _ e i _ _ => mo_collapse nex R γ Gs s x s' e i.1 i.2.1 i.2.2 (hbond _ s i)
      (hcolT nex R γ Gs s i))
  lazyShut o laz l0 R γ Gs := keepI_and (Kd.lazyShut o laz l0 R γ Gs)
    (keepI_ofGXl fun s x s' _ e i _ _ => mo_lazyShut o laz l0 R γ Gs s x s' e i.1 i.2.1 i.2.2 (hbond _ s i)
      (hshutT o laz l0 R γ Gs s i))
  kerf nex R γ Gs hj := keepI_and (Kd.kerf nex R γ Gs hj)
    (keepI_ofGXl fun s x s' _ e i _ _ => mo_kerf nex R γ Gs hj s x s' e i.1 i.2.1 i.2.2 (hbond _ s i))
  sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 i0 :=
    keepI_and (Kd.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 i0.1)
    fun s t s' _ e i _ d => mo_sect nex0 nex1 th0.there th1.there rb cb cw th γ0 γ1 R γ Gs s t s' e i.2.1 i.2.2
      (sect_tie i.2.1.lab e) ⟨d.tgtLt (List.mem_cons_self ..) (List.mem_cons_self ..),
        d.tgtLt (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩
  softBond nex region R γ Gs hj := keepI_and (Kd.softBond nex region R γ Gs hj) (hsoftBond nex region R γ Gs hj)
  meanBond prol b subNed t aux region R γ Gs := keepI_and (Kd.meanBond prol b subNed t aux region R γ Gs)
    (hmeanBond prol b subNed t aux region R γ Gs)
  mede th som laz R γ Gs hj := keepI_and (Kd.mede th som laz R γ Gs hj)
    (keepI_ofGXl fun s x s' _ e i _ _ => mo_mede th som laz R γ Gs hj s x s' e i.1 i.2.1 i.2.2 (hbond _ s i))
  leap laz rest q r bys th R γ Gs s h i := ⟨Kd.leap laz rest q r bys th R γ Gs s h i.1,
    mi_leap laz rest q r bys th R γ Gs s h i.2.1,
    os_leap laz rest q r bys th R γ Gs s h i.2.1 i.2.2⟩
  drop laz th R γ Gs s hn i := ⟨Kd.drop laz th R γ Gs s hn i.1, mi_drop laz th R γ Gs s i.2.1, os_drop laz th R γ Gs s i.2.2⟩

#check @mi_blind
#check @gFam_DIMI
#check @DMO
#check @gFam_DMO
#check @kuStepsGS_DMO

end Raw
end SkaModel
end Formalization
