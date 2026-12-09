import lemmas.Ska.RunFamProd
import lemmas.Ska.MeanRunStep
import lemmas.Ska.TieKeepFork
import lemmas.Ska.MeanRunAsk
import lemmas.Ska.MeanRunBond
import lemmas.Ska.DownParVSoftStep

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

/-- **Every soft entry bonded at the hop after its key** (track C9s; `HeadNext`, which gives W28s's state fact
`hbond`, `Bonded` at every key), a family that reads no stack.  At `Nw = true` it is an invariant of the run:
`+soft-new` puts an entry only inside the combined call step, which bonds it (`mo_tailBond`). -/
abbrev BondAll {Γ : Type} : List (GEl S Γ) → GenSf Map → Prop := fun _ s => HeadNext s.soft

/-- **The triple product** (track W28o): `D`, then `MI` with `OS` as one second family (`MI`'s merges read
`OS`, `OS`'s steps read `MI`'s `LabLt` and `klt`: neither can come first).  Track C9s: over any family `D` that
gives `DI` (at `Nw = true`, `AndI DI SoftSt`, `kuStepsGS_prod`), with `BondAll` beside `MI` and `OS`. -/
abbrev DMO {Γ : Type} (D : List (GEl S Γ) → GenSf Map → Prop) : List (GEl S Γ) → GenSf Map → Prop :=
  AndI D (AndI (AndI (MI (Map := Map)) OS) BondAll)

/-- **The laws of the triple product.** -/
theorem gFam_DMO {Γ : Type} {D : List (GEl S Γ) → GenSf Map → Prop} (hF : GFam D) : GFam (DMO (Map := Map) D) :=
  gFam_and hF (gFam_and (gFam_and gFam_MI gFam_OS os_blind) (gFam_const _) fun _ h => h)
    fun s h => ⟨⟨mi_blind s h.1.1, os_blind s h.1.2⟩, h.2⟩

/-- **A lifted step keeps `BondAll`** (the soft map is kept). -/
theorem bondAll_lift {α : Type} {m : CM Map α} {s s' : GenSf Map} {x : α} (e : liftS m s = some (x, s'))
    (h : HeadNext s.soft) : HeadNext s'.soft := by
  obtain ⟨g', -, rfl⟩ := liftS_some e
  exact h

/-- **The state bundle of `BondAll` at `Nw = true`**: a neutral step keeps the soft map; no `+soft-new` is asked
there (`NewReq true`), and the asks and the move are asked at the stack-level fields. -/
theorem bondAll_same {Γ : Type} (Gs : List (GEl S Γ)) :
    KUStepsIS S Map (BondAll (Map := Map) Gs) (fun _ => []) (fun _ m => NCR m) False true where
  neutral := fun _ _ s x s' _ e D _ => bondAll_lift e D
  forl := False.elim
  ask := False.elim
  new := fun _ _ _ hc _ _ => False.elim hc
  move := False.elim
  pot := softPot_nil

/-- **Every soft entry's head is below `bo`** at the soft clause (`SoftI.lab`; track C9s: `hDS` of `kuStepsGS_DMO` at
`D = AndI DI SoftSt`). -/
theorem softSt_headLt {Γ : Type} {Gs : List (GEl S Γ)} {s : GenSf Map} (h : SoftSt Gs s) :
    ∀ k c, HoonMap.get s.soft k = some c → c.head < s.g.bo :=
  fun k c hc => (h.1.lab k c hc).2 _ (Or.inl rfl)

/-- **The target of a `%next` element at `DI`** (`DI.tgtLt`; track W28u: `MI.elt` at a fresh target reads `DI`
after the step). -/
theorem DI.nextLt {Γ : Type} {laz : Lazy S} {th : Jmp} {R : List (Lazy S)} {γ : Γ} {Gs : List (GEl S Γ)}
    {s : GenSf Map} (d : DI ((CGoalL.next laz th, R, γ) :: Gs) s) : th.there < s.g.bo :=
  d.tgtLt (List.mem_cons_self ..) (List.mem_singleton_self _)

/-- **The state facts the asking steps read** (track C9t: the three premises of `kuStepsGS_DMO`, named as one; KIND:
state facts of the product `DMO D` before a step; EXECUTED, all three (W28t, W28u: nothing fails; `hcolT` by `colB` in
`checks/Ska/MeanRunCheck.lean`).  `intoQ` (W28m's `IntoQuiet`): no entry of the goal's tree at a live `%mean` key before
`+into`; `fromQ`: no quiet one at a `%0` from axis 2 on; `colT`: no soft entry at `+collapse-lazy-atom`'s goal target
(track W29: its second half, none from `bo` on, is a theorem at every state of the product, `softNone_of_head`: every
key is below its head, `HeadNext`, which is below `bo`; the target half is O51's `DFSt.ent` at the top). -/
structure DMOAsk {Γ : Type} (D : List (GEl S Γ) → GenSf Map → Prop) : Prop where
  intoQ : ∀ (nex : NextL S) (axe : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map), NoA nex.th →
    LL nex.laz s.g → DMO D ((nex.goal, R, γ) :: Gs) s → LiveOnly (fun _ => False) s (entries nex.laz)
  fromQ : ∀ (ax : Nat) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
    2 ≤ ax → DMO D ((CGoalL.next laz th, R, γ) :: Gs) s → LiveOnly (fun x => ¬ Quiet x) s (treeEs laz th.there)
  colT : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
    DMO D ((nex.goal, R, γ) :: Gs) s → HoonMap.get s.soft nex.th.there = Option.none

/-- **No soft entry from `bo` on, nor at a label with none** (track W29; `colT`'s second half): every key is below its
head (`HeadNext`), and every head below `bo`. -/
theorem softNone_of_head {s : GenSf Map} (hDS : ∀ k c, HoonMap.get s.soft k = some c → c.head < s.g.bo)
    (hH : HeadNext s.soft) {t : Nat} (ht : HoonMap.get s.soft t = Option.none) :
    ∀ k, k = t ∨ s.g.bo ≤ k → HoonMap.get s.soft k = Option.none := by
  rintro k (rfl | hk)
  · exact ht
  · cases hc : HoonMap.get s.soft k with
    | none => rfl
    | some c =>
      have h1 := hDS k c hc
      rw [hH k c hc] at h1
      omega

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
track W28r: `OS` carries it (`AllOneSide`), so `split` and `leap` have no premise (`os_split`, `os_leap`).
Track W28s: `kerf`, `lazyShut` and `collapse` have no step premise (`mo_kerf`, `mo_lazyShut`, `mo_collapse`:
`+kern`'s asks keep `MI` and `OS` through the node clause `MQ`); they read `Bonded` at every key, and `lazyShut`
also `hshutT` (no `%mean` entry at the kern's label: at both call sites it is the label emitted just before,
where `MI.noMeanAt` gives it; the field does not say so), and `collapse` `hcolT` (no soft entry at the
collapse's label, the goal's target or the fresh `bo`: its source there is the collapsed register, a register
of the asked need, so an ask there would break `SrcOut`).  Track W28t: `mede` has no step premise (`mo_mede`).
Track C9s (W28v 7.1): at `Nw = true`, over a family `D` that gives `DI` (`hD`; `D = AndI DI SoftSt`,
`kuStepsGS_prod`).  The separate `+soft-bond` steps are not asked there; the combined call step is `mo_tailBond`
(the bond's sure need of a `%mean` entry is its own need, `NewSur`).  W28s's premise `hbond` (every `%mean`
entry bonded at every state; FALSE at a reached state at `Nw = false`, right after `%mean`'s `+soft-new`) is GONE:
`BondAll` is a family of the product (`bondAll_same`, `bondAll_lift`; the asks grow the soft map, `SoftMono`;
`mo_tailBond` bonds the entry it puts).  `hshutT` is GONE too: the field `lazyShut` now says its label `o` was emitted
last (`o + 1 = bo`), every entry's head is the hop after its key (`HeadNext`, the family `BondAll`) and below `bo`
(`hDS`, the soft clause of `D`), so no entry is keyed at `o`.  Track C13: at every potential `Rq` and switch `Sm` of `Kd`
(`+sect`'s field by `cases Sm`; the product runs at `reqPot` and `Sm = true`).  Track CU7: at every floor `Dl` of `Kd`
(`SectBD.map`, `DlSel.imp`; the product runs at the floor `keyDK`); at every `Sq` of `Kd` that the product gives at
every state (`hSq`; none at the default): the result is at the default `Sq = none`, the bundle a run reads (the
product `kuStepsGS_prod` asks `SrcOut` of the soft map in `+sect`'s pre, and `MI.out` gives it). -/
theorem kuStepsGS_DMO {Γ : Type} {D : List (GEl S Γ) → GenSf Map → Prop} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    {Hr : Prop} {Rk : SixRunK S Map} {Rq : Map SoftCall → List Nat} {Sm : Bool} {Dl : Option (Comp.Gen Map → Nat → Nat)}
    (hD : ∀ Gs s, D Gs s → DI Gs s)
    (hDS : ∀ Gs s, D Gs s → ∀ k c, HoonMap.get s.soft k = some c → c.head < s.g.bo)
    {Sq : Option (GenSf Map → Prop)}
    (Kd : KUStepsGS S Map D Rq Ck Hr Rk true (Sm := Sm) (Dl := Dl) (Sq := Sq)) (hA : DMOAsk (Map := Map) D)
    (hSq : ∀ q, Sq = some q → ∀ Gs s, DMO (Map := Map) D Gs s → q s := by exact fun _ e => nomatch e) :
    KUStepsGS S Map (DMO (Map := Map) D) Rq Ck Hr Rk true (Sm := Sm) (Dl := Dl) where
  past cod nex nom region R γ Gs hj := keepI_and (Kd.past cod nex nom region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_past cod nex nom region R γ Gs hj s x s' p e i.2.1.1 gx
      ⟨⟨W.1, os_wrapKeep i.2.1.1 i.2.1.2 W.2⟩, bondAll_lift e i.2.2⟩)
  copy first second R γ Gs hj := keepI_and (Kd.copy first second R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => ⟨⟨mi_copy first second R γ Gs hj s x s' e i.2.1.1
      (os_hCopy first [second] R γ Gs s i.2.1.2) ⟨p.1.1, p.2.1⟩,
      os_copy first second R γ Gs hj ⟨p.1.1, p.2.1⟩ s x s' e i.2.1.1 i.2.1.2⟩, bondAll_lift e i.2.2⟩)
  tail b sur rs G R γ Gs ri hb hj hd := keepI_and (Kd.tail b sur rs G R γ Gs ri hb hj hd)
    fun s o s' _ e i _ _ => ⟨mo_tail b sur rs G R γ Gs s o s' e i.2.1.1 i.2.1.2, bondAll_lift e i.2.2⟩
  same Gs := (KUStepsIS.and (Kd.sameS Gs) (KUStepsIS.and (mo_same Gs) (bondAll_same Gs))).toKUStepsI
  forl r o reg tst rs laz th R γ Gs ri hn ht := keepI_and (Kd.forl r o reg tst rs laz th R γ Gs ri hn ht)
    fun s x s' p e i gx _ => keepI_forlTest_tail (I := AndI (AndI (MI (Map := Map)) OS) BondAll)
      (kuLift_liftS (Rq := fun _ => [])) r o reg tst rs laz th R γ γ Gs ri (fun q y n => (ht q y n).2)
      (keepI_ofGXl fun s x s' p e i gx => ⟨⟨mi_forl hn p e i.1.1 gx, os_forl e i.1.1 i.1.2⟩, bondAll_lift e i.2⟩)
      ((KUStepsIS.and (mo_same _) (bondAll_same _)).neutral (P := fun _ => True) ncr_re fun g x g' _ e => (UpM.re').reBo g x g' e)
      (fun x r' ri' s o s' _ e i _ => ⟨mo_tail _ (fun _ => lazyReg r') (fun _ => rs) _ R γ Gs s o s' e i.1.1 i.1.2,
        bondAll_lift e i.2⟩)
      s x s' p e i.2 gx
  split nex R γ Gs hj := keepI_and (Kd.split nex R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx d => ⟨⟨mi_split nex R γ Gs hj s x s' (hD _ _ i.1).rg.drop e i.2.1.1
      (hD _ _ d).nextLt, os_split nex R γ Gs hj s x s' (hD _ _ i.1).rg.drop e i.2.1.1 i.2.1.2⟩, bondAll_lift e i.2.2⟩)
  into nex axe R γ Gs hj := keepI_and (Kd.into nex axe R γ Gs hj)
    fun s x s' p e i _ d => ⟨mo_into nex axe R γ Gs hj s x s' e i.2.1.1 i.2.1.2 (hA.intoQ nex axe R γ Gs s hj p i)
      (hD _ _ d).nextLt, bondAll_lift e i.2.2⟩
  simpleNext goal R γ Gs hg := keepI_and (Kd.simpleNext goal R γ Gs hg)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_simpleNext goal R γ Gs hg s x s' p e i.2.1.1 gx
      ⟨⟨W.1, os_simpleNext i.2.1.2 W.2⟩, bondAll_lift e i.2.2⟩)
  pastIf snd nex nom region R γ Gs hj := keepI_and (Kd.pastIf snd nex nom region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_pastIf snd nex nom region R γ Gs hj s x s' p e i.2.1.1 gx
      ⟨⟨W.1, os_wrapKeep i.2.1.1 i.2.1.2 W.2⟩, bondAll_lift e i.2.2⟩)
  lazyBound nex region R γ Gs hj := keepI_and (Kd.lazyBound nex region R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => have W := mi_lazyBound nex region R γ Gs hj s x s' p e i.2.1.1 gx
      ⟨⟨W.1, os_wrapKeep i.2.1.1 i.2.1.2 W.2⟩, bondAll_lift e i.2.2⟩)
  copyAll nex bys R γ Gs hj := keepI_and (Kd.copyAll nex bys R γ Gs hj)
    (keepI_ofGXl fun s x s' p e i gx _ => ⟨mo_copyAll R γ Gs bys nex s x s' hj e i.2.1.1 i.2.1.2
      ⟨p.1.1, fun b hb => (p.2 b hb).1⟩, bondAll_lift e i.2.2⟩)
  leaf env sup nm goal region R γ Gs hn hg := keepI_and (Kd.leaf env sup nm goal region R γ Gs hn hg)
    (keepI_ofGXl fun s x s' p e i gx d => ⟨mo_leaf env sup nm goal region R γ Gs hn hg s x s' p e i.2.1.1 i.2.1.2 gx
      (fun ax laz th _ h2 hgl => hA.fromQ ax laz th R γ Gs s h2 (by subst hgl; exact i)) (hD _ _ d).nextLt,
      bondAll_lift e i.2.2⟩)
  hop b laz th R γ Gs hb hj hf := keepI_and (Kd.hop b laz th R γ Gs hb hj hf)
    fun s o s' _ e i _ _ => ⟨⟨mi_hop b laz th R γ Gs hb hj hf s o s' e i.2.1.1,
      os_hop b laz th R γ Gs s o s' e i.2.1.1 i.2.1.2⟩, bondAll_lift e i.2.2⟩
  fork nex rc R γ Gs := keepI_and (Kd.fork nex rc R γ Gs)
    fun s x s' p e i _ d => ⟨mo_fork nex rc R γ Gs s x s' p e (hD _ _ i.1) i.2.1.1 i.2.1.2
      (forkL_tie i.2.1.1.lab p e).1 (hD _ _ d).nextLt
      ((hD _ _ d).tgtLt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_singleton_self _)),
      bondAll_lift e i.2.2⟩
  forkSure laz th R γ Gs hth hn := keepI_and (Kd.forkSure laz th R γ Gs hth hn)
    fun s x s' _ e i _ d => ⟨mo_forkSure laz th R γ Gs s x s' e i.2.1.1 i.2.1.2 (forkSureO_tie i.2.1.1.lab e)
      (hD _ _ d).nextLt ((hD _ _ d).tgtLt (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (List.mem_singleton_self _)),
      by show HeadNext _; rw [(forkSureO_keep e).1]; exact i.2.2⟩
  hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 hG hn hd0 hd s y s1 n s' e0 e1 _ i :=
    ⟨Kd.hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs h1 h2 h3 h4 h5 h6 hG hn hd0 hd s y s1 n s' e0 e1 trivial i.1,
      mo_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs s y s1 n s' e0 e1 i.2.1.1 i.2.1.2,
      bondAll_lift e1 (bondAll_lift e0 i.2.2)⟩
  pastFork cod laz nom G R γ Gs := keepI_and (Kd.pastFork cod laz nom G R γ Gs)
    fun s x s' _ e i _ _ => ⟨⟨mi_pastFork cod laz nom G R γ Gs s x s' e i.2.1.1,
      os_pastFork cod laz nom G R γ Gs s x s' e i.2.1.2⟩, bondAll_lift e i.2.2⟩
  rst {g R γ Gs} s i := by
    obtain ⟨γ', d, c⟩ := Kd.rst s i.1
    exact ⟨γ', ⟨d, ⟨mi_blind s i.2.1.1, os_blind s i.2.1.2⟩, i.2.2⟩, c⟩
  ckAny := Kd.ckAny
  sameS Gs := KUStepsIS.and (Kd.sameS Gs) (KUStepsIS.and (mo_same Gs) (bondAll_same Gs))
  collapse nex R γ Gs := keepI_and (Kd.collapse nex R γ Gs)
    (keepI_ofGXl fun s x s' _ e i _ _ =>
      have W := mo_collapse nex R γ Gs s x s' e (hD _ _ i.1) i.2.1.1 i.2.1.2 (HeadNext.bonded i.2.2)
        (softNone_of_head (hDS _ _ i.1) i.2.2 (hA.colT nex R γ Gs s i))
      ⟨⟨W.1, W.2.1⟩, HeadNext.mono i.2.2 W.2.2⟩)
  lazyShut o laz l0 R γ Gs := keepI_and (Kd.lazyShut o laz l0 R γ Gs)
    (keepI_ofGXl fun s x s' p e i _ _ =>
      have W := mo_lazyShut o laz l0 R γ Gs s x s' e (hD _ _ i.1) i.2.1.1 i.2.1.2 (HeadNext.bonded i.2.2)
        fun c hc _ => absurd (hDS _ _ i.1 o c hc) (by rw [i.2.2 o c hc, p.2]; exact Nat.lt_irrefl _)
      ⟨⟨W.1, W.2.1⟩, HeadNext.mono i.2.2 W.2.2⟩)
  kerf nex R γ Gs hj := keepI_and (Kd.kerf nex R γ Gs hj)
    (keepI_ofGXl fun s x s' _ e i _ _ =>
      have W := mo_kerf nex R γ Gs hj s x s' e (hD _ _ i.1) i.2.1.1 i.2.1.2 (HeadNext.bonded i.2.2)
      ⟨⟨W.1, W.2.1⟩, HeadNext.mono i.2.2 W.2.2⟩)
  sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 i0 := by
    cases Sm
    · exact keepI_andPre (Kd.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 i0.1)
          (fun s i p => SqSel.mk (fun q e => hSq q e _ s i)
            fun h => (p h).mapB fun _ _ b => b.map ⟨b.sectB.1.imp fun _ h => h.1, b.sectB.2.1⟩)
        fun s t s' _ e i _ d => ⟨mo_sect nex0 nex1 th0.there th1.there rb cb cw th γ0 γ1 R γ Gs s t s' e i.2.1.1 i.2.1.2
          (sect_tie i.2.1.1.lab e) ⟨(hD _ _ d).tgtLt (List.mem_cons_self ..) (List.mem_cons_self ..),
            (hD _ _ d).tgtLt (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩,
          bondAll_lift e i.2.2⟩
    · exact fun Dm hT => (Kd.sect laz s0 nex0 nex1 l0 l1 th0 th1 rb cb cw th γ0 γ1 R γ Gs c1 c0 i0.1 Dm hT).imp fun K =>
        keepI_andPre K
          (fun s i p => SqSel.mk (fun q e => hSq q e _ s i)
            fun h => (p h).mapB fun _ _ b => b.map ⟨b.sectB.1.imp fun _ h => h.1, b.sectB.2.1⟩)
        fun s t s' _ e i _ d => ⟨mo_sect nex0 nex1 th0.there th1.there rb cb cw th γ0 γ1 R γ Gs s t s' e i.2.1.1 i.2.1.2
          (sect_tie i.2.1.1.lab e) ⟨(hD _ _ d).tgtLt (List.mem_cons_self ..) (List.mem_cons_self ..),
            (hD _ _ d).tgtLt (List.mem_cons_self ..) (List.mem_cons_of_mem _ (List.mem_singleton_self _))⟩,
          bondAll_lift e i.2.2⟩
  softBond _ _ _ _ _ _ := fun _ _ _ p => False.elim p.1
  meanBond _ _ _ _ _ _ _ _ _ := fun _ _ _ p => False.elim p
  mede th som laz R γ Gs hj := keepI_and (Kd.mede th som laz R γ Gs hj)
    (keepI_ofGXl fun s x s' _ e i _ _ =>
      have W := mo_mede th som laz R γ Gs hj s x s' e (hD _ _ i.1) i.2.1.1 i.2.1.2 (HeadNext.bonded i.2.2)
      ⟨⟨W.1, W.2.1⟩, HeadNext.mono i.2.2 W.2.2⟩)
  leap laz rest q r bys th R γ Gs s h i := ⟨Kd.leap laz rest q r bys th R γ Gs s h i.1,
    ⟨mi_leap laz rest q r bys th R γ Gs s h i.2.1.1, os_leap laz rest q r bys th R γ Gs s h i.2.1.1 i.2.1.2⟩, i.2.2⟩
  drop laz th R γ Gs s hn i := ⟨Kd.drop laz th R γ Gs s hn i.1,
    ⟨mi_drop laz th R γ Gs s i.2.1.1, os_drop laz th R γ Gs s i.2.1.2⟩, i.2.2⟩
  tailBond b c sur region ri G R γ Gs hb hj hc hs := fun s x s' p e i gx =>
    ⟨Kd.tailBond b c sur region ri G R γ Gs hb hj hc hs s x s'
        ⟨p.1, p.2.1, fun h => (p.2.2 h).mono fun _ _ q => q.1⟩ e i.1 gx,
      mo_tailBond b c sur region G R γ Gs hs s x s' e i.2.1.1 i.2.1.2 i.2.2⟩

#check @mi_blind
#check @gFam_DIMI
#check @DMO
#check @gFam_DMO
#check @DI.nextLt
#check @BondAll
#check @bondAll_lift
#check @bondAll_same
#check @softSt_headLt
#check @DMOAsk
#check @softNone_of_head
#check @kuStepsGS_DMO
#print axioms kuStepsGS_DMO

end Raw
end SkaModel
end Formalization
