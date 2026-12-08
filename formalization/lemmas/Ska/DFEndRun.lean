import lemmas.Ska.DFEndForkInd
import lemmas.Ska.DFEndLeaf
import lemmas.Ska.DFEndSame
import lemmas.Ska.DFEndJoin

/-! # `DFRunEnd` from the `DFG` fields (track O51x)

The family `DFGS := DFG ∧ DFSide` run through the calculus: `kuStepsGS_of` at `DI := DFGS`, `Nw = true`, `Sm = false`,
`Rq := fun _ => []`, `Rk := runLCS2`, any ghost type `Γ` and `cond` link `Ck` (with `hck`), every field filled by its
field lemma (`dfGS_*`, `dfGS_htail`, `dfGS_htailBond`, `dfGS_hleaf`, `dfGS_fork`, `dfGS_hopJoin`, `dfGS_sameS`, ...),
then `kurs_runCn` from `gen0` (`dfG_gen0`, `dfSide_gen0`) and `dfCoEnd_of_DFG` at the answer.

* `DFGS`, `gFam_DFGS` (the seven laws: both parts read the stack through `StackEq`), `dfSide_gen0`.
* `EntStep`: the steps that move the top's forest to a fresh hop (O51e's `hent`: the top's target an entry).
* **`DFStepOpen`**: the OPEN parts, ONE bundle.  The fields `forl` and `sect` in the calculus' composite forms
  (CALC-O51: `forlTestO` with the test block, `SixHist` with `SectB`).  Run facts per step (each at the pre-state of its step, as the
  field lemma asks it): `ent` (`hent`; FALSE at a reachable state, below), `hop` (the hop's body: see below),
  `simple` (`SimpleRun`), `kerf`, `lazyShut`, `collapse` (`CandC` at `KernPx`), `fork` (`hok`; `hrc` is `dfSide_reFresh`, the calculus at `Fk := true`), `join`
  (`JoinKid`), `tail`, `tailBond` (`TailRun`), `leaf` (`LeafRun`).  (Track DF1: `narrow` LEFT the bundle: the run
  goes through `kuStepsGS_of` at `Ns := true`, whose `hC` is `sameStep_neuDF`, `DFEndSame.lean`.)
* **`kuStepsGS_DFG`**: the calculus' bundle `KUStepsGS` at `DFGS` from `DFStepOpen`.
* **`dfRunEnd_of`**: `DFRunEnd` from `DFStepOpen` alone (track DF1: `hacyc` is `runOK_runLCS2`'s `RG` at the run's
  end, its `Ranked`).

**FINDING (track DF1): `ent` is FALSE at a reachable state**, and with it `TailRun.hent`.  The top's target need not be
an entry of the stack: under a goal `%pick y n` a constant (`%1 0`) answers `%next` at `y` itself with no register,
and `y` may already be reached from the sibling branch's result, which is on the stack.  Witness (env
`MeanForkCheck.envF`, top goal `%done`): `[6 [6 [0 2] [7 [[0 2] [0 3]] [1 0]] [6 [0 6] [1 0] [1 1]]] [1 0] [1 1]]`:
`+split` runs at the top `%next` at `y` that `[1 0]` under `%pick y n` returned, and the result of the branch
`[6 [0 6] ..]`, on the stack, reaches `y` (scratch `scratch-2026-12-09/track-df1/t1.lean`, `t1.log`: `CK split
topEnt=false`).  `DFG` itself holds before and after.  The registered compiles and the 396 witnesses never have the
shape (616 of 616 executed).  At 1500 random nomms (`t2.lean`, `t2.log`): 100 tops whose target is no entry, each
with no register and no rider, sharing its target with a `%pick` element, with `DFOrph`'s first alternative at the
target.  So the field lemmas that take `hent` (`EntStep`, `TailRun`, `LeafRun`) need a second case, "the top has no
register and its target meets the orphan claim", and the family a clause that gives it; that clause must tell such a
top from the pending element of `+fork` / `+fork-sure` (same shape, claim false), which the family cannot read
from the stack as the calculus hands it over (the laws allow any permutation; `kuStepsGS_of` fixes `Pd := none`).

`hop`: `dfG_hop` asked a quiet body (no alias read), FALSE at the run's hops, the hint epilogues `%hde tag toke`
(`%11` dynamic) and `%hme b subV` (`%mean`), whose op reads the token / the sub-need's fresh registers (O51e: 1348
hops, all of these two kinds).  Track O51x: `dfG_emitTop`, `dfG_hop` (and `dfSide_*`) now take a body that defines
nothing and reads first only registers below `re` that are orphans after the step (`dfG_emitBlk`'s `hrd` admits
them); the run fact `hop` says so (`+re`'s token, `+need-ord-alloc-regs`'s sub-need: fresh, no op defines them). -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace Formalization
namespace SkaModel
namespace Raw
open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The family of the assembly**: `DFG` and the state facts its steps read, `DFSide`. -/
abbrev DFGS {Γ : Type} (Gs : List (GEl S Γ)) (s : GenSf Map) : Prop := DFG Gs s ∧ DFSide Gs s

/-- **`DFGS` meets the seven laws**: both parts read the stack only through `StackEq`. -/
theorem gFam_DFGS {Γ : Type} : GFam (S := S) (Γ := Γ) (DFGS (Map := Map)) :=
  gFam_of_stackEq fun _ he h => ⟨h.1.congr he, h.2.congr he⟩

/-- **`DFSide` at the start of the top run**: no block, no soft entry, an empty `cond`, the goal `%done`. -/
theorem dfSide_gen0 {Γ : Type} (γ : Γ) :
    DFSide (S := S) [((CGoalL.done : CGoalL S), ([] : List (Lazy S)), γ)] (GenSf.ofGen (gen0 : Comp.Gen Map)) where
  drop := rfl
  lab k b hb := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  jmp k b j hb := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  tgt e he t ht := by
    simp only [List.mem_singleton] at he; subst he; simp [gTgts] at ht
  vlt z q hq := by
    rcases hq with hq | hq
    · simp [GenSf.ofGen, softV_empty] at hq
    · obtain ⟨e, he, x, hx, -⟩ := mem_elsV.mp hq
      simp only [List.mem_singleton] at he; subst he
      simp [elEs, gTree] at hx
  vbo z q _ := ⟨by simp [GenSf.ofGen, softV_empty], fun hq => by
    obtain ⟨e, he, x, hx, -⟩ := mem_elsV.mp hq
    simp only [List.mem_singleton] at he; subst he
    simp [elEs, gTree] at hx⟩
  soft o c hc := by simp [GenSf.ofGen, HoonMap.get_empty] at hc
  ment x b z hb := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hb
  cond r w l hc := by simp [GenSf.ofGen, gen0, HoonMap.get_empty] at hc
  head o c hc := by simp [GenSf.ofGen, HoonMap.get_empty] at hc

/-- **The register `re` hands out is fresh** (track DF1; `+fork`'s `hrc`, the calculus' `hfork` at `Fk = true`): it is
below the new `re`, no block defines it modulo `unproxy` (every definition is below the old `re`, `DFSide.ment`, and
so is every original of `cond`, `DFSide.cond`), and it is of no stack tree and of no req need (`DFSide.vlt`). -/
theorem dfSide_reFresh [MapKeys Map] {Γ : Type} {Gs : List (GEl S Γ)} {s0 s : GenSf Map} {rc : Nat}
    (St : DFSide Gs s0) (e : liftS (re : CM Map Nat) s0 = some (rc, s)) :
    rc < s.g.re ∧ ¬ Defd (unpM s.g) rc ∧ ∀ z, rc ∉ elsV Gs z ∧ rc ∉ softV s.soft z := by
  obtain ⟨g', e', rfl⟩ := liftS_some e
  simp only [re, Option.some.injEq, Prod.mk.injEq] at e'
  obtain ⟨rfl, rfl⟩ := e'
  refine ⟨Nat.lt_succ_self _, fun hd => ?_, fun z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨y, hy, hdy⟩ := defd_unpM_back hd
    obtain ⟨o, b, hb, hm⟩ := defd_iff.mp hdy
    have hyl : y < s0.g.re := St.ment o b y hb (Or.inr (mem_blockDefs_post.mpr (Or.inl hm)))
    dsimp only [unproxy] at hy
    cases hc : HoonMap.get s0.g.cond y with
    | none => rw [hc] at hy; dsimp only at hy; omega
    | some p =>
      obtain ⟨w, l⟩ := p
      rw [hc] at hy
      have := St.cond y w l hc
      dsimp only at hy; omega
  · exact Nat.lt_irrefl _ (St.vlt z _ (Or.inr h))
  · exact Nat.lt_irrefl _ (St.vlt z _ (Or.inl h))

/-- **The steps that move the top's forest to a fresh hop** (O51e's `hent`: each field lemma asks the top's target
`th` an entry of the stack): `+past`, `+past-if`, `+lazy-bound`, `+copy`, `+copy-all`, `+split`, `+into`, `+mede`,
`+kerf`, `+fork-sure` (with its two `oo`), `+fork`, and a hop block to the top's target (`hhop`). -/
inductive EntStep : {α : Type} → CMS Map α → Jmp → Prop where
  | past (cod : Bell → Option Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
      EntStep (liftS (pastL cod nex nom region)) nex.th
  | pastIf (snd : Nomm → NeedOrd → Bool) (nex : NextL S) (nom : Nomm) (region : List Nat) :
      EntStep (liftS (pastIfL snd nex nom region)) nex.th
  | lazyBound (nex : NextL S) (region : List Nat) : EntStep (liftS (Comp.lazyBound nex region)) nex.th
  | copy (first : NextL S) (second : Lazy S) : EntStep (liftS (copyL first second)) first.th
  | copyAll (nex : NextL S) (bys : List (Lazy S)) : EntStep (liftS (copyAll nex bys)) nex.th
  | split (nex : NextL S) : EntStep (liftS (splitL nex)) nex.th
  | into (nex : NextL S) (axe : Nat) : EntStep (liftS (intoL nex axe)) nex.th
  | mede (th : Jmp) (som : Noun) (laz : Lazy S) : EntStep (medeLS th som laz) th
  | kerf (nex : NextL S) : EntStep (kerfS nex) nex.th
  | forkSure (laz : Lazy S) (th : Jmp) : EntStep (forkSureO (fun m => liftS m) laz.sure th.there) th
  | fork (nex : NextL S) (rc : Nat) : EntStep (liftS (forkL nex rc)) nex.th
  | hop (b : Blob) (th : Jmp) (hf : b.fin = Termin.hop th) : EntStep (liftS (emit b : CM Map Nat)) th

/-- **The OPEN parts of `DFRunEnd`** (track O51x), at `DI := DFGS`, `Nw = true`, `Sm = false`, `Rq := fun _ => []`,
`Rk := runLCS2`.  KIND calculus ask (the calculus changes, `track-O51x.md` section 7; `narrow` left, track DF1):
`forl` (FALSE as a step of its own at 60 of 118, O51w; `DFG` holds again after the `%clq` / `%eqq` tail,
118 of 118), `sect` (`cond` recorded at the branch starts).  KIND run fact, each at the pre-state of its step: `hop`
(the hop's body defines nothing and reads first only orphans below `re`: NOT executed; argued, the module doc), `ent`
(EXECUTED, O51e, O51g, O51h, O51m: at every hop, every sub-run start with a `%next` goal, every `+copy`, `+split`,
`+into`, `+mede`, `+fork-sure` 616/616; `+fork` 158/158; but FALSE at a reachable state outside those compiles,
track DF1: the module doc), `simple` (EXECUTED at the 9686 `%0 ax` leaves, O51w; the
other `+simple-next` sites not), `kerf`, `lazyShut`, `collapse` (`CandC`, EXECUTED as `candL`, O51j/O51k/O51l),
`fork` (`hok` only, 158/158, O51n; `hrc` is a theorem, `dfSide_reFresh`, track DF1: the calculus asks `+fork` over
`re` at `Fk = true`), `join` (`JoinKid`, 263/263, O51n), `tail` (`TailRun`, 2682/2682, O51u,
O51v), `tailBond` (`TailRun` at the tailBond blocks, O51v), `leaf` (`LeafRun`: axis 9686, bomb 180, imm 38, pick 30). -/
structure DFStepOpen {Γ : Type} (Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop) : Prop where
  forl : ∀ (r o : Nat) (reg : Option Nat) (tst : Nat → Jmp → Jmp → Termin) (rs : List (Sure S)) (laz : Lazy S) (th : Jmp)
    (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA th → (∀ q y n, getJmps (tst q y n) = [y, n]) →
    ∀ (s : GenSf Map) x s', ForlAt o th s.g →
      (∀ q ∈ reg.toList ++ rs.flatMap (fun t => flattenNeed t.ned), q < s.g.re) →
      forlTestO (fun m => liftS m) r o reg tst s = some (x, s') →
      DFGS ((CGoalL.next laz th, R, γ) :: Gs) s → GXl s.g.re [r] →
      DFGS ((CGoalL.next (ofSure (lazyReg x.1)) (jmp0 x.2), rs.map ofSure ++ R, γ) :: Gs) s'
  sect : ∀ (laz : Lazy S) (s0 : GenSf Map) (nex0 nex1 : NextL S) (l0 l1 : Lazy S) (th0 th1 : Jmp) (rb : List Nat)
    (cb cw : Map (Nat × List Nat)) (th : Jmp) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) x s', Ck γ1 (CGoalL.next l1 th1) cb → Ck γ0 (CGoalL.next l0 th0) cw →
    DFGS ((CGoalL.next laz th, R, γ) :: Gs) s0 →
    SixHist laz th s0 l0 l1 th0 th1 nex0 nex1 rb cb cw s runLCS2 (some (SectB DFGS l0 l1 th0 th1 nex1 γ0 γ1 th R γ Gs)) →
    liftS (sect nex0 nex1 th0.there th1.there rb cb cw) s = some (x, s') →
    DFGS ((nex0.goal, [], γ0) :: (nex1.goal, [], γ1) :: (CGoalL.next (ofSure Sure.bunt) th, R, γ) :: Gs) s →
    DFGS ((CGoalL.pick (jmp0 x.2.1) (jmp0 x.2.2), x.1 :: R, γ) :: Gs) s'
  hop : ∀ (b : Blob) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), b.par = [] →
    (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th → ∀ (s : GenSf Map) o s',
    liftS (emit b : CM Map Nat) s = some (o, s') → DFGS ((CGoalL.next laz th, R, γ) :: Gs) s →
    (∀ op ∈ b.body, aliasDst op = Option.none) ∧
      ∀ z, OpsRF b.body z → z < s.g.re ∧ OrphA ((CGoalL.next laz (jmp0 o), R, γ) :: Gs) s'.g s'.soft z
  ent : ∀ {α : Type} (m : CMS Map α) (laz : Lazy S) (th : Jmp) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ))
    (s : GenSf Map) (x : α) (s' : GenSf Map), EntStep (S := S) m th → m s = some (x, s') →
    DFGS ((CGoalL.next laz th, R, γ) :: Gs) s → GEntry s.g.blocks ((CGoalL.next laz th, R, γ) :: Gs) th.there
  simple : ∀ (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), GoalJ NoA goal →
    ∀ (s : GenSf Map) x s', liftS (simpleNextL goal) s = some (x, s') → DFGS ((goal, R, γ) :: Gs) s →
    SimpleRun goal R γ Gs s
  kerf : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)), NoA nex.th → ∀ (s : GenSf Map) x s',
    kerfS nex s = some (x, s') → DFGS ((nex.goal, R, γ) :: Gs) s →
    CandC ((CGoalL.next (ofSure ⟨Need.this x.2, HoonSet.empty⟩) (jmp0 x.1), R, γ) :: Gs) s'.g s'.soft
      (KernPx (fun e => e ∈ (x.1, nex.laz) :: entries nex.laz) x.1 x.2 s'.g.cond)
  lazyShut : ∀ (o : Nat) (laz l0 : Lazy S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    lazyShutS o laz s = some (x, s') → DFGS ((CGoalL.next l0 (jmp0 o), laz :: R, γ) :: Gs) s →
    ∀ r, kernS o laz s = some (r, s') →
      CandC ((CGoalL.next l0 (jmp0 o), ofSure ⟨Need.this r, HoonSet.empty⟩ :: R, γ) :: Gs) s'.g s'.soft
        (KernPx (fun e => e ∈ (o, laz) :: entries laz) o r s'.g.cond)
  collapse : ∀ (nex : NextL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    LL nex.laz s.g → collapseLazyAtomLS nex s = some (x, s') → DFGS ((nex.goal, R, γ) :: Gs) s →
    ∀ r o, x = some (r, o) → CandC ((nex.goal, R, γ) :: Gs) s'.g s'.soft
      (KernPx (fun e => e ∈ entries nex.laz) o r s'.g.cond)
  fork : ∀ (nex : NextL S) (rc : Nat) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map) x s',
    LL nex.laz s.g → liftS (forkL nex rc) s = some (x, s') → DFGS ((nex.goal, R, γ) :: Gs) s →
    ∀ e ∈ entries nex.laz, ∀ o c, HoonMap.get s.soft o = some c → c.head ≠ e.1 ∧ c.last ≠ e.1
  join : ∀ (b0 b : Blob) (l0 l1 : Lazy S) (th0 th1 : Jmp) (G : CGoalL S) (γ0 γ1 : Γ) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)), b0.par = [] → (∀ j ∈ getJmps b0.fin, NoA j) → b0.fin = Termin.hop th0 → b.par = [] →
    (∀ j ∈ getJmps b.fin, NoA j) → b.fin = Termin.hop th1 → ∀ (s : GenSf Map) y s1 n s',
    liftS (emit b0 : CM Map Nat) s = some (y, s1) → liftS (emit b : CM Map Nat) s1 = some (n, s') →
    DFGS ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) s →
    JoinKid b0 b l0 l1 th0 th1 G R ((CGoalL.next l0 th0, [], γ0) :: (CGoalL.next l1 th1, [], γ1) :: (G, R, γ) :: Gs) Gs s
  tail : ∀ (b : Blob) (sur : Nat → Sure S) (rs : Nat → List (Sure S)) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → TailJ G b s.g →
    (∀ o, ∀ q ∈ tailRegs (sur o) (rs o), q < s.g.re) → DFG ((G, R, γ) :: Gs) s → DFSide ((G, R, γ) :: Gs) s →
    TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure (sur s.g.bo)) (jmp0 s.g.bo), (rs s.g.bo).map ofSure ++ R, γ)
      Gs s b
  tailBond : ∀ (b : Blob) (c : Option SoftCall) (sur : Sure S) (G : CGoalL S) (R : List (Lazy S)) (γ : Γ)
    (Gs : List (GEl S Γ)) (s : GenSf Map), b.par = [] → (∀ j ∈ getJmps b.fin, NoA j) → NewFit b c →
    TailJ G b s.g → NewLab c s.g → DFG ((G, R, γ) :: Gs) s → DFSide ((G, R, γ) :: Gs) s →
    TailRun ((G, R, γ) : GEl S Γ) (CGoalL.next (ofSure sur) (jmp0 s.g.bo), R, γ) Gs s b
  leaf : ∀ (nm : Nomm) (goal : CGoalL S) (R : List (Lazy S)) (γ : Γ) (Gs : List (GEl S Γ)) (s : GenSf Map),
    GoalJ NoA goal → DFG ((goal, R, γ) :: Gs) s → DFSide ((goal, R, γ) :: Gs) s → LeafRun nm goal R γ Gs s

/-- **The calculus' bundle at `DFGS`** (track O51x): `kuStepsGS_of` with every field filled by its field lemma and the
open parts from `DFStepOpen`; `softBond`, `meanBond` are `True` at `Nw = true` (the pair runs inside `tailBondS`);
`sameS` is `dfGS_sameS` at the class `NeuDF`, which holds the calculus' `SameStep` (`sameStep_neuDF`, `Ns := true`). -/
theorem kuStepsGS_DFG [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop}
    (hck : ∀ g c, ∃ γ', Ck γ' g c) (H : DFStepOpen (S := S) (Map := Map) Ck) :
    KUStepsGS S Map (DFGS (Map := Map)) (fun _ => []) Ck True runLCS2 true true none false (Ns := true) (Fk := true) :=
  kuStepsGS_of (DI := DFGS) (Rq := fun _ => []) (Rk := runLCS2) (Nw := true) (Sm := false) (Ns := true) (Fk := true)
    (hsame := dfGS_sameS softPot_nil) (hC := fun _ _ h => sameStep_neuDF h.2)
    (hforl := H.forl)
    (hcollapse := fun nex R γ Gs s x s' hL e D _ =>
      dfGS_collapse nex R γ Gs s x s' hL e D.1 D.2 (H.collapse nex R γ Gs s x s' hL e D))
    (hpast := fun cod nex nom region R γ Gs hn s x s' _ e D _ =>
      dfGS_past cod nex nom region R γ Gs hn s x s' e D.1 D.2
        (H.ent _ nex.laz nex.th R γ Gs s x s' (.past cod nex nom region) e D))
    (hcopy := fun first second R γ Gs hn s x s' hL e D _ =>
      have h := dfGS_copy first second R γ Gs hn s x s' hL e D.1 D.2
        (H.ent _ first.laz first.th (second :: R) γ Gs s x s' (.copy first second) e D)
      ⟨h.1, h.2.1⟩)
    (htail := dfGS_htail H.tail)
    (hsplit := fun nex R γ Gs hn s x s' hL e D _ =>
      have h := dfGS_split nex R γ Gs hn s x s' hL e D.1 D.2 (H.ent _ nex.laz nex.th R γ Gs s x s' (.split nex) e D)
      ⟨h.1, h.2.1⟩)
    (hinto := fun nex axe R γ Gs hn s x s' hL e D _ =>
      have h := dfGS_into nex axe R γ Gs hn s x s' hL e D.1 D.2
        (H.ent _ nex.laz nex.th R γ Gs s x s' (.into nex axe) e D)
      ⟨h.1, h.2.1⟩)
    (hsimpleNext := fun goal R γ Gs hg s x s' _ e D _ =>
      have P := H.simple goal R γ Gs hg s x s' e D
      dfGS_simpleNext goal R γ Gs hg s x s' e D.1 D.2 P.1 P.2.1 P.2.2)
    (hpastIf := fun snd nex nom region R γ Gs hn s x s' _ e D _ =>
      dfGS_pastIf snd nex nom region R γ Gs hn s x s' e D.1 D.2
        (H.ent _ nex.laz nex.th R γ Gs s x s' (.pastIf snd nex nom region) e D))
    (hlazyBound := fun nex region R γ Gs hn s x s' _ e D _ =>
      dfGS_lazyBound nex region R γ Gs hn s x s' e D.1 D.2
        (H.ent _ nex.laz nex.th R γ Gs s x s' (.lazyBound nex region) e D))
    (hcopyAll := fun nex bys R γ Gs hn s x s' hL e D _ =>
      have h := dfGS_copyAll R γ Gs bys nex s x s' hn hL.1 hL.2 e D.1 D.2
        (H.ent _ nex.laz nex.th (bys ++ R) γ Gs s x s' (.copyAll nex bys) e D)
      ⟨h.1, h.2.1⟩)
    (hleaf := dfGS_hleaf H.leaf)
    (hhop := fun b laz th R γ Gs hp hj hf s o s' e D =>
      have P := H.hop b laz th R γ Gs hp hj hf s o s' e D
      have hth : NoA th := hj th (by rw [hf]; simp [getJmps])
      have hent := H.ent _ laz th R γ Gs s o s' (.hop b th hf) e D
      ⟨dfG_hop hp P.1 (fun z hz => (P.2 z hz).2) hth hf e D.1 D.2 hent (fun _ _ => Iff.rfl),
        dfSide_hop hp P.1 (fun z hz => (P.2 z hz).1) hth hf e D.1 D.2 (fun _ _ => Iff.rfl)⟩)
    (hfork := fun nex rc R γ Gs s0 s x s' D0 er hL e _ =>
      have D : DFGS ((nex.goal, R, γ) :: Gs) s := by
        obtain ⟨g', e', rfl⟩ := liftS_some er
        exact dfGS_neuK D0.1 D0.2 (neuDF_re s0.g rc g' D0.2.drop D0.2.lab e')
      dfGS_fork nex rc R γ Gs s x s' hL e D.1 D.2 (H.ent _ nex.laz nex.th R γ Gs s x s' (.fork nex rc) e D)
        (dfSide_reFresh D0.2 er) (H.fork nex rc R γ Gs s x s' hL e D))
    (hforkSure := fun laz th R γ Gs _ hn s x s' e D _ =>
      dfGS_forkSure laz th R γ Gs [] [] (tw_entries_none hn) s x s' e D.1 D.2
        (H.ent _ laz th R γ Gs s x s' (.forkSure laz th) e D))
    (hsect := H.sect)
    (hhopJoin := fun b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hp0 hj0 hf0 hp1 hj1 hf1 s y s1 n s' e0 e1 D =>
      dfGS_hopJoin b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hp0 hj0 hf0 hp1 hj1 hf1 s y s1 n s' e0 e1 D.1 D.2
        (H.join b0 b l0 l1 th0 th1 G γ0 γ1 R γ Gs hp0 hj0 hf0 hp1 hj1 hf1 s y s1 n s' e0 e1 D))
    (hpastFork := fun cod laz nom G R γ Gs s x s' e D => dfGS_pastFork cod laz nom G R γ Gs s x s' e D)
    (hlazyShut := fun o laz l0 R γ Gs s x s' _ e D _ =>
      dfGS_lazyShut o laz l0 R γ Gs s x s' e D.1 D.2 (H.lazyShut o laz l0 R γ Gs s x s' e D))
    (hkerf := fun nex R γ Gs hn s x s' _ e D _ =>
      have h := dfGS_kerf nex R γ Gs hn s x s' e D.1 D.2 (H.ent _ nex.laz nex.th R γ Gs s x s' (.kerf nex) e D)
        (H.kerf nex R γ Gs hn s x s' e D)
      ⟨h.1, h.2.1⟩)
    (hsoftBond := trivial)
    (hmeanBond := trivial)
    (hmede := fun th som laz R γ Gs hn s o s' e D _ =>
      have h := dfGS_mede th som laz R γ Gs hn s o s' e D.1 D.2 (H.ent _ laz th R γ Gs s o s' (.mede th som laz) e D)
      ⟨h.1, h.2.1⟩)
    (hleap := fun laz rest q r bys th R γ Gs s h D => dfGS_leap laz rest q r bys th R γ Gs s h D)
    (hdrop := fun laz th R γ Gs s hn D => dfGS_drop laz th R γ Gs s hn D)
    (hrst := fun g R γ Gs s D => dfGS_rst hck g R γ Gs s D.1 D.2)
    (hck := fun g c _ => hck g c)
    (htailBond := dfGS_htailBond (Rq := fun _ => []) (Rk := runLCS2) H.tailBond)

/-- **`DFRunEnd` from the open parts** (track O51x): `kurs_runCn` at `kuStepsGS_DFG` from `gen0` (`dfG_gen0`,
`dfSide_gen0`), then `dfCoEnd_of_DFG` at the answer; the falling rank of the blocks there is `RG`'s (`runOK_runLCS2`
from `rg_gen0`; track DF1). -/
theorem dfRunEnd_of [MapKeys Map] {Γ : Type} {Ck : Γ → CGoalL S → Map (Nat × List Nat) → Prop} (γ : Γ)
    (hck : ∀ g c, ∃ γ', Ck γ' g c) (H : DFStepOpen (S := S) (Map := Map) Ck) (env : CallEnv)
    (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    DFRunEnd (S := S) (Map := Map) env snd nm := by
  intro nex g1 h
  have E := (kurs_runCn (dFam_blind fun _ _ => rfl) (fun _ => dAx_noD) (fun _ => kuSteps) (fun _ => kuStepsS dAx_noD)
    gFam_DFGS cnOK_true (kuStepsGS_DFG hck H) env snd (fun _ => false) nm Option.none trivial [] [] γ [] tieD_nil
    CGoalL.done [] goalJ_done _ nex g1 trivial h).2.2.2.2 ⟨dfG_gen0 γ, dfSide_gen0 γ⟩ (by
      show GXD _ gen0 (((fun _ => []) : Map SoftCall → List Nat) HoonMap.empty ++ [])
      exact gxd_of_gxl (gxl_nil _))
  have P := runOK_runLCS2 env snd nm Option.none _ _ _ _ _ h rg_gen0
    ⟨trivial, (fun _ _ e => by cases e), (fun x hx => False.elim hx), softI_empty _, fun x hp => absurd hp (pl_empty x)⟩
  obtain ⟨ρ, hρ⟩ := P.rg.rk.2.1
  exact dfCoEnd_of_DFG E.1 hρ

#check @DFGS
#check @gFam_DFGS
#check @dfSide_gen0
#check @dfSide_reFresh
#check @EntStep
#check @DFStepOpen
#check @kuStepsGS_DFG
#check @dfRunEnd_of
#print axioms gFam_DFGS
#print axioms dfSide_gen0
#print axioms kuStepsGS_DFG
#print axioms dfRunEnd_of

end Raw
end SkaModel
end Formalization
