import lemmas.RunS.RunHop

/-! # (HOME) by families: the definitions (track RN1, run thirty-five, Fable 5.2, 2026-12-21)

The hypotheses `hH` and `hA` of `preR_of` (`RunSoftRest.lean`) say of every register that an open call writes or
will write that it is named only AT HOME of the call (`Home`).  This file states the invariant that carries it,
as a clause of the STATE with no pending set, and the frame under which two steps toward different goals compose.
Designed in rows first (harness H74, `frRows74` and `runRows56`).

* `Fam s o c x`, THE FAMILY of the open call `c` at `o`: the registers of the callee's need, of the needs of the
  recorded requests, the destinations of the ops of the block of the bond and the operands of its `con` ops.
* (FAM-HOME), `FamHome s`: every register of the family of an open call is named only at home.  Rows `sFam3Use`,
  `sFam3EpiFin`, `sFam3Src`, `sFam3Ned`, `sFam3Pro`, `sFam3CondK`, `sFam3CondD`, `sFam3Oth`.
* (GOAL-FREE), `GFree s laz`: a block register of a need (of its sure part, of an entry at a block) is in no
  family.  Rows `sGoalBlkFree3`, `sFlightBlkFree3`, `sFam3NexBlk`.
* (PEND-FAM), `PendFam s laz`: a register of an entry at a soft label is in the family of the call that the
  label names.  Rows `sGoalPendInFam3`, `sFlightPendInFam3`, `sPendInFam3`.
* THE FRAME, `FamFr sa sb`: (FAM-OLD) an old register in a family behind the step was in the family of that call
  before it (row `sFam3Old`, with `sFam3OldK`); (FAM-GROW) a family loses nothing (row `sFam3Grow`).
* THE COMPOSITION of two steps toward different goals: (GOAL-FREE) and (PEND-FAM) of a need IN FLIGHT (the goal
  of a later step) are kept by the frame alone (`GFree.frame`, `PendFam.frame`); a step is `FamP`, which composes
  in a row (`FamP.then`).

Since the thirty-eighth run every post carries the pass as a field `fam` under the premise `Leaves` (below): the
statements about one function of the model that are not proved yet.  `Leaves` is a closed proposition: no run
of the compiler is in it but for `LeavesL.deferNames`, which is no leaf (see `DeferNames`). -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- The block `y` is a home block of the call `e` at `o`: the block of the bond, `plain`, or the epilogue of a
deferred `%mean`. -/
def HomeB (o : Nat) (e : SoftCall) (y : Nat) : Prop :=
  y = o ∨ y = e.plain ∨ (e.kin = 2 ∧ ∃ body, e.aux = some (y, body))

/-- **(HOME)**: the register `x` is named only at home of the open call `e` at `o`.  No block of the open code
but a home block names it (`blk`), nor do the epilogue's terminator and its ops in front of the pop (`epi`; the
ops since the round of 2026-12-21, row `Fam3EpiPre` of H76b); it is the source of no
recorded request (`src`), in the need of no other callee (`ned`), the product of no call (`pro`), no proxy and
what no proxy stands for (`nprox`, `ndef`), and in the need of no recorded request of another call (`oth`). -/
structure Home (s : GenSf TM) (o : Nat) (e : SoftCall) (x : Nat) : Prop where
  blk : ∀ y b, HoonMap.get (unpM s.g) y = some b → ¬ HomeB o e y →
    x ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  epi : ∀ ep body b, e.kin = 2 → e.aux = some (ep, body) → HoonMap.get (unpM s.g) ep = some b →
    x ∉ b.body.dropLast.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  src : ∀ y e', HoonMap.get s.soft y = some e' → ∀ q ∈ e'.req, unproxy s.g.cond q.1 ≠ x
  ned : ∀ y e', HoonMap.get s.soft y = some e' → y ≠ o → x ∉ flattenNeed e'.ned
  pro : ∀ y e', HoonMap.get s.soft y = some e' → e'.kin = 0 → e'.pro ≠ x
  nprox : HoonMap.get s.g.cond x = none
  ndef : ∀ k c, HoonMap.get s.g.cond k = some c → c.1 ≠ x
  oth : ∀ y e', HoonMap.get s.soft y = some e' → y ≠ o → ∀ q ∈ e'.req, x ∉ flattenNeed q.2.1

/-- The registers that an op of the block of a bond brings into the family of its call: its destination, and the
operands of a `con`. -/
def famOp (p : Pole) : List Nat :=
  (Opt.aliasDst p).toList ++ match p with
    | Pole.con h t _ => [h, t]
    | _ => []

theorem mem_famOp_dst {p : Pole} {x : Nat} (h : Opt.aliasDst p = some x) : x ∈ famOp p := by
  unfold famOp; rw [h]; simp

/-- **The family** of the open call `c` at `o`. -/
def Fam (s : GenSf TM) (o : Nat) (c : SoftCall) (x : Nat) : Prop :=
  x ∈ flattenNeed c.ned ∨ (∃ q ∈ c.req, x ∈ flattenNeed q.2.1) ∨
    ∃ b, HoonMap.get (unpM s.g) o = some b ∧ x ∈ b.body.flatMap famOp

/-- **(FAM-HOME)**: every register of the family of an open call is named only at home. -/
def FamHome (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ x, Fam s o c x → Home s o c x

/-- A block register of a need: a register of its sure part or of an entry at a block. -/
def BlkReg (s : GenSf TM) (laz : Lazy LS) (x : Nat) : Prop :=
  x ∈ flattenNeed laz.sure.ned ∨
    ∃ e ∈ laz.ents, HoonMap.get s.sofp e.o = none ∧ x ∈ flattenNeed e.sure.ned

/-- **(GOAL-FREE)**: no block register of the need is in a family. -/
def GFree (s : GenSf TM) (laz : Lazy LS) : Prop :=
  ∀ x, BlkReg s laz x → ∀ o c, HoonMap.get s.soft o = some c → ¬ Fam s o c x

/-- **(PEND-FAM)**: a register of an entry at a soft label is in the family of the call that the label names. -/
def PendFam (s : GenSf TM) (laz : Lazy LS) : Prop :=
  ∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ r ∈ flattenNeed e.sure.ned,
    ∃ c, HoonMap.get s.soft p.o = some c ∧ Fam s p.o c r

/-- **The frame of the families**: (FAM-OLD) and (FAM-GROW). -/
structure FamFr (sa sb : GenSf TM) : Prop where
  old : ∀ o c' x, HoonMap.get sb.soft o = some c' → Fam sb o c' x → x < sa.g.re →
    ∃ c, HoonMap.get sa.soft o = some c ∧ Fam sa o c x
  grow : ∀ o c x, HoonMap.get sa.soft o = some c → Fam sa o c x →
    ∃ c', HoonMap.get sb.soft o = some c' ∧ Fam sb o c' x

theorem FamFr.refl (s : GenSf TM) : FamFr s s :=
  ⟨fun o c x hc hf _ => ⟨c, hc, hf⟩, fun o c x hc hf => ⟨c, hc, hf⟩⟩

theorem FamFr.trans {sa s1 sb : GenSf TM} (h1 : FamFr sa s1) (h2 : FamFr s1 sb) (hre : sa.g.re ≤ s1.g.re) :
    FamFr sa sb :=
  ⟨fun o c'' x hc hf hx => by
    obtain ⟨c', hc', hf'⟩ := h2.old o c'' x hc hf (Nat.lt_of_lt_of_le hx hre)
    exact h1.old o c' x hc' hf' hx,
   fun o c x hc hf => by
    obtain ⟨c', hc', hf'⟩ := h1.grow o c x hc hf
    exact h2.grow o c' x hc' hf'⟩

/-- A step that keeps the records of the open calls and the open code of the blocks of their bonds. -/
theorem FamFr.same {sa sb : GenSf TM} (hso : sb.soft = sa.soft)
    (hb : ∀ o c, HoonMap.get sa.soft o = some c → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o) :
    FamFr sa sb := by
  have key : ∀ o c x, HoonMap.get sa.soft o = some c → (Fam sb o c x ↔ Fam sa o c x) := fun o c x hc => by
    unfold Fam; rw [hb o c hc]
  exact ⟨fun o c' x hc hf _ => by
      rw [hso] at hc; exact ⟨c', hc, (key o c' x hc).1 hf⟩,
    fun o c x hc hf => ⟨c, by rw [hso]; exact hc, (key o c x hc).2 hf⟩⟩

/-- **(FAM-KEEP)** (run 36): the step makes no family grow.  A register in a family behind the step was in the
family of that call before it, the registers that are new of `sa` included; so a register in no family stays in
none (`FamKeep.noFam`, `RunFamLeaf.lean`).  Every leaf of the pass but the birth of a call is such a step.  A law
needs it for the registers that it makes and names in several of its steps, of which `FamFr.old` says nothing. -/
def FamKeep (sa sb : GenSf TM) : Prop :=
  ∀ o c' x, HoonMap.get sb.soft o = some c' → Fam sb o c' x → ∃ c, HoonMap.get sa.soft o = some c ∧ Fam sa o c x

theorem FamKeep.refl (s : GenSf TM) : FamKeep s s := fun _ c _ hc hf => ⟨c, hc, hf⟩

theorem FamKeep.trans {sa s1 sb : GenSf TM} (h1 : FamKeep sa s1) (h2 : FamKeep s1 sb) : FamKeep sa sb :=
  fun o c'' x hc hf => by
    obtain ⟨c', hc', hf'⟩ := h2 o c'' x hc hf
    exact h1 o c' x hc' hf'

theorem FamKeep.same {sa sb : GenSf TM} (hso : sb.soft = sa.soft)
    (hb : ∀ o c, HoonMap.get sa.soft o = some c → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o) :
    FamKeep sa sb := fun o c' x hc hf => by
  rw [hso] at hc
  refine ⟨c', hc, ?_⟩
  unfold Fam at hf ⊢
  rw [hb o c' hc] at hf
  exact hf

/-- **(GOAL-FREE) of a need in flight** across a step toward another goal: its block registers are old, and
they are block registers as before (no entry of it gets or loses a soft label). -/
theorem GFree.frame {sa sb : GenSf TM} {laz : Lazy LS} (h : GFree sa laz) (hF : FamFr sa sb)
    (hreg : ∀ x, BlkReg sb laz x → BlkReg sa laz x ∧ x < sa.g.re) : GFree sb laz :=
  fun x hx o c' hc' hf => by
    obtain ⟨hb, hlt⟩ := hreg x hx
    obtain ⟨c, hc, hf0⟩ := hF.old o c' x hc' hf hlt
    exact h x hb o c hc hf0

/-- **(PEND-FAM) of a need in flight** across a step toward another goal: the soft labels of its entries are
the same. -/
theorem PendFam.frame {sa sb : GenSf TM} {laz : Lazy LS} (h : PendFam sa laz) (hF : FamFr sa sb)
    (hl : ∀ e ∈ laz.ents, ∀ p, HoonMap.get sb.sofp e.o = some p → HoonMap.get sa.sofp e.o = some p) :
    PendFam sb laz :=
  fun e he p hp r hr => by
    obtain ⟨c, hc, hf⟩ := h e he p (hl e he p hp) r hr
    exact hF.grow p.o c r hc hf

/-- What a step toward a need assumes, and hands back of the need it hands back. -/
def FamG (s : GenSf TM) (laz : Lazy LS) : Prop := FamHome s ∧ GFree s laz ∧ PendFam s laz

/-- **A step toward a need**, from the state `sa` with the goal's need `laz` to `sb` with the need `nex`: from
(FAM-HOME), (GOAL-FREE) and (PEND-FAM) before it, the same behind it, and the frame of the families. -/
def FamP (sa sb : GenSf TM) (laz nex : Lazy LS) : Prop := FamG sa laz → FamG sb nex ∧ FamFr sa sb

/-- **Two steps in a row**: the second toward the need that the first hands back. -/
theorem FamP.then {sa s1 sb : GenSf TM} {laz nq nex : Lazy LS} (h1 : FamP sa s1 laz nq) (h2 : FamP s1 sb nq nex)
    (hre : sa.g.re ≤ s1.g.re) : FamP sa sb laz nex := fun hG => by
  obtain ⟨g1, f1⟩ := h1 hG
  obtain ⟨g2, f2⟩ := h2 g1
  exact ⟨g2, f1.trans f2 hre⟩

/-- **Two steps toward different goals** (the two halves of a need, the two branches of a test): the first
toward `l1`, the second toward `l2` with what the first handed back riding along.  The second step may assume
(GOAL-FREE) and (PEND-FAM) of `l2` in the state behind the first: the frame of the first step keeps them. -/
theorem FamG.flight {sa s1 : GenSf TM} {l2 : Lazy LS} (hF : FamFr sa s1) (hH : FamHome s1)
    (h2 : GFree sa l2 ∧ PendFam sa l2)
    (hreg : ∀ x, BlkReg s1 l2 x → BlkReg sa l2 x ∧ x < sa.g.re)
    (hl : ∀ e ∈ l2.ents, ∀ p, HoonMap.get s1.sofp e.o = some p → HoonMap.get sa.sofp e.o = some p) :
    FamG s1 l2 := ⟨hH, h2.1.frame hF hreg, h2.2.frame hF hl⟩

/-- The register is in no family. -/
def NoFam (s : GenSf TM) (x : Nat) : Prop := ∀ o c, HoonMap.get s.soft o = some c → ¬ Fam s o c x

/-! ## The leaves of the pass (thirty-eighth run)

The posts carry the pass as a field `fam` that takes `Leaves`: the facts of the gates of the walks, each a
statement about one function of the model.  The sites of the posts compose them; the leaves are to be proved one
by one above the laws.  NONE IS PROVED YET, and no row has tested their statements: they are hypotheses. -/

/-- A register that a gate may read: below `re-gen`, no proxy, in no family. -/
def RegOK (s : GenSf TM) (y : Nat) : Prop := y < s.g.re ∧ HoonMap.get s.g.cond y = none ∧ NoFam s y

/-- **What a gate asks of an entry at a block**: a block of the state that is a home block of no open call ((OWN)
of the entry), its need of registers that the gate may read ((GOAL-FREE)), none twice. -/
def EntPre (s : GenSf TM) (o : Nat) (sur : Sure LS) : Prop :=
  o < s.g.bo ∧ (∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c o) ∧
    (∀ y ∈ flattenNeed sur.ned, RegOK s y) ∧ (flattenNeed sur.ned).Nodup

/-- **What a gate at a block leaves** (a block that is a home block of no open call; the gate reads registers
in no family): a well formed state with the same calls, (FAM-HOME), the frame of the families, no family
grown; `re-gen` and `bo-gen` at least as before, the old proxies the same. -/
structure GateFam (s : GenSf TM) (g' : Gen TM) : Prop where
  ok : StOK ⟨g', s.soft, s.sofp⟩
  home : FamHome ⟨g', s.soft, s.sofp⟩
  fr : FamFr s ⟨g', s.soft, s.sofp⟩
  keep : FamKeep s ⟨g', s.soft, s.sofp⟩
  re_le : s.g.re ≤ g'.re
  bo_le : s.g.bo ≤ g'.bo
  cond_old : ∀ k, k < s.g.re → HoonMap.get g'.cond k = HoonMap.get s.g.cond k

/-- **The leaf of a gate `f` of a walk at blocks**, reading the registers `R` besides the entry's need. -/
def GateLeaf (f : Nat → Sure LS → CM TM Unit) (R : Nat → Prop) : Prop :=
  ∀ (o : Nat) (sur : Sure LS) (s : GenSf TM) (g' : Gen TM), f o sur s.g = some ((), g') → StOK s → FamHome s →
    EntPre s o sur → (∀ y, R y → RegOK s y) → GateFam s g'

/-- The register occurs nowhere in the state: no block of the open code names it, it is no proxy and what no
proxy stands for, and no open call has it in its need, as its product, as the source or in the need of a
recorded request. -/
structure Unused (s : GenSf TM) (x : Nat) : Prop where
  blk : ∀ y b, HoonMap.get (unpM s.g) y = some b → x ∉ b.body.flatMap Opt.poleRegs ++ Opt.finRegs b.fin
  nprox : HoonMap.get s.g.cond x = none
  ndef : ∀ k e, HoonMap.get s.g.cond k = some e → e.1 ≠ x
  call : ∀ y e', HoonMap.get s.soft y = some e' → x ∉ flattenNeed e'.ned ∧ (e'.kin = 0 → e'.pro ≠ x) ∧
    ∀ q ∈ e'.req, unproxy s.g.cond q.1 ≠ x ∧ x ∉ flattenNeed q.2.1

/-- **What a walk over a need, soft labels included, asks of the need**: its registers are below `re-gen`, no
proxies, none twice; no two entries at one place ((TAG)); every entry at a block is at a block of the state,
every entry belongs to no call and is at no block of a bond. -/
structure NeedFam (s : GenSf TM) (laz : Lazy LS) : Prop where
  reg : ∀ y ∈ lazyRegs laz, y < s.g.re ∧ HoonMap.get s.g.cond y = none
  nodup : (lazyRegs laz).Nodup
  keys : KeysOK laz
  ent : ∀ e ∈ laz.ents, (HoonMap.get s.sofp e.o = none → e.o < s.g.bo) ∧
    (∀ x c, HoonMap.get s.soft x = some c → e.o ≠ c.last ∧ e.o ≠ c.plain ∧
      ∀ ep body, c.kin = 2 → c.aux = some (ep, body) → e.o ≠ ep) ∧ HoonMap.get s.soft e.o = none

/-- A block that a walk may put ops into: a block of the state that is no soft label and a home block of no
open call. -/
def BlkFree (s : GenSf TM) (o : Nat) : Prop :=
  o < s.g.bo ∧ HoonMap.get s.sofp o = none ∧ ∀ o' c, HoonMap.get s.soft o' = some c → ¬ HomeB o' c o

/-- **The names of the registers of `sub-ned` behind the bracket of a deferred `%mean`** (Hoon lines 4303 to
4328; `+past-if`, the epilogue block with the pop op `%hme` that names them, the run `rq` of the hinted formula
toward it, `+lazy-bound`): registers that occur nowhere in the state before and are not of the goal's need are
named, behind the bracket, only by the last op of the epilogue block.  So they are at home (`Home`) of every
call of kind `%mean` with that epilogue: what the birth of the soft call of the trap asks (`FamHome.born`).

This is NOT a leaf about one function of the model when `rq` is the run of the compiler: it needs the frame of
the NAMES of a call ("a call names no old register that is not of its goal's need"), which no law carries yet
(task 3 of the brief of run 38). -/
def DeferNames (snd : Nomm → NeedOrd → Bool) (rq : CGoalL LS → List Nat → CMS TM (NextL LS)) (q : Nomm) (b : Bell)
    (body : Noun) (subNed : Need) : Prop :=
  ∀ (nx : NextL LS) (region : List Nat) (sx s1 s2 s3 s4 : GenSf TM) (n1 nf nb : NextL LS) (epil : Nat),
    liftS (pastIfL snd nx q region) sx = some (n1, s1) →
    liftS (emit ⟨[], [Pole.hme b (flattenNeed subNed) body], Termin.hop n1.th⟩) s1 = some (epil, s2) →
    rq (CGoalL.next n1.laz (jmp0 epil)) region s2 = some (nf, s3) →
    liftS (lazyBound nf region) s3 = some (nb, s4) →
    StOK sx → nx.th.args = [] → (∃ bk, HoonMap.get (unpM sx.g) nx.th.there = some bk ∧ bk.par = []) →
    HoonMap.get sx.soft nx.th.there = none →
    (∀ y ∈ lazyRegs nx.laz, y < sx.g.re ∧ HoonMap.get sx.g.cond y = none) → (lazyRegs nx.laz).Nodup →
    KeysOK nx.laz →
    (∀ e ∈ nx.laz.ents, (HoonMap.get sx.sofp e.o = none → e.o < sx.g.bo) ∧
      (∀ x c, HoonMap.get sx.soft x = some c → e.o ≠ c.last ∧ e.o ≠ c.plain ∧
        ∀ ep body, c.kin = 2 → c.aux = some (ep, body) → e.o ≠ ep) ∧ HoonMap.get sx.soft e.o = none) →
    (∀ x ∈ flattenNeed subNed, x < sx.g.re ∧ x ∉ lazyRegs nx.laz ∧ Unused sx x) → (flattenNeed subNed).Nodup →
    ∀ r ∈ flattenNeed subNed, ∀ (o : Nat) (c : SoftCall), c.kin = 2 → c.aux = some (epil, body) → Home s4 o c r

/-- **The leaves of the pass at soft labels that are not theorems yet.** -/
structure LeavesL : Prop where
  /-- NOT a leaf of one function (see `DeferNames`): the names behind the bracket of a deferred `%mean`, for the
  run of the compiler. -/
  deferNames : ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (sup : Option Nomm) (q : Nomm) (b : Bell)
    (body : Noun) (subNed : Need), DeferNames snd (runLCS2 env snd sup q) q b body subNed
  /-- the walk of `+mede` (Hoon line 5967) over a need, soft labels included: at a block the looks and the
  constant into the registers of the need; at a soft label the constant into the block of the bond, an atom where
  a cell is wanted asked for (`+soft-ask`), the label retired. -/
  medeS : ∀ (k : Noun) (o : Nat) (laz : Lazy LS) (s s' : GenSf TM),
    walkLazyS (medeGateS k) o laz s = some ((), s') → StOK s → NeedFam s laz → BlkFree s o →
    (∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
      noLax e.sure.ned = true ∧ ∀ x ∈ c.req, ∀ r ∈ flattenNeed e.sure.ned, r ∉ flattenNeed x.2.1) →
    FamG s laz → FamHome s' ∧ FamFr s s'
  /-- `+collapse-lazy-atom` (Hoon line 6012) toward a need that is not none-equivalent: the ops of
  `+sure-require-look` and of `+lax-whole` in front of the target (or a new block that crashes), then the walk of
  its gate over the entries, soft labels included.  The target is a block without parameters that is no block of
  a bond, and at home of no call when the sure part holds a `%lax` ((OWN)); an entry at a soft label holds no
  `%lax`. -/
  collapse : ∀ (laz : Lazy LS) (th r o : Nat) (s s' : GenSf TM),
    collapseLazyAtomLS ⟨laz, jmp0 th⟩ s = some (some (r, o), s') → StOK s → NeedFam s laz →
    (∃ b, HoonMap.get (unpM s.g) th = some b ∧ b.par = []) → HoonMap.get s.soft th = none →
    (noLax laz.sure.ned = false → Own s th) →
    (∀ e ∈ laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
      noLax e.sure.ned = true) →
    FamG s laz → FamG s' (ofSure ⟨Need.this r, HoonSet.empty⟩) ∧ FamFr s s'
  /-- `+split` (Hoon line 5788) of a need of the class (PIECE): a hop block with the `con` ops of the sure part,
  the `con` ops in front of the blocks of the entries, and for an entry at a soft label the `con` op in the block
  of the bond and two new labels of the same call (`+soft-split`).  Both halves are needs of the pass. -/
  split : ∀ (nex : NextL LS) (hed tel : Lazy LS) (o : Nat) (s s' : GenSf TM),
    splitLS nex s = some ((hed, tel, o), s') → StOK s → NeedFam s nex.laz → nex.th.args = [] →
    (∃ b, HoonMap.get (unpM s.g) nex.th.there = some b ∧ b.par = []) → HoonMap.get s.soft nex.th.there = none →
    laxOK nex.laz = true →
    (∀ q ∈ entries (A 0) nex.laz whole, ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
      noLax q.sur.ned = true ∧ ∀ x ∈ c.req, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed x.2.1) →
    FamG s nex.laz → FamG s' hed ∧ FamG s' tel ∧ FamFr s s'
  /-- `+into` (Hoon line 5850) of a need of the class (PIECE), the same with the ops along the axis
  (`+soft-into`). -/
  into : ∀ (nex : NextL LS) (axe : Nat) (hed tel : Lazy LS) (o : Nat) (s s' : GenSf TM),
    intoLS nex axe s = some ((hed, tel, o), s') → StOK s → NeedFam s nex.laz → nex.th.args = [] →
    (∃ b, HoonMap.get (unpM s.g) nex.th.there = some b ∧ b.par = []) → HoonMap.get s.soft nex.th.there = none →
    laxOK nex.laz = true →
    (∀ q ∈ entries (A 0) nex.laz whole, ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
      noLax q.sur.ned = true ∧ ∀ x ∈ c.req, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed x.2.1) →
    FamG s nex.laz → FamG s' hed ∧ FamG s' tel ∧ FamFr s s'

/-- **The leaves of the pass that are not theorems yet.** -/
structure Leaves : Prop where
  /-- the leaves stated in the vocabulary of a walk over a need, soft labels included -/
  late : LeavesL
  /-- the gate of `+mede` (Hoon line 5975) at a block: the looks, the constant into the registers of the need -/
  medeGate : ∀ k : Noun, GateLeaf (medeGate k) (fun _ => False)
  /-- `+copy` (Hoon line 5916) of a `next` and a second need: a hop block, the merge of the sure parts in it, the
  merges of the entries at blocks that hold an entry of both.  The registers of the two needs are below `re-gen`,
  no proxies, none twice; every entry at a block is at a block of the state, every entry belongs to no call and
  is at no block of a bond; no soft label holds an entry of both. -/
  copy : ∀ (first : NextL LS) (second : Lazy LS) (s s' : GenSf TM) (nex : NextL LS),
    liftS (copyL first second) s = some (nex, s') → StOK s → first.th.args = [] →
    (∀ y ∈ lazyRegs first.laz ++ lazyRegs second, y < s.g.re ∧ HoonMap.get s.g.cond y = none) →
    (lazyRegs first.laz ++ lazyRegs second).Nodup →
    (∀ e ∈ first.laz.ents ++ second.ents, (HoonMap.get s.sofp e.o = none → e.o < s.g.bo) ∧
      (∀ x c, HoonMap.get s.soft x = some c → e.o ≠ c.last ∧ e.o ≠ c.plain ∧
        ∀ ep body, c.kin = 2 → c.aux = some (ep, body) → e.o ≠ ep) ∧ HoonMap.get s.soft e.o = none) →
    (∀ e ∈ first.laz.ents, ∀ m ∈ second.ents, e.o = m.o → HoonMap.get s.sofp e.o = none) →
    FamG s first.laz → GFree s second ∧ PendFam s second → FamG s' nex.laz ∧ FamFr s s'

/-! ## With no soft call open there is no family (the laws at `mono` `&`) -/

theorem FamHome.ofNone {s : GenSf TM} (h : ∀ o, HoonMap.get s.soft o = none) : FamHome s :=
  fun o c hc => by rw [h o] at hc; cases hc

theorem GFree.ofNone {s : GenSf TM} {laz : Lazy LS} (h : ∀ o, HoonMap.get s.soft o = none) : GFree s laz :=
  fun _ _ o c hc => by rw [h o] at hc; cases hc

theorem FamFr.ofNone {sa sb : GenSf TM} (ha : ∀ o, HoonMap.get sa.soft o = none)
    (hb : ∀ o, HoonMap.get sb.soft o = none) : FamFr sa sb :=
  ⟨fun o c' _ hc => (by rw [hb o] at hc; cases hc), fun o c _ hc => (by rw [ha o] at hc; cases hc)⟩

theorem FamG.ofNone {s : GenSf TM} {laz : Lazy LS} (h : ∀ o, HoonMap.get s.soft o = none)
    (hl : ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none) : FamG s laz :=
  ⟨FamHome.ofNone h, GFree.ofNone h, fun e he p hp => (by rw [hl e he] at hp; cases hp)⟩

/-- **A step between two states with no soft call open** is a step of the families, toward a need with no
entry at a soft label. -/
theorem FamP.ofNone {sa sb : GenSf TM} {laz nex : Lazy LS} (ha : ∀ o, HoonMap.get sa.soft o = none)
    (hb : ∀ o, HoonMap.get sb.soft o = none) (hl : ∀ e ∈ nex.ents, HoonMap.get sb.sofp e.o = none) :
    FamP sa sb laz nex := fun _ => ⟨FamG.ofNone hb hl, FamFr.ofNone ha hb⟩

/-- (GOAL-FREE) and (PEND-FAM) of the sure part alone. -/
theorem FamG.sure {s : GenSf TM} {laz : Lazy LS} (h : FamG s laz) : FamG s (ofSure laz.sure) :=
  ⟨h.1, fun x hx => h.2.1 x (hx.elim Or.inl (fun ⟨_, he, _⟩ => (by cases he))), fun _ he => (by cases he)⟩

/-- A step toward the sure part of a need is a step toward the need. -/
theorem FamP.ofSure {sa sb : GenSf TM} {laz nex : Lazy LS} (h : FamP sa sb (ofSure laz.sure) nex) :
    FamP sa sb laz nex := fun hG => h hG.sure

/-- **What a case with two parts owes for the step in front of its parts** (the split of the goal's need, the
blocks of a call): the step of the families from the goal `laz` to the goal `lq` of the first part, and the
registers of the sure goal `surP` of the second part in no family. -/
def FamX (s1 s3 : GenSf TM) (laz lq : Lazy LS) (surP : Sure LS) : Prop :=
  FamG s1 laz → (FamG s3 lq ∧ FamFr s1 s3) ∧ ∀ r ∈ flattenNeed surP.ned, NoFam s3 r

/-- The same when the goal of the second part is a need with entries (the need of the subject of a soft call):
(GOAL-FREE) and (PEND-FAM) of it behind the step. -/
def FamXL (s1 s3 : GenSf TM) (laz lq lazP : Lazy LS) : Prop :=
  FamG s1 laz → (FamG s3 lq ∧ FamFr s1 s3) ∧ GFree s3 lazP ∧ PendFam s3 lazP

/-- With no soft call open before and behind the step in front of the two parts, there is nothing to show. -/
theorem FamX.ofNone {s1 s3 : GenSf TM} {laz lq : Lazy LS} {surP : Sure LS}
    (h1 : ∀ o, HoonMap.get s1.soft o = none) (h3 : ∀ o, HoonMap.get s3.soft o = none)
    (hl : ∀ e ∈ lq.ents, HoonMap.get s3.sofp e.o = none) : FamX s1 s3 laz lq surP := fun _ =>
  ⟨⟨FamG.ofNone h3 hl, FamFr.ofNone h1 h3⟩, fun r _ o c hc => (by rw [h3 o] at hc; cases hc)⟩

end Formalization.SkaModel.RunSpec
