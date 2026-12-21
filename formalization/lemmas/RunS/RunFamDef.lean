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

No law carries `FamP` yet: the pass over the posts is the next step (RESUME block FABLE-35). -/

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

end Formalization.SkaModel.RunSpec
