import lemmas.RunS.RunLaw
import lemmas.RunS.RunShapeDef
import lemmas.RunS.RunEntDef
import lemmas.RunS.RunFamLeaf
import lemmas.RunS.RunNamesLeaf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) in the form the induction over `+run` needs, for goals WITH a need (track RN1, 2026-12-10)

The statement for a goal `[%next laz then]`.  The equation is `eqRUNA` of `lemmas/Run/LawRun.lean`, unchanged.
What differs from `RunLawGA` of `RunLawA.lean` (goals without a need):

* `GoalN`: what a call of `$` may assume of the need of its goal.  The target is a block without parameters,
  jumped to without arguments.  The blocks of the entries exist.  The registers are below `re-gen`, none is named
  twice, none is a proxy (a key of `cond`).
* `PostN`: what the call hands back.  The frame is weaker than for a goal without a need: **the call may put ops
  in front of the blocks of the entries of the goal's need** (`+add-ops` of `+mede`, `+kern`, `+copy`), so only
  the other blocks below the old `bo-gen` keep their open code (`frame`); every old block stays, with its
  parameters (`keep`).  `then.nex` is a new block or the goal's target.  The entries of the need handed back are
  at new blocks or at blocks of entries of the goal's need; its registers are new or the goal's, none twice, none
  a proxy.  A new proxy is a new register; its tag ends in the region of the call or is the tag of the block of
  an entry of the goal's need (`+proxy`, line 5124, takes the tag of the lazy block it is made for).
* `RunEqNA`: (RUN) at one call.  The world is old for the goal's need and the riders, and the goal's need is apart
  from the riders in registers, as the riders are from each other (`RidersApart ((laz, _) :: rs)`).
* `RunLawNGA`: at every call of a run toward a goal with a need.  A call closes no soft call, with no premise.
  `PostN` and `RunEqNA` hold from a well formed state (`StOK`, `GoalN`, and the static part `StatPre` of
  `RunLawA.lean`) when no soft call is open in the final state: with one open, `+crash-need` writes
  into the head block of the soft call (Hoon line 5989), which the frame does not allow, and the executed frame
  check fails exactly there (report, section 3.4).

All clauses of `GoalN` and `PostN` were executed on the corpus at every call of `$` toward a `%next` goal before
they were stated (report, section 3.4).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- Clause 1 of (LABEL): no other request is at a soft label that an entry of the need is at. -/
def LabApart (s : GenSf TM) (laz : Lazy LS) (others : List Req) : Prop :=
  ∀ q ∈ entries (A 0) laz whole, (HoonMap.get s.sofp q.o).isSome = true → ∀ e ∈ others, e.o ≠ q.o

/-- **(PIECE)** (SPEC-SOFT section 4): the live soft entries of a call and its recorded requests hold disjoint
pieces of the callee's need.  For every entry of the need at a soft label, with the open call `c` that the label
names: the need of the entry holds no `%lax` part (a callee's need is a function shape, which holds none), and
no register of it is in the need of a recorded request of the call.  (That no register is in the needs of two
live entries is `GoalN.nodup` and `RidersApart`.  That a label is one entry of one need is `LabApart`, clause 1
of (LABEL).)

Until 2026-12-16 17:53 there was a clause (b) between the two: every register of the entry's need is a register
of the callee's need.  It is false of the halves that `+soft-split` and `+soft-into` make of a register (finding
F-H, SPEC-CASES-2026-12-16 section 7.5), and under repair (A), `fillOwn` giving a noun to every register of a
cut, no law reads it: the clause is gone from the class.  (PIECE) (b) of the spec, "a register of the callee's
need, or an operand of a `con` that a soft arm put into the block of the bond", is about the block of the bond,
which a class of entries does not see (`EntClass.mono`); it is executed (harness H16, rows `piece*`), and it is
what (SOFT-EMIT) will need, not (RUN-S). -/
def SoftPiece (s : GenSf TM) (laz : Lazy LS) : Prop :=
  ∀ q ∈ entries (A 0) laz whole, ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    noLax q.sur.ned = true ∧ ∀ x ∈ c.req, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed x.2.1

/-! ## Classes of needs, entry by entry

Since 2026-12-16 a law concludes of the need that it hands back what it assumes of the need of its goal: the
class `G` of `RunLawGA` and `RunLawNGA`.  The classes in use are given entry by entry (`Ents E`), by a predicate
that holds of every entry at a block and that looks at an entry at a soft label only through its label and the
record of its call (`EntClass`). -/

/-- The class of the needs whose every entry meets `E`. -/
def Ents (E : GenSf TM → Req → Prop) (s : GenSf TM) (laz : Lazy LS) : Prop :=
  ∀ q ∈ entries (A 0) laz whole, E s q

/-- (PIECE) of one entry. -/
def PieceQ (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    noLax q.sur.ned = true ∧ ∀ x ∈ c.req, ∀ r ∈ flattenNeed q.sur.ned, r ∉ flattenNeed x.2.1

theorem softPiece_iff (s : GenSf TM) (laz : Lazy LS) : SoftPiece s laz ↔ Ents PieceQ s laz := Iff.rfl

/-- The record of the soft call of one entry against `env`: the need in the record of a call (kind 0 or 1) is
the need of its callee in `env`.  This is what ties an open call to the premise `OracleBlind` of the oracle,
which speaks of `env` alone.  (A deferred `%mean`, kind 2, calls nothing: after a failed try its subject is
pushed as the trap.) -/
def EnvQ (need : Bell → Option NeedOrd) (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    c.kin ≠ 2 → need c.b = some (needToOrd c.ned)

/-- (PIECE), and the record of its call against `env`: the class of the round of 2026-12-16 as it was before
the thirty-third run. -/
def PieceE0 (need : Bell → Option NeedOrd) (s : GenSf TM) (q : Req) : Prop := PieceQ s q ∧ EnvQ need s q

/-- **(ENT-SHAPE) of one entry** (thirty-third run, 2026-12-21): at a soft label, the need of the entry is of
(ENT-SHAPE) (`ShapeE` of `RunShapeDef.lean`) at the part of its label, against the need in the record of its
call.  Executed: harness H64, rows `uGEntShape`, `uNEntShape`; H65, rows `uGEntShapeL`, `uNEntShapeL`. -/
def ShapeQ (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    ShapeE c.ned p.node q.sur.ned p.pre

/-- The three clauses of one entry at a soft label against the need of its callee (`EntR` of `RunEntDef.lean`:
(ENT-SHAPE), (ENT-REG), (ENT-PATH) with (ENT-OFF)) and "its need holds no `%lax`": what a gate of a soft call
needs of the entries it walks, for the record to be of the shape (`WkS.rsh`, `WkM.rsh`) and for (BOND-POS)
(`WkM.bondPos`, `LerfPost.bondPos`).  Until the thirty-fourth run it said (ENT-SHAPE) only. -/
def ShQ (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    EntR c.ned p.node q.sur.ned p.pre ∧ noLax q.sur.ned = true

/-- (ENT-SHAPE) and "no `%lax`" of an entry of `ShQ`. -/
theorem ShQ.sh {s : GenSf TM} {q : Req} (h : ShQ s q) :
    ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
      ShapeE c.ned p.node q.sur.ned p.pre ∧ noLax q.sur.ned = true :=
  fun p hp c hc => ⟨(h p hp c hc).1.shape, (h p hp c hc).2⟩

/-- **The three clauses of one entry against the need of its callee** (thirty-fourth run, 2026-12-21): at a
soft label, the need of the entry meets `EntR` (`RunEntDef.lean`: (ENT-SHAPE), (ENT-REG), (ENT-PATH) with
(ENT-OFF)) at the part of its label, against the need in the record of its call.  Executed: harness H70, rows
`uGEntRegsE`, `uGEntPathE` and the `uN` ones; H64 for the shape. -/
def EntQ (s : GenSf TM) (q : Req) : Prop :=
  ∀ p, HoonMap.get s.sofp q.o = some p → ∀ c, HoonMap.get s.soft p.o = some c →
    EntR c.ned p.node q.sur.ned p.pre

theorem EntQ.shapeQ {s : GenSf TM} {q : Req} (h : EntQ s q) : ShapeQ s q := fun p hp c hc => (h p hp c hc).shape

/-- **The class of the round**, of one entry: (PIECE), the record of its call against `env`, and the three
clauses of an entry at a soft label against the need of its callee (`EntQ`: (ENT-SHAPE) since the thirty-third
run, (ENT-REG) and (ENT-PATH) with (ENT-OFF) since the thirty-fourth, 2026-12-21). -/
def PieceE (need : Bell → Option NeedOrd) (s : GenSf TM) (q : Req) : Prop := PieceE0 need s q ∧ EntQ s q

/-- The entry is at no soft label. -/
def NoSoftQ (s : GenSf TM) (q : Req) : Prop := HoonMap.get s.sofp q.o = none

/-- A predicate of entries that makes a class of needs: it holds of an entry at a block, and of an entry at a
soft label it depends only on the label and on the record of the call that the label names.  `relab` (since
2026-12-16, for `+soft-from`): an entry that gets another label which names the same call, and a need with the
same registers and no `%lax` part more, stays in the class.  Since the thirty-third run (2026-12-21) the rules
`relab` and `part` take besides that the step hands the clauses of the entry on; since the thirty-fourth run it
is stated on `EntR` (`RunEntDef.lean`: (ENT-SHAPE), (ENT-REG), (ENT-PATH) with (ENT-OFF)) and against the need in
the record of the call alone: the new entry meets `EntR` against that need when the old one does. -/
structure EntClass0 (E : GenSf TM → Req → Prop) : Prop where
  blk : ∀ s q, HoonMap.get s.sofp q.o = none → E s q
  mono : ∀ s s' q, E s q → HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o →
    (∀ p, HoonMap.get s.sofp q.o = some p → HoonMap.get s'.soft p.o = HoonMap.get s.soft p.o) → E s' q
  relab : ∀ s s' q q' p p', E s q → HoonMap.get s.sofp q.o = some p → HoonMap.get s'.sofp q'.o = some p' →
    p'.o = p.o → HoonMap.get s'.soft p.o = HoonMap.get s.soft p.o → noLax q'.sur.ned = noLax q.sur.ned →
    flattenNeed q'.sur.ned = flattenNeed q.sur.ned →
    (∀ c, HoonMap.get s.soft p.o = some c → EntR c.ned p.node q.sur.ned p.pre →
      EntR c.ned p'.node q'.sur.ned p'.pre) → E s' q'
  /-- `part` (since 2026-12-16, for the pieces that `+soft-split` and `+soft-into` make of an entry at a soft
  label): an entry at another label of the same call, with the same record, with no `%lax` part, stays in the
  class when every register of it that a recorded request of the call names is a register of the old entry -/
  part : ∀ s s' q q' p p', E s q → HoonMap.get s.sofp q.o = some p → HoonMap.get s'.sofp q'.o = some p' →
    p'.o = p.o → HoonMap.get s'.soft p.o = HoonMap.get s.soft p.o → noLax q'.sur.ned = true →
    (∀ c, HoonMap.get s.soft p.o = some c → ∀ x ∈ c.req, ∀ r ∈ flattenNeed q'.sur.ned, r ∈ flattenNeed x.2.1 →
      r ∈ flattenNeed q.sur.ned) →
    (∀ c, HoonMap.get s.soft p.o = some c → EntR c.ned p.node q.sur.ned p.pre →
      EntR c.ned p'.node q'.sur.ned p'.pre) → E s' q'
  /-- `grow` (since 2026-12-16 23:30, for the clause of SPEC-CASES 7.4 (b)): an entry stays in the class when the
  record of its call keeps its bell, need and kind and gains only requests that name no register of the entry -/
  grow : ∀ s s' q, E s q → HoonMap.get s'.sofp q.o = HoonMap.get s.sofp q.o →
    (∀ p, HoonMap.get s.sofp q.o = some p → ∀ c', HoonMap.get s'.soft p.o = some c' →
      ∃ c, HoonMap.get s.soft p.o = some c ∧ c'.b = c.b ∧ c'.ned = c.ned ∧ c'.kin = c.kin ∧
        ∀ x ∈ c'.req, x ∈ c.req ∨ ∀ r ∈ flattenNeed x.2.1, r ∉ flattenNeed q.sur.ned) → E s' q

/-- **A class of entries** (`EntClass0`) whose entries at soft labels are of (ENT-SHAPE) and hold no `%lax`
(since the thirty-third run, 2026-12-21: what the gates that record a request need of the entries they walk).
The laws of `+run` are stated for these. -/
structure EntClass (E : GenSf TM → Req → Prop) : Prop extends EntClass0 E where
  sh : ∀ s q, E s q → ShQ s q

theorem EntClass.noSoft : EntClass NoSoftQ :=
  ⟨⟨fun _ _ h => h, fun _ _ _ h e _ => (by unfold NoSoftQ at *; rw [e]; exact h),
    fun s _ q _ p _ h hp _ _ _ _ _ _ => (by unfold NoSoftQ at h; rw [h] at hp; cases hp),
    fun s _ q _ p _ h hp _ _ _ _ _ _ => (by unfold NoSoftQ at h; rw [h] at hp; cases hp),
    fun _ _ _ h e _ => (by unfold NoSoftQ at *; rw [e]; exact h)⟩,
    fun s q h p hp => (by unfold NoSoftQ at h; rw [h] at hp; cases hp)⟩

theorem EntClass0.piece0 (need : Bell → Option NeedOrd) : EntClass0 (PieceE0 need) := by
  refine ⟨fun s q h => ?_, fun s s' q h e hs => ?_, fun s s' q q' p p' h hp hp' hpo hso hnl hfl _ => ?_,
    fun s s' q q' p p' h hp hp' hpo hso hnl hreg _ => ?_, fun s s' q h e hg => ?_⟩
  · constructor
    · intro p hp; rw [h] at hp; cases hp
    · intro p hp; rw [h] at hp; cases hp
  · constructor
    · intro p hp c hc
      rw [e] at hp; rw [hs p hp] at hc
      exact h.1 p hp c hc
    · intro p hp c hc
      rw [e] at hp; rw [hs p hp] at hc
      exact h.2 p hp c hc
  · constructor
    · intro p0 hp0 c hc
      rw [hp'] at hp0; cases hp0
      rw [hpo, hso] at hc
      have := h.1 p hp c hc
      rw [hnl, hfl]; exact this
    · intro p0 hp0 c hc
      rw [hp'] at hp0; cases hp0
      rw [hpo, hso] at hc
      exact h.2 p hp c hc
  · constructor
    · intro p0 hp0 c hc
      rw [hp'] at hp0; cases hp0
      rw [hpo, hso] at hc
      obtain ⟨_, a2⟩ := h.1 p hp c hc
      exact ⟨hnl, fun x hx r hr hr' => a2 x hx r (hreg c hc x hx r hr hr') hr'⟩
    · intro p0 hp0 c hc
      rw [hp'] at hp0; cases hp0
      rw [hpo, hso] at hc
      exact h.2 p hp c hc
  · constructor
    · intro p hp c' hc'
      rw [e] at hp
      obtain ⟨c, hc, _, _, _, r1⟩ := hg p hp c' hc'
      obtain ⟨a1, a2⟩ := h.1 p hp c hc
      refine ⟨a1, fun x hx r hr hr' => ?_⟩
      rcases r1 x hx with h1 | h1
      · exact a2 x h1 r hr hr'
      · exact h1 r hr' hr
    · intro p hp c' hc' hk
      rw [e] at hp
      obtain ⟨c, hc, b1, n1, k1, _⟩ := hg p hp c' hc'
      rw [b1, n1]
      exact h.2 p hp c hc (by rw [← k1]; exact hk)

/-- **The three clauses make a class**: they read only the label and the need in the record of the call. -/
theorem EntClass0.ent : EntClass0 EntQ := by
  refine ⟨fun s q h p hp => ?_, fun s s' q h e hs p hp c hc => ?_,
    fun s s' q q' p p' h hp hp' hpo hso _ _ hT p0 hp0 c hc => ?_,
    fun s s' q q' p p' h hp hp' hpo hso _ _ hT p0 hp0 c hc => ?_, fun s s' q h e hg p hp c' hc' => ?_⟩
  · rw [h] at hp; cases hp
  · rw [e] at hp; rw [hs p hp] at hc; exact h p hp c hc
  · rw [hp'] at hp0; cases hp0
    rw [hpo, hso] at hc
    exact hT c hc (h p hp c hc)
  · rw [hp'] at hp0; cases hp0
    rw [hpo, hso] at hc
    exact hT c hc (h p hp c hc)
  · rw [e] at hp
    obtain ⟨c, hc, _, n1, _, _⟩ := hg p hp c' hc'
    rw [n1]; exact h p hp c hc

/-- The conjunction of two classes of entries is a class. -/
theorem EntClass0.and {E F : GenSf TM → Req → Prop} (hE : EntClass0 E) (hF : EntClass0 F) :
    EntClass0 (fun s q => E s q ∧ F s q) :=
  ⟨fun s q h => ⟨hE.blk s q h, hF.blk s q h⟩,
    fun s s' q h e hs => ⟨hE.mono s s' q h.1 e hs, hF.mono s s' q h.2 e hs⟩,
    fun s s' q q' p p' h a b c d e f g =>
      ⟨hE.relab s s' q q' p p' h.1 a b c d e f g, hF.relab s s' q q' p p' h.2 a b c d e f g⟩,
    fun s s' q q' p p' h a b c d e f g =>
      ⟨hE.part s s' q q' p p' h.1 a b c d e f g, hF.part s s' q q' p p' h.2 a b c d e f g⟩,
    fun s s' q h e hg => ⟨hE.grow s s' q h.1 e hg, hF.grow s s' q h.2 e hg⟩⟩

/-- **The class of the round is a class**: the closure rules of (PIECE) and of the record against `env`
(`EntClass0.piece0`), those of the three clauses of an entry (`EntClass0.ent`), and the shape with "no `%lax`". -/
theorem EntClass.piece (need : Bell → Option NeedOrd) : EntClass (PieceE need) :=
  ⟨(EntClass0.piece0 need).and EntClass0.ent,
    fun _ _ h p hp c hc => ⟨h.2 p hp c hc, (h.1.1 p hp c hc).1⟩⟩

/-- A need without entries is in every class. -/
theorem Ents.ofSure (E : GenSf TM → Req → Prop) (s : GenSf TM) (sur : Sure LS) : Ents E s (ofSure sur) :=
  fun q hq => by cases hq

theorem Ents.piece {need : Bell → Option NeedOrd} {s : GenSf TM} {laz : Lazy LS} (h : Ents (PieceE need) s laz) :
    SoftPiece s laz := fun q hq => (h q hq).1.1

/-- What a call of `$` toward `[%next laz th]` may assume of the goal in the state `s`. -/
structure GoalN (s : GenSf TM) (laz : Lazy LS) (th : Jmp) : Prop where
  /-- the target is a block without parameters, jumped to without arguments -/
  th_args : th.args = []
  th_blk : ∃ b, HoonMap.get (unpM s.g) th.there = some b ∧ b.par = []
  /-- the target is no block of a bond -/
  th_soft : HoonMap.get s.soft th.there = none
  /-- every entry is at a block that is no block of a bond, or at a soft label -/
  ent : ∀ q ∈ entries (A 0) laz whole, EntAt s q.o
  /-- the registers are below `re-gen`, none is named twice, none is a proxy -/
  regs : ∀ r ∈ lazyRegs laz, r < s.g.re
  nodup : (lazyRegs laz).Nodup
  ncond : ∀ r ∈ lazyRegs laz, HoonMap.get s.g.cond r = none
  /-- (ONCE), since 2026-12-17 (finding F-M): nothing of the state writes a register of the need.  Executed:
  harness H28, row `nOnceGW`. -/
  once : Once s laz
  /-- (OWN), since 2026-12-20 (Fable 5.2, thirtieth run): no entry of the need is at `last` or `plain` of an
  open soft call, nor is the target when the sure part holds a `%lax`.  Executed: harness H53, rows `sGoalTOwn`,
  `sGoalEOwn`. -/
  own : OwnG s laz th
  /-- (CEL-G), since 2026-12-23 (Fable 5.2, run 46; `CelG`, `RunMonoC.lean`; the text (G) of the mono `&` `cel`):
  the block of the target and the block of every entry of the need are guarded in their own bodies (every
  `%hed` / `%tal` behind a `%cel` of its register): the call puts ops in front of them and emits jumps to the
  target.  Executed: harness H89, rows `GoalThCel`, `GoalEntCel`. -/
  cel : CelG s laz th

theorem NeedFam.mono {s s' : GenSf TM} {laz : Lazy LS} (h : NeedFam s laz) (hre : s.g.re ≤ s'.g.re)
    (hcond : s'.g.cond = s.g.cond) (hbo : s.g.bo ≤ s'.g.bo) (hso : s'.soft = s.soft) (hsp : s'.sofp = s.sofp) :
    NeedFam s' laz :=
  ⟨fun y hy => ⟨Nat.lt_of_lt_of_le (h.reg y hy).1 hre, by rw [hcond]; exact (h.reg y hy).2⟩, h.nodup, h.keys,
    fun e he => ⟨fun hp => Nat.lt_of_lt_of_le ((h.ent e he).1 (by rw [← hsp]; exact hp)) hbo,
      fun x c hc => (h.ent e he).2.1 x c (by rw [← hso]; exact hc), by rw [hso]; exact (h.ent e he).2.2⟩⟩

/-- **What a walk asks of the need of a goal**, from the goal and (TAG). -/
theorem GoalN.needFam {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) (hok : StOK s)
    (hkeys : KeysOK laz) : NeedFam s laz := by
  have hq : ∀ e ∈ laz.ents, (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole :=
    fun e he => List.mem_map.2 ⟨e, he, rfl⟩
  exact ⟨fun y hy => ⟨hG.regs y hy, hG.ncond y hy⟩, hG.nodup, hkeys,
    fun e he => ⟨fun _ => EntAt.lt hok (hG.ent _ (hq e he)),
      hG.own.ent _ (hq e he), EntAt.soft_none hok (hG.ent _ (hq e he))⟩⟩

/-- **What the gate of a walk asks of an entry of a goal's need at a block**, from (GOAL-FREE) (thirty-eighth
run, the pass of (HOME)). -/
theorem GoalN.entPre {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) (hok : StOK s)
    (hGF : GFree s laz) {e : LazyEnt LS} (he : e ∈ laz.ents) (hp : HoonMap.get s.sofp e.o = none) :
    EntPre s e.o e.sure := by
  have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := List.mem_map.2 ⟨e, he, rfl⟩
  have hb : e.o < s.g.bo := by
    rcases hG.ent _ hq with ⟨hb, _⟩ | hl
    · have hb' : (HoonMap.get (unpM s.g) e.o).isSome = true := hb
      rw [isSome_unpM] at hb'
      cases hb0 : HoonMap.get s.g.blocks e.o with
      | none => rw [hb0] at hb'; cases hb'
      | some b' => exact (hok.lab _ b' hb0).1
    · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
      rw [hp] at hl'; cases hl'
  exact ⟨hb, Own.noHome (hG.own.ent _ hq) (EntAt.soft_none hok (hG.ent _ hq)),
    fun y hy => ⟨hG.regs y (mem_lazyRegs.2 (Or.inr ⟨_, hq, hy⟩)), hG.ncond y (mem_lazyRegs.2 (Or.inr ⟨_, hq, hy⟩)),
      hGF y (Or.inr ⟨e, he, hp, hy⟩)⟩, lazyRegs_nodup_ent hG.nodup he⟩

/-- **What the gate of a walk asks of an entry of a goal's need at a block, without the families** (for
(QUIET)). -/
theorem GoalN.entPre0 {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) (hok : StOK s)
    {e : LazyEnt LS} (he : e ∈ laz.ents) (hp : HoonMap.get s.sofp e.o = none) : EntPre0 s e.o e.sure := by
  have hq : (⟨e.o, e.sure, A 0, whole⟩ : Req) ∈ entries (A 0) laz whole := List.mem_map.2 ⟨e, he, rfl⟩
  have hb : e.o < s.g.bo := by
    rcases hG.ent _ hq with ⟨hb, _⟩ | hl
    · have hb' : (HoonMap.get (unpM s.g) e.o).isSome = true := hb
      rw [isSome_unpM] at hb'
      cases hb0 : HoonMap.get s.g.blocks e.o with
      | none => rw [hb0] at hb'; cases hb'
      | some b' => exact (hok.lab _ b' hb0).1
    · have hl' : (HoonMap.get s.sofp e.o).isSome = true := hl
      rw [hp] at hl'; cases hl'
  exact ⟨hb, Own.noHome (hG.own.ent _ hq) (EntAt.soft_none hok (hG.ent _ hq)),
    fun y hy => ⟨hG.regs y (mem_lazyRegs.2 (Or.inr ⟨_, hq, hy⟩)), hG.ncond y (mem_lazyRegs.2 (Or.inr ⟨_, hq, hy⟩))⟩,
    lazyRegs_nodup_ent hG.nodup he⟩

/-- The registers of the sure part of a goal's need are registers that a gate may read. -/
theorem GoalN.sureReg {s : GenSf TM} {laz : Lazy LS} {th : Jmp} (hG : GoalN s laz th) (hGF : GFree s laz) :
    ∀ y ∈ flattenNeed laz.sure.ned, RegOK s y := fun y hy =>
  ⟨hG.regs y (mem_lazyRegs.2 (Or.inl hy)), hG.ncond y (mem_lazyRegs.2 (Or.inl hy)), hGF y (Or.inl hy)⟩

/-- **A need in flight across a call toward a goal without a need**: its entries are at old labels and its
registers are old. -/
theorem Post.fly {s1 s2 : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post s1 s2 goal region nex) {l : Lazy LS} (hF : FamFr s1 s2) (hH : FamHome s2)
    (h : GFree s1 l ∧ PendFam s1 l) (hreg : ∀ x ∈ lazyRegs l, x < s1.g.re)
    (hent : ∀ e ∈ l.ents, e.o < s1.g.bo) : FamG s2 l :=
  FamG.fly hF hH h hreg (fun e he => P.sofp_old _ (hent e he))

/-- The target of a goal is a block, so below `bo-gen`. -/
theorem GoalN.th_lt {s : GenSf TM} (hok : StOK s) {laz : Lazy LS} {th : Jmp} (G : GoalN s laz th) :
    th.there < s.g.bo := by
  obtain ⟨b, hb, _⟩ := G.th_blk
  have h : (HoonMap.get (unpM s.g) th.there).isSome = true := by rw [hb]; rfl
  rw [isSome_unpM] at h
  cases hb' : HoonMap.get s.g.blocks th.there with
  | none => rw [hb'] at h; cases h
  | some b' => exact (hok.lab _ b' hb').1

/-- (OWN) of what a step toward `[%next laz th]` hands back when it opens no call: the entries of the need
handed back are new or entries of the goal's need, `then.nex` is new or the goal's target, and the sure part
has a `%lax` only if the goal's has one (three clauses of `PostN0`). -/
theorem GoalN.ownP {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS} (hok : StOK sa)
    (G : GoalN sa laz th) (hA : OwnAll sa sb) (hnew : sa.g.bo ≤ nex.th.there ∨ nex.th.there = th.there)
    (hlax : nex.th.there < sa.g.bo → noLax laz.sure.ned = true → noLax nex.laz.sure.ned = true)
    (hent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) laz whole, e.o = q.o) :
    OwnP sa sb nex :=
  OwnP.ofAllN hok hA G.own (G.th_lt hok) hnew hlax hent

/-- **The clause of SPEC-CASES 7.4 (b)** (executed: harness H19, row `nReqs`): from the state `sa` to `sb`, every
old soft call that is open in `sb` was open in `sa` with the same bell, need, kind, head, `aux` and `out` (the
two last since 2026-12-21, run 34, for `RecFr` and `EJ` of (EPI-DOM)), and every recorded request
of it in `sb` is a recorded request of it in `sa`, or names only registers that are new (`re-gen` of `sa` or
above) or registers of `R`.  In `PostN`, `R` are the registers of the goal's need: a rider, whose registers are
old and apart from the goal's, keeps (PIECE) under the run. -/
def ReqOld (sa sb : GenSf TM) (R : List Nat) : Prop :=
  ∀ o, o < sa.g.bo → ∀ c', HoonMap.get sb.soft o = some c' → ∃ c, HoonMap.get sa.soft o = some c ∧
    c'.b = c.b ∧ c'.ned = c.ned ∧ c'.kin = c.kin ∧ c'.head = c.head ∧ c'.aux = c.aux ∧ c'.out = c.out ∧
    ∀ x ∈ c'.req, x ∈ c.req ∨ ∀ r ∈ flattenNeed x.2.1, sa.g.re ≤ r ∨ r ∈ R

/-- No old soft call changes. -/
theorem ReqOld.of_eq {sa sb : GenSf TM} {R : List Nat}
    (h : ∀ o, o < sa.g.bo → HoonMap.get sb.soft o = HoonMap.get sa.soft o) : ReqOld sa sb R :=
  fun o ho c' hc' => ⟨c', by rw [← h o ho]; exact hc', rfl, rfl, rfl, rfl, rfl, rfl, fun x hx => Or.inl hx⟩

/-- The frame of the records of the old calls, with no call opened, keeps the callee, the need and the kind of
every open call (`RecK`, what a premise `pre` of the laws is kept under). -/
theorem RecK.of_reqOld {sa sb : GenSf TM} {R : List Nat} (hs : SoftTop sa)
    (hk : ∀ o, HoonMap.get sa.soft o = none → HoonMap.get sb.soft o = none) (h : ReqOld sa sb R) : RecK sa sb := by
  intro o c' hc'
  rcases Nat.lt_or_ge o sa.g.bo with ho | ho
  · obtain ⟨c, hc, hb, hn, hkk, _⟩ := h o ho c' hc'
    exact ⟨c, hc, hb, hn, hkk⟩
  · rw [hk o (hs o ho)] at hc'; cases hc'

theorem ReqOld.trans {sa sm sb : GenSf TM} {R1 R2 R : List Nat} (h1 : ReqOld sa sm R1) (h2 : ReqOld sm sb R2)
    (hbo : sa.g.bo ≤ sm.g.bo) (hre : sa.g.re ≤ sm.g.re)
    (hR1 : ∀ r ∈ R1, sa.g.re ≤ r ∨ r ∈ R) (hR2 : ∀ r ∈ R2, sa.g.re ≤ r ∨ r ∈ R) : ReqOld sa sb R := by
  intro o ho c'' hc''
  obtain ⟨c', hc', b2, n2, k2, d2, a2, o2, r2⟩ := h2 o (by omega) c'' hc''
  obtain ⟨c, hc, b1, n1, k1, d1, a1, o1, r1⟩ := h1 o ho c' hc'
  refine ⟨c, hc, b2.trans b1, n2.trans n1, k2.trans k1, d2.trans d1, a2.trans a1, o2.trans o1, fun x hx => ?_⟩
  rcases r2 x hx with h | h
  · rcases r1 x h with h' | h'
    · exact Or.inl h'
    · exact Or.inr (fun r hr => (h' r hr).elim Or.inl (hR1 r))
  · exact Or.inr (fun r hr => (h r hr).elim (fun h3 => Or.inl (by omega)) (hR2 r))

/-- From an earlier base state with the same soft calls. -/
theorem ReqOld.base {sa sa' sb : GenSf TM} {R : List Nat} (h : ReqOld sa' sb R) (hbo : sa.g.bo ≤ sa'.g.bo)
    (hre : sa.g.re ≤ sa'.g.re) (hs : sa'.soft = sa.soft) : ReqOld sa sb R := by
  intro o ho c' hc'
  obtain ⟨c, hc, b1, n1, k1, d1, a1, o1, r1⟩ := h o (by omega) c' hc'
  exact ⟨c, by rw [← hs]; exact hc, b1, n1, k1, d1, a1, o1,
    fun x hx => (r1 x hx).imp id (fun h' r hr => (h' r hr).imp (fun h3 => by omega) id)⟩

theorem ReqOld.mono {sa sb : GenSf TM} {R R' : List Nat} (h : ReqOld sa sb R)
    (hR : ∀ r ∈ R, sa.g.re ≤ r ∨ r ∈ R') : ReqOld sa sb R' := by
  intro o ho c' hc'
  obtain ⟨c, hc, b1, n1, k1, d1, a1, o1, r1⟩ := h o ho c' hc'
  exact ⟨c, hc, b1, n1, k1, d1, a1, o1, fun x hx => (r1 x hx).imp id (fun h' r hr => (h' r hr).elim Or.inl (hR r))⟩

/-- (FRONT) of a block that is the same in the open code. -/
theorem front_of_eq {ga gb : Gen TM} {o : Nat} {b : Blob}
    (h : HoonMap.get (unpM gb) o = HoonMap.get (unpM ga) o) (hb : HoonMap.get (unpM ga) o = some b) :
    ∃ K, HoonMap.get (unpM gb) o = some ⟨b.par, K ++ b.body, b.fin⟩ := ⟨[], by rw [h, hb]; rfl⟩

/-- (FRONT) twice. -/
theorem front_trans {g1 gb : Gen TM} {o : Nat} {b : Blob} {K1 : List Pole}
    (h1 : HoonMap.get (unpM g1) o = some ⟨b.par, K1 ++ b.body, b.fin⟩)
    (h2 : ∃ K, HoonMap.get (unpM gb) o = some ⟨b.par, K ++ (K1 ++ b.body), b.fin⟩) :
    ∃ K, HoonMap.get (unpM gb) o = some ⟨b.par, K ++ b.body, b.fin⟩ := by
  obtain ⟨K2, h2⟩ := h2
  exact ⟨K2 ++ K1, by rw [h2, List.append_assoc]⟩

/-- **(ENT-REG-OLD)** (since 2026-12-23, track V's finding F1; the field `entReg` of `PostN0`, word for word): a
register of an entry of the need `nl` at a block below `bo-gen` of `sa` is at or above `re-gen` of `sa`, or a
register of the entry of `laz` at that block. -/
def EntReg (sa : GenSf TM) (laz nl : Lazy LS) : Prop :=
  ∀ q ∈ nl.ents, q.o < sa.g.bo → ∀ r ∈ flattenNeed q.sure.ned,
    sa.g.re ≤ r ∨ ∃ e ∈ laz.ents, e.o = q.o ∧ r ∈ flattenNeed e.sure.ned

/-- The need handed back has no entry. -/
theorem EntReg.nil (sa : GenSf TM) (laz : Lazy LS) {nl : Lazy LS} (h : nl.ents = []) : EntReg sa laz nl :=
  fun q hq => by rw [h] at hq; cases hq

/-- A need without entries. -/
theorem EntReg.ofSure (sa : GenSf TM) (laz : Lazy LS) (sur : Sure LS) : EntReg sa laz (ofSure sur) :=
  fun q hq => by cases hq

/-- The entries of the need handed back are at new blocks. -/
theorem EntReg.new {sa : GenSf TM} (laz : Lazy LS) {nl : Lazy LS} (h : ∀ q ∈ nl.ents, sa.g.bo ≤ q.o) :
    EntReg sa laz nl := fun q hq hlt => absurd (h q hq) (Nat.not_le.2 hlt)

/-- The entries of the need handed back are at new blocks, in the words of the clause `ent`. -/
theorem EntReg.ofNew {sa : GenSf TM} (laz : Lazy LS) {nl : Lazy LS}
    (h : ∀ q ∈ entries (A 0) nl whole, sa.g.bo ≤ q.o) : EntReg sa laz nl :=
  fun q hq hlt => absurd (h ⟨q.o, q.sure, A 0, whole⟩ (List.mem_map.2 ⟨q, hq, rfl⟩)) (Nat.not_le.2 hlt)

/-- A call toward a need without entries, behind a step from an earlier base, toward any goal. -/
theorem EntReg.ofSureG {sa sa' : GenSf TM} {sur : Sure LS} {nl : Lazy LS} (laz : Lazy LS)
    (h : EntReg sa' (Lazy.ofSure sur) nl) (hbo : sa.g.bo ≤ sa'.g.bo) (hre : sa.g.re ≤ sa'.g.re) : EntReg sa laz nl :=
  fun q hq hlt r hr => (h q hq (Nat.lt_of_lt_of_le hlt hbo) r hr).elim (fun h1 => Or.inl (Nat.le_trans hre h1))
    (fun ⟨e, he, _⟩ => by cases he)

/-- The need handed back has the goal's entries. -/
theorem EntReg.sub (sa : GenSf TM) {laz nl : Lazy LS} (h : ∀ q ∈ nl.ents, q ∈ laz.ents) : EntReg sa laz nl :=
  fun q hq _ r hr => Or.inr ⟨q, h q hq, rfl, hr⟩

theorem EntReg.refl (sa : GenSf TM) (laz : Lazy LS) : EntReg sa laz laz := EntReg.sub sa fun _ h => h

/-- The entries of the need handed back are at new blocks, or entries of the goal's need with their needs. -/
theorem EntReg.either {sa : GenSf TM} {laz nl : Lazy LS} (h : ∀ q ∈ nl.ents, sa.g.bo ≤ q.o ∨ q ∈ laz.ents) :
    EntReg sa laz nl := fun q hq hlt r hr =>
  (h q hq).elim (fun h1 => absurd h1 (Nat.not_le.2 hlt)) (fun h1 => Or.inr ⟨q, h1, rfl, hr⟩)

/-- **Two calls in a row**: the first from `sa` toward `laz` hands `nq`, the second from `s1` toward `nq` hands
`nl`. -/
theorem EntReg.trans {sa s1 : GenSf TM} {laz nq nl : Lazy LS} (h1 : EntReg sa laz nq) (h2 : EntReg s1 nq nl)
    (hbo : sa.g.bo ≤ s1.g.bo) (hre : sa.g.re ≤ s1.g.re) : EntReg sa laz nl := by
  intro q hq hlt r hr
  rcases h2 q hq (Nat.lt_of_lt_of_le hlt hbo) r hr with h | ⟨e, he, eo, er⟩
  · exact Or.inl (Nat.le_trans hre h)
  · exact h1 e he (by rw [eo]; exact hlt) r er |>.imp id (fun ⟨e', he', eo', er'⟩ => ⟨e', he', eo'.trans eo, er'⟩)

/-- From an earlier base. -/
theorem EntReg.base {sa sa' : GenSf TM} {laz nl : Lazy LS} (h : EntReg sa' laz nl) (hbo : sa.g.bo ≤ sa'.g.bo)
    (hre : sa.g.re ≤ sa'.g.re) : EntReg sa laz nl := fun q hq hlt r hr =>
  (h q hq (Nat.lt_of_lt_of_le hlt hbo) r hr).imp (fun h1 => Nat.le_trans hre h1) id

/-- Toward a goal with more entries. -/
theorem EntReg.wide {sa : GenSf TM} {laz laz' nl : Lazy LS} (h : EntReg sa laz nl)
    (hl : ∀ e ∈ laz.ents, e ∈ laz'.ents) : EntReg sa laz' nl := fun q hq hlt r hr =>
  (h q hq hlt r hr).imp id (fun ⟨e, he, eo, er⟩ => ⟨e, hl e he, eo, er⟩)

/-- What a call of `$` toward `[%next laz th]` hands back, from the state `sa` to `sb` with `nex`: every clause
but (JUMPS).  (Apart since 2026-12-17: the ending shared by the calls of two parts hands these back toward any
need and target, and (JUMPS) toward the targets that the blocks of the call jump to.) -/
structure PostN0 (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (nex : NextL LS)
    (W : Prop := True) : Prop where
  ok : StOK sb
  bo_le : sa.g.bo ≤ sb.g.bo
  re_le : sa.g.re ≤ sb.g.re
  /-- frame: an old block that holds no entry of the goal's need, and is neither the block of the bond nor the
  head of the soft call of an entry of the goal's need, has the same open code; the goal's TARGET is excused
  when the sure part of the goal's need holds a `%lax` (since 2026-12-17, finding F-K: `+collapse-lazy-atom`
  puts the ops of a `%lax` need in front of the target, Hoon lines 6021 and 6029).  Executed: harness H23,
  row `nFrameL`. -/
  frame : ∀ o, o < sa.g.bo → (o = th.there → noLax laz.sure.ned = true) →
    (∀ q ∈ entries (A 0) laz whole, q.o ≠ o) → ¬ SoftBlk sa laz o →
    HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o
  /-- frame of the soft calls: no soft call is opened at an old block; a soft call that no entry of the goal's
  need is a label of is the same; an old soft label that is no entry of the goal's need is the same; an old
  proxy is the same -/
  soft_keys : ∀ o, o < sa.g.bo → HoonMap.get sa.soft o = none → HoonMap.get sb.soft o = none
  soft_old : ∀ o, o < sa.g.bo → (∀ q ∈ entries (A 0) laz whole, ∀ p, HoonMap.get sa.sofp q.o = some p → p.o ≠ o) →
    HoonMap.get sb.soft o = HoonMap.get sa.soft o
  sofp_old : ∀ l, l < sa.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ l) →
    HoonMap.get sb.sofp l = HoonMap.get sa.sofp l
  cond_old : ∀ k, k < sa.g.re → HoonMap.get sb.g.cond k = HoonMap.get sa.g.cond k
  /-- every old block stays, with its parameters -/
  keep : ∀ o b, HoonMap.get (unpM sa.g) o = some b → ∃ b', HoonMap.get (unpM sb.g) o = some b' ∧ b'.par = b.par
  /-- (FRONT), since 2026-12-23 (Fable 5.2, run 44; for the epilogue of a deferred `%mean`, `CallShape.epi`): an
  old block that holds no entry of the goal's need keeps its parameters and its terminator and gets ops only in
  front (`+meet-lax` cuts only a block of an entry; `+collapse-lazy-atom` and the walks put ops in front). -/
  front : ∀ o b, o < sa.g.bo → HoonMap.get (unpM sa.g) o = some b → (∀ q ∈ entries (A 0) laz whole, q.o ≠ o) →
    ∃ K, HoonMap.get (unpM sb.g) o = some ⟨b.par, K ++ b.body, b.fin⟩
  /-- `then.nex` is a block without parameters, jumped to without arguments: a new block or the goal's target -/
  th_args : nex.th.args = []
  th_new : sa.g.bo ≤ nex.th.there ∨ nex.th.there = th.there
  th_blk : ∃ b, HoonMap.get (unpM sb.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at new blocks or at blocks of entries of the goal's need, and the
  blocks exist -/
  ent : ∀ q ∈ entries (A 0) nex.laz whole,
    (sa.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) laz whole, e.o = q.o) ∧ EntAt sb q.o
  /-- (ENT-REG-OLD), since 2026-12-23 (track V, run three; finding F1): a register of an entry of the need
  handed back at an OLD block is new, or a register of the goal's entry at that block.  Executed: harness V6,
  row `EntOld` (wide, 0 false of 38,175 at mono `|`, 0 of 36,395 at mono `&`). -/
  entReg : ∀ q ∈ nex.laz.ents, q.o < sa.g.bo → ∀ r ∈ flattenNeed q.sure.ned,
    sa.g.re ≤ r ∨ ∃ e ∈ laz.ents, e.o = q.o ∧ r ∈ flattenNeed e.sure.ned
  /-- `then.nex` is no block of a bond -/
  th_soft : HoonMap.get sb.soft nex.th.there = none
  /-- the registers of the need handed back are new or the goal's, none twice, none a proxy -/
  regs : ∀ r ∈ lazyRegs nex.laz, (sa.g.re ≤ r ∨ r ∈ lazyRegs laz) ∧ r < sb.g.re
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ r ∈ lazyRegs nex.laz, HoonMap.get sb.g.cond r = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag ends in the region of
  the call, or is the tag of the block of an entry of the goal's need, or the tag of the block of the bond of the
  soft call that an entry of the goal's need is a label of -/
  cond : ∀ k e, HoonMap.get sb.g.cond k = some e → HoonMap.get sa.g.cond k = some e ∨
    (sa.g.re ≤ k ∧ (region <:+ e.2 ∨ ∃ q ∈ entries (A 0) laz whole, HoonMap.get sa.g.tags q.o = some e.2 ∨
      ∃ p, HoonMap.get sa.sofp q.o = some p ∧ HoonMap.get sa.g.tags p.o = some e.2))
  /-- the tag of an old block is the same; a tag at an entry of the need handed back, or at the block of the bond
  of the soft call that the entry is a label of, ends in the region of the call or is such a tag of an entry of
  the goal's need.  (Restated on 2026-12-16, as in `Post`.) -/
  tags : ∀ o, o < sa.g.bo → HoonMap.get sb.g.tags o = HoonMap.get sa.g.tags o
  ent_tag : ∀ q ∈ entries (A 0) nex.laz whole, ∀ t, (HoonMap.get sb.g.tags q.o = some t ∨
      ∃ p, HoonMap.get sb.sofp q.o = some p ∧ HoonMap.get sb.g.tags p.o = some t) →
    region <:+ t ∨ ∃ q' ∈ entries (A 0) laz whole, HoonMap.get sa.g.tags q'.o = some t ∨
      ∃ p', HoonMap.get sa.sofp q'.o = some p' ∧ HoonMap.get sa.g.tags p'.o = some t
  /-- an old block that is the block of the bond or the head of the soft call of an entry of the need handed back
  is that of an entry of the goal's need (so the frame of the next call excludes no more than this one's) -/
  blk : ∀ o, o < sa.g.bo → SoftBlk sb nex.laz o → SoftBlk sa laz o
  /-- the `%lax` parts of the need handed back hold no pair -/
  lax : laxOK nex.laz = true
  /-- the need handed back holds no pair of two `%none`s, and no two of its entries are at one block ((TAG)) -/
  norm : NormA nex.laz
  /-- (NORM-B), since 2026-12-23 (Fable 5.2, run 44): the need handed back holds no `%both` of two `%none`s. -/
  normB : NormB nex.laz
  keys : KeysOK nex.laz
  /-- a soft label of the need handed back names a soft call that the call opened, or one that a soft label of
  the goal's need names -/
  lab_new : ∀ q ∈ entries (A 0) nex.laz whole, ∀ p, HoonMap.get sb.sofp q.o = some p →
    sa.g.bo ≤ p.o ∨ ∃ e ∈ entries (A 0) laz whole, ∃ p', HoonMap.get sa.sofp e.o = some p' ∧ p'.o = p.o
  /-- the clause of SPEC-CASES 7.4 (b): the record of an old soft call gains only requests on registers that are
  new or the goal's -/
  req_old : ReqOld sa sb (lazyRegs laz)
  /-- when the goal's target is handed back (`then.nex` is an old block) and the sure part of the goal's need
  holds no `%lax`, the sure part of the need handed back holds none (since 2026-12-17, with the excuse of
  `frame`: a consumer that chains two calls needs the target of the first as it was).  Executed: harness H23,
  row `nThLax`. -/
  th_lax : nex.th.there < sa.g.bo → noLax laz.sure.ned = true → noLax nex.laz.sure.ned = true
  /-- (DEFS), since 2026-12-17 (finding F-M): a register that the state after writes is written by the state
  before, is new, or is a register of the goal's need.  Executed: harness H28, row `nDefsW`. -/
  defs : Defs sa sb (fun x => x ∈ lazyRegs laz)
  /-- (ONCE) of the need handed back.  Executed: harness H28, row `nOnceW`. -/
  once : Once sb nex.laz
  /-- (OWN), since 2026-12-20 (Fable 5.2, thirtieth run).  Executed: harness H53, rows `sNexTOwn`, `sNexEOwn`. -/
  own : OwnP sa sb nex
  /-- (VIEW), since 2026-12-23 (track V, run four; `VwN`, `RunVwDef.lean`): the three view clauses (LIVE-REL),
  (ARG-ND) / (ARG-NS), (SRC-ND) in their step forms, over the entries in flight beside the goal's.  Behind the
  scaffold `VwTodo` while the sweep of the sites runs (see there), and under the law's own preconditions (`StOK`
  of the state before, `GoalN` of the goal).  Executed: harness V5 to V7 of track V, rows
  `LiveRel`, `ArgND`, `ArgNS`, `ArgNDE`, `SrcND` (wide, 0 false). -/
  vw : W → Total.VwTodo → StOK sa → GoalN sa laz th → Total.VwN sa sb laz th nex

/-- What a call of `$` toward `[%next laz th]` hands back, from the state `sa` to `sb` with `nex`: every clause
but the step of the families (`PostN.fam`).  (Apart since 2026-12-22, run 38: a step that names registers that
are not of its goal's need, like the block of a hint's op, is a step of the families only behind the steps
that made those registers; `PostN.thenG` composes it.) -/
structure PostN1 (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (nex : NextL LS)
    (W : Prop := True) : Prop extends PostN0 sa sb laz th region nex W where
  /-- (JUMPS), since 2026-12-17 (finding F-L): the call makes no jump to an old block that was no jump target
  before, except to the goal's target.  Executed: harness H24, row `nJmp`. -/
  jumps : Jmps sa sb (fun t => t = th.there)
  /-- (TH-NOJMP), since 2026-12-20 (Fable 5.2, thirtieth run): the call makes no jump to the block that it hands
  back as `then.nex`, a new block or the goal's target.  Executed: harness H53, rows `sThNoJmpNew`,
  `sThNoJmpOld`. -/
  th_nojmp : NoJmp sa nex.th.there → NoJmp sb nex.th.there
  /-- (EPI-DOM), since 2026-12-21 (Fable 5.2, run 34): the frame of the edges with homes (`EJ`); a new block of
  the spine jumps to new blocks or to the goal's target.  Executed in shadows: harness H71, rows `sEdgeNewC`,
  `sEdgeOld`; H73, rows `sEdgeNewT`, `sEdgeOldCut`. -/
  edges : ELt sa → EJ sa.g.bo sa sb (fun t => t = th.there)
  /-- (EPI-DOM), since 2026-12-21 (Fable 5.2, run 34): of the deferred `%mean`s that the call opens, `then.nex`
  is behind no epilogue, and no old block is (`BornP`).  Executed in shadows: harness H71, rows `sEpiFrBorn`,
  `sEpiFrOld`. -/
  born : SoftTop sa → BornP sa.g.bo sb nex.th.there
  /-- (CHAIN), since 2026-12-22 (Fable 5.2, run 40; `ChainN`, `RunChain.lean`): a call that the call of `$` opens
  has its `plain` at a new label, every edge into its `last` is from the block of its bond, and every edge into
  its `plain` is from its `last`. -/
  chain : SoftTop sa → ChainN sa.g.bo sb
  /-- (BLK-SHAPE), since 2026-12-23 (Fable 5.2, run 43): the pass of the shape of the blocks (`BlkShape`,
  `RunBlkShape.lean`). -/
  shape : BlkShape sa → BlkShape sb
  /-- (CEL-KEEP), since 2026-12-23 (Fable 5.2, run 46; `CelKeep`, `RunMonoC.lean`; the text (K) of the mono `&`
  `cel`): an old block whose `%hed` / `%tal` are guarded in its own body stays so (the call puts guarded ops in
  front of old blocks, or cuts one).  Executed: harness H90, row `CelKeepRow`. -/
  celKeep : CelKeep sa sb
  /-- (PAR-KEEP), since 2026-12-23 (track RN1, run forty-seven; `ParKeep`, `RunMonoC.lean`; ruled by the
  coordinator for (ENT-PAR)): an old label that is no block with parameters stays so (a block that appears at an
  old label, by `+emir` at a soft label, has no parameter).  Unfolded: `∀ o, o < sa.g.bo →
  (∀ b, HoonMap.get sa.g.blocks o = some b → b.par = []) → ∀ b, HoonMap.get sb.g.blocks o = some b → b.par = []`.
  Executed: harness of track V, row `ParKeep` (0 false of 5,664,925 at mono `|`, 0 of 6,587,140 at mono `&`);
  the row tests the old BLOCKS only, the labels that become blocks are paid by the proofs at the sites. -/
  parKeep : ParKeep sa sb
  /-- (CEL-G), since 2026-12-23 (Fable 5.2, run 46; `CelG`, `RunMonoC.lean`; the text (G)): the block of
  `then.nex` and the block of every entry of the need handed back are guarded in their own bodies.  Executed:
  harness H89, rows `NexThCel`, `NexEntCel`. -/
  celG : CelG sb nex.laz nex.th

/-- What a call of `$` toward `[%next laz th]` hands back, from the state `sa` to `sb` with `nex`. -/
structure PostN (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (nex : NextL LS)
    (W : Prop := True) : Prop extends PostN1 sa sb laz th region nex W where
  /-- (FAM-HOME), since 2026-12-22 (Fable 5.2, run 38): the call is a step of the families (`FamP`,
  `RunFamDef.lean`): from (FAM-HOME) before it and (GOAL-FREE), (PEND-FAM) of the goal's need, the same behind
  it of the need handed back, and the frame of the families. -/
  fam : FamP sa sb laz nex.laz
  /-- (NAMES), since 2026-12-22 (Fable 5.2, run 38), proved at every site since run 39: an
  old register that is none of the goal's need and is quiet at an old block that holds no entry of the goal's
  need (it occurs nowhere but in the last op of the block) is quiet there behind the call.  The goal's target
  is not excused: `+collapse-lazy-atom` puts its ops IN FRONT of the target. -/
  names : Names sa sb (fun x => x ∈ lazyRegs laz) (fun o => ∃ q ∈ entries (A 0) laz whole, q.o = o)

/-- **A HALF** (2026-12-23, track V, run four; ruled by the coordinator): the law of a step that a pair site
keeps toward ONE of the two needs of a block (`+split` with one of its halves, a call block with the need of
one operand), the other need riding.  It is `PostN` at the flag `W = False`: every clause of the law but (VIEW),
whose field reads `False → ..` and states nothing.  The clause (LIVE-REL) is false of a half (the other need's
registers are live at the block handed back); the view clauses of a half are stated in the rider form
(`Total.VwG`), beside the law.  A law at the default flag (`PostN sa sb laz th region nex`, `W = True`) is a
whole call and carries (VIEW). -/
abbrev PostNH (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (nex : NextL LS) : Prop :=
  PostN sa sb laz th region nex False

/-- A law, whole or half, is a half: (VIEW) is dropped. -/
theorem PostN.toH {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN sa sb laz th region nex W) : PostNH sa sb laz th region nex :=
  { P with vw := fun h => h.elim }

/-- (SPEC-CASES 7.4 (b)) gives the frame of the records: an old call that is open was open with the same kind
and `aux`. -/
theorem ReqOld.recFr {sa sb : GenSf TM} {R : List Nat} (h : ReqOld sa sb R) : RecFr sa.g.bo sa sb :=
  fun x c' hx hc' => by
    obtain ⟨c, hc, _, _, hk, _, ha, _, _⟩ := h x hx c' hc'
    exact ⟨c, hc, hk, ha⟩

/-- The frame of the records of a call toward a need. -/
theorem PostN0.recFr {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN0 sa sb laz th region nex W) : RecFr sa.g.bo sa sb := ReqOld.recFr P.req_old

/-- The frame of the old calls that (CHAIN) reads (`SoftFr`, `RunChain.lean`). -/
theorem PostN0.softFr {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN0 sa sb laz th region nex W) (hl : SoftLt sa) : SoftFr sa sb :=
  SoftFr.of_rec hl (fun o ho c' hc' => by
    obtain ⟨c, hc, _, _, hk, _, _, hout, _⟩ := P.req_old o ho c' hc'
    exact ⟨c, hc, hk, hout⟩)

/-- (OWN) of the block handed back by a call toward a need, seen from a base `n` at or below the call: at or
above `n` it belongs to no call, when the goal's target at or above `n` belongs to none. -/
theorem PostN0.ownTh {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN0 sa sb laz th region nex W) {n : Nat} (h : n ≤ th.there → Own sa th.there)
    (hn : n ≤ nex.th.there) : Own sb nex.th.there := by
  rcases Nat.lt_or_ge nex.th.there sa.g.bo with hlt | hge
  · have a : nex.th.there = th.there := P.th_new.resolve_left (by omega)
    rw [a] at hlt hn ⊢
    exact P.own.old.1 _ hlt (h hn)
  · exact P.own.th hge

/-- **(CHAIN) behind a call toward a need behind a step** (`ChainN.seq` in the terms of the law): the target of
the call, when it is at or above `n`, is `last` and `plain` of no open call. -/
theorem PostN1.chainAfter {s1 s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN1 s1 s' laz th region nex W) (hok1 : StOK s1) {n : Nat} (hn : n ≤ s1.g.bo) (h1 : ChainN n s1)
    (hT : n ≤ th.there → th.there < s1.g.bo → OwnLP s1 th.there) : ChainN n s' :=
  h1.seq (P.chain hok1.softTop) (P.edges hok1.elt) hok1 P.ok hn (P.softFr hok1.softLt)
    (fun t ht h1 h2 => by
      have e : t = th.there := ht
      subst e
      exact hT h1 h2)

/-- **(CHAIN) of the whole state behind a call toward a need** whose target is `last` and `plain` of no open
call. -/
theorem PostN1.chainAll {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN1 sa sb laz th region nex W) (hok : StOK sa) (hC : Chain sa)
    (hT : th.there < sa.g.bo → OwnLP sa th.there) : Chain sb :=
  hC.ofN (P.chain hok.softTop) (P.edges hok.elt) hok P.ok (P.softFr hok.softLt) (fun t ht hlt => by
    have e : t = th.there := ht
    subst e
    exact hT hlt)

/-- **A call toward a need behind a step** (`BornP.seqE` in the terms of the law): the target of the call is
behind no epilogue of a deferred `%mean` open at or above `n`, so what the call hands back is behind none. -/
theorem PostN1.bornAfter {s1 s' : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN1 s1 s' laz th region nex W) (hl : Lite s1) {n : Nat} (hn : n ≤ s1.g.bo)
    (h1 : BornP n s1 th.there) : BornP n s' nex.th.there :=
  BornP.seqE hl.epi hn h1 (P.born hl.top) P.recFr (P.edges hl.elt) P.th_new
    (fun a => P.th_nojmp (NoJmp.of_elt hl.elt a))

/-- The target handed back by a call toward a need, seen from a base `n` at or below the call: the goal's target
or a new label that nothing jumps to. -/
theorem PostN.tgt {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {region : List Nat} {nex : NextL LS} {W : Prop}
    (P : PostN sa sb laz th region nex W) (hok : ELt sa) {n : Nat} {T : Nat → Prop} (hn : n ≤ sa.g.bo)
    (h : TgtOK n sa T th.there) : TgtOK n sb T nex.th.there := by
  rcases P.th_new with a | a
  · exact ⟨Or.inl (by omega), fun _ => P.th_nojmp (NoJmp.of_elt hok a)⟩
  · have a' : nex.th.there = th.there := a
    rw [a']
    exact ⟨h.1, fun b => by have := P.th_nojmp (by rw [a']; exact h.2 b); rw [a'] at this; exact this⟩

/-- **(RUN) at one call of `$` toward `[%next laz th]`**, from `sa` to `sb` with `nex`: `eqRUNA` up to the content
of mean frames, for a world old for `sa`, the goal's need and the riders, riders that are in `sa` and apart in
registers from each other and from the goal's need, and the premises of `lawRUNA`. -/
def RunEqNA (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (laz : Lazy LS) (th : Jmp)
    (sa sb : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    LabApart sa laz (ridersE rs ++ w.frames) →
    OracleAtA w.O ans gul code env fuel 0 → FitsS (gul := gul) code sup nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommA libT gul ans fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUNSA ans gul w code fuel sa sb nm (CGoalL.next laz th) nex subj f f' rs).blur.holds

/-- `RunEqNA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read (`lemmas/RunS/RunRef.lean` gives it
from `RunEqNA`). -/
def RunEqN (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (laz : Lazy LS) (th : Jmp)
    (sa sb : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    LabApart sa laz (ridersE rs ++ w.frames) →
    OracleAt (gul := gul) w.O code env.need fuel 0 → FitsS (gul := gul) code sup nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommF libT gul code fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUNS (gul := gul) w code fuel sa sb nm (CGoalL.next laz th) nex subj f f' rs).blur.holds

/-- No entry of the need is at a soft label. -/
def NoSoftEnt (s : GenSf TM) (laz : Lazy LS) : Prop := ∀ e ∈ laz.ents, HoonMap.get s.sofp e.o = none

/-- Every need. -/
def AnyEnt (_ : GenSf TM) (_ : Lazy LS) : Prop := True

theorem NoSoftEnt.entries {s : GenSf TM} {laz : Lazy LS} (h : NoSoftEnt s laz) {v : Noun} {f : Form} {q : Req}
    (hq : q ∈ entries v laz f) : HoonMap.get s.sofp q.o = none := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
  exact h e he

theorem NoSoftEnt.ofSure (s : GenSf TM) (sur : Sure LS) : NoSoftEnt s (ofSure sur) := fun e he => by cases he

theorem Ents.noSoft_iff {s : GenSf TM} {laz : Lazy LS} : Ents NoSoftQ s laz ↔ NoSoftEnt s laz :=
  ⟨fun h e he => h ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩), fun h q hq => h.entries hq⟩

/-- A need with no entry at a soft label has (PIECE) for nothing. -/
theorem SoftPiece.of_noSoft {s : GenSf TM} {laz : Lazy LS} (h : NoSoftEnt s laz) : SoftPiece s laz :=
  fun q hq p hp => by rw [h.entries hq] at hp; cases hp

theorem SoftPiece.ofSure (s : GenSf TM) (sur : Sure LS) : SoftPiece s (ofSure sur) := fun q hq => by cases hq

/-- With no soft call open no block is a soft label. -/
theorem NoSoftEnt.of_none {s : GenSf TM} (hok : StOK s) (h : SoftNone s) (laz : Lazy LS) : NoSoftEnt s laz := by
  intro e _
  cases hp : HoonMap.get s.sofp e.o with
  | none => rfl
  | some p =>
    have := hok.sofp _ p hp
    rw [h p.o] at this; cases this

/-- (RUN) for the nomm `nm` compiled by `run`, toward every goal with a need in the class `G`, from every
well-formed state and goal that meets `pre` (`(EnvIf Ev env.need)` at `mono` `|`, `SoftNone` at `mono` `&`): the final state
meets `pre`, `PostN` and `RunEqNA`, and the need handed back is in the class `G` again. -/
def RunLawNGA (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop) (run : CGoalL LS → List Nat → CMS TM (NextL LS))
    (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run (CGoalL.next laz th) region sa = some (nex, sb) →
    pre sa → StOK sa → GoalN sa laz th → G sa laz → StatPre sa (CGoalL.next laz th) region →
      pre sb ∧ PostN sa sb laz th region nex ∧ RunEqNA ans gul env code sup nm laz th sa sb nex ∧ G sb nex.laz

/-- `RunLawNGA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `lemmas/Fin`, `lemmas/Total` and `lemmas/Bwd` read (`lemmas/RunS/RunRef.lean` gives it
from `RunLawNGA`). -/
def RunLawNG (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop) (run : CGoalL LS → List Nat → CMS TM (NextL LS))
    (env : CallEnv) (code : Bell → Option Nomm) (sup : Option Nomm) (nm : Nomm) (gul : Noun := A 0) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run (CGoalL.next laz th) region sa = some (nex, sb) →
    pre sa → StOK sa → GoalN sa laz th → G sa laz → StatPre sa (CGoalL.next laz th) region →
      pre sb ∧ PostN sa sb laz th region nex ∧ RunEqN (gul := gul) env code sup nm laz th sa sb nex ∧ G sb nex.laz

/-- **(RUN) for a nomm toward every goal with a need**, `mono` `|` (`runLCS2`), whatever soft calls are open. -/
def RunLawNA (ans : CallAns) (gul : Noun) (Ev : Prop) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawNGA ans gul AnyEnt (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm

/-- The same toward the goals whose need has no entry at a soft label. -/
def RunLawN0A (ans : CallAns) (gul : Noun) (Ev : Prop) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawNGA ans gul NoSoftEnt (EnvIf Ev env.need) (runLCS2 env snd sup nm) env code sup nm

/-- The same at `mono` `&` (`runLCHR`), from a state with no soft call open. -/
def RunLawNHA (ans : CallAns) (gul : Noun) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawNGA ans gul AnyEnt SoftNone (runH env snd sup nm) env code sup nm

/-- With no soft call open the law toward the needs with no entry at a soft label is the law. -/
theorem RunLawNGA.of_none {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (h : RunLawNGA ans gul NoSoftEnt SoftNone run env code sup nm) :
    RunLawNGA ans gul AnyEnt SoftNone run env code sup nm :=
  fun laz th region sa sb nex hr hp hok hG _ hst => by
    obtain ⟨a, b, c, _⟩ := h laz th region sa sb nex hr hp hok hG (NoSoftEnt.of_none hok hp laz) hst
    exact ⟨a, b, c, trivial⟩

/-- The law toward the goals with a need, for an equivalent class. -/
theorem RunLawNGA.congr {G G' : GenSf TM → Lazy LS → Prop} {pre : GenSf TM → Prop}
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv} {code : Bell → Option Nomm} {nm : Nomm}
    (hc : ∀ s l, G s l ↔ G' s l) (h : RunLawNGA ans gul G pre run env code sup nm) : RunLawNGA ans gul G' pre run env code sup nm :=
  fun laz th region sa sb nex hr hp hok hG hg hst => by
    obtain ⟨a, b, c, d⟩ := h laz th region sa sb nex hr hp hok hG ((hc _ _).2 hg) hst
    exact ⟨a, b, c, (hc _ _).1 d⟩

/-- With no soft call open the law toward the needs with no entry at a soft label is the law toward every class
of needs that is given entry by entry. -/
theorem RunLawNGA.of_noneE {E : GenSf TM → Req → Prop} (hE : EntClass E)
    {run : CGoalL LS → List Nat → CMS TM (NextL LS)} {env : CallEnv}
    {code : Bell → Option Nomm} {nm : Nomm} (h : RunLawNGA ans gul NoSoftEnt SoftNone run env code sup nm) :
    RunLawNGA ans gul (Ents E) SoftNone run env code sup nm :=
  fun laz th region sa sb nex hr hp hok hG _ hst => by
    obtain ⟨a, b, c, _⟩ := h laz th region sa sb nex hr hp hok hG (NoSoftEnt.of_none hok hp laz) hst
    exact ⟨a, b, c, fun q hq => hE.blk _ _ ((NoSoftEnt.of_none b.ok a nex.laz).entries hq)⟩

end Formalization.SkaModel.RunSpec
