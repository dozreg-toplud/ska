import proofs.Sound.Run.RunReq
import proofs.Sound.Run.RunEpiPath
import proofs.Sound.Run.RunChain
import proofs.Sound.Run.RunFamDef
import proofs.Sound.Run.RunBlkShape
import proofs.Sound.Run.RunVwDef

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # (RUN) in the form the induction over `+run` needs, for goals without a need

A first form of the law, with the equation `eqRUNA` and no premise on the state, was false.  Five small witnesses
refute it: a state that drops its
blocks, a state with a jump to a label not yet made, a goal whose target is no block, two riders that name one
register, a rider under `%done` whose noun lacks a part.  Here is the statement with the premises that those
five witnesses lack, and with what a call of `$` must hand back for the next call to be used: `RunLawA`.  The
equation is `eqRUNA` of `proofs/Sound/Run/LawRun.lean`, unchanged.

* `NeedsOK`, `WOld`: the third clause of `stateOK` and `World.old` of `proofs/Sound/Run/Run.lean`, as Props.
  (`StOK` of `RunHop.lean` holds the first two clauses of `stateOK`.)
* `Flat`: the goal is `%done` or `%pick`.  `GoalOK`: the targets of a `%pick` are blocks without parameters,
  jumped to without arguments (every `%pick` of the Hoon is made so: lines 4811, 4817, 4938).
* `Post`: what a call of `$` toward a goal without a need hands back.  `then.nex` is a new block or, for `[%1 0]`
  and `[%1 1]` under `%pick` (line 4619), a target of the goal (`PickT`).  The need handed back names no register
  twice and no proxy; a new proxy is a new register with a tag that ends in the region of the call (`+proxy`
  takes the tag of a lazy block, and every lazy block that a call makes is in its region).
* `RunEqA`: (RUN) at one call, for a final state with no soft call open, riders apart in registers
  (`RidersApart` of `RunReq.lean`) and, under `%done`, riders whose nouns have their parts (`DoneRiders`).
* `NoPNN`, `NormA`, `KeysOK`, `StatPre`: what a call assumes of the goal's need: no pair of two `%none`s, (TAG), and
  `laxOK`.
* `RunLawGA`: `Post` and `RunEqA` at every call of a run on a nomm toward a goal without a need.  `RunLawA`: at
  `mono` `|` (`runLCS2`).  `RunLawHA`: at `mono` `&` (`runLCHR`).
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.Compiler (TreapMap)
open Lazy

variable {σ : Type}
variable {ans : CallAns}
variable {gul : Noun}

/-- An entry of a need is in the state at `o`: at a block that is no block of a bond, or at a soft label. -/
def EntAt (s : GenSf TM) (o : Nat) : Prop :=
  ((HoonMap.get (unpM s.g) o).isSome = true ∧ HoonMap.get s.soft o = none) ∨ (HoonMap.get s.sofp o).isSome = true

/-- The place of an entry is no block of a bond (a soft label is no block, the block of a bond is one). -/
theorem EntAt.soft_none {s : GenSf TM} (hok : StOK s) {o : Nat} (h : EntAt s o) : HoonMap.get s.soft o = none := by
  rcases h with ⟨_, h⟩ | h
  · exact h
  · cases hp : HoonMap.get s.sofp o with
    | none => rw [hp] at h; cases h
    | some p =>
      cases hc : HoonMap.get s.soft o with
      | none => rfl
      | some c =>
        have h1 := hok.soft.key o c hc
        rw [(hok.soft.lab o p hp).2] at h1
        cases h1

theorem isSome_unpM (g : Comp.Gen TM) (o : Nat) :
    (HoonMap.get (unpM g) o).isSome = (HoonMap.get g.blocks o).isSome := by
  rw [get_unpM]; cases HoonMap.get g.blocks o <;> rfl

/-- A block or a soft label is below `bo-gen`. -/
theorem EntAt.lt {s : GenSf TM} (hok : StOK s) {o : Nat} (h : EntAt s o) : o < s.g.bo := by
  rcases h with ⟨h, _⟩ | h
  · rw [isSome_unpM] at h
    cases hb : HoonMap.get s.g.blocks o with
    | none => rw [hb] at h; cases h
    | some b => exact (hok.lab o b hb).1
  · cases hp : HoonMap.get s.sofp o with
    | none => rw [hp] at h; cases h
    | some p => exact (hok.soft.lab o p hp).1

/-- A block is no soft label. -/
theorem StOK.not_label {s : GenSf TM} (hok : StOK s) {o : Nat} (h : (HoonMap.get (unpM s.g) o).isSome = true) :
    HoonMap.get s.sofp o = none := by
  cases hp : HoonMap.get s.sofp o with
  | none => rfl
  | some p =>
    rw [isSome_unpM, (hok.soft.lab o p hp).2] at h
    cases h

/-- The needs `ls` are in the state: their registers are below `re-gen`, the blocks and the soft labels of their
entries are below `bo-gen`. -/
def NeedsOK (s : GenSf TM) (ls : List (Lazy LS)) : Prop :=
  ∀ l ∈ ls, (∀ r ∈ lazyRegs l, r < s.g.re) ∧ ∀ q ∈ entries (A 0) l whole, q.o < s.g.bo

/-- Fills the field `good` of `WOld`: `trivial` at the coarse instance, else the field of a `WOld` at hand. -/
syntax "wold_good" : tactic

/-- `World.old`: the store gives values only below `re-gen`, and every request of another frame is at a block
below `bo-gen`, on registers below `re-gen` that no need of `ls` names. -/
structure WOld (w : World σ) (s : GenSf TM) (ls : List (Lazy LS)) : Prop where
  store : ∀ k x, HoonMap.get w.store k = some x → k < s.g.re
  frames : ∀ q ∈ w.frames, q.o < s.g.bo ∧ ∀ r ∈ flattenNeed q.sur.ned, r < s.g.re ∧ ∀ l ∈ ls, r ∉ lazyRegs l
  /-- the trace of the world is one at which the oracle is asked to be right (the set of the class `BlurAt`;
  every trace at the coarse instance).  Filled by `wold_good` where a `WOld` of a world with the same trace is at
  hand. -/
  good : traceG w.trace := by wold_good

macro_rules
  | `(tactic| wold_good) =>
    `(tactic| first
      | exact trivial
      | assumption
      | exact WOld.good (by assumption)
      | (dsimp only; first | assumption | exact WOld.good (by assumption)))

/-- A goal without a need: `%done` or `%pick`. -/
def Flat : CGoalL LS → Prop
  | CGoalL.next _ _ => False
  | _ => True

/-- The targets of a `%pick` are blocks without parameters, jumped to without arguments, and no blocks of a bond (`[%7
p q]` compiles `p` toward `[%next nex then]` where `then` may be a target of the `%pick`, when `q` is `[%1 0]` or `[%1
1]`, and `GoalN` asks that of the target of a `%next`).  The two targets are blocks guarded in their own bodies
(`CelLab`; a `%brn` to them is emitted). -/
def GoalOK (s : GenSf TM) : CGoalL LS → Prop
  | CGoalL.pick z o => z.args = [] ∧ o.args = [] ∧
      (∃ b, HoonMap.get (unpM s.g) z.there = some b ∧ b.par = []) ∧
      (∃ b, HoonMap.get (unpM s.g) o.there = some b ∧ b.par = []) ∧
      HoonMap.get s.soft z.there = none ∧ HoonMap.get s.soft o.there = none ∧
      CelLab s z.there ∧ CelLab s o.there
  | _ => True

/-- `t` is a target of the goal `%pick`. -/
def PickT : CGoalL LS → Nat → Prop
  | CGoalL.pick z o, t => t = z.there ∨ t = o.there
  | _, _ => False

/-! `NoPNN`, `NormE`, `NormA`, `KeysOK` are in `proofs/Sound/Run/Run.lean`: the Props of `LawsSix.lean` take them as
premises. -/

/-- The block `o` is the block of the bond or the head of the soft call that an entry of the need is a label
of. -/
def SoftBlk (s : GenSf TM) (laz : Lazy LS) (o : Nat) : Prop :=
  ∃ q ∈ entries (A 0) laz whole, ∃ p, HoonMap.get s.sofp q.o = some p ∧
    (p.o = o ∨ ∃ e, HoonMap.get s.soft p.o = some e ∧ e.head = o)

/-- **(ONCE)**: nothing of the state writes a register of the need. -/
def Once (s : GenSf TM) (laz : Lazy LS) : Prop := ∀ x ∈ lazyRegs laz, NoDef s x

/-- A need without registers. -/
theorem Once.nil {s : GenSf TM} {laz : Lazy LS} (h : lazyRegs laz = []) : Once s laz :=
  fun x hx => by rw [h] at hx; cases hx

theorem Once.bunt (s : GenSf TM) : Once s (ofSure (Sure.bunt : Sure LS)) := Once.nil rfl

/-- (ONCE) after `+emit` of a block that defines no register that stands for a register of the need. -/
theorem Once.emit {s : GenSf TM} {laz : Lazy LS} (h : Once s laz) (b : Blob)
    (hb : ∀ d ∈ b.par ++ Opt.blockDefs b, unproxy s.g.cond d ∉ lazyRegs laz) : Once (emitS s b) laz :=
  fun x hx => (h x hx).emit b (fun d hd e => hb d hd (e ▸ hx))

/-- **(OWN) of a goal `[%next laz th]`**: no entry of the need is at `last` or `plain` of an open soft call, and the
target is neither when the sure part of the need holds a `%lax` (only then ops are put in front of the target). -/
structure OwnG (s : GenSf TM) (laz : Lazy LS) (th : Jmp) : Prop where
  th : noLax laz.sure.ned = false → Own s th.there
  ent : ∀ q ∈ entries (A 0) laz whole, Own s q.o

/-- **(OWN) of what a call hands back**: the frame (`Owns`), `then.nex` when it is a new block (whatever the
need), and (OWN) of the need handed back with `then.nex` as a goal in the state after.
-/
structure OwnP (sa sb : GenSf TM) (nex : NextL LS) : Prop where
  old : Owns sa sb
  th : sa.g.bo ≤ nex.th.there → Own sb nex.th.there
  g : OwnG sb nex.laz nex.th

theorem OwnG.ofSure {s : GenSf TM} (sur : Sure LS) {th : Jmp} (h : Own s th.there) : OwnG s (Lazy.ofSure sur) th :=
  ⟨fun _ => h, fun q hq => by cases hq⟩

/-- A need whose sure part holds no `%lax` and that has no entry. -/
theorem OwnG.ofSureNoLax {s : GenSf TM} (sur : Sure LS) (th : Jmp) (h : noLax sur.ned = true) :
    OwnG s (Lazy.ofSure sur) th :=
  ⟨fun h' => (by rw [show (Lazy.ofSure sur).sure.ned = sur.ned from rfl, h] at h'; cases h'),
    fun q hq => by cases hq⟩

theorem OwnG.same {s s' : GenSf TM} {laz : Lazy LS} {th : Jmp} (G : OwnG s laz th) (hso : s'.soft = s.soft) :
    OwnG s' laz th := ⟨fun h => (G.th h).same hso, fun q hq => (G.ent q hq).same hso⟩

/-- (OWN) of a need whose entries are new and whose target is new unless the sure part holds no `%lax`, in a
state with the calls of `sa`. -/
theorem OwnG.fresh {sa sb : GenSf TM} {nex : NextL LS} (hok : StOK sa) (hA : OwnAll sa sb)
    (hlax : nex.th.there < sa.g.bo → noLax nex.laz.sure.ned = true)
    (hent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o) : OwnG sb nex.laz nex.th :=
  ⟨fun h => (by
    by_cases hc : sa.g.bo ≤ nex.th.there
    · exact (Own.of_ge hok hc).all hA
    · rw [hlax (Nat.lt_of_not_le hc)] at h; cases h), fun q hq => (Own.of_ge hok (hent q hq)).all hA⟩

/-- (OWN) of a need whose entries are new or entries of the goal's need, and whose target is new or the goal's,
with a `%lax` in the sure part only if the goal's has one, in a state with the calls of `sa`. -/
theorem OwnG.freshN {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS} (hok : StOK sa)
    (hA : OwnAll sa sb) (G : OwnG sa laz th) (hlt : th.there < sa.g.bo)
    (hnew : sa.g.bo ≤ nex.th.there ∨ nex.th.there = th.there)
    (hlax : nex.th.there < sa.g.bo → noLax laz.sure.ned = true → noLax nex.laz.sure.ned = true)
    (hent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) laz whole, e.o = q.o) :
    OwnG sb nex.laz nex.th :=
  ⟨fun h => (by
    rcases hnew with hc | hc
    · exact (Own.of_ge hok hc).all hA
    · have hl : noLax laz.sure.ned = false := by
        cases hx : noLax laz.sure.ned with
        | false => rfl
        | true => rw [hlax (by rw [hc]; exact hlt) hx] at h; cases h
      rw [hc]; exact (G.th hl).all hA), fun q hq => (by
    rcases hent q hq with h | ⟨e, he, h⟩
    · exact (Own.of_ge hok h).all hA
    · rw [← h]; exact (G.ent e he).all hA)⟩

/-- `last` of an open call is the head of no open call ((POS) for its own head, (OWN-APART) for another). -/
theorem StOK.last_ne_head {s : GenSf TM} (h : StOK s) {o : Nat} {c : SoftCall}
    (hc : HoonMap.get s.soft o = some c) {o2 : Nat} {c2 : SoftCall}
    (h2 : HoonMap.get s.soft o2 = some c2) : c2.head ≠ c.last := by
  intro e
  by_cases eo : o = o2
  · subst eo
    rw [hc] at h2; cases h2
    have := (h.dom.shape o c hc).pos; omega
  · exact h.dom.apart o c o2 c2 hc h2 eo c.last (Or.inr (Or.inr (Or.inl rfl))) (Or.inl e.symm)

/-- A step that opens no call, toward a goal without a need. -/
theorem OwnP.ofAll {sa sb : GenSf TM} {nex : NextL LS} (hok : StOK sa) (hA : OwnAll sa sb)
    (hlax : nex.th.there < sa.g.bo → noLax nex.laz.sure.ned = true)
    (hent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o) : OwnP sa sb nex :=
  ⟨hA.owns, fun h => (Own.of_ge hok h).all hA, OwnG.fresh hok hA hlax hent⟩

/-- A step that opens no call, toward `[%next laz th]`. -/
theorem OwnP.ofAllN {sa sb : GenSf TM} {laz : Lazy LS} {th : Jmp} {nex : NextL LS} (hok : StOK sa)
    (hA : OwnAll sa sb) (G : OwnG sa laz th) (hlt : th.there < sa.g.bo)
    (hnew : sa.g.bo ≤ nex.th.there ∨ nex.th.there = th.there)
    (hlax : nex.th.there < sa.g.bo → noLax laz.sure.ned = true → noLax nex.laz.sure.ned = true)
    (hent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) laz whole, e.o = q.o) :
    OwnP sa sb nex :=
  ⟨hA.owns, fun h => (Own.of_ge hok h).all hA, OwnG.freshN hok hA G hlt hnew hlax hent⟩

/-- Steps before: the frame of (OWN) from `sa` to `sm`; `then.nex`, where it is a block made by those steps,
belongs to no call of `sm`. -/
theorem OwnP.trans {sa sm sb : GenSf TM} {nex : NextL LS} (h1 : Owns sa sm) (P2 : OwnP sm sb nex)
    (hbo : sa.g.bo ≤ sm.g.bo)
    (hth : sa.g.bo ≤ nex.th.there → nex.th.there < sm.g.bo → Own sm nex.th.there) : OwnP sa sb nex :=
  ⟨h1.trans P2.old hbo, fun h => (by
    by_cases hc : sm.g.bo ≤ nex.th.there
    · exact P2.th hc
    · exact P2.old.1 _ (Nat.lt_of_not_le hc) (hth h (Nat.lt_of_not_le hc))), P2.g⟩

/-- Steps before, when `then.nex` is a block of the last step. -/
theorem OwnP.transNew {sa sm sb : GenSf TM} {nex : NextL LS} (h1 : Owns sa sm) (P2 : OwnP sm sb nex)
    (hbo : sa.g.bo ≤ sm.g.bo) (hth : sm.g.bo ≤ nex.th.there) : OwnP sa sb nex :=
  OwnP.trans h1 P2 hbo (fun _ h => absurd hth (Nat.not_le.2 h))

/-- What a call of `$` toward a goal without a need hands back, from the state `sa` to `sb` with `nex`. -/
structure Post (sa sb : GenSf TM) (goal : CGoalL LS) (region : List Nat) (nex : NextL LS) : Prop where
  /-- the state is well formed -/
  ok : StOK sb
  bo_le : sa.g.bo ≤ sb.g.bo
  re_le : sa.g.re ≤ sb.g.re
  /-- frame: the open code below the old `bo-gen` is the same -/
  frame : ∀ o, o < sa.g.bo → HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o
  /-- frame of the soft calls: a soft call whose bond is at an old block, a soft label that is old, and an old
  proxy are the same -/
  soft_old : ∀ o, o < sa.g.bo → HoonMap.get sb.soft o = HoonMap.get sa.soft o
  sofp_old : ∀ l, l < sa.g.bo → HoonMap.get sb.sofp l = HoonMap.get sa.sofp l
  cond_old : ∀ k, k < sa.g.re → HoonMap.get sb.g.cond k = HoonMap.get sa.g.cond k
  /-- `then.nex` is a block without parameters, jumped to without arguments: a new block, or a target of the
  goal `%pick` (`[%1 0]` and `[%1 1]` hand back `z.goal` and `o.goal`, line 4619) -/
  th_args : nex.th.args = []
  th_new : sa.g.bo ≤ nex.th.there ∨ PickT goal nex.th.there
  th_blk : ∃ b, HoonMap.get (unpM sb.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at new blocks, which are no blocks of a bond, or at new soft
  labels -/
  ent : ∀ q ∈ entries (A 0) nex.laz whole, sa.g.bo ≤ q.o ∧ EntAt sb q.o
  /-- the registers of the need handed back are new -/
  regs : ∀ r ∈ lazyRegs nex.laz, sa.g.re ≤ r ∧ r < sb.g.re
  /-- none of them is named twice, none is a proxy -/
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ r ∈ lazyRegs nex.laz, HoonMap.get sb.g.cond r = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag ends in the region of
  the call -/
  cond : ∀ k e, HoonMap.get sb.g.cond k = some e →
    HoonMap.get sa.g.cond k = some e ∨ (sa.g.re ≤ k ∧ region <:+ e.2)
  /-- the tag of an old block is the same; a tag at an entry of the need handed back, or at the block of the bond of the
  soft call that the entry is a label of, ends in the region of the call. -/
  tags : ∀ o, o < sa.g.bo → HoonMap.get sb.g.tags o = HoonMap.get sa.g.tags o
  ent_tag : ∀ q ∈ entries (A 0) nex.laz whole, ∀ t, (HoonMap.get sb.g.tags q.o = some t ∨
    ∃ p, HoonMap.get sb.sofp q.o = some p ∧ HoonMap.get sb.g.tags p.o = some t) → region <:+ t
  /-- no old block is the block of the bond or the head of the soft call of an entry of the need handed back -/
  blk : ∀ o, o < sa.g.bo → ¬ SoftBlk sb nex.laz o
  /-- the `%lax` parts of the need handed back hold no pair -/
  lax : laxOK nex.laz = true
  /-- the need handed back holds no pair of two `%none`s, and no two of its entries are at one block ((TAG)) -/
  norm : NormA nex.laz
  /-- (NORM-B): the `%both` half of the normal form: the need handed back holds no `%both` of two `%none`s (`NoBNN`,
  `NormB` of `Run.lean`; with `norm` it is `NormT` of every request, `normT_iff`). -/
  normB : NormB nex.laz
  keys : KeysOK nex.laz
  /-- a soft label of the need handed back names a soft call that the call opened -/
  lab_new : ∀ q ∈ entries (A 0) nex.laz whole, ∀ p, HoonMap.get sb.sofp q.o = some p → sa.g.bo ≤ p.o
  /-- `then.nex`, when it is a new block, is no block of a bond -/
  th_soft : sa.g.bo ≤ nex.th.there → HoonMap.get sb.soft nex.th.there = none
  /-- when `then.nex` is an old block (a target of the goal `%pick`), the sure part of the need handed back holds no
  `%lax` (a later call toward that need may change its target only when the sure part holds one, `PostN.frame`). -/
  th_lax : nex.th.there < sa.g.bo → noLax nex.laz.sure.ned = true
  /-- (JUMPS): the call makes no jump to an old block that was no jump target before, except to a target of the goal
  `%pick`. -/
  jumps : Jmps sa sb (PickT goal)
  /-- (DEFS): a register that the state after writes is written by the state before or is new. -/
  defs : Defs sa sb NoT
  /-- (ONCE) of the need handed back. -/
  once : Once sb nex.laz
  /-- (TH-NOJMP): the call makes no jump to the block that it hands back as `then.nex`: when the block was no jump
  target before (every new block; a target of the goal `%pick` that nothing jumped to), it is none after.
  -/
  th_nojmp : NoJmp sa nex.th.there → NoJmp sb nex.th.there
  /-- (OWN): the call puts no call's `last` or `plain` at an old label that was none, and `then.nex` (a new block) and
  the entries of the need handed back are none. -/
  own : OwnP sa sb nex
  /-- (EPI-DOM): the frame of the edges with homes (`EJ`, `RunEpiPath.lean`).  An old block keeps its edges or gains
  edges to new blocks of which it is the home; a new block with a home jumps where its home jumped; a new block of the
  spine jumps to new blocks or to a target of the goal `%pick`. -/
  edges : ELt sa → EJ sa.g.bo sa sb (PickT goal)
  /-- (EPI-DOM): of the deferred `%mean`s that the call opens, `then.nex` is behind no epilogue, and no old block is
  (`BornP`, `RunEpiPath.lean`). -/
  born : SoftTop sa → BornP sa.g.bo sb nex.th.there
  /-- (FAM-HOME): the pass of (HOME) by families.  From (FAM-HOME) before the call: (FAM-HOME) behind it, (GOAL-FREE)
  and (PEND-FAM) of the need handed back, and the frame of the families. -/
  fam : FamHome sa → FamG sb nex.laz ∧ FamFr sa sb
  /-- (NAMES), proved at every site: an old register that is quiet at an old block (it occurs nowhere but in the last op
  of the block) is quiet there behind the call.  A goal without a need excuses no register and no block. -/
  names : Names sa sb (fun _ => False) (fun _ => False)
  /-- (CHAIN) (`ChainN`, `RunChain.lean`): a call that the call of `$` opens has its `plain` at a new label, every edge
  into its `last` is from the block of its bond, and every edge into its `plain` is from its `last`.  With the frame
  of the edges it gives (CHAIN) of the whole state behind (`Post.chainAll`), which is the clauses `lastPred`, `outL`,
  `plainPred`, `outP` of `CallS`. -/
  chain : SoftTop sa → ChainN sa.g.bo sb
  /-- (BLK-SHAPE) (`BlkShape`, `RunBlkShape.lean`): the pass of the shape of the blocks: distinct parameters, only a hop
  passes arguments, as many as its target has parameters, none of them `~`, and none to a label that is no block.  The
  fields `par`, `two`, `arity`, `some` of `PreOptN` (`blkShape_preOptN`). -/
  shape : BlkShape sa → BlkShape sb
  /-- (CEL-KEEP) (`CelKeep`, `RunMonoC.lean`): an old block whose `%hed` / `%tal` are guarded in its own body stays so
  (the call puts guarded ops in front of old blocks, or cuts one). -/
  celKeep : CelKeep sa sb
  /-- (PAR-KEEP) (`ParKeep`, `RunMonoC.lean`; for (ENT-PAR)): an old label that is no block with parameters stays so (a
  block that appears at an old label, by `+emir` at a soft label, has no parameter).  Unfolded: `∀ o, o < sa.g.bo → (∀
  b, HoonMap.get sa.g.blocks o = some b → b.par = []) → ∀ b, HoonMap.get sb.g.blocks o = some b → b.par = []`. -/
  parKeep : ParKeep sa sb
  /-- (CEL-G) (`CelG`, `RunMonoC.lean`): the block of `then.nex` and the block of every entry of the need handed back
  are guarded in their own bodies.
  -/
  celG : CelG sb nex.laz nex.th
  /-- (VIEW) (`VwF`, `RunVwDef.lean`): the three view clauses (LIVE-REL), (ARG-ND) / (ARG-NS), (SRC-ND) in their step
  forms, toward the heads of the flat goal.  Behind the scaffold `VwTodo` while the sweep of the sites runs (see
  there), and under the law's own preconditions (`StOK` of the state before, `GoalOK` of the goal). -/
  vw : Total.VwTodo → StOK sa → GoalOK sa goal → Total.VwF sa sb (Total.flatHeads goal) nex

/-- The frame of the records of a call: the old calls are the same. -/
theorem Post.recFr {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) : RecFr sa.g.bo sa sb := RecFr.of_lt P.soft_old

/-- **A call behind a step** (`BornP.seqP` in the terms of the law): the targets of the goal at or above `n`
are behind no epilogue of a deferred `%mean` open at or above `n` (`th0`: any label that is behind none), so what
the call hands back is behind none. -/
theorem Post.bornAfter {s1 s' : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post s1 s' goal region nex) (hl : Lite s1) {n th0 : Nat} (hn : n ≤ s1.g.bo) (h0 : BornP n s1 th0)
    (h1 : ∀ g, PickT goal g → n ≤ g → BornP n s1 g) : BornP n s' nex.th.there :=
  BornP.seqP hl.epi hn h0 h1 (P.born hl.top) P.recFr (P.edges hl.elt) P.th_new
    (fun a => P.th_nojmp (NoJmp.of_elt hl.elt a))

theorem Post.softFr {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hl : SoftLt sa) : SoftFr sa sb := SoftFr.of_eq hl P.soft_old

/-- **(CHAIN) behind a call behind a step** (`ChainN.seq` in the terms of the law): the targets of the goal at or
above `n` are `last` and `plain` of no open call. -/
theorem Post.chainAfter {s1 s' : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post s1 s' goal region nex) (hok1 : StOK s1) {n : Nat} (hn : n ≤ s1.g.bo) (h1 : ChainN n s1)
    (hT : ∀ t, PickT goal t → n ≤ t → t < s1.g.bo → OwnLP s1 t) : ChainN n s' :=
  h1.seq (P.chain hok1.softTop) (P.edges hok1.elt) hok1 P.ok hn (P.softFr hok1.softLt) hT

/-- **(CHAIN) of the whole state behind a call** toward a goal whose targets are `last` and `plain` of no open
call. -/
theorem Post.chainAll {sa sb : GenSf TM} {goal : CGoalL LS} {region : List Nat} {nex : NextL LS}
    (P : Post sa sb goal region nex) (hok : StOK sa) (hC : Chain sa)
    (hT : ∀ t, PickT goal t → t < sa.g.bo → OwnLP sa t) : Chain sb :=
  hC.ofN (P.chain hok.softTop) (P.edges hok.elt) hok P.ok (P.softFr hok.softLt) hT

/-- Under the goal `%done` nothing is left to ride: the noun of every rider has the parts that its sure part
names.  (`K` of a `%done` goal does not fetch the riders, so a rider that lacks a part would crash on the left
of (RUN) only.) -/
def DoneRiders (goal : CGoalL LS) (rs : List Rider) : Prop :=
  goal = CGoalL.done → ∀ r ∈ rs, hasParts r.1.sure r.2.1 = true

/-- **(RUN) at one call of `$`**, from `sa` to `sb` with `nex`: `eqRUNA` up to the content of mean frames, for a world old for `sa`, riders that are in `sa`, and a goal whose targets are
blocks. -/
def RunEqA (ans : CallAns) (gul : Noun) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (sa sb : GenSf TM) (nex : NextL LS) (mine : Rets := Rets.one) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    OracleAtA w.O ans gul code env fuel 0 → Fits (gul := gul) code nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommA libT gul ans fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUNSA ans gul w code fuel sa sb nm goal nex subj f f' rs mine).blur.holds

/-- `RunEqA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `proofs/Sound/Compile`, `proofs/Total` and `proofs/Sound/Backward` read (`proofs/Sound/Run/RunRef.lean` gives it
from `RunEqA`). -/
def RunEq (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (goal : CGoalL LS)
    (sa sb : GenSf TM) (nex : NextL LS) (gul : Noun := A 0) (mine : Rets := Rets.one) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart rs → DoneRiders goal rs →
    OracleAt (gul := gul) w.O code env.need fuel 0 → OracleRetsAt w.O gul env.rets → Fits (gul := gul) code nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommF libT gul code fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUNS (gul := gul) w code fuel sa sb nm goal nex subj f f' rs (mine := mine)).blur.holds

/-! ## What a call assumes of the needs of its goal

The flat lazy need left the path of `+fork` of `[%6 p q r]` without a subject, and with it the static part of a
well formed state that only that path read (the static law of a run).  What stays is about
the needs of the goal alone: `StatPre`. -/

/-- What a call of `$` may assume of the goal's need: no request of the need holds a `%pair` of two `%none`s, no
two entries of the need are at one block ((TAG) of design Q), and no `%lax` part of the need holds a pair
(`laxOK` of `Run.lean`). -/
structure StatPre (s : GenSf TM) (goal : CGoalL LS) (region : List Nat) : Prop where
  norm : ∀ l ∈ goalNeeds goal, NormA l
  keys : ∀ l ∈ goalNeeds goal, KeysOK l
  /-- (LAXIN), and (NORM-B): no request of the goal's need holds a `%both` of two `%none`s (`NormB` of `Run.lean`).  The
  two are ONE field, read through `StatPre.lax` and `StatPre.normB` below, so that a `StatPre` toward a goal without a
  need is still three vacuous facts (the many sites of that form in other tracks' files stay as they are). -/
  laxB : ∀ l ∈ goalNeeds goal, laxOK l = true ∧ NormB l

theorem StatPre.lax {s : GenSf TM} {goal : CGoalL LS} {region : List Nat} (h : StatPre s goal region) :
    ∀ l ∈ goalNeeds goal, laxOK l = true := fun l hl => (h.laxB l hl).1

theorem StatPre.normB {s : GenSf TM} {goal : CGoalL LS} {region : List Nat} (h : StatPre s goal region) :
    ∀ l ∈ goalNeeds goal, NormB l := fun l hl => (h.laxB l hl).2

/-- The needs of the requests of a need in the normal form are normal (for (REQ-NORM)). -/
theorem normT_about {v : Noun} {o : Nat} {l : Lazy LS} {f : Form} (hn : NormA l) (hb : NormB l) :
    ∀ q ∈ about v o l f, NormT q.sur.ned := by
  intro q hq
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact (normT_iff _).2 ⟨hn.1, hb.1⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact (normT_iff _).2 ⟨hn.2 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩), hb.2 e he⟩

/-- The same from the needs of the entries. -/
theorem normT_aboutE {v : Noun} {o : Nat} {sur : Sure LS} {ents : List (LazyEnt LS)} {f : Form}
    (h1 : NormT sur.ned) (hE : ∀ e ∈ ents, NormT e.sure.ned) :
    ∀ q ∈ about v o (⟨sur, ents⟩ : Lazy LS) f, NormT q.sur.ned := by
  intro q hq
  rw [about_eq] at hq
  rcases List.mem_cons.1 hq with rfl | hq
  · exact h1
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hq
    exact hE e he

/-- The needs of the entries of a need in the normal form are normal. -/
theorem normT_ents {l : Lazy LS} (hn : NormA l) (hb : NormB l) : ∀ e ∈ l.ents, NormT e.sure.ned :=
  fun e he => (normT_iff _).2 ⟨hn.2 ⟨e.o, e.sure, A 0, whole⟩ (List.mem_map.2 ⟨e, he, rfl⟩), hb.2 e he⟩

theorem keysOK_ofSure (s : Sure LS) : KeysOK (ofSure s) := List.nodup_nil

/-- `StatPre` toward a goal without a need. -/
theorem StatPre.of_flat {s : GenSf TM} {goal : CGoalL LS} {region : List Nat} (hN : goalNeeds goal = []) :
    StatPre s goal region :=
  ⟨fun l hl => (by rw [hN] at hl; cases hl), fun l hl => (by rw [hN] at hl; cases hl),
    fun l hl => (by rw [hN] at hl; cases hl)⟩

/-- `StatPre` toward a goal whose need has a sure part only. -/
theorem StatPre.of_sure {s : GenSf TM} {sur : Sure LS} {th : Jmp} {region : List Nat} (hn : NoPNN sur.ned)
    (hx : laxIn false sur.ned = true) (hb : NoBNN sur.ned) :
    StatPre s (CGoalL.next (ofSure sur) th) region :=
  ⟨fun l hl => (by rw [List.mem_singleton.1 hl]; exact ⟨hn, fun q hq => by cases hq⟩),
    fun l hl => (by rw [List.mem_singleton.1 hl]; exact keysOK_ofSure _),
    fun l hl => (by
      rw [List.mem_singleton.1 hl]
      exact ⟨by simpa [laxOK, ofSure] using hx, hb, fun e he => by cases he⟩)⟩

/-- No soft call is open in the state (`softFree` of `Run.lean`, as a Prop). -/
def SoftNone (s : GenSf TM) : Prop := ∀ o, HoonMap.get s.soft o = none

/-- **(ENV)**: the record of every open call of kind 0 or 1 holds the need of its callee in `need` (`env.need`), and
the record of a tail call (kind 1) the shape `mine` in which this function returns its product (`env.mine`): a call is
a tail call only where the two shapes are the same.  (A deferred `%mean`, kind 2, calls nothing.)  The first part is
the clause `env` of `CallS`. -/
def EnvSoft (need : Bell → Option NeedOrd) (mine : Rets) (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c →
    (c.kin ≠ 2 → need c.b = some (needToOrd c.ned)) ∧ (c.kin = 1 → c.ret = mine)

theorem EnvSoft.ofNone {need : Bell → Option NeedOrd} {mine : Rets} {s : GenSf TM}
    (h : ∀ o, HoonMap.get s.soft o = none) : EnvSoft need mine s := fun o c hc => by rw [h o] at hc; cases hc

/-- **What `+run` at `mono` `|` keeps of the soft calls of a state** (the slot `pre` of the laws): (ENV), under a
premise `Ev` that the caller of the law chooses.  At `Ev := False` it asks nothing (the laws from every well formed
state); at `Ev := True` it is (ENV). -/
def EnvIf (Ev : Prop) (need : Bell → Option NeedOrd) (mine : Rets) (s : GenSf TM) : Prop :=
  Ev → EnvSoft need mine s

theorem EnvIf.any {need : Bell → Option NeedOrd} {mine : Rets} (s : GenSf TM) : EnvIf False need mine s := fun h => h.elim

/-- Every open call of the later state is a call of the earlier one, with the same callee, need, kind and shape of the
product. -/
def RecK (s s' : GenSf TM) : Prop :=
  ∀ o c', HoonMap.get s'.soft o = some c' → ∃ c, HoonMap.get s.soft o = some c ∧
    c'.b = c.b ∧ c'.ned = c.ned ∧ (c'.kin, c'.ret) = (c.kin, c.ret)

theorem RecK.of_eq {s s' : GenSf TM} (h : s'.soft = s.soft) : RecK s s' :=
  fun o c' hc' => ⟨c', by rw [← h]; exact hc', rfl, rfl, rfl⟩

theorem RecK.trans {s s1 s' : GenSf TM} (h1 : RecK s s1) (h2 : RecK s1 s') : RecK s s' := fun o c'' hc'' => by
  obtain ⟨c', hc', b2, n2, k2⟩ := h2 o c'' hc''
  obtain ⟨c, hc, b1, n1, k1⟩ := h1 o c' hc'
  exact ⟨c, hc, b2.trans b1, n2.trans n1, k2.trans k1⟩

theorem RecK.keys {s s' : GenSf TM} (h : RecK s s') :
    ∀ o, HoonMap.get s.soft o = none → HoonMap.get s'.soft o = none := fun o ho => by
  cases hc : HoonMap.get s'.soft o with
  | none => rfl
  | some c' => obtain ⟨c, hc0, _⟩ := h o c' hc; rw [ho] at hc0; cases hc0

/-- A premise on the soft calls of a state that holds on when no soft call is opened and the callee, the need, the
kind and the shape of every open call stay (before it: when no soft call is opened). -/
def PreOK (pre : GenSf TM → Prop) : Prop :=
  ∀ s s', RecK s s' → pre s → pre s'

theorem PreOK.none : PreOK SoftNone := fun _ _ h hs o => h.keys o (hs o)

theorem PreOK.envIf {Ev : Prop} {need : Bell → Option NeedOrd} {mine : Rets} : PreOK (EnvIf Ev need mine) :=
  fun _ _ h hs hE o c' hc' => by
    obtain ⟨c, hc, hb, hn, hkr⟩ := h o c' hc'
    have hkk : c'.kin = c.kin := congrArg Prod.fst hkr
    have hrt : c'.ret = c.ret := congrArg Prod.snd hkr
    rw [hb, hn, hkk, hrt]
    exact hs hE o c hc

theorem PreOK.same {pre : GenSf TM → Prop} (hp : PreOK pre) {s s' : GenSf TM} (h : s'.soft = s.soft) (hs : pre s) :
    pre s' := hp s s' (RecK.of_eq h) hs

/-- (RUN) for the nomm `nm` compiled by `run`, toward every goal without a need, from every well-formed state (`StOK`,
`GoalOK`, `StatPre`) that meets `pre`: the final state meets `pre`, `Post` and `RunEqA`, and the need handed back is
in the class `G` of the needs that a call may be given (what a call assumes of its goal's need is what it concludes of
the need that it hands back).  `pre` asks nothing at `mono` `|` and is `SoftNone` at `mono` `&`, which opens no soft call
and does not read `sofp.gen`. -/
def RunLawGA (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv)
    (code : Bell → Option Nomm) (nm : Nomm) (mine : Rets := Rets.one) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → Flat goal →
    pre sa → StOK sa → GoalOK sa goal → StatPre sa goal region →
      pre sb ∧ Post sa sb goal region nex ∧ RunEqA ans gul env code nm goal sa sb nex mine ∧ G sb nex.laz

/-- **The law at the goal `%done` of a function that returns its product in parts** (`mine` is a pair): the part
of `RunLawGA` that a law toward the goals without a need takes as given, because it comes from the law toward
`[%next ..]`: `+done-next` makes the return a `%next` goal whose need is the need of the parts (`rets-need`). -/
def RunLawDoneA (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv)
    (code : Bell → Option Nomm) (nm : Nomm) (mine : Rets) : Prop :=
  ∀ (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run CGoalL.done region sa = some (nex, sb) →
    pre sa → StOK sa → StatPre sa CGoalL.done region →
      pre sb ∧ Post sa sb CGoalL.done region nex ∧ RunEqA ans gul env code nm CGoalL.done sa sb nex mine ∧
        G sb nex.laz

/-- `RunLawGA` at the answers of the reference itself, in the text it had before the answers were a
parameter: the form that `proofs/Sound/Compile`, `proofs/Total` and `proofs/Sound/Backward` read (`proofs/Sound/Run/RunRef.lean` gives it
from `RunLawGA`). -/
def RunLawG (G : GenSf TM → Lazy LS → Prop) (pre : GenSf TM → Prop)
    (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv)
    (code : Bell → Option Nomm) (nm : Nomm) (gul : Noun := A 0) (mine : Rets := Rets.one) : Prop :=
  ∀ (goal : CGoalL LS) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run goal region sa = some (nex, sb) → Flat goal →
    pre sa → StOK sa → GoalOK sa goal → StatPre sa goal region →
      pre sb ∧ Post sa sb goal region nex ∧ RunEq (gul := gul) env code nm goal sa sb nex (mine := mine) ∧ G sb nex.laz

/-- **(RUN) for a nomm, toward every goal without a need, from every well-formed state**, `mono` `|`
(`runLCS2`), whatever soft calls are open. -/
def RunLawA (ans : CallAns) (gul : Noun) (Ev : Prop) (G : GenSf TM → Lazy LS → Prop) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm) : Prop :=
  RunLawGA ans gul G (EnvIf Ev env.need env.mine) (runLCS2 env snd nm) env code nm env.mine

/-- The model of `$` at `mono` `&`, as `runModel` of `LawRun.lean` has it: `runLCHR` on the code, `soft.gen`
kept. -/
def runH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    CGoalL LS → List Nat → CMS TM (NextL LS) :=
  fun goal region => liftS (runLCHR env snd true nm goal region)

/-- The same at `mono` `&` (`runLCHR`), from a state with no soft call open. -/
def RunLawHA (ans : CallAns) (gul : Noun) (G : GenSf TM → Lazy LS → Prop) (env : CallEnv) (snd : Nomm → NeedOrd → Bool)
    (code : Bell → Option Nomm) (nm : Nomm) : Prop :=
  RunLawGA ans gul G SoftNone (runH env snd nm) env code nm

/-! ## `Run` across a hop and across a frame -/

/-- A block of the open code: its label and its targets are below `bo-gen`, and its targets are below it in the
rank. -/
theorem unpM_targets {s : GenSf TM} (h : StOK s) (rank : Nat → Nat)
    (hrank : ∀ o b, HoonMap.get s.g.blocks o = some b → ∀ t ∈ finTargets b.fin, rank t < rank o)
    {o : Nat} {b : Blob} (hb : HoonMap.get (unpM s.g) o = some b) :
    o < s.g.bo ∧ ∀ t ∈ finTargets b.fin, t < s.g.bo ∧ rank t < rank o := by
  rw [get_unpM] at hb
  cases hg : HoonMap.get s.g.blocks o with
  | none => rw [hg] at hb; cases hb
  | some b0 =>
    rw [hg] at hb
    simp only [Option.map_some, Option.some.injEq] at hb
    rw [← hb]
    simp only [renBlob, finTargets_renFin]
    exact ⟨(h.lab o b0 hg).1, fun t ht => ⟨(h.lab o b0 hg).2 t ht, hrank o b0 hg t ht⟩⟩

/-- **`RunS` across a block that only jumps.**  The state `s'` has at `o` a block without parameters and ops
that is no block of a bond, whose terminator, on the store that the requests at `o` leave, jumps to the block `t`
of `s` (a block without parameters) and changes nothing, and the open code of `s` below `bo-gen` of `s`.  The run
of `s'` from `o` is the run of `s` from `t` when the requests at `o` and then at `t` on the one side do to the
store what the requests at `t` do on the other, the requests at every other block of `s` do the same on both
sides, and the hooks of the two states do the same at every block of `s` (`HSame`). -/
theorem RunS_via {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (fin : Termin) (b : Blob) (ho : HoonMap.get (unpM s'.g) o = some ⟨[], [], fin⟩)
    (hso : HoonMap.get s'.soft o = none)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w'.frames) (rq ++ w.frames) x)
    (hfin : ∀ m2, fills w'.store ((rq' ++ w'.frames).filter (·.o == o)) = some m2 →
      finStep w.O gul fin w.st m2 w.trace = some (.inr (w.st, m2, w.trace, ⟨[], t⟩)))
    (hT : fills w'.store ((rq' ++ w'.frames).filter (·.o == o) ++ (rq' ++ w'.frames).filter (·.o == t)) =
      fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    RunS (gul := gul) w' s' ⟨[], o⟩ rq' = RunS (gul := gul) w s ⟨[], t⟩ rq := by
  obtain ⟨rank, hrank, hrankS⟩ := hok.acyc
  have ht := unpM_targets hok rank hrank hb
  rw [RunS_eq, RunS_eq, hO, hst, htr]
  congr 1
  exact runSoft_via (fun x => x < s.g.bo ∧ rank x < rank t)
    (fun x hx => hfr x hx.1)
    (fun x hx m => hrq x hx.1 (fun e => by rw [e] at hx; exact Nat.lt_irrefl _ hx.2) m)
    (fun x hx => (hX x hx.1).same _ _)
    (fun x b' hx hb' y hy => by
      have := (unpM_targets hok rank hrank hb').2 y hy
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    (fun x hx st m tr st' m' tr' j' h => by
      have := softX_target hok rank hrankS h
      exact ⟨this.1, Nat.lt_trans this.2 hx.2⟩)
    o t fin b ho (softX_inert hso) hb (by rw [hfr t ht.1]; exact hb) hpar ((hX t ht.1).same _ _)
    (fun y hy => ht.2 y hy)
    (fun st m tr st' m' tr' j' h => softX_target hok rank hrankS h)
    w.st w.store w'.store w.trace hfin hT

/-- **`RunS` across a hop.**  The state `s'` has at `o` an empty hop to the block `t` of `s` (a block without
parameters) and the open code of `s` below `bo-gen` of `s`. -/
theorem RunS_hop {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (o t : Nat) (b : Blob) (ho : HoonMap.get (unpM s'.g) o = some ⟨[], [], Termin.hop ⟨[], t⟩⟩)
    (hso : HoonMap.get s'.soft o = none)
    (hb : HoonMap.get (unpM s.g) t = some b) (hpar : b.par = [])
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w'.frames) (rq ++ w.frames) x)
    (hT : fills w'.store ((rq' ++ w'.frames).filter (·.o == o) ++ (rq' ++ w'.frames).filter (·.o == t)) =
      fills w.store ((rq ++ w.frames).filter (·.o == t)))
    (hrq : ∀ x, x < s.g.bo → x ≠ t → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x))) :
    RunS (gul := gul) w' s' ⟨[], o⟩ rq' = RunS (gul := gul) w s ⟨[], t⟩ rq :=
  RunS_via (gul := gul) hok hfr o t _ b ho hso hb hpar w w' hO hst htr rq rq' hX (fun _ _ => rfl) hT hrq

/-- **`RunS` across a frame.**  The state `s'` has the open code of `s` below `bo-gen` of `s`; the run from a
block of `s` is the same in both, when the requests at every block of `s` do the same on both sides and the hooks
of the two states do the same at every block of `s`. -/
theorem RunS_frame {s s' : GenSf TM} (hok : StOK s)
    (hfr : ∀ o, o < s.g.bo → HoonMap.get (unpM s'.g) o = HoonMap.get (unpM s.g) o)
    (w w' : World σ) (hO : w'.O = w.O) (hst : w'.st = w.st) (htr : w'.trace = w.trace)
    (hsto : w'.store = w.store) (rq rq' : List Req)
    (hX : ∀ x, x < s.g.bo → HSame s' s (rq' ++ w'.frames) (rq ++ w.frames) x)
    (hrq : ∀ x, x < s.g.bo → ∀ m, fills m ((rq' ++ w'.frames).filter (·.o == x)) =
      fills m ((rq ++ w.frames).filter (·.o == x)))
    (t : Jmp) (ht : t.there < s.g.bo) : RunS (gul := gul) w' s' t rq' = RunS (gul := gul) w s t rq := by
  rw [RunS_eq, RunS_eq, hO, hst, htr, hsto]
  congr 1
  exact runSoft_frame (fun x => x < s.g.bo) hfr hrq (fun x hx => (hX x hx).same _ _)
    (fun x b hx hb => unpM_closed hok x b hx hb) (softX_closed hok _ _ _) _ _ _ _ ht

end Formalization.SkaModel.RunSpec
