import lemmas.Run.RunLaw

/-! # (RUN) in the form the induction over `+run` needs, for goals WITH a need (track RN1, 2026-12-10)

The statement for a goal `[%next laz then]`.  The equation is `eqRUN` of `lemmas/Run/LawRun.lean`, unchanged.
What differs from `RunLawG` of `RunLaw.lean` (goals without a need):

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
* `RunEqN`: (RUN) at one call.  The world is old for the goal's need and the riders, and the goal's need is apart
  from the riders in registers, as the riders are from each other (`RidersApart ((laz, _) :: rs)`).
* `RunLawNG`: at every call of a run toward a goal with a need.  A call closes no soft call, with no premise.
  `PostN` and `RunEqN` hold from a well formed state (`StOK`, `GoalN`, and the static part `StatPre` of
  `RunLaw.lean`) when no soft call is open in the final state: with one open, `+crash-need` writes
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

/-- What a call of `$` toward `[%next laz th]` may assume of the goal in the state `s`. -/
structure GoalN (s : GenSf TM) (laz : Lazy LS) (th : Jmp) : Prop where
  /-- the target is a block without parameters, jumped to without arguments -/
  th_args : th.args = []
  th_blk : ∃ b, HoonMap.get (unpM s.g) th.there = some b ∧ b.par = []
  /-- the blocks of the entries exist -/
  ent : ∀ q ∈ entries (A 0) laz whole, (HoonMap.get (unpM s.g) q.o).isSome = true
  /-- the registers are below `re-gen`, none is named twice, none is a proxy -/
  regs : ∀ r ∈ lazyRegs laz, r < s.g.re
  nodup : (lazyRegs laz).Nodup
  ncond : ∀ r ∈ lazyRegs laz, HoonMap.get s.g.cond r = none

/-- What a call of `$` toward `[%next laz th]` hands back, from the state `sa` to `sb` with `nex`. -/
structure PostN (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (region : List Nat) (nex : NextL LS) : Prop where
  ok : StOK sb
  bo_le : sa.g.bo ≤ sb.g.bo
  re_le : sa.g.re ≤ sb.g.re
  /-- frame: an old block that holds no entry of the goal's need has the same open code -/
  frame : ∀ o, o < sa.g.bo → (∀ q ∈ entries (A 0) laz whole, q.o ≠ o) →
    HoonMap.get (unpM sb.g) o = HoonMap.get (unpM sa.g) o
  /-- every old block stays, with its parameters -/
  keep : ∀ o b, HoonMap.get (unpM sa.g) o = some b → ∃ b', HoonMap.get (unpM sb.g) o = some b' ∧ b'.par = b.par
  /-- `then.nex` is a block without parameters, jumped to without arguments: a new block or the goal's target -/
  th_args : nex.th.args = []
  th_new : sa.g.bo ≤ nex.th.there ∨ nex.th.there = th.there
  th_blk : ∃ b, HoonMap.get (unpM sb.g) nex.th.there = some b ∧ b.par = []
  /-- the entries of the need handed back are at new blocks or at blocks of entries of the goal's need, and the
  blocks exist -/
  ent : ∀ q ∈ entries (A 0) nex.laz whole,
    (sa.g.bo ≤ q.o ∨ ∃ e ∈ entries (A 0) laz whole, e.o = q.o) ∧ (HoonMap.get (unpM sb.g) q.o).isSome = true
  /-- the registers of the need handed back are new or the goal's, none twice, none a proxy -/
  regs : ∀ r ∈ lazyRegs nex.laz, (sa.g.re ≤ r ∨ r ∈ lazyRegs laz) ∧ r < sb.g.re
  nodup : (lazyRegs nex.laz).Nodup
  ncond : ∀ r ∈ lazyRegs nex.laz, HoonMap.get sb.g.cond r = none
  /-- a proxy of the state after is one of the state before, or a new register whose tag ends in the region of
  the call or is the tag of the block of an entry of the goal's need -/
  cond : ∀ k e, HoonMap.get sb.g.cond k = some e → HoonMap.get sa.g.cond k = some e ∨
    (sa.g.re ≤ k ∧ (region <:+ e.2 ∨ ∃ q ∈ entries (A 0) laz whole, HoonMap.get sa.g.tags q.o = some e.2))
  /-- the tag of an old block stays; the block of every entry of the need handed back has a tag that ends in the
  region of the call or is the tag of the block of an entry of the goal's need -/
  tags : ∀ o t, o < sa.g.bo → HoonMap.get sa.g.tags o = some t → HoonMap.get sb.g.tags o = some t
  ent_tag : ∀ q ∈ entries (A 0) nex.laz whole, ∃ t, HoonMap.get sb.g.tags q.o = some t ∧
    (region <:+ t ∨ ∃ q' ∈ entries (A 0) laz whole, HoonMap.get sa.g.tags q'.o = some t)
  /-- the `%lax` parts of the need handed back hold no pair -/
  lax : laxOK nex.laz = true
  /-- the need handed back holds no pair of two `%none`s, and no two of its entries are at one block ((TAG)) -/
  norm : NormA nex.laz
  keys : KeysOK nex.laz

/-- **(RUN) at one call of `$` toward `[%next laz th]`**, from `sa` to `sb` with `nex`: `eqRUN` up to the content
of mean frames, for a world old for `sa`, the goal's need and the riders, riders that are in `sa` and apart in
registers from each other and from the goal's need, and the premises of `lawRUN`. -/
def RunEqN (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (laz : Lazy LS) (th : Jmp) (sa sb : GenSf TM)
    (nex : NextL LS) : Prop :=
  ∀ {σ : Type} (w : World σ) (subj : Noun) (rs : List Rider) (fuel : Nat) (f : Form),
    WOld w sa (laz :: rs.map (·.1)) → NeedsOK sa (rs.map (·.1)) → RidersApart ((laz, A 0, whole) :: rs) →
    OracleOK w.O code env.need → Fits code nm subj → (∀ r ∈ rs, ridesOn env.cod nm r.1 r.2.1 = true) →
    (nommF libT (A 0) code fuel w.trace subj nm).isSome = true →
    ∃ f', (eqRUN w code fuel sa sb nm (CGoalL.next laz th) nex subj f f' rs).blur.holds

/-- (RUN) for the nomm `nm` compiled by `run`, toward every goal with a need.  A call closes no soft call.  When
none is open in the final state, from every well-formed state and goal: `PostN` and `RunEqN`. -/
def RunLawNG (run : CGoalL LS → List Nat → CMS TM (NextL LS)) (env : CallEnv) (code : Bell → Option Nomm)
    (nm : Nomm) : Prop :=
  ∀ (laz : Lazy LS) (th : Jmp) (region : List Nat) (sa sb : GenSf TM) (nex : NextL LS),
    run (CGoalL.next laz th) region sa = some (nex, sb) →
    (softFree sb = true → softFree sa = true) ∧
    (softFree sb = true → StOK sa → GoalN sa laz th → StatPre sa (CGoalL.next laz th) region →
      PostN sa sb laz th region nex ∧ RunEqN env code nm laz th sa sb nex)

/-- **(RUN) for a nomm toward every goal with a need**, `mono` `|` (`runLCS2`). -/
def RunLawN (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawNG (runLCS2 env snd sup nm) env code nm

/-- The same at `mono` `&` (`runLCHR`). -/
def RunLawNH (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (code : Bell → Option Nomm) (sup : Option Nomm)
    (nm : Nomm) : Prop :=
  RunLawNG (runH env snd sup nm) env code nm

end Formalization.SkaModel.RunSpec
