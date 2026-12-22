import lemmas.Total.PreOpt

/-!
# `PreOptN`: what a walk hands to the steps behind it, at either mono (track TOT, run twenty-one, task 2)

(OPT-INV) of the compile BY ARGUMENTS asks `OptOK` of the straight that `member` of `+compile-scc-in` makes at
`%done` (`memberDone`, `lemmas/Run/Model/Ska/Member.lean`).  A `%dire` poke by arguments hands that straight to
`+optimize` (Hoon 10021 to 10030), so the poke returns only if `+optimize` does.

WHAT STANDS BETWEEN THE WALK AND THE STRAIGHT at mono `|` (the compile by arguments does not pass `+kerf`), in
the Hoon's order (`member`, Hoon 3551 to 3608):

1. `+collapse-shape` (`collapseShapeS`): the shape of the subject, with registers allocated for it (`ned-final`);
2. `+bake-need` (`bakeNeed`): the need without the leaves that the sock of the bell knows, and the registers to
   load with constants;
3. `+coerce-lazy` (`coerceLazyLS`): the need of the walk met from the registers of `ned-final`, at the block of
   `then.nex` and at the block of every entry; at an entry at a SOFT LABEL nothing is emitted: each register is
   asked of the soft call of the label (`+soft-ask`, a request in `soft.gen`);
4. `+soft-done` (`softDone softEmit`): every soft call with a request gets its tries, its fall and its merge
   (`+soft-emit`); the registers asked are defined by the ops that go into the head block of the call;
5. the load of the baked registers at the block of `then.nex` (`addOps`);
6. at a pessimized shape, `+coerce-soft` (`coerceSoftM`): a new entry need and, with requests, a chain of tries
   in front of the block;
7. `+to-straight` (`toStraightF`) of the entry need, which is no single register: when its registers are no run
   it goes the map path (`mapBlocks`), a renaming made in the order of first appearance.

`PreOptN nex s` is ONE predicate for the two walks.  It is `PreOpt` with one change in the view: an entry of the
need at a soft label is filled at the head block of the soft call of its label (`homeOf`).  A state with no soft
label has the view of `PreOpt` (`preViewN_noSoft`), so `PreOptN` IS `PreOpt` there (`preOptN_iff`); the walk at
mono `&` leaves no soft label (`runModel_true_sofp`), so `WalkPre` is `PreOptN` of the walk at mono `&`
(`walkPre_iff`).

* **`WalkPreN`**: the walk at mono `|` hands back `PreOptN`, under the statics with which it is proved to return
  (`Called` in the place of `CalledM`).  NOT PROVED, for the track of the walk (RN1).
* **`WalkPreB`**: the two in one statement, by the mode; `walkPreB_iff`.
* **`FinishOpt`**: steps 1 to 7 take `PreOptN` of the walk to `OptOK` of the straight.  NOT PROVED, a NAMED
  PREMISE, OURS (the step of `+kerf` in the unary compile was `KerfMid`, proved in `KerfProof.lean`).
* **`MemberOpt`**: (OPT-INV) of one compile by arguments; `memberOpt_of : WalkPreN → FinishOpt → MemberOpt`.

Executed (harness `t21/nary`, native): at every `%done` compile of the D rows, 296 compiles: the clauses of
`PreOptN` at the end of the walk, the twelve clauses behind `+soft-done` and behind the load of the baked
registers with the registers of the entry need given, the twelve clauses of the straight; 0 false.  THE ROW SETS
ARE THIN behind the walk: one function (two compiles) has a soft call with a request, no compile bakes a
register, none has an entry need that is no run, none is pessimized.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)

/-! ## The view with soft labels -/

/-- **Where the registers of an entry of the need are filled**: at its block; for an entry at a soft label, at
the head block of the soft call of the label (`+soft-emit` puts the ops that define them there). -/
def homeOf (s : GenSf TM) (o : Nat) : Nat :=
  match HoonMap.get s.sofp o with
  | Option.none => o
  | some p => ((HoonMap.get s.soft p.o).map (·.head)).getD o

/-- The registers of the entries of the need whose home is block `k`. -/
def entRegsN (nex : NextL LS) (s : GenSf TM) (k : Nat) : List Nat :=
  (nex.laz.ents.filter fun e => homeOf s e.o == k).flatMap fun e => flattenNeed e.sure.ned

/-- **The view of `(nex, s)`**, soft labels read: `preView` with every entry filled at its home. -/
def preViewN (nex : NextL LS) (s : GenSf TM) : BG := fun k =>
  if k = 0 then some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩
  else (HoonMap.get s.g.blocks k).map fun b =>
    ⟨b.par.map (unproxy s.g.cond), fillOps (entRegsN nex s k) ++ b.body.map (renPole (unproxy s.g.cond)),
      renFin (unproxy s.g.cond) b.fin⟩

/-- **What a walk hands to the steps behind it**, at either mono: the clauses of `PreOpt`, the paths on the view
with soft labels. -/
structure PreOptN (nex : NextL LS) (s : GenSf TM) : Prop where
  /-- (local) the parameters of a block are distinct -/
  par : ∀ o b, HoonMap.get s.g.blocks o = some b → b.par.Nodup
  /-- (local) a two-way end passes no argument -/
  two : ∀ o b j, HoonMap.get s.g.blocks o = some b → twoWay b.fin = true → j ∈ getJmps b.fin → j.args = []
  /-- (local to the emit site of the jump) a jump passes as many arguments as its target has parameters -/
  arity : ∀ o b j b2, HoonMap.get s.g.blocks o = some b → j ∈ getJmps b.fin →
    HoonMap.get s.g.blocks j.there = some b2 → j.args.length = b2.par.length
  /-- (local) a proxy register is only read, and the base of a proxy is no proxy -/
  proxy : (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ r ∈ blockDefs b, HoonMap.get s.g.cond r = none) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → HoonMap.get s.g.cond e.1 = none
  /-- (the need handed back) its registers are distinct and none is a proxy -/
  need : (needRegs nex).Nodup ∧ ∀ r ∈ needRegs nex, HoonMap.get s.g.cond r = none
  /-- (the jump handed back) `then.nex` passes as many arguments as its target has parameters -/
  th : ∀ b, HoonMap.get s.g.blocks nex.th.there = some b → nex.th.args.length = b.par.length
  /-- (local) the registers of the blocks and of `cond` are below `re-gen` -/
  regs : (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.par ++ blockDefs b, x < s.g.re) ∧
    (∀ o b, HoonMap.get s.g.blocks o = some b → ∀ x ∈ b.body.flatMap Opt.poleRegs ++ finRegs b.fin, x < s.g.re) ∧
    ∀ k e, HoonMap.get s.g.cond k = some e → k < s.g.re ∧ e.1 < s.g.re
  /-- (paths) single assignment of the view with soft labels, entered at its block 0, nothing given -/
  view : GInv (fun _ => False) (preViewN nex s) 0

/-! ## With no soft label it is `PreOpt` -/

theorem homeOf_noSoft {s : GenSf TM} (h : ∀ o, HoonMap.get s.sofp o = none) (o : Nat) : homeOf s o = o := by
  unfold homeOf
  rw [h o]

theorem preViewN_noSoft {nex : NextL LS} {s : GenSf TM} (h : ∀ o, HoonMap.get s.sofp o = none) :
    preViewN nex s = preView nex s := by
  funext k
  unfold preViewN preView entRegsN entRegs
  simp only [homeOf_noSoft h]

/-- **On a state with no soft label, `PreOptN` is `PreOpt`.** -/
theorem preOptN_iff {nex : NextL LS} {s : GenSf TM} (h : ∀ o, HoonMap.get s.sofp o = none) :
    PreOptN nex s ↔ PreOpt nex s := by
  constructor
  · intro p
    exact ⟨p.par, p.two, p.arity, p.proxy, p.need, p.th, p.regs, by rw [← preViewN_noSoft h]; exact p.view⟩
  · intro p
    exact ⟨p.par, p.two, p.arity, p.proxy, p.need, p.th, p.regs, by rw [preViewN_noSoft h]; exact p.view⟩

/-- **The walk at mono `&` writes no soft call and no soft label.** -/
theorem runModel_true_sofp {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {sup : Option Nomm} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {s0 s1 : GenSf TM} {nex : NextL LS}
    (h : runModel true env snd sup nm goal region s0 = some (nex, s1)) : s1.soft = s0.soft ∧ s1.sofp = s0.sofp := by
  unfold runModel at h
  simp only [if_true, liftS, Option.map_eq_some_iff] at h
  obtain ⟨p, -, e⟩ := h
  cases e
  exact ⟨rfl, rfl⟩

/-! ## The statements for the walk -/

/-- **"The walk at mono `|` gives `PreOptN`"**: for the track of the walk (RN1), with `WalkPre`. -/
def WalkPreN : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    SndOK snd → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1

/-- **"The walk gives `PreOptN`", at either mono**: ONE statement for the track of the walk. -/
def WalkPreB : Prop :=
  ∀ (mono : Bool) (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    SndOK snd → Hinted env.cod nm → (if mono then CalledM env nm else Called env nm) → Axis10 nm →
    runModel mono env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1

/-- **`WalkPre` is `PreOptN` of the walk at mono `&`.** -/
theorem walkPre_iff : WalkPre ↔
    ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
      SndOK snd → Hinted env.cod nm → CalledM env nm → Axis10 nm →
      runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 := by
  have hs : ∀ {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL LS} {s1 : GenSf TM},
      runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      ∀ o, HoonMap.get s1.sofp o = none := by
    intro env snd nm nex s1 h o
    rw [(runModel_true_sofp h).2]
    exact HoonMap.get_empty o
  constructor
  · intro h env snd nm nex s1 a b c d e
    exact (preOptN_iff (hs e)).mpr (h env snd nm nex s1 a b c d e)
  · intro h env snd nm nex s1 a b c d e
    exact (preOptN_iff (hs e)).mp (h env snd nm nex s1 a b c d e)

/-- **The one statement is the two.** -/
theorem walkPreB_iff : WalkPreB ↔ WalkPre ∧ WalkPreN := by
  rw [walkPre_iff]
  constructor
  · intro h
    exact ⟨fun env snd nm nex s1 a b c d e => h true env snd nm nex s1 a b c d e,
      fun env snd nm nex s1 a b c d e => h false env snd nm nex s1 a b c d e⟩
  · intro h mono env snd nm nex s1 a b c d e
    cases mono with
    | true => exact h.1 env snd nm nex s1 a b c d e
    | false => exact h.2 env snd nm nex s1 a b c d e

/-! ## The steps behind the walk at mono `|` -/

/-- **The steps behind the walk of the compile by arguments** (1 to 7 of the head of the file): they take
`PreOptN` of what the walk hands back to `OptOK` of the straight of `member`.  NOT PROVED: a named premise. -/
def FinishOpt : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM) (nex : NextL LS) (s1 : GenSf TM),
    SndOK snd → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) → PreOptN nex s1 →
    memberDone env snd b nm keep was prev NeedOrd.none = some out → OptOK out.str

/-- **(OPT-INV) of one compile by arguments**, under the statics of the compile. -/
def MemberOpt : Prop :=
  ∀ (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM), SndOK snd → Hinted env.cod nm → Called env nm → Axis10 nm →
    memberDone env snd b nm keep was prev NeedOrd.none = some out → OptOK out.str

/-- `member` at `%done` that returns has run its walk. -/
theorem memberDone_walk {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm keep was prev topB = some out) :
    ∃ nex s1, runModel false env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
  unfold memberDone at h
  split at h
  · cases h
  · obtain ⟨⟨r, st⟩, hr, -⟩ := Option.bind_eq_some_iff.mp h
    unfold memberRes at hr
    split at hr
    · cases hr
    · obtain ⟨⟨nex, s1⟩, hw, -⟩ := Option.bind_eq_some_iff.mp hr
      exact ⟨nex, s1, hw⟩

/-- **(OPT-INV) of one compile by arguments from "the walk gives `PreOptN`" and the steps behind it.** -/
theorem memberOpt_of (hW : WalkPreN) (hF : FinishOpt) : MemberOpt := by
  intro env snd b nm keep was prev out hsnd hh hc hx h
  obtain ⟨nex, s1, hw⟩ := memberDone_walk h
  exact hF env snd b nm keep was prev out nex s1 hsnd hh hc hx hw (hW env snd nm nex s1 hsnd hh hc hx hw) h

end Formalization.SkaModel.Total
