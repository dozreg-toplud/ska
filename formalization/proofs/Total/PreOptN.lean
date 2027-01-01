import proofs.Total.PreOpt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# `PreOptN`: what a walk hands to the steps behind it, at either mono

(OPT-INV) of the compile BY ARGUMENTS asks `OptOK` of the straight that `member` of `+compile-scc-in` makes at
`%done` (`memberDone`, `proofs/Model/Ska/Member.lean`).  A `%dire` poke by arguments hands that straight to
`+optimize`, so the poke returns only if `+optimize` does.

WHAT STANDS BETWEEN THE WALK AND THE STRAIGHT at mono `|` (the compile by arguments does not pass `+kerf`), in
the Hoon's order (`member`, Hoon 4204 to 4261):

1. `+collapse-shape` (`collapseShapeS`): the shape of the subject, with registers allocated for it (`ned-final`);
2. `+bake-need` (`bakeNeed`): the need without the leaves that the sock of the bell knows, and the registers to
   load with constants;
3. `+coerce-lazy` (`coerceLazyLS`): the need of the walk met from the registers of `ned-final`, at the block of
   `then.nex` and at the block of every entry; at an entry at a SOFT LABEL nothing is emitted: each register is
   asked of the soft call of the label (`+soft-ask`, a request in `soft.gen`);
4. `+soft-done` (`softDone (softEmit mine)`): every soft call with a request gets its tries, its fall and its merge
   (`+soft-emit`); the registers asked are defined by the ops that go into the head block of the call;
5. the load of the baked registers at the block of `then.nex` (`addOps`);
6. at a pessimized shape, `+coerce-soft` (`coerceSoftM`): a new entry need and, with requests, a chain of tries
   in front of the block;
7. `+to-straight` (`toStraightF`) of the entry need, which is no single register: when its registers are no run
   it goes the map path (`mapBlocks`), a renaming made in the order of first appearance.

`PreOptN nex s` is ONE predicate for the two walks.  It is `PreOpt` with two changes in the view and one clause more.
THE VIEW: what `+soft-emit` will put at the END of the head block of a soft call stands there in the view: the read of
the source of every request the call holds (`%cel`), then the fills of the registers of the needs of its requests
(`reqOps`), then the fills of the registers of the entries of the need that are at a soft label of the call
(`entSoft`).  An entry at a block is filled in front of its block, as in `PreOpt` (`entOwn`).  A form with the fills
in front of the head block and the sources read at the block `last` would not say what `+soft-emit` needs: the cuts go
to the end of the head block and read the sources THERE.  THE CLAUSE `args`: no jump passes a register that the end of
a head block fills; the flag path of `+soft-emit` makes such registers parameters of its merge blocks, and `DownPar`
speaks of every block, reached or not.  A state with no soft call and no soft label has the view of `PreOpt`
(`preViewN_noSoft`), so `PreOptN` is `PreOpt` there; the walk at mono `&` leaves none
(`runModel_true_sofp`), so `WalkPre` is `PreOptN` of the walk at mono `&`.

* **`WalkPreN`**: the walk at mono `|` hands back `PreOptN`, under the statics with which it is proved to return
  (`Called` in the place of `CalledM`, and `SofOK`).  It is a theorem: `walkPreN_of_rest` with
  `walkGivesOptimizerInput` (`WalkGivesOptimizerInput.lean`).
* **`FinishOpt`**: steps 1 to 7 take `PreOptN` of the walk to `OptPre` of the straight.  Cut into one statement per
  step in `FinishMid.lean`.
* **`MemberOpt`**: (OPT-INV) of one compile by arguments; `memberOpt_of : WalkPreN → FinishOpt → MemberOpt`.

Four clauses are there for the step of `+coerce-lazy` (`CoerceMid`, `FinishMid.lean`): `nodef` (in `PreOpt` too),
`bond`, `qreg` (the walk's invariant has each: `GoalN.once`, `SoftShape`, `SoftInv.req`,
`proofs/Sound/Run`), and `qsrc`, of the registers of the entries at a soft label
(`qsrcSoft_post`, `proofs/Sound/Run/RunPreOptReadMore.lean`).
And `some` (in `PreOpt` too): no jump of the walk passes `~`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)

variable {mine : Formalization.SkaModel.Rets}

/-! ## The view with soft labels -/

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
  /-- (local) no jump passes a register that the end of a head block fills in the view: a register of the need of a
  request, or of an entry at a soft label -/
  args : ∀ o b j r, HoonMap.get s.g.blocks o = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    ∀ k, unproxy s.g.cond r ∉ (reqOps s.soft k).filterMap aliasDst ∧ unproxy s.g.cond r ∉ entSoft nex s k
  /-- (the need handed back and the requests) no register of the need handed back is filled in the view as a register of
  the need of a request -/
  nreq : ∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps s.soft k).filterMap aliasDst
  /-- (paths) single assignment of the view with soft labels, entered at its block 0, nothing given -/
  view : GInv (fun _ => False) (preViewN nex s) 0
  /-- (paths) the source of a request of a soft call is no parameter of a block at or below the head block of the call -/
  psrc : ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
    GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par
  /-- (local) the source of a request is no register of the need of a request (of any open call) -/
  rsrc : ∀ k k' op r, op ∈ reqOps s.soft k → r ∈ aliasReads op →
    unproxy s.g.cond r ∉ (reqOps s.soft k').filterMap aliasDst
  /-- (NEED-ONCE; the need handed back) no block has a register of the need handed back as a parameter or as the
  destination of an op, reached from the entry or not: `Once` of the walk's invariant (`GoalN.once`,
  `proofs/Sound/Run/RunNext.lean`).  `+coerce-lazy` puts the definitions of those registers in front of other blocks
  than the view does (of the sure need: the block of `then.nex`, not block 0; of an entry at a soft label: the bond of
  its call, not the end of the head block), so `view.once` does not carry them -/
  nodef : ∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b
  /-- (BOND-HOP; local to `+soft-bond`) the head block of the soft call of an entry of the need at a soft label is a
  block that hops, without arguments, to the key of the call (its bond): `SoftShape` of the walk's invariant
  (`StOK.dom`, `proofs/Sound/Run/RunHop.lean`).  `+coerce-lazy` puts the moves of such an entry in front of the bond,
  the view fills its registers at the end of the head block -/
  bond : ∀ e ∈ nex.laz.ents, ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
    ∃ b, HoonMap.get s.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩
  /-- (REQ-REGS; local to `+soft-ask`) the source and the registers of the need of a request of an open soft call are
  below `re-gen`: `SoftInv.req` of the walk's invariant.  The registers of `ned-final` are new (`+collapse-shape`
  allocates them), so no request defines one -/
  qreg : ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, q.1 < s.g.re ∧ ∀ r ∈ flattenNeed q.2.1, r < s.g.re
  /-- (REQ-SRC; the need handed back and the requests) the source of a request of an open soft call, read through the
  proxies, is no register of the need of an ENTRY AT A SOFT LABEL.  `+coerce-lazy` files the need of an entry at a
  soft label as the need of a new request; with a source of an old request among its registers, `rsrc` would be false
  behind it.  The clause speaks of the registers of the entries at a soft label only, the only ones the one use reads
  (`coerceMid_of_softPre`, `CoerceMid.lean`, through `CoCtx.reqOrigin`); `qsrcSoft_post`
  (`proofs/Sound/Run/RunPreOptReadMore.lean`, from (FAM-HOME)) has this conclusion; at a register of the sure part or of
  an entry at a block no invariant of the walk gives it, and nothing reads it there -/
  qsrc : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ x ∈ flattenNeed e.sure.ned,
    ∀ k op r, op ∈ reqOps s.soft k → r ∈ aliasReads op → unproxy s.g.cond r ≠ x
  /-- (CEL; local) seen through `unproxy`, a `%hed` / `%tal` of a register is behind a `%cel` of it in its own body,
  with no write of the register between (`+kern-need`).  The FIRST case of `PreOpt.cel` alone: at mono `|` there is no
  `+mono-try-call`.  The text is `Opt.CelBodyW s.g` (`proofs/Sound/Optimizer/CelWalk.lean`), word for word -/
  cel : ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r
  /-- (POIS-W; local) no jump of a block passes `~`: the walk passes registers only (at `+sect`: `sect_plain`); the one
  `~` of the code is made later, by `+soft-emit` at the join of a deferred `%mean`.  LAST field: its name shadows
  `Option.some` behind it -/
  some : ∀ o b j, HoonMap.get s.g.blocks o = Option.some b → j ∈ getJmps b.fin → Option.none ∉ j.args

/-! ## With no soft label it is `PreOpt` -/

theorem softHome_noSoft {s : GenSf TM} (h : ∀ o, HoonMap.get s.sofp o = none) (o : Nat) : softHome s o = none := by
  unfold softHome
  rw [h o]; rfl

theorem reqOps_empty (k : Nat) : reqOps (HoonMap.empty : TM SoftCall) k = [] := by
  unfold reqOps
  have e : TreapMap.tap (HoonMap.empty : TM SoftCall) = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun p hp => ?_
    have := (Formalization.Compiler.TreapMap.mem_tap _ p.1 p.2).mp hp
    rw [show Formalization.Compiler.TreapMap.get (HoonMap.empty : TM SoftCall) p.1 = HoonMap.get (HoonMap.empty : TM SoftCall) p.1 from rfl,
      HoonMap.get_empty] at this
    cases this
  rw [e]; rfl

theorem preViewN_noSoft {nex : NextL LS} {s : GenSf TM} (h : ∀ o, HoonMap.get s.sofp o = none)
    (hq : s.soft = HoonMap.empty) : preViewN nex s = preView nex s := by
  funext k
  have e0 : ∀ l : List (LazyEnt LS), l.filter (fun _ => false) = [] := fun l => by
    induction l with
    | nil => rfl
    | cons a l ih => simpa using ih
  unfold preViewN preView entOwn entSoft entRegs
  simp [softHome_noSoft h, hq, reqOps_empty, e0, fillOps]

/-- **The walk at mono `&` writes no soft call and no soft label.** -/
theorem runModel_true_sofp {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm}
    {goal : CGoalL LS} {region : List Nat} {s0 s1 : GenSf TM} {nex : NextL LS}
    (h : runModel true env snd nm goal region s0 = some (nex, s1)) : s1.soft = s0.soft ∧ s1.sofp = s0.sofp := by
  unfold runModel at h
  simp only [ite_true, liftS, Option.map_eq_some_iff] at h
  obtain ⟨p, -, e⟩ := h
  cases e
  exact ⟨rfl, rfl⟩

/-! ## The statements for the walk -/

/-- **"The walk at mono `|` gives `PreOptN`"**, with `WalkPre`.  Under the statics of the compile by arguments, at the
oracle `sndOf code` of a code table (no generic `snd`): `EnvStat` of the environment and strictly normal socks of the
callees (the two static premises of `SoftPre'`; the driver supplies both, `done_stat`), (SOF) (`SofOK`: the driver's
environment has it, `sofOK_envOf`), (HINTED), (CALLED), (N10-AXIS). -/
def WalkPreN : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptN nex s1

/-! ## The steps behind the walk at mono `|` -/

/-- **The steps behind the walk of the compile by arguments** (1 to 7 of the head of the file): they take
`PreOptN` of what the walk hands back to `OptPre` of the straight of `member`, at the oracle `sndOf code` of a code table (the one the driver compiles
with; the statics of the steps are proved for it) and a previous shape that is strictly normal (the driver's
`map-local` holds such shapes only; `+coerce-soft` is proved to hand on `StraightPre` under it).  It is the theorem
`finishOpt_of_softPre` (`CoerceMid.lean`) at `RunSpec.softPre` (`proofs/Sound/Compile/FinSoftStatic.lean`). -/
def FinishOpt : Prop :=
  ∀ {hel fre : Cape} (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm → (∀ p, prev = some p → SNormO p) →
    runModel false env (sndOf code) nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptN nex s1 → memberDone env (sndOf code) b nm hel fre keep was prev NeedOrd.none = some out → OptPre out.str

/-- **(OPT-INV) of one compile by arguments**, under the statics of the compile. -/
def MemberOpt : Prop :=
  ∀ {hel fre : Cape} (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM), EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    (∀ p, prev = some p → SNormO p) →
    memberDone env (sndOf code) b nm hel fre keep was prev NeedOrd.none = some out → OptOK out.str

/-- `member` at `%done` that returns has run its walk. -/
theorem memberDone_walk {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {b : Bell} {nm : Nomm} {keep : Bool}
    {was prev : Option NeedOrd} {topB : NeedOrd} {out : MemOut TM}
    (h : memberDone env snd b nm hel fre keep was prev topB = some out) :
    ∃ nex s1, runModel false env snd nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) := by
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
  intro hel fre env code b nm keep was prev out hst hno hso hh hc hx hp h
  obtain ⟨nex, s1, hw⟩ := memberDone_walk h
  exact ⟨hF env code b nm keep was prev out nex s1 hst hno hso hh hc hx hp hw
    (hW env code nm nex s1 hst hno hso hh hc hx hw) h, _, _, RW.memberDone_rets h⟩

end Formalization.SkaModel.Total
