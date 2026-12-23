import lemmas.Total.PreOpt

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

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

`PreOptN nex s` is ONE predicate for the two walks.  It is `PreOpt` with two changes in the view and one clause
more.  THE VIEW (restated in run twenty-three, with rows first): what `+soft-emit` will put at the END of the head
block of a soft call stands there in the view: the read of the source of every request the call holds (`%cel`),
then the fills of the registers of the needs of its requests (`reqOps`), then the fills of the registers of the
entries of the need that are at a soft label of the call (`entSoft`).  An entry at a block is filled in front of
its block, as in `PreOpt` (`entOwn`).  The form of run twenty-two (the fills in front of the head block, the
sources read at the block `last`) held on every row too, but it does not say what `+soft-emit` needs: the cuts go
to the end of the head block and read the sources THERE.  THE CLAUSE `args` (run twenty-three): no jump passes a
register that the end of a head block fills; the flag path of `+soft-emit` makes such registers parameters of
its merge blocks, and `DownPar` speaks of every block, reached or not.  A state with no soft call and no soft label has the view of
`PreOpt` (`preViewN_noSoft`), so `PreOptN` IS `PreOpt` there (`preOptN_iff`); the walk at mono `&` leaves none
(`runModel_true_sofp`), so `WalkPre` is `PreOptN` of the walk at mono `&` (`walkPre_iff`).

* **`WalkPreN`**: the walk at mono `|` hands back `PreOptN`, under the statics with which it is proved to return
  (`Called` in the place of `CalledM`, and `SofOK`).  NOT PROVED, for the track of the walk (RN1).
* **`WalkPreB`**: the two in one statement, by the mode; `walkPreB_iff`.
* **`FinishOpt`**: steps 1 to 7 take `PreOptN` of the walk to `OptOK` of the straight.  Cut into one statement per
  step in `FinishMid.lean` (run twenty-two).
* **`MemberOpt`**: (OPT-INV) of one compile by arguments; `memberOpt_of : WalkPreN → FinishOpt → MemberOpt`.

Executed (run twenty-two, harness `t22/rows`, native): the clauses of `PreOptN` at the end of the walk of every
`%done` compile of the row sets of run twenty-one and of four sets of random programs with soft calls, requests,
baked registers and pessimized shapes.  FINDING of those rows: the view of run twenty-one (no request ops) is
false where the walk itself files a request.

Run twenty-five: FOUR clauses more, for the step of `+coerce-lazy` (`CoerceMid`, `FinishMid.lean`), each with rows
first at the state behind the walk at mono `|` of every `%done` compile of 19 sets (1669 states, harness
`t25/rows/mkq25.py`, 0 false): `nodef` (NEED-ONCE; in `PreOpt` too, 0 false of 893 states at mono `&`), `bond`
(BOND-HOP), `qreg` (REQ-REGS): the walk's invariant has each (`GoalN.once`, `SoftShape`, `SoftInv.req`,
`lemmas/RunS`); `qsrc` (REQ-SRC, 38 states with an open request and an entry of the need at a soft label):
narrowed on 2026-12-23 to the registers of the entries at a soft label, where the walk's track has it
(`qsrcSoft_post`, `lemmas/RunS/RunPreOptRead2.lean`).
And `some` (POIS-W, from track OPT's probe; in `PreOpt` too): no jump of the walk passes `~`.
-/

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt (twoWay)

/-! ## The view with soft labels -/

/-- **The head block of the soft call of a soft label** (`none`: the label is a block, or its call is gone). -/
def softHome (s : GenSf TM) (o : Nat) : Option Nat :=
  (HoonMap.get s.sofp o).bind fun p => (HoonMap.get s.soft p.o).map (·.head)

/-- The registers of the entries of the need AT BLOCK `k`: filled in front of the block. -/
def entOwn (nex : NextL LS) (s : GenSf TM) (k : Nat) : List Nat :=
  (nex.laz.ents.filter fun e => softHome s e.o == Option.none && e.o == k).flatMap fun e => flattenNeed e.sure.ned

/-- The registers of the entries of the need at a SOFT LABEL of a call whose head block is `k`: filled at the end
of that head block (`+soft-emit` puts the ops that define them there, or behind it). -/
def entSoft (nex : NextL LS) (s : GenSf TM) (k : Nat) : List Nat :=
  (nex.laz.ents.filter fun e => softHome s e.o == some k).flatMap fun e => flattenNeed e.sure.ned

/-- A register of `entSoft` is a register of the need of an entry at a soft label. -/
theorem entSoft_mem {nex : NextL LS} {s : GenSf TM} {k x : Nat} (h : x ∈ entSoft nex s k) :
    ∃ e ∈ nex.laz.ents, ∃ p, HoonMap.get s.sofp e.o = some p ∧ x ∈ flattenNeed e.sure.ned := by
  unfold entSoft at h
  obtain ⟨e, he, hx⟩ := List.mem_flatMap.1 h
  obtain ⟨he1, he2⟩ := List.mem_filter.1 he
  cases hp : HoonMap.get s.sofp e.o with
  | none => simp [softHome, hp] at he2
  | some p => exact ⟨e, he1, p, hp, hx⟩

/-- **The ops that stand, in the view, for the requests of the soft calls whose head block is `k`** (restated in
run twenty-three).  The walk at mono `|` files requests itself (`+kern` of a lazy need at a soft label), so they
are in the state that the walk hands back, and `+coerce-lazy` files more.  `+soft-emit` meets a request
`[src ned]` by ops at the END of the head block of the call (the cuts, which read `src`, and the moves) and by
tries behind them.  In the view, at the end of the head block: the register `src` of every request is read
(`%cel`, which defines nothing), then every register of the needs of the requests is filled. -/
def reqOps (soft : TM SoftCall) (k : Nat) : List Pole :=
  (((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p => p.2.req.map fun q => Pole.cel q.1) ++
    ((TreapMap.tap soft).filter fun p => p.2.head == k).flatMap fun p =>
      p.2.req.flatMap fun q => fillOps (flattenNeed q.2.1)

/-- **The view of `(nex, s)`**, soft labels and requests read: block 0 fills the sure need and hops to `then.nex`;
a block of `s` has the fills of the entries at it in front of its body, and behind its body the request ops and
the fills of the entries at the soft labels of a call whose head it is; proxies read as their bases. -/
def preViewN (nex : NextL LS) (s : GenSf TM) : BG := fun k =>
  if k = 0 then some ⟨[], fillOps (flattenNeed nex.laz.sure.ned), Termin.hop nex.th⟩
  else (HoonMap.get s.g.blocks k).map fun b =>
    ⟨b.par.map (unproxy s.g.cond),
      fillOps (entOwn nex s k) ++ (b.body ++ reqOps s.soft k).map (renPole (unproxy s.g.cond)) ++
        fillOps (entSoft nex s k),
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
  /-- (local; run twenty-three) no jump passes a register that the end of a head block fills in the view: a
  register of the need of a request, or of an entry at a soft label -/
  args : ∀ o b j r, HoonMap.get s.g.blocks o = some b → j ∈ getJmps b.fin → some r ∈ j.args →
    ∀ k, unproxy s.g.cond r ∉ (reqOps s.soft k).filterMap aliasDst ∧ unproxy s.g.cond r ∉ entSoft nex s k
  /-- (the need handed back and the requests; run twenty-three, rows first) no register of the need handed back
  is filled in the view as a register of the need of a request -/
  nreq : ∀ r ∈ needRegs nex, ∀ k, r ∉ (reqOps s.soft k).filterMap aliasDst
  /-- (paths) single assignment of the view with soft labels, entered at its block 0, nothing given -/
  view : GInv (fun _ => False) (preViewN nex s) 0
  /-- (paths; run twenty-four, rows first) the source of a request of a soft call is no parameter of a block at
  or below the head block of the call -/
  psrc : ∀ k op r z bz, op ∈ reqOps s.soft k → r ∈ aliasReads (renPole (unproxy s.g.cond) op) →
    GFrom (preViewN nex s) k z → preViewN nex s z = some bz → r ∉ bz.par
  /-- (local; run twenty-four, rows first) the source of a request is no register of the need of a request (of
  any open call) -/
  rsrc : ∀ k k' op r, op ∈ reqOps s.soft k → r ∈ aliasReads op →
    unproxy s.g.cond r ∉ (reqOps s.soft k').filterMap aliasDst
  /-- (NEED-ONCE; the need handed back; run twenty-five, rows first) no block has a register of the need handed
  back as a parameter or as the destination of an op, reached from the entry or not: `Once` of the walk's
  invariant (`GoalN.once`, `lemmas/RunS/RunNext.lean`).  `+coerce-lazy` puts the definitions of those registers
  in front of other blocks than the view does (of the sure need: the block of `then.nex`, not block 0; of an entry
  at a soft label: the bond of its call, not the end of the head block), so `view.once` does not carry them -/
  nodef : ∀ r ∈ needRegs nex, ∀ o b, HoonMap.get s.g.blocks o = some b → r ∉ blockDefs b
  /-- (BOND-HOP; local to `+soft-bond`; run twenty-five, rows first) the head block of the soft call of an entry
  of the need at a soft label is a block that hops, without arguments, to the key of the call (its bond):
  `SoftShape` of the walk's invariant (`StOK.dom`, `lemmas/RunS/RunHop.lean`).  `+coerce-lazy` puts the moves of
  such an entry in front of the bond, the view fills its registers at the end of the head block -/
  bond : ∀ e ∈ nex.laz.ents, ∀ p c, HoonMap.get s.sofp e.o = some p → HoonMap.get s.soft p.o = some c →
    ∃ b, HoonMap.get s.g.blocks c.head = some b ∧ b.fin = Termin.hop ⟨[], p.o⟩
  /-- (REQ-REGS; local to `+soft-ask`; run twenty-five, rows first) the source and the registers of the need of
  a request of an open soft call are below `re-gen`: `SoftInv.req` of the walk's invariant.  The registers of
  `ned-final` are new (`+collapse-shape` allocates them), so no request defines one -/
  qreg : ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, q.1 < s.g.re ∧ ∀ r ∈ flattenNeed q.2.1, r < s.g.re
  /-- (REQ-SRC; the need handed back and the requests; run twenty-five, rows first: 0 false of 1669 states, 38 of
  them with an open request and an entry of the need at a soft label) the source of a request of an open soft
  call, read through the proxies, is no register of the need of an ENTRY AT A SOFT LABEL.  `+coerce-lazy` files the
  need of an entry at a soft label as the need of a new request; with a source of an old request among its
  registers, `rsrc` would be false behind it.  NARROWED 2026-12-23 (ruled by the coordinator) from "no register of
  the need handed back" to the registers of the entries at a soft label, the only ones the one use reads
  (`coerceMid_of_softPre`, `CoerceMid.lean`, through `CoCtx.reqOrigin`), in the wording of the walk's track, whose
  `qsrcSoft_post` (`lemmas/RunS/RunPreOptRead2.lean`, from (FAM-HOME)) has this conclusion; at a register of the
  sure part or of an entry at a block no invariant of the walk gives it, and nothing reads it there -/
  qsrc : ∀ e ∈ nex.laz.ents, ∀ p, HoonMap.get s.sofp e.o = some p → ∀ x ∈ flattenNeed e.sure.ned,
    ∀ k op r, op ∈ reqOps s.soft k → r ∈ aliasReads op → unproxy s.g.cond r ≠ x
  /-- (CEL; local; run twenty-six, the ruling of 2026-12-23; rows of track OPT first: 0 false at 2425 end states
  of the walk at mono `|`) seen through `unproxy`, a `%hed` / `%tal` of a register is behind a `%cel` of it in its
  own body, with no write of the register between (`+kern-need`).  The FIRST case of `PreOpt.cel` alone: at mono
  `|` there is no `+mono-try-call`.  The text is track OPT's `Opt.CelBodyW s.g` (`lemmas/Opt/CelWalk.lean`), word
  for word -/
  cel : ∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r
  /-- (POIS-W; local; run twenty-five, from track OPT's probe, rows first) no jump of a block passes `~`: the walk
  passes registers only (at `+sect`: `sect_plain` of the walk's track); the one `~` of the code is made later, by
  `+soft-emit` at the join of a deferred `%mean`.  LAST field: its name shadows `Option.some` behind it -/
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

/-- **On a state with no soft call and no soft label, `PreOptN` is `PreOpt` with the cell guard in the body
form** (run twenty-six: `PreOpt.cel` has the second case, of `+mono-try-call`, which `PreOptN.cel` has not). -/
theorem preOptN_iff {nex : NextL LS} {s : GenSf TM} (h : ∀ o, HoonMap.get s.sofp o = none)
    (hq : s.soft = HoonMap.empty) : PreOptN nex s ↔ PreOpt nex s ∧
  (∀ o b i p r, HoonMap.get s.g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy s.g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy s.g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy s.g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) := by
  constructor
  · intro p
    exact ⟨⟨p.par, p.two, p.arity, p.proxy, p.need, p.th, p.regs, by rw [← preViewN_noSoft h hq]; exact p.view,
      p.nodef, fun o b i q r hb hq' hs => Or.inl (p.cel o b i q r hb hq' hs), p.some⟩, p.cel⟩
  · rintro ⟨p, hcel⟩
    refine ⟨p.par, p.two, p.arity, p.proxy, p.need, p.th, p.regs, fun o b j r _ _ _ k => ?_,
      fun r _ k hk => by rw [hq, reqOps_empty] at hk; simp at hk,
      by rw [preViewN_noSoft h hq]; exact p.view,
      fun k op r z bz hop => (by rw [hq, reqOps_empty] at hop; cases hop),
      fun k k' op r hop => (by rw [hq, reqOps_empty] at hop; cases hop),
      p.nodef,
      fun e _ p c hp => (by rw [h e.o] at hp; cases hp),
      fun o c hc => (by rw [hq, HoonMap.get_empty] at hc; cases hc),
      fun e _ p hp => (by rw [h e.o] at hp; cases hp), hcel, p.some⟩
    rw [hq, reqOps_empty]
    have e0 : ∀ l : List (LazyEnt LS), l.filter (fun _ => false) = [] := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih => simpa using ih
    unfold entSoft
    simp [softHome_noSoft h, e0]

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

/-- **"The walk at mono `|` gives `PreOptN`"**: for the track of the walk (RN1), with `WalkPre`.  Under the
statics of the compile by arguments, at the oracle `sndOf code` of a code table (run twenty-six: no generic
`snd`): `EnvStat` of the environment and strictly normal socks of the callees (the two static premises of FIN's
`SoftPre'`; the driver supplies both, `done_stat`), (SOF) (`SofOK`, run twenty-two: the driver's environment has
it, `sofOK_envOf`), (HINTED), (CALLED), (N10-AXIS). -/
def WalkPreN : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptN nex s1

/-- **"The walk gives `PreOpt` at mono `&` and `PreOptN` at mono `|`"**: ONE statement for the track of the walk
(run twenty-six: at `sndOf code`, with the two static premises in front; and the conclusion by the mode, since the
cell guard of `PreOptN` is the body form, which the walk at mono `&` does not have). -/
def WalkPreB : Prop :=
  ∀ (mono : Bool) (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
    Hinted env.cod nm → (if mono then CalledM env nm else Called env nm ∧ SofOK env (sndOf code)) → Axis10 nm →
    runModel mono env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    if mono then PreOpt nex s1 else PreOptN nex s1

/-- **`WalkPre` from `PreOptN` of the walk at mono `&`** (one way only since run twenty-six: `PreOptN.cel` is
the body form, which the walk at mono `&` does not have). -/
theorem walkPre_of_n : (
    ∀ (env : CallEnv) (code : Bell → Option Nomm) (nm : Nomm) (nex : NextL LS) (s1 : GenSf TM),
      EnvStat env (sndOf code) → (∀ b, b ∈ callB nm → Drv.sockNorm b.less = true) →
      Hinted env.cod nm → CalledM env nm → Axis10 nm →
      runModel true env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      PreOptN nex s1) → WalkPre := by
  have hs : ∀ {env : CallEnv} {snd : Nomm → NeedOrd → Bool} {nm : Nomm} {nex : NextL LS} {s1 : GenSf TM},
      runModel true env snd Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
      (∀ o, HoonMap.get s1.sofp o = none) ∧ s1.soft = HoonMap.empty := by
    intro env snd nm nex s1 h
    refine ⟨fun o => ?_, (runModel_true_sofp h).1⟩
    rw [(runModel_true_sofp h).2]
    exact HoonMap.get_empty o
  intro h env code nm nex s1 a a' b c d e
  exact ((preOptN_iff (hs e).1 (hs e).2).mp (h env code nm nex s1 a a' b c d e)).1

/-- **The one statement is the two.** -/
theorem walkPreB_iff : WalkPreB ↔ WalkPre ∧ WalkPreN := by
  constructor
  · intro h
    exact ⟨fun env code nm nex s1 a a' b c d e => h true env code nm nex s1 a a' b c d e,
      fun env code nm nex s1 a a' so b c d e => h false env code nm nex s1 a a' b ⟨c, so⟩ d e⟩
  · intro h mono env code nm nex s1 a a' b c d e
    cases mono with
    | true => exact h.1 env code nm nex s1 a a' b c d e
    | false => exact h.2 env code nm nex s1 a a' c.2 b c.1 d e

/-! ## The steps behind the walk at mono `|` -/

/-- **The steps behind the walk of the compile by arguments** (1 to 7 of the head of the file): they take
`PreOptN` of what the walk hands back to `OptOK` of the straight of `member`, at the oracle `sndOf code` of a code table (the one the driver compiles
with; the statics of the steps are proved for it) and a previous shape that is strictly normal (the driver's
`map-local` holds such shapes only; `+coerce-soft` is proved to hand on `StraightPre` under it).  `finishOpt_of_steps` (`FinishWire.lean`): from the statements
of the steps that are not proved yet. -/
def FinishOpt : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM) (nex : NextL LS) (s1 : GenSf TM),
    EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm → (∀ p, prev = some p → SNormO p) →
    runModel false env (sndOf code) Option.none nm CGoalL.done [] (GenSf.ofGen gen0) = some (nex, s1) →
    PreOptN nex s1 → memberDone env (sndOf code) b nm keep was prev NeedOrd.none = some out → OptOK out.str

/-- **(OPT-INV) of one compile by arguments**, under the statics of the compile. -/
def MemberOpt : Prop :=
  ∀ (env : CallEnv) (code : Bell → Option Nomm) (b : Bell) (nm : Nomm) (keep : Bool) (was prev : Option NeedOrd)
    (out : MemOut TM), EnvStat env (sndOf code) → (∀ k, k ∈ callB nm → Drv.sockNorm k.less = true) →
    SofOK env (sndOf code) → Hinted env.cod nm → Called env nm → Axis10 nm →
    (∀ p, prev = some p → SNormO p) →
    memberDone env (sndOf code) b nm keep was prev NeedOrd.none = some out → OptOK out.str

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
  intro env code b nm keep was prev out hst hno hso hh hc hx hp h
  obtain ⟨nex, s1, hw⟩ := memberDone_walk h
  exact hF env code b nm keep was prev out nex s1 hst hno hso hh hc hx hp hw
    (hW env code nm nex s1 hst hno hso hh hc hx hw) h

end Formalization.SkaModel.Total
