import lemmas.RunS.RunHop
import lemmas.Total.OptCarry.OptAliasSSA

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The view of the walk: the definitions, below the law (track V, run four, 2026-12-23; step A, a pure move)

The law of the walk (`RunLaw.lean`, `RunNext.lean`) carries the three view clauses (LIVE-REL), (ARG-ND) / (ARG-NS),
(SRC-ND) as fields, and the site files pay them with the kit.  The definitions were in `lemmas/Total/PreOpt.lean`,
`lemmas/Total/PreOptN.lean` (which import every site file) and in `RunViewOf*.lean` (which import those).  They are
here VERBATIM, in the same namespace, so that the law can name them:

* from `Total/PreOpt.lean`: `BG`, `GFrom`, `GPath`, `GDefd`, `GDefSite`, `fillOps`;
* from `Total/PreOptN.lean`: `softHome`, `entOwn`, `entSoft`, `entSoft_mem`, `reqOps`, `preViewN`;
* from `RunViewOf.lean`: `Scope`, `noZero`, `noZero_ne`, `Live`, `viewE`, `LiveEnd`, `LiveRel`, `FlightOK`,
  `FlightApart`, `LiveField`, `LiveFieldFlat`;
* from `RunViewOfArg.lean`: `DefB`, `ArgND`, `ArgNS`, `ArgField`, `ArgFieldFlat`;
* from `RunViewOfKit3.lean`: `SrcNDv`, `SrcField`, `SrcFieldFlat`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.SkaModel.Total

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec
open Formalization.Compiler (TreapMap)
open Formalization.SkaModel.Opt (getJmps blockDefs aliasDst aliasReads finRegs)
open Formalization.SkaModel.TotOpt.Opt (ReadAt)

/-! ## Block graphs as functions (from `Total/PreOpt.lean`) -/

/-- A block graph as a function of the label. -/
abbrev BG := Nat → Option Blob

/-- `z` is reached from `x` along jumps. -/
inductive GFrom (G : BG) : Nat → Nat → Prop
  | refl (x : Nat) : GFrom G x x
  | step {x z : Nat} {b : Blob} {j : Jmp} : G x = some b → j ∈ getJmps b.fin → GFrom G j.there z → GFrom G x z

/-- A path of blocks from `e` along jumps, the last block first. -/
inductive GPath (G : BG) (e : Nat) : List Nat → Prop
  | start : GPath G e [e]
  | step {p : List Nat} {o : Nat} {b : Blob} {j : Jmp} :
      GPath G e (o :: p) → G o = some b → j ∈ getJmps b.fin → GPath G e (j.there :: o :: p)

/-- Some block defines `r` (as a parameter or by an op). -/
def GDefd (G : BG) (r : Nat) : Prop := ∃ o b, G o = some b ∧ r ∈ blockDefs b

/-- A place that defines `r`: a parameter of block `o` (`(o, none)`) or its op `i` (`(o, some i)`). -/
def GDefSite (G : BG) (r : Nat) : Nat × Option Nat → Prop
  | (o, none) => ∃ b, G o = some b ∧ r ∈ b.par
  | (o, some i) => ∃ b op, G o = some b ∧ b.body[i]? = some op ∧ aliasDst op = some r

/-- The fill of a list of registers: an immediate into each. -/
def fillOps (l : List Nat) : List Pole := l.map fun x => Pole.imm (A 0) x

/-! ## The view with soft labels (from `Total/PreOptN.lean`) -/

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

/-! ## The scope, what is live, the step form (from `RunViewOf.lean`) -/

/-- **(SCOPE)**: `Av o r`, "the register `r` is owed to the block `o` from above", is closed along the jumps and
covers the reads. -/
structure Scope (G : BG) (Av : Nat → Nat → Prop) : Prop where
  /-- what is owed to the target of a jump is owed to the jumping block or defined in it -/
  edge : ∀ o b j, G o = some b → j ∈ getJmps b.fin → ∀ r, Av j.there r → Av o r ∨ r ∈ blockDefs b
  /-- a register read at a place of a block is owed to the block, is a parameter of it, or is the destination of
  an op in front of the place -/
  read : ∀ o b i r, G o = some b → ReadAt b i r →
    Av o r ∨ r ∈ b.par ∨ r ∈ (b.body.take i).filterMap aliasDst

/-- The graph without its block 0. -/
def noZero (G : BG) : BG := fun k => if k = 0 then none else G k

theorem noZero_ne (G : BG) {k : Nat} (h : k ≠ 0) : noZero G k = G k := if_neg h

/-- **`Live G o r`**: the register `r` is read, on some way down from the head of the block `o`, before an op or a
parameter defines it (the least scope; "live at the head of `o`"). -/
inductive Live (G : BG) : Nat → Nat → Prop where
  | read {o : Nat} {b : Blob} {i r : Nat} : G o = some b → ReadAt b i r → r ∉ b.par →
      r ∉ (b.body.take i).filterMap aliasDst → Live G o r
  | edge {o : Nat} {b : Blob} {j : Jmp} {r : Nat} : G o = some b → j ∈ getJmps b.fin → Live G j.there r →
      r ∉ blockDefs b → Live G o r

/-- **The view of a state for a list of entries in flight**: the blocks of `preViewN` other than block 0 (the
fills of the entries at their blocks, the request ops and the fills of the entries at soft labels at the heads of
the calls; proxies read as their bases). -/
def viewE (ents : List (LazyEnt LS)) (s : GenSf TM) : BG :=
  noZero (preViewN ⟨⟨Sure.bunt, ents⟩, jmp0 0⟩ s)

/-- **(LIVE-END)**: what is live at the target of the jump handed back is a register of the sure need handed
back. -/
def LiveEnd (nex : NextL LS) (s : GenSf TM) : Prop :=
  ∀ r, Live (viewE nex.laz.ents s) nex.th.there r → r ∈ flattenNeed nex.laz.sure.ned

/-- **(LIVE-REL)**, the step form of (LIVE-END), of a call from the view `Ga` to the view `Gb`: what is live behind
at a head `h'` of the need handed back (`H'`: the target of the jump handed back, the blocks of its entries) is a
register of the sure need handed back (`s'`), or was live before at a head of the goal (`H`) and is no register of
the goal's sure need (`gs`). -/
def LiveRel (Ga Gb : BG) (H gs H' s' : List Nat) : Prop :=
  ∀ h' ∈ H', ∀ r, Live Gb h' r → r ∈ s' ∨ (r ∉ gs ∧ ∃ h ∈ H, Live Ga h r)

/-- **The side condition on the entries in flight beside the goal's**, first half (the text of the label half of
`NeedsOK`): each is at a label below `bo-gen`. -/
def FlightOK (s : GenSf TM) (F : List (LazyEnt LS)) : Prop := ∀ e ∈ F, e.o < s.g.bo

/-- The second half of the side condition on the entries in flight (the shape of `LabApart`, clause 1 of
(LABEL)): none is at a soft label of an entry of the goal's need (`+soft-end` deletes such a label, and the fill
of an entry at it would leave the view). -/
def FlightApart (s : GenSf TM) (laz : Lazy LS) (F : List (LazyEnt LS)) : Prop :=
  ∀ q ∈ laz.ents, (HoonMap.get s.sofp q.o).isSome = true → ∀ e ∈ F, e.o ≠ q.o

/-- **(LIVE-REL) as the field of `PostN0 sa sb laz th region nex`** (the proposed text). -/
def LiveField (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop :=
  ∀ F : List (LazyEnt LS), FlightOK sa F → FlightApart sa laz F →
    LiveRel (viewE (laz.ents ++ F) sa) (viewE (nex.laz.ents ++ F) sb) [th.there] (flattenNeed laz.sure.ned)
      [nex.th.there] (flattenNeed nex.laz.sure.ned)

/-- **(LIVE-REL) as the field of `Post sa sb goal region nex`** for a flat goal with the heads `H` (none for
`%done`, the two targets for `%pick`). -/
def LiveFieldFlat (sa sb : GenSf TM) (H : List Nat) (nex : NextL LS) : Prop :=
  ∀ F : List (LazyEnt LS), FlightOK sa F →
    LiveRel (viewE F sa) (viewE (nex.laz.ents ++ F) sb) H [] [nex.th.there] (flattenNeed nex.laz.sure.ned)

/-! ## (ARG-ND), (ARG-NS) (from `RunViewOfArg.lean`) -/

/-- `r` is defined at or below the block `x`. -/
def DefB (G : BG) (x r : Nat) : Prop := ∃ z bz, GFrom G x z ∧ G z = some bz ∧ r ∈ blockDefs bz

/-- **(ARG-ND)**: no jump of a block passes a register that a block at or below the jump's target defines. -/
def ArgND (G : BG) : Prop :=
  ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args → ¬ DefB G j.there r

/-- **(ARG-NS)**: a jump whose target reaches `t` passes no register of `sure`. -/
def ArgNS (G : BG) (t : Nat) (sure : List Nat) : Prop :=
  ∀ y b j, G y = some b → j ∈ getJmps b.fin → ∀ r, some r ∈ j.args → GFrom G j.there t → r ∉ sure

/-- **(ARG-ND) as the field of `PostN0 sa sb laz th region nex`** (the proposed text, in the shape of
`LiveField`).  `F`: the entries in flight beside the goal's (their fills are definitions of the view).  `X`: the
sure registers in flight beside the goal's, which ride on the goal's target (the roots of the riders of
`DownParVRun.lean`): old registers that the goal's need does not name.

The registers of `F` are OLD (run three, accepted by the coordinator 2026-12-23 17:25).  Without that hypothesis
the text is FALSE, by a hand-built `F`: toward `[%next (this r) th]` at a `%6`, `+fork-need` takes `r0 = re-gen`
and emits `o0 = [~ ~ hop [[r0] barg]]`, `barg = [[r] ~ hop [~ th]]`; with `F := [⟨th.there, [], this r0⟩]`
(ARG-ND) and (ARG-NS) hold before (nothing passes `r0`), and behind `o0` passes `r0` while the fill of `r0` at
`th.there` is a definition below `barg`.  (`FlightOK` and `FlightApart` hold for this `F`.) -/
def ArgField (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop :=
  ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → FlightApart sa laz F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) →
    (∀ r ∈ X, r < sa.g.re ∧ r ∉ lazyRegs laz) →
    ArgND (viewE (laz.ents ++ F) sa) →
    ArgNS (viewE (laz.ents ++ F) sa) th.there (flattenNeed laz.sure.ned ++ X) →
    ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)

/-- **(ARG-ND) as the field of `Post sa sb goal region nex`** for a flat goal with the heads `H` (none for
`%done`, the two targets for `%pick`). -/
def ArgFieldFlat (sa sb : GenSf TM) (H : List Nat) (nex : NextL LS) : Prop :=
  ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) → (∀ r ∈ X, r < sa.g.re) →
    ArgND (viewE F sa) → (∀ h ∈ H, ArgNS (viewE F sa) h X) →
    ArgND (viewE (nex.laz.ents ++ F) sb) ∧
      ArgNS (viewE (nex.laz.ents ++ F) sb) nex.th.there (flattenNeed nex.laz.sure.ned ++ X)

/-! ## (SRC-ND) (from `RunViewOfKit3.lean`) -/

/-- (SRC-ND) on a graph `G` beside the state `s`: the source of a recorded request of an open soft call, read
through the proxies, is defined by nothing at or below the block of the bond. -/
def SrcNDv (G : BG) (s : GenSf TM) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ¬ DefB G o (unproxy s.g.cond q.1)

/-- **(REQ-NP)**, since 2026-12-24 (finding of W 5 at collapse toward a head `%this` / `%lax`, ruled by the
coordinator 12-23 23:39): no register of the need of a recorded request of an open soft call is a proxy.

Why: a view block shows, at the end of the head block of a call, the fills of the needs of its recorded requests,
READ THROUGH THE PROXIES (`reqOps`, renamed by `unproxy`).  Collapse at a head `%this r0` / `%lax` files a record
whose source is the goal's OLD register `r0`; (SRC-ND) behind asks that no view block at or below the bond of the
call defines `r0`.  `NoDef.req` gives `r0 ∉ flattenNeed q.2.1` raw only.  Without the clause (SRC-ND) is not
inductive, by a hand-built state (W 5, `S/w4/STOPS-2212-23.md`): calls `c1` upstream and `c2` below `c1.out`,
`c2.req = [[x (this z)]]`, `cond z = [r0 tag]`, the goal `[[%this r0] lok]` with one entry at a soft label of
`c1`: `StOK`, `GoalN`, (SRC-ND), (SRC-AP), (SRC-NS), (ENT-FAR) hold before, the walk files a record with the source
`r0` at `c1`, and behind it the head of `c2` shows `[%imm 0 r0]` at or below the bond of `c1`.

The written attempt to refute it as a fact of runs (W 5): a record's need is the need of an entry of a goal when
it is filed (`GoalN.ncond`, `FrontW.npR`) or holds new registers of `+soft-split` / `+soft-into`; a proxy is made
only at `re-gen`, so an old register that is no proxy never becomes one (`ReqNP.frame`).  Executed: harness H34,
row `eNoProxy` of the requests, 0 false. -/
def ReqNP (s : GenSf TM) : Prop :=
  ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1, HoonMap.get s.g.cond z = none

/-- (REQ-NP) in a state with no open call (the start of a top run). -/
theorem ReqNP.of_noCall {s : GenSf TM} (h0 : ∀ o, HoonMap.get s.soft o = none) : ReqNP s :=
  fun c e hc => by rw [h0 c] at hc; cases hc

/-- (REQ-NP) reads the calls and the proxies. -/
theorem ReqNP.eq {s s' : GenSf TM} (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft) (h : ReqNP s) :
    ReqNP s' := fun c e he q hq z hz => by
  rw [hso] at he
  rw [hc]
  exact h c e he q hq z hz

/-- **The step of (REQ-NP).**  The registers of the needs of the old records are below `re-gen` (`hold`:
`StOK.soft.req`), the old registers keep their proxies, and a record behind is an old record of the same call or
its need names no proxy behind. -/
theorem ReqNP.frame {s s' : GenSf TM} (h : ReqNP s)
    (hold : ∀ c e, HoonMap.get s.soft c = some e → ∀ q ∈ e.req, ∀ z ∈ flattenNeed q.2.1, z < s.g.re)
    (hc : ∀ k, k < s.g.re → HoonMap.get s'.g.cond k = HoonMap.get s.g.cond k)
    (hreq : ∀ c e' q, HoonMap.get s'.soft c = some e' → q ∈ e'.req →
      (∃ e, HoonMap.get s.soft c = some e ∧ q ∈ e.req) ∨
      ∀ z ∈ flattenNeed q.2.1, HoonMap.get s'.g.cond z = none) : ReqNP s' := by
  intro c e' he' q hq z hz
  rcases hreq c e' q he' hq with ⟨e, he, hqe⟩ | h1
  · rw [hc z (hold c e he q hqe z hz)]
    exact h c e he q hqe z hz
  · exact h1 z hz

/-- **(SRC-AP)**, carried beside (SRC-ND) since 2026-12-23 (ruling (P1) of the coordinator): the source of a
recorded request of an open soft call, read through the proxies, is no register of an entry (of the list `E` in
flight) at a soft label of that call.

Why: `+soft-split`, `+soft-into` and `+lerf` at a soft entry put the ops that DEFINE the registers of the old
entry in front of the block of the BOND (Hoon `+soft-split`, `split-sure sure.e o.p`), where the view filled them
at the end of the head block before.  (SRC-ND) behind such a step needs that no record of the call has such a
register as its source.  Without it (SRC-ND) is not inductive, by a hand-built state: the call `c` with
`c.req = [[r ned]]` and the goal's entry `[l (this r)]` at a soft label `l` of `c`; `StOK`, `GoalN` and (SRC-ND)
hold before, and behind `+soft-split` the op `[%con h t r]` in front of the bond's block defines the source `r`.
(The walk's law excludes that state by `Home.src` under `FamG`, which the view clauses do not have.)

Since 2026-12-24 (finding of W 5, ruled by the coordinator 12-23 23:39) the second conjunct is (REQ-NP), a fact of
the state alone (`ReqNP`). -/
def SrcAp (E : List (LazyEnt LS)) (s : GenSf TM) : Prop :=
  (∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, ∀ e ∈ E, softHome s e.o = some c.head →
    unproxy s.g.cond q.1 ∉ flattenNeed e.sure.ned) ∧ ReqNP s

/-- (SRC-AP) in a state with no open call (the start of a top run). -/
theorem SrcAp.of_noCall {E : List (LazyEnt LS)} {s : GenSf TM} (h0 : ∀ o, HoonMap.get s.soft o = none) :
    SrcAp E s := ⟨fun o c hc => (by rw [h0 o] at hc; cases hc), ReqNP.of_noCall h0⟩

/-- (SRC-AP) of fewer entries. -/
theorem SrcAp.mono {E E' : List (LazyEnt LS)} {s : GenSf TM} (h : SrcAp E s) (hE : ∀ e ∈ E', e ∈ E) :
    SrcAp E' s := ⟨fun o c hc q hq e he => h.1 o c hc q hq e (hE e he), h.2⟩

/-- **The step of (SRC-AP).**  A record behind is a record before of the same call (the same head) whose source
reads the same, or (a record that the step files) its source is no register of an entry behind at a soft label
of its call; an entry behind at a soft label stands, with registers of an entry before, at a soft label of the
same call. -/
theorem SrcAp.step {E E' : List (LazyEnt LS)} {s s' : GenSf TM} (h : SrcAp E s)
    (hreq : ∀ o c' q, HoonMap.get s'.soft o = some c' → q ∈ c'.req →
      (∃ c, HoonMap.get s.soft o = some c ∧ c.head = c'.head ∧ q ∈ c.req ∧
        unproxy s'.g.cond q.1 = unproxy s.g.cond q.1) ∨
      ∀ e' ∈ E', softHome s' e'.o = some c'.head → unproxy s'.g.cond q.1 ∉ flattenNeed e'.sure.ned)
    (hE : ∀ e' ∈ E', ∀ k, softHome s' e'.o = some k → ∀ r ∈ flattenNeed e'.sure.ned,
      s.g.re ≤ r ∨ ∃ e ∈ E, softHome s e.o = some k ∧ r ∈ flattenNeed e.sure.ned)
    (hold : ∀ o c q, HoonMap.get s.soft o = some c → q ∈ c.req → unproxy s.g.cond q.1 < s.g.re)
    (hnp : ReqNP s') : SrcAp E' s' := by
  refine ⟨?_, hnp⟩
  have h := h.1
  intro o c' hc' q hq e' he' hh hm
  rcases hreq o c' q hc' hq with ⟨c, hc, hhd, hqc, hu⟩ | h1
  · rw [hu] at hm
    rcases hE e' he' _ hh _ hm with h2 | ⟨e, he, hhe, hr⟩
    · have := hold o c q hc hqc
      omega
    · exact h o c hc q hqc e he (by rw [hhd]; exact hhe) hr
  · exact h1 e' he' hh hm

/-- (SRC-AP) beside a state reads its calls, its soft labels and its proxies. -/
theorem SrcAp.eq {E : List (LazyEnt LS)} {s s' : GenSf TM} (hc : s'.g.cond = s.g.cond) (hso : s'.soft = s.soft)
    (hsp : s'.sofp = s.sofp) (h : SrcAp E s) : SrcAp E s' := by
  refine ⟨?_, h.2.eq hc hso⟩
  have h := h.1
  intro o c hc' q hq e he hh
  rw [hso] at hc'
  have hh' : softHome s e.o = some c.head := by
    unfold softHome at hh ⊢
    rw [hsp, hso] at hh
    exact hh
  rw [hc]
  exact h o c hc' q hq e he hh'

/-- **(SRC-NS)**, the twin of (ARG-NS), since 2026-12-23 23:00 (finding (S2) of W 4, ruled by the coordinator):
a record of an open soft call whose bond reaches `t` has no source, read through the proxies, in `sure`.

Why: the view shows the registers of ENTRIES as fills and not the registers of the SURE part of a side, and
collapse at a `%lax` head (Hoon 6115, `lax-whole`) and a look into a `%lax` (7538 to 7540) put ops in front of
the OLD target that define sure registers of the goal.  Without the clause (SRC-ND) is not inductive, by a
hand-built state: one open call `h → c → last → plain → out` with `c.req = [(ρ, this q)]`, the goal at
`th = out` with the sure need `lax g r0 (pair (this ρ) (this ρ2))`; `StOK`, `GoalN`, (SRC-ND) and (SRC-AP) hold
before, and behind collapse `[%imm 0 ρ]` in front of `th` defines the source `ρ` below the bond.
`SrcNS G s t sure` is (SRC-ND) on the graph with the registers `sure` filled in front of `t`. -/
def SrcNS (G : BG) (s : GenSf TM) (t : Nat) (sure : List Nat) : Prop :=
  ∀ o c, HoonMap.get s.soft o = some c → ∀ q ∈ c.req, GFrom G o t → unproxy s.g.cond q.1 ∉ sure

/-- **(ENT-FAR)**, since 2026-12-23 23:00: the bond of the call of an entry of the SIDE at a soft label does not
reach the side's target.  (Over the side's entries only, never the entries in flight: at a fork the entries of
the first branch are in flight across the second, which runs toward the same old target.)

Why: collapse at a head `%this r` with an entry at a soft label of a call `c'` files the record `(r, ned)` at
`c'` (`+soft-ask`, Hoon 6146 to 6150) and hands back the old target with the sure register `r`; (SRC-NS) behind
asks that `c'` does not reach the target.  No clause of `StOK` or `GoalN` gives that (`acyc` orders only blocks
joined by jumps). -/
def EntFar (G : BG) (s : GenSf TM) (E : List (LazyEnt LS)) (t : Nat) : Prop :=
  ∀ e ∈ E, ∀ p, HoonMap.get s.sofp e.o = some p → ¬ GFrom G p.o t

/-- **The SRC third of a side** (the entries `E` of the side, the entries `F` in flight, the target `t`, the sure
registers `g`, riders included): (SRC-ND) and (SRC-AP) over `E ++ F`, (SRC-NS) toward `t` for `g`, (ENT-FAR) of
`E` toward `t`.  The statements of the kit name only `SrcSide`. -/
def SrcSide (s : GenSf TM) (E F : List (LazyEnt LS)) (t : Nat) (g : List Nat) : Prop :=
  (SrcNDv (viewE (E ++ F) s) s ∧ SrcAp (E ++ F) s) ∧
    SrcNS (viewE (E ++ F) s) s t g ∧ EntFar (viewE (E ++ F) s) s E t

/-- **(SRC-ND) as the field of `PostN0 sa sb laz th region nex`** (the proposed text, in the shape of `ArgField`),
with (SRC-AP) carried beside it (since 2026-12-23, ruling (P1)). -/
def SrcField (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop :=
  ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → FlightApart sa laz F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re ∧ r ∉ lazyRegs laz) →
    (∀ r ∈ X, r < sa.g.re ∧ r ∉ lazyRegs laz) →
    SrcSide sa laz.ents F th.there (flattenNeed laz.sure.ned ++ X) →
    SrcSide sb nex.laz.ents F nex.th.there (flattenNeed nex.laz.sure.ned ++ X)

/-- **(SRC-ND) as the field of `Post sa sb goal region nex`** for a flat goal with the heads `H` (since
2026-12-23 23:00 with (SRC-NS) at the heads before and the whole SRC third of the side behind). -/
def SrcFieldFlat (sa sb : GenSf TM) (H : List Nat) (nex : NextL LS) : Prop :=
  ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) → (∀ r ∈ X, r < sa.g.re) →
    SrcNDv (viewE F sa) sa ∧ SrcAp F sa → (∀ h ∈ H, SrcNS (viewE F sa) sa h X) →
    SrcSide sb nex.laz.ents F nex.th.there (flattenNeed nex.laz.sure.ned ++ X)

/-! ## Reach and reads: three lemmas the kit of the sites needs (from `Total/PreGraph.lean`, `Total/KerfGraph.lean`) -/

theorem GFrom.trans {G : BG} {x y z : Nat} (h : GFrom G x y) (h' : GFrom G y z) : GFrom G x z := by
  induction h with
  | refl => exact h'
  | step hb hj _ ih => exact GFrom.step hb hj (ih h')

theorem readAt_iff {b : Blob} {i r : Nat} :
    ReadAt b i r ↔ (∃ op, b.body[i]? = some op ∧ r ∈ aliasReads op) ∨ (i = b.body.length ∧ r ∈ finRegs b.fin) := by
  unfold ReadAt
  rw [List.head?_drop]
  cases b.body[i]? <;> simp

/-- A read of a block with a prefix is a read of an op of the prefix, or a read behind it, which is there
behind any other prefix. -/
theorem readAt_pref {par : List Nat} {p body : List Pole} {fin : Termin} {i r : Nat}
    (h : ReadAt ⟨par, p ++ body, fin⟩ i r) :
    (∃ op, p[i]? = some op ∧ r ∈ aliasReads op) ∨
      (p.length ≤ i ∧ ∀ q : List Pole, ReadAt ⟨par, q ++ body, fin⟩ (i - p.length + q.length) r) := by
  rw [readAt_iff] at h
  by_cases hi : i < p.length
  · rcases h with ⟨op, hop, hr⟩ | ⟨e, -⟩
    · exact Or.inl ⟨op, by rw [← hop]; exact (List.getElem?_append_left hi).symm, hr⟩
    · have e' : i = p.length + body.length := by simpa using e
      omega
  · have hle : p.length ≤ i := by omega
    refine Or.inr ⟨hle, fun q => ?_⟩
    rw [readAt_iff]
    rcases h with ⟨op, hop, hr⟩ | ⟨e, hr⟩
    · refine Or.inl ⟨op, ?_, hr⟩
      have h1 : (p ++ body)[i]? = body[i - p.length]? := List.getElem?_append_right hle
      have h2 : (q ++ body)[i - p.length + q.length]? = body[i - p.length + q.length - q.length]? :=
        List.getElem?_append_right (by omega)
      show (q ++ body)[i - p.length + q.length]? = some op
      rw [h2, Nat.add_sub_cancel, ← h1]
      exact hop
    · refine Or.inr ⟨?_, hr⟩
      have e' : i = p.length + body.length := by simpa using e
      show i - p.length + q.length = (q ++ body).length
      rw [List.length_append]; omega

theorem getJmps_ren (ren : Nat → Nat) (t : Termin) : getJmps (renFin ren t) = (getJmps t).map (renJmp ren) := by
  cases t <;> rfl

/-! ## The bundle of the three view clauses as ONE field of the law, and the scaffold of the sweep (run four) -/

/-- The heads of a flat goal: none for `%done`, the two targets for `%pick`. -/
def flatHeads : CGoalL LS → List Nat
  | CGoalL.pick z o => [z.there, o.there]
  | _ => []

/-- **The three view clauses of a call toward `[%next laz th]`** (the field `vw` of `PostN0`): (LIVE-REL),
(ARG-ND) / (ARG-NS), (SRC-ND), each in its step form over the entries in flight. -/
structure VwN (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop where
  live : LiveField sa sb laz th nex
  arg : ArgField sa sb laz th nex
  src : SrcField sa sb laz th nex

/-- **The three view clauses of a call toward a flat goal with the heads `H`** (the field `vw` of `Post`). -/
structure VwF (sa sb : GenSf TM) (H : List Nat) (nex : NextL LS) : Prop where
  live : LiveFieldFlat sa sb H nex
  arg : ArgFieldFlat sa sb H nex
  src : SrcFieldFlat sa sb H nex

/-! ## The form between two sides (the rider form; kit in `RunVwRide.lean`) -/

/-- The registers of a side: its sure registers and the registers of its entries. -/
def sideRegs (E : List (LazyEnt LS)) (g : List Nat) : List Nat := g ++ E.flatMap fun e => flattenNeed e.sure.ned

/-- **The three view clauses between two sides** (the rider form).  The side before: the entries `Ea`, the
target `ta`, the sure registers `ga`; the side behind: `Eb`, `tb`, `gb`.  The texts are those of `LiveField`,
`ArgField`, `SrcField` with the entries and the sure registers of a need replaced by those of a side. -/
structure VwG (sa sb : GenSf TM) (Ea : List (LazyEnt LS)) (ta : Nat) (ga : List Nat)
    (Eb : List (LazyEnt LS)) (tb : Nat) (gb : List Nat) : Prop where
  live : ∀ F : List (LazyEnt LS), FlightOK sa F → FlightApart sa ⟨Sure.bunt, Ea⟩ F →
    LiveRel (viewE (Ea ++ F) sa) (viewE (Eb ++ F) sb) [ta] ga [tb] gb
  arg : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → FlightApart sa ⟨Sure.bunt, Ea⟩ F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) →
    (∀ r ∈ X, r < sa.g.re ∧ r ∉ sideRegs Ea ga) →
    ArgND (viewE (Ea ++ F) sa) → ArgNS (viewE (Ea ++ F) sa) ta (ga ++ X) →
    ArgND (viewE (Eb ++ F) sb) ∧ ArgNS (viewE (Eb ++ F) sb) tb (gb ++ X)
  src : ∀ (F : List (LazyEnt LS)) (X : List Nat), FlightOK sa F → FlightApart sa ⟨Sure.bunt, Ea⟩ F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re ∧ r ∉ sideRegs Ea ga) →
    (∀ r ∈ X, r < sa.g.re ∧ r ∉ sideRegs Ea ga) →
    SrcSide sa Ea F ta (ga ++ X) → SrcSide sb Eb F tb (gb ++ X)

/-- **THE SCAFFOLD OF THE SECOND SWEEP.  IT IS FALSE AS A PROPOSITION** (two states with nothing in common
refute it), **AND IT IS TO BE EMPTIED.**  It is no premise and no fact.  The field `vw` of the law reads
`W → VwTodo → StOK sa → GoalN sa laz th → ..` (`W`: the flag of a whole call, `PostNH` of `RunNext.lean` is the law at `W = False`); a construction that is not paid yet takes its view clauses from the
scaffold, and only them (`vw := fun hT _ _ => hT.n ..`, `hT.f ..`); a paid construction ignores `hT`.  `hT` pays no other clause and closes
no other goal.  The sweep is over when no proof names `VwTodo.n`, `VwTodo.f` or `VwTodo.g`: then the fields are deleted,
the structure is `True`, and every proof builds unchanged.  Until then `VwTodo` occurs in no file outside
`lemmas/RunS`, and the fields `view` / `psrc` of `lemmas/Total/WalkPreNRest.lean` stay owed. -/
structure VwTodo : Prop where
  n : ∀ (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS), VwN sa sb laz th nex
  f : ∀ (sa sb : GenSf TM) (H : List Nat) (nex : NextL LS), VwF sa sb H nex
  /-- the rider form of a half, or the form of a gate between two sides, not paid yet (since 2026-12-23 20:26) -/
  g : ∀ (sa sb : GenSf TM) (Ea : List (LazyEnt LS)) (ta : Nat) (ga : List Nat) (Eb : List (LazyEnt LS)) (tb : Nat)
    (gb : List Nat), VwG sa sb Ea ta ga Eb tb gb
  /-- the new half of a `src` clause, (SRC-NS) and (ENT-FAR) behind, not paid yet (since 2026-12-23 23:00); it
  pays nothing else -/
  s : ∀ (G : BG) (s : GenSf TM) (t : Nat) (g : List Nat) (E : List (LazyEnt LS)),
    SrcNS G s t g ∧ EntFar G s E t

end Formalization.SkaModel.Total
