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

/-- **(SRC-ND) as the field of `PostN0 sa sb laz th region nex`** (the proposed text, in the shape of `ArgField`). -/
def SrcField (sa sb : GenSf TM) (laz : Lazy LS) (th : Jmp) (nex : NextL LS) : Prop :=
  ∀ F : List (LazyEnt LS), FlightOK sa F → FlightApart sa laz F →
    (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re ∧ r ∉ lazyRegs laz) →
    SrcNDv (viewE (laz.ents ++ F) sa) sa → SrcNDv (viewE (nex.laz.ents ++ F) sb) sb

/-- **(SRC-ND) as the field of `Post sa sb goal region nex`** for a flat goal. -/
def SrcFieldFlat (sa sb : GenSf TM) (nex : NextL LS) : Prop :=
  ∀ F : List (LazyEnt LS), FlightOK sa F → (∀ e ∈ F, ∀ r ∈ flattenNeed e.sure.ned, r < sa.g.re) →
    SrcNDv (viewE F sa) sa → SrcNDv (viewE (nex.laz.ents ++ F) sb) sb

end Formalization.SkaModel.Total
