import lemmas.RunS.RunSoftEmitMean
import lemmas.RunS.RunSoftTries

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # (SOFT-RET): what `+soft-emit` of an open call needs in order to return (track RN1, run forty-one, Fable 5.2, 2026-12-22)

`softDone` (`lemmas/Run/Model/Ska/SccLoopSoftFin.lean`) runs `softEmit o e` (`SccLoopSoftTry.lean`) of every open
call `[o e]` of `soft.gen`, one after the other.  `softEmit` is partial: `none` is a crash of the Hoon arm.  This
file holds THE DEFINITION of the precondition under which `softEmit o e` returns from a `gen` `g`:

* `NormT`: the normal form of the comment of `+$  need` (no `%pair` and no `%both` of two `%none`s);
* `RetPre g o e`: the precondition.

NOTHING IS PROVED HERE YET.  The plan of (SOFT-RET), in three parts:

* half 1 (track RN1, this file, next): `RetPre g o e → ∃ g', softEmit o e g = some ((), g')`, with a frame;
* half 2a (track FIN): `RetPre` of every open call at the state behind `+coerce-lazy`;
* half 2b (track TOT): `RetPre` of an open call is kept across the `softEmit` of the other open calls.

Where each field is read by the arm (the Hoon lines are those of `+soft-emit`, `+soft-cut`, `+soft-fits`):

* `drop`: `softDone` runs `softEmit` only when the mode is not `%drop`.
* `kin`: the kind is `%call` (0), `%tail` (1) or `%mean` (2); another one crashes the arm.
* `nolax`: `+soft-axes` crashes on a `%lax` in the callee's need (`%lax-in-a-shape`).  At kind 2 this is
  (NED-NOLAX-2), a fact of the record set at the birth of the deferred `%mean`: it is a FIELD here, not derived.
* `bell`: `+sure-at` and `+soft-walk` crash on the sock `%void`.
* `fits`: `+soft-fits` of every recorded request answers `&` (the arm asserts it); this also says that the need
  of a request holds no `%lax`.
* `pre`: a request at a node has a prefix that is not 0 (`+cap` of 0 crashes in `+soft-halves`).
* `regs`: the registers of the need of a request are below `re-gen`.
* `norm`: the need of a request is normal.  A top `[%both r none none]` would make the try need
  `[none none]`, on which `+need-ord-alloc-regs` crashes; `NoPNN` (`Run.lean`) is the `%pair` half alone.
* `once`: no node of the callee's subject gets two nouns (the assert `tags-once` on the parts that the cuts
  hand on; `reqTops` of `RunSoftTries.lean` is the static mirror of the cuts, `softCutsM_tops`).
* `head`, `last`, `bond`: the three blocks of the bond as `+soft-bond` made them: `head` has no parameter and
  hops to the block `o` of the bond; `last` is empty and hops to `plain` ((LAST-EMPTY), `CallShape.lastE` of
  `RunHop.lean`); the block of the bond hops to `last` (so `softFreeF` answers within the fuel).
* `lab`: the labels `o` and `plain` are below `bo-gen` and are two labels.
* `k2`: at kind 2 the record holds the epilogue `[epil body]`; the block `plain` (the prologue) has no parameter
  and hops with no argument; the epilogue block is there, has no parameter, ends in a hop, and its last op is
  the pop `%hme` (the asserts of the `%mean` branch, `softEmitMean`).  This is (EPI-SHAPE): a FIELD here, not
  derived.  The epilogue is none of `plain`, `head`, `last`, which the arm rewrites. -/

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)
open Lazy

/-- **The normal form of a need** (the comment of `+$  need`): no `%pair` of two `%none`s and no `%both` of two
`%none`s, at any depth. -/
def NormT : Need → Prop
  | Need.pair p q => ¬(p = Need.none ∧ q = Need.none) ∧ NormT p ∧ NormT q
  | Need.both _ h t => ¬(h = Need.none ∧ t = Need.none) ∧ NormT h ∧ NormT t
  | Need.lax _ _ h t => NormT h ∧ NormT t
  | _ => True

/-- **(SOFT-RET), the precondition**: what `softEmit o e` reads of the `gen` `g` and of the record `e` of the open
call at the block `o`.  See the head of the file for the arm's line behind each field. -/
structure RetPre (g : Gen TM) (o : Nat) (e : SoftCall) : Prop where
  drop : g.drop = false
  kin : e.kin ≤ 2
  nolax : noLax e.ned = true
  bell : e.b.less ≠ Sock.void
  fits : ∀ axs, softAxes e.ned 1 [] = some axs → ∀ q ∈ e.req,
    softFits axs q.2.2.1 q.2.2.2 q.2.1 1 = some true
  pre : ∀ q ∈ e.req, q.2.2.1 ≠ 0 → q.2.2.2 ≠ 0
  regs : ∀ q ∈ e.req, ∀ r ∈ flattenNeed q.2.1, r < g.re
  norm : ∀ q ∈ e.req, NormT q.2.1
  once : tagsOnce ((e.req.reverse.flatMap (reqTops e.sur e.b.less)).map (·.1)) = true
  head : ∃ b, HoonMap.get g.blocks e.head = some b ∧ b.par = [] ∧ b.fin = Termin.hop (jmp0 o)
  last : HoonMap.get g.blocks e.last = some ⟨[], [], Termin.hop (jmp0 e.plain)⟩
  bond : ∃ b, HoonMap.get g.blocks o = some b ∧ b.fin = Termin.hop (jmp0 e.last)
  lab : o < g.bo ∧ e.plain < g.bo ∧ o ≠ e.plain
  k2 : e.kin = 2 → ∃ (ep : Nat) (body : Noun) (pla epi : Blob), e.aux = some (ep, body) ∧
    HoonMap.get g.blocks e.plain = some pla ∧ pla.par = [] ∧ (hopJmp pla.fin).map (·.args) = some [] ∧
    HoonMap.get g.blocks ep = some epi ∧ epi.par = [] ∧ hopJmp epi.fin ≠ Option.none ∧
    epi.body.getLast?.map Pole.isHme = some true ∧ ep < g.bo ∧ ep ≠ e.plain ∧ ep ≠ e.head ∧ ep ≠ e.last

end Formalization.SkaModel.RunSpec
