import core.Nock
import lemmas.Run.Model.Compiler.CompSetTreapKeys
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CoerceSoft
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompDirectM
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.CompRunLC
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.CompUnproxyTop
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Opt
import lemmas.Run.Model.Ska.SccLoopSoft
import lemmas.Run.Model.Ska.SccLoopSoft2
import lemmas.Run.Model.Ska.SccLoopSoftFin
import lemmas.Run.Model.Ska.ShapeCol
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.SofModel
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/SccLoopSoftTry.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `&(a b)`: `b` is not evaluated when `a` is no, so a crash in it is not reached. -/
def andB : Option Bool → Option Bool → Option Bool
  | some true, b => b
  | some false, _ => some false
  | Option.none, _ => Option.none

/-- The gate `ok` of `+soft-fits` (Hoon line 5690): a register of the callee's need (`axs`) is at the part at
`x` of the noun of the request only where the node has it: below the prefix. -/
def softOk (axs : List (Nat × Nat)) (node pre x r : Nat) : Option Bool :=
  match axs.lookup r with
  | Option.none => some true
  | some a =>
    if node = 0 then some false else
    (gep pre x).map fun y => match y with
      | Option.none => false
      | some y => decide (a = Hoon.pegF node y)

/-- **`+soft-fits`** (Hoon line 5684): every register of the callee's need (`axs`) that the need `ned` of a
request holds is at the place the request says: below the prefix `pre`, where the node has it.  `none` is a
crash (`%lax-in-a-request`, `+gep` on a zero axis). -/
def softFits (axs : List (Nat × Nat)) (node pre : Nat) : Need → Nat → Option Bool
  | Need.lax _ _ _ _, _ => Option.none
  | Need.none, _ => some true
  | Need.this r, x => softOk axs node pre x r
  | Need.pair h t, x =>
      andB (softFits axs node pre h (Hoon.pegF x 2)) (softFits axs node pre t (Hoon.pegF x 3))
  | Need.both r h t, x =>
      andB (softOk axs node pre x r)
        (andB (softFits axs node pre h (Hoon.pegF x 2)) (softFits axs node pre t (Hoon.pegF x 3)))

/-- **`+sure-at`** (line 7682); `none` is a crash (`+cell-sure` on `%void`, `+cap` of `0`). -/
def sureAt (axe : Nat) (sur : NeedOrd) (k : Sock) : Option Bool :=
  if h1 : axe = 1 then cellSure sur k else
  if h0 : axe = 0 then none else
  if cap axe = 2 then sureAt (mas axe) (ordHed sur) (So.hed k)
  else sureAt (mas axe) (ordTel sur) (So.tel k)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- The parts of the two halves in `+soft-cut` (Hoon line 5755): nodes below the node, or the way to it and
what is beside the way.  `none` is the crash of `+cap` on a prefix 0. -/
def softHalves (node pre : Nat) : Option ((Nat × Nat) × (Nat × Nat)) :=
  if node = 0 then some ((0, 1), (0, 1)) else
  if pre = 1 then some ((Hoon.pegF node 2, 1), (Hoon.pegF node 3, 1)) else
  if pre = 0 then Option.none else
  if cap pre = 2 then some ((node, mas pre), (0, 1)) else some ((0, 1), (node, mas pre))

/-- `got` and `chk` of `+soft-emit`: the parts fetched with a crash so far, and the cells checked, by register
and axis.  Association lists: the first match is the last `+put`. -/
abbrev SoftGot := List ((Nat × Nat) × Nat)
abbrev SoftChk := List (Nat × Nat)

/-- **`+soft-cut`** (Hoon line 5716), the loop: the noun in `src`, the part at `x` of the noun of the request
(whose register, seen through `cond.gen`, is `org`), to be taken apart to meet `ned`, where the part at `pre`
of this noun is the node `node` of the callee's subject.  `[ops tops got chk]`: the fetches that crash, the
parts that are handed on whole or tried (node, register, need), and the two tables: no fetch is made twice. -/
def softCutM (sur : NeedOrd) (k : Sock) (org : Nat) :
    Nat → Need → Nat → Nat → Nat → SoftGot → SoftChk →
      CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk)
  | _, Need.none, _, _, _, got, chk => pure ([], [], got, chk)
  | _, Need.lax _ _ _ _, _, _, _, _, _ => crashM
  | src, Need.this r, _, node, pre, got, chk =>
    if node ≠ 0 ∧ pre = 1 then pure ([], [(node, src, Need.this r)], got, chk)
    else pure (if src = r then [] else [Pole.mov src r], [], got, chk)
  | src, Need.pair h t, x, node, pre, got, chk =>
    let go : CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk) :=
      match softHalves node pre with
      | Option.none => crashM
      | some (ph, pt) => do
        let cel := if chk.contains (org, x) then [] else [Pole.cel src]
        let chk := (org, x) :: chk
        let gh := got.lookup (org, Hoon.pegF x 2)
        let gt := got.lookup (org, Hoon.pegF x 3)
        let rh ← (match gh with | some u => pure u | Option.none => re : CM Map Nat)
        let rt ← (match gt with | some u => pure u | Option.none => re : CM Map Nat)
        let useH := decide (h ≠ Need.none)
        let useT := decide (t ≠ Need.none)
        let got := if useH then ((org, Hoon.pegF x 2), rh) :: got else got
        let got := if useT then ((org, Hoon.pegF x 3), rt) :: got else got
        let (oa, ta, got, chk) ← softCutM sur k org rh h (Hoon.pegF x 2) ph.1 ph.2 got chk
        let (ob, tb, got, chk) ← softCutM sur k org rt t (Hoon.pegF x 3) pt.1 pt.2 got chk
        pure (cel ++ (if !useH || gh.isSome then [] else [Pole.hed src rh]) ++ oa ++
          (if !useT || gt.isSome then [] else [Pole.tal src rt]) ++ ob, ta ++ tb, got, chk)
    if node ≠ 0 ∧ pre = 1 then
      match sureAt node sur k with
      | Option.none => crashM
      | some false => pure ([], [(node, src, Need.pair h t)], got, chk)
      | some true => go
    else go
  | src, Need.both r h t, x, node, pre, got, chk =>
    let go : CM Map (List Pole × List (Nat × Nat × Need) × SoftGot × SoftChk) :=
      match softHalves node pre with
      | Option.none => crashM
      | some (ph, pt) => do
        let whole := if src = r then [] else [Pole.mov src r]
        let cel := if chk.contains (org, x) then [] else [Pole.cel src]
        let chk := (org, x) :: chk
        let gh := got.lookup (org, Hoon.pegF x 2)
        let gt := got.lookup (org, Hoon.pegF x 3)
        let rh ← (match gh with | some u => pure u | Option.none => re : CM Map Nat)
        let rt ← (match gt with | some u => pure u | Option.none => re : CM Map Nat)
        let useH := decide (h ≠ Need.none)
        let useT := decide (t ≠ Need.none)
        let got := if useH then ((org, Hoon.pegF x 2), rh) :: got else got
        let got := if useT then ((org, Hoon.pegF x 3), rt) :: got else got
        let (oa, ta, got, chk) ← softCutM sur k org rh h (Hoon.pegF x 2) ph.1 ph.2 got chk
        let (ob, tb, got, chk) ← softCutM sur k org rt t (Hoon.pegF x 3) pt.1 pt.2 got chk
        pure (whole ++ cel ++ (if !useH || gh.isSome then [] else [Pole.hed src rh]) ++ oa ++
          (if !useT || gt.isSome then [] else [Pole.tal src rt]) ++ ob, ta ++ tb, got, chk)
    if node ≠ 0 ∧ pre = 1 then
      match sureAt node sur k with
      | Option.none => crashM
      | some false => pure ([], [(node, src, Need.both r h t)], got, chk)
      | some true => go
    else go

/-- The loop of `+soft-emit` over the requests (Hoon line 5449), which come flopped: each is checked by
`+soft-fits` and cut by `+soft-cut`, with its register seen through `cond.gen` (`org`). -/
def softCutsM (axs : List (Nat × Nat)) (sur : NeedOrd) (k : Sock) :
    List (Nat × Need × Nat × Nat) → SoftGot → SoftChk → List Pole × List (Nat × Nat × Need) →
      CM Map (List Pole × List (Nat × Nat × Need))
  | [], _, _, acc => pure acc
  | (src, ned, node, pre) :: rest, got, chk, acc =>
    match softFits axs node pre ned 1 with
    | some true => do
      let g ← get
      let org := match HoonMap.get g.cond src with
        | Option.none => src
        | some e => e.1
      let (o, t, got, chk) ← softCutM sur k org src ned 1 node pre got chk
      softCutsM axs sur k rest got chk (acc.1 ++ o, acc.2 ++ t)
    | _ => crashM

/-- `tries` (line 5350): the `tops` entries that are cells, a `%both` as its pair. -/
def softTriesP (tops : List (Nat × Nat × Need)) : List (Nat × Nat × Need) :=
  tops.filterMap fun (q, r, ned) => match ned with
    | Need.none => none
    | Need.this _ => none
    | Need.lax _ _ _ _ => none
    | Need.both _ h t => some (q, r, Need.pair h t)
    | n => some (q, r, n)

/-- **`+soft-try`** (line 5517). -/
def softTry (src : Nat) (ned : Need) (pre f nxt : Nat) : CM Map Nat := do
  let out := flattenNeed ned
  let merge ← emit ⟨out ++ [f], [], Termin.hop (jmp0 nxt)⟩
  let tem ← needOrdAllocRegs (needToOrd ned)
  let good ← emit ⟨[], [], Termin.hop ⟨(flattenNeed tem).map some ++ [some pre], merge⟩⟩
  let zero ← re
  let one ← re
  let bad ← emit ⟨[], [Pole.imm (A 0) zero, Pole.imm (A 1) one],
    Termin.hop ⟨out.map (fun _ => some zero) ++ [some one], merge⟩⟩
  monoTryCall tem good src bad

/-- `n` registers, front to back. -/
def reN : Nat → CM Map (List Nat)
  | 0 => pure []
  | n + 1 => do
    let r ← re
    let rest ← reN n
    pure (r :: rest)

/-- The loop of `flag` over the flopped tries and flags: `[first f]`. -/
def softFlagLoop (f0 : Nat) : List (Nat × Nat × Need) → List Nat → Nat → CM Map (Nat × Nat)
  | [], _, nxt => pure (nxt, f0)
  | (_, r, ned) :: tops, fl :: fla, nxt => do
    let pre := match fla with
      | [] => f0
      | p :: _ => p
    let n ← softTry r ned pre fl nxt
    let (fir, _) ← softFlagLoop f0 tops fla n
    pure (fir, fl)
  | _ :: _, [], _ => crashM

/-- **`flag`** (line 5361): the tries before the bond, the flag tested at its last block. -/
def softFlag (s : SoftCall) (ops : List Pole) (tries : List (Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : CM Map Nat := do
  let f0 ← re
  let fla ← reN tries.length
  let (first, f) ← softFlagLoop f0 tries.reverse fla.reverse ht.there
  emir s.head ⟨[], ops ++ [Pole.imm (A 0) f0], Termin.hop (jmp0 first)⟩
  emir s.last ⟨[], [], Termin.brz f lt (jmp0 fail)⟩
  pure f

/-- The successors `+soft-free` follows. -/
def finNext : Termin → List Nat
  | Termin.hop t => [t.there]
  | Termin.clq _ z o => [z.there, o.there]
  | Termin.eqq _ _ z o => [z.there, o.there]
  | Termin.brn _ z o => [z.there, o.there]
  | Termin.brz _ z o => [z.there, o.there]
  | _ => []

/-- **`+soft-free`** (line 5490) with fuel; `none` is a crash (`+got:by`) or the fuel out. -/
def softFreeF (blocks : Map Blob) (las : Nat) (dfn : List Nat) : Nat → List Nat → List Nat → Option Bool
  | 0, _, _ => none
  | _ + 1, [], _ => some true
  | n + 1, i :: todo, seen =>
    if i = las ∨ i ∈ seen then softFreeF blocks las dfn n todo seen else
    match HoonMap.get blocks i with
    | none => none
    | some b =>
      if b.body.any (fun op => (Opt.poleRegs op).any (· ∈ dfn)) then some false else
      if finNext b.fin = [] then some false else
      softFreeF blocks las dfn n (finNext b.fin ++ todo) (i :: seen)

/-- **The fuel of `+soft-free`**: `2 K + 2` for the `K` keys of the blocks.  The walk visits a block
at most once and pushes at most two successors per visit, so it pops at most `2 K + 1` entries
(`softFreeF_fuel`). -/
def softFuel [HoonMapKeys Map] (bs : Map Blob) : Nat := 2 * (HoonMapKeys.keys bs).length + 2

/-- A block of the form `[~ ~ %hop ~ *]` (asserted), or `[~ * %hop ~ *]` where `body` (the head of a
soft call, where `+crash-need` puts immediates, line 5388): the block and its jump. -/
def hopOf (o : Nat) (body : Bool) : CM Map (Blob × Jmp) := fun g =>
  (HoonMap.get g.blocks o).bind fun b =>
    if b.par = [] ∧ (body = true ∨ b.body = []) then
      match b.fin with
      | Termin.hop t => if t.args = [] then some ((b, t), g) else none
      | _ => none
    else none

/-- A block that is there (`+got:by`). -/
def blobAt (o : Nat) : CM Map Blob := fun g => (HoonMap.get g.blocks o).map fun b => (b, g)

/-- The jump of a `%hop`. -/
def hopJmp : Termin → Option Jmp
  | Termin.hop t => some t
  | _ => Option.none

/-- `?=([%hme *] p)`: the pop of a deferred `%mean`. -/
def Pole.isHme : Pole → Bool
  | Pole.hme _ _ _ => true
  | _ => false

/-- **The `%mean` branch of `+soft-emit`** (lines 5411 to 5431): a trap whose arm lacks a part is
pushed whole.  `join` takes the pushed noun in `rum`; `fail` makes the trap `rub` (`kon`, of
`+soft-cons`) and pushes it as the plain interpreter does (`%hdp %mean`); the block `plain` of the
prologue (`%hmp`, asserted `[~ * %hop ~ *]`) goes on to `join` with no noun; the tries always take
the flag path (`flag`, the arm of line 5361 at the entry: `softFlag`), and the epilogue `epil`
(asserted `[~ * %hop *]`, and that its last op is the `%hme`) takes its pick by the flag: its own block
(`epa`, `%hme`) or a copy of it whose last op is the pop of the trap (`epb`: the ops in front of the `%hme`,
which are the goal's, then `%hde %mean`; the round of 2026-12-21, Hoon 5562 to 5571).  `aux`, `out`, `plain`
are the entry's.  The walks `wal` of `+soft-cons` go in front of `fail` (`+soft-walks`, Hoon 5557; the round of
2026-12-20). -/
def softEmitMean (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (wal : List SoftWalk) (kon : List Pole) (rub : Nat) : CM Map Unit :=
  match aux with
  | Option.none => crashM
  | some (epil, body) => do
    let rum ← re
    let join ← emit ⟨[rum], [], Termin.hop (jmp0 out)⟩
    let fail0 ← emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
    let fail ← softWalksM wal fail0
    let pla ← blobAt plain
    if pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some [] then crashM else do
    emir plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
    let f ← flag fail
    let epi ← blobAt epil
    if epi.par ≠ [] ∨ hopJmp epi.fin = Option.none then crashM else do
    -- `?>  ?=([%hme *] (rear body.epi))`: the last op of the epilogue is the pop of the deferred frame
    if epi.body.getLast?.map Pole.isHme ≠ some true then crashM else do
    -- the ops in front of the pop are the goal's: they stay in the epilogue block, in front of the test of the
    -- flag, and the two copies hold the pop alone (the round of 2026-12-22: no register is defined twice; the
    -- round of 2026-12-21 kept them in both copies, and before it the copy of the failed try had lost them)
    let epa ← emit ⟨[], epi.body.getLast?.toList, epi.fin⟩
    let epb ← emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
    emir epil ⟨[], epi.body.dropLast, Termin.brz f (jmp0 epa) (jmp0 epb)⟩

/-- **`kno` of `+soft-emit`** (Hoon 5544 to 5546; the round of 2026-12-23): the sock that `+soft-cons` reads where the
callee's need has nothing.  For a deferred `%mean` (kind 2) axis 2 is known as the arm's formula `fol.b.s`: the head
of a trap is its arm's formula, which the renderer runs, and the bell has it whatever its sock knows there.  For a
call and a tail call it is the callee's sock. -/
def softKno (s : SoftCall) : Sock :=
  if s.kin = 2 then So.knit (Sock.mk Cape.yes s.b.fol) (So.tel s.b.less) else s.b.less

/-- **`+soft-emit`** (Hoon line 5437), the ring `rin.s` a parameter of the subject-version call of
`%tail` and `%call`: `jumpOpR` / `callOpR` of it (`%jsp` / `%cal` / `%csl` without a ring, `%jsf` /
`%caf` / `%csf` with one); the kind `%mean` (2, track I9) by `softEmitMean`.  The walks of `+soft-cons` go in
front of the block `fail` (`softWalksM`, Hoon 5598; the round of 2026-12-20): the hot path is unchanged. -/
def softEmit [HoonMapKeys Map] (o : Nat) (s : SoftCall) : CM Map Unit :=
  if s.req = [] then pure () else
  match softAxes s.ned 1 [] with
  | Option.none => crashM
  | some axs => do
  let (opsC, topsC) ← softCutsM axs s.sur s.b.less s.req.reverse [] [] ([], [])
  -- one noun for each node of the callee's subject
  if !(tagsOnce (topsC.map fun e => e.1)) then crashM else do
  let ops := opsC ++ softMoves topsC
  let tries := softTriesP topsC
  let (hed, ht) ← hopOf s.head true
  let ops := hed.body ++ ops
  if tries = [] then emir s.head ⟨[], ops, hed.fin⟩ else do
  let (_, lt) ← hopOf s.last false
  let tom := (topsC.map fun (q, r, _) => (q, r)).reverse
  let (wal, kon, rub) ← softConsM tom s.ned 1 (softKno s)
  if s.kin = 2 then softEmitMean s.aux s.out s.plain (fun fail => softFlag s ops tries ht lt fail) wal kon rub else do
  let pes ← (if s.kin = 1 then emit ⟨[], [], jumpOpR s.b s.rin (some rub) []⟩
    else if s.kin = 0 then do
      let proOpt ← re
      let proPes ← re
      let merged ← re
      let merge ← emit ⟨[merged], [Pole.mov merged s.pro], Termin.hop (jmp0 s.out)⟩
      emir s.plain ⟨[], [match s.key with
          | some k => Pole.cam s.b (flattenNeed s.ned) proOpt k
          | Option.none => callOpR s.b s.rin Option.none Option.none (flattenNeed s.ned) proOpt],
        Termin.hop ⟨[some proOpt], merge⟩⟩
      emit ⟨[], [match s.key with
          | some k => Pole.csm s.b rub proPes k
          | Option.none => callOpR s.b s.rin Option.none (some rub) [] proPes],
        Termin.hop ⟨[some proPes], merge⟩⟩
    else crashM : CM Map Nat)
  let fail0 ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
  let fail ← softWalksM wal fail0
  let dfn := (tries.map fun (_, _, n) => flattenNeed n).flatten
  let g ← get
  match softFreeF g.blocks s.last dfn (softFuel g.blocks) [o] [] with
  | none => crashM
  | some false => do
    let _ ← softFlag s ops tries ht lt fail
    pure ()
  | some true => do
    let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) lt.there
    emir s.head ⟨[], ops, hed.fin⟩
    emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩

end Comp
end SkaModel
end Formalization
