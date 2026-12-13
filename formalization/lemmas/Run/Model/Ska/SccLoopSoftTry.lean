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

/-- The cell case of `+soft-node`: the parent of a head at `2q` and of a tail at `2q+1` is `q`; the outer `none`
is a crash (the `?>` of the arm: a head that is not at an even node above the root, a tail not at an odd one). -/
def softNodeCell : Option (Option Nat) → Option (Option Nat) → Option (Option Nat)
  | Option.none, _ => Option.none
  | some (some u), _ => if u > 1 ∧ u % 2 = 0 then some (some (u / 2)) else Option.none
  | some Option.none, Option.none => Option.none
  | some Option.none, some Option.none => some Option.none
  | some Option.none, some (some u) => if u > 1 ∧ u % 2 = 1 then some (some (u / 2)) else Option.none

/-- **`+soft-node`**: the node of the callee's subject that `ned` is the need at, that of the root of `ned`;
`some none` if `ned` has no register of the callee's (`axs`, `softAxes`); `none` is a crash. -/
def softNode (axs : List (Nat × Nat)) : Need → Option (Option Nat)
  | Need.none => some Option.none
  | Need.this r => some (axs.lookup r)
  | Need.pair h t => softNodeCell (softNode axs h) (softNode axs t)
  | Need.both r h t => match axs.lookup r with
    | some a => some (some a)
    | Option.none => softNodeCell (softNode axs h) (softNode axs t)

/-- **`+soft-own`**: a need without a root register that is none of the callee's (the register of a noun that
this function conses, `+must`). -/
def softOwn (axs : List (Nat × Nat)) : Need → Need
  | Need.both r h t => if (axs.lookup r).isSome then Need.both r h t else Need.pair h t
  | n => n

/-- **`+soft-at`**: the need at `axe` of the noun that `ned` is the need of; `none` is a crash (`+cap` of `0`). -/
def softAt (ned : Need) (axe : Nat) : Option Need :=
  if h1 : axe = 1 then some ned else
  if h0 : axe = 0 then Option.none else
  let ht : Need × Need := match ned with
    | Need.pair h t => (h, t)
    | Need.both _ h t => (h, t)
    | _ => (Need.none, Need.none)
  if cap axe = 2 then softAt ht.1 (mas axe) else softAt ht.2 (mas axe)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- **`+sure-at`** (line 7682); `none` is a crash (`+cell-sure` on `%void`, `+cap` of `0`). -/
def sureAt (axe : Nat) (sur : NeedOrd) (k : Sock) : Option Bool :=
  if h1 : axe = 1 then cellSure sur k else
  if h0 : axe = 0 then none else
  if cap axe = 2 then sureAt (mas axe) (ordHed sur) (So.hed k)
  else sureAt (mas axe) (ordTel sur) (So.tel k)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- The fetch of a head or tail in `+soft-cut`: nothing when that side has nothing. -/
def softSide (p : Pole) (ops : List Pole) (tops : List (Nat × Nat × Need)) : List Pole :=
  if ops = [] ∧ tops = [] then [] else p :: ops

/-- **`+soft-cut`**: `[ops tops]` for the noun in `src`, the callee's noun at the node `q` of its subject, with
the callee's need `ned` there.  A cell that the callee reads first thing (`sureAt`) is fetched with a crash and
its halves go on at `2q` and `2q+1` (`+peg`; `q` is never `0`), with the node itself in `tops` under `[%none ~]`;
any other need is tried or moved (`tops`). -/
def softCutM (sur : NeedOrd) (k : Sock) : Nat → Need → Nat → CM Map (List Pole × List (Nat × Nat × Need))
  | _, Need.none, _ => pure ([], [])
  | src, Need.this r, q => pure ([], [(q, src, Need.this r)])
  | src, Need.pair h t, q => match sureAt q sur k with
    | none => crashM
    | some false => pure ([], [(q, src, Need.pair h t)])
    | some true => do
      let rh ← re
      let rt ← re
      let (oh, th) ← softCutM sur k rh h (2 * q)
      let (ot, tt) ← softCutM sur k rt t (2 * q + 1)
      pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt),
        (q, src, Need.none) :: (th ++ tt))
  | src, Need.both r h t, q => match sureAt q sur k with
    | none => crashM
    | some false => pure ([], [(q, src, Need.both r h t)])
    | some true =>
      if src = r then crashM else do
      let rh ← re
      let rt ← re
      let (oh, th) ← softCutM sur k rh h (2 * q)
      let (ot, tt) ← softCutM sur k rt t (2 * q + 1)
      pure (Pole.mov src r :: Pole.cel src ::
        (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), (q, src, Need.none) :: (th ++ tt))

/-- The loop of `+soft-emit` over `req.s`: the node of each request is read off its need (`softNode`); a request
with no register of the callee's is a `%this` and a plain move; else the need must be the callee's need `nedS` at
the node, register for register (asserted, `softOwn`, `softAt`), and the noun is cut there (`softCutM`). -/
def softCutsM (axs : List (Nat × Nat)) (nedS : Need) (sur : NeedOrd) (k : Sock) :
    List (Nat × Need) → List Pole × List (Nat × Nat × Need) → CM Map (List Pole × List (Nat × Nat × Need))
  | [], acc => pure acc
  | (src, ned) :: rest, acc =>
    match softNode axs ned with
    | Option.none => crashM
    | some Option.none =>
      (match ned with
      | Need.this r => if src = r then crashM else softCutsM axs nedS sur k rest (Pole.mov src r :: acc.1, acc.2)
      | _ => crashM)
    | some (some q) =>
      if softAt nedS q ≠ some (softOwn axs ned) then crashM else do
      let (o, t) ← softCutM sur k src ned q
      softCutsM axs nedS sur k rest (o ++ acc.1, t ++ acc.2)

/-- `tries` (line 5350): the `tops` entries that are cells, a `%both` as its pair. -/
def softTriesP (tops : List (Nat × Nat × Need)) : List (Nat × Nat × Need) :=
  tops.filterMap fun (q, r, ned) => match ned with
    | Need.none => none
    | Need.this _ => none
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

/-- **The `%mean` branch of `+soft-emit`** (lines 5411 to 5431): a trap whose arm lacks a part is
pushed whole.  `join` takes the pushed noun in `rum`; `fail` makes the trap `rub` (`kon`, of
`+soft-cons`) and pushes it as the plain interpreter does (`%hdp %mean`); the block `plain` of the
prologue (`%hmp`, asserted `[~ * %hop ~ *]`) goes on to `join` with no noun; the tries always take
the flag path (`flag`, the arm of line 5361 at the entry: `softFlag`), and the epilogue `epil`
(asserted `[~ * %hop *]`) takes its pick by the flag: its own block (`epa`, `%hme`) or the pop of
the trap (`epb`, `%hde %mean`).  `aux`, `out`, `plain` are the entry's. -/
def softEmitMean (aux : Option (Nat × Noun)) (out plain : Nat) (flag : Nat → CM Map Nat)
    (kon : List Pole) (rub : Nat) : CM Map Unit :=
  match aux with
  | Option.none => crashM
  | some (epil, body) => do
    let rum ← re
    let join ← emit ⟨[rum], [], Termin.hop (jmp0 out)⟩
    let fail ← emit ⟨[], kon ++ [Pole.hdp Tag.mean rub body], Termin.hop ⟨[some rub], join⟩⟩
    let pla ← blobAt plain
    if pla.par ≠ [] ∨ (hopJmp pla.fin).map (·.args) ≠ some [] then crashM else do
    emir plain ⟨[], pla.body, Termin.hop ⟨[Option.none], join⟩⟩
    let f ← flag fail
    let epi ← blobAt epil
    if epi.par ≠ [] ∨ hopJmp epi.fin = Option.none then crashM else do
    let epa ← emit epi
    let epb ← emit ⟨[], [Pole.hde Tag.mean rum body], epi.fin⟩
    emir epil ⟨[], [], Termin.brz f (jmp0 epa) (jmp0 epb)⟩

/-- **`+soft-emit`**, the ring `rin.s` a parameter of the subject-version call of
`%tail` and `%call`: `jumpOpR` / `callOpR` of it (`%jsp` / `%cal` / `%csl` without a ring, `%jsf` /
`%caf` / `%csf` with one, lines 5435 to 5453); the kind `%mean` (2, track I9) by `softEmitMean`. -/
def softEmit [HoonMapKeys Map] (o : Nat) (s : SoftCall) : CM Map Unit :=
  if s.req = [] then pure () else do
  let (opsC, topsC) ← softCutsM (softAxes s.ned 1 []) s.ned s.sur s.b.less s.req ([], [])
  let ops := opsC ++ softMoves topsC
  let tries := softTriesP topsC
  let (hed, ht) ← hopOf s.head true
  let ops := hed.body ++ ops
  if tries = [] then emir s.head ⟨[], ops, hed.fin⟩ else do
  let (_, lt) ← hopOf s.last false
  let tom := (topsC.map fun (q, r, _) => (q, r)).reverse
  -- every node is asked for once (`?>  =(~(wyt by tom) (lent tops.cut))`)
  if !(decide (topsC.map fun (q, _, _) => q).Nodup) then crashM else do
  let (kon, rub) ← softConsM tom s.ned 1 s.b.less
  if s.kin = 2 then softEmitMean s.aux s.out s.plain (fun fail => softFlag s ops tries ht lt fail) kon rub else do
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
  let fail ← emit ⟨[], kon, Termin.hop (jmp0 pes)⟩
  -- the tries last: the block of the bond reads no register that a try defines
  let first ← tries.foldlM (fun nxt (_, r, n) => monoTryCall n nxt r fail) lt.there
  emir s.head ⟨[], ops, hed.fin⟩
  emir s.last ⟨[], [], Termin.hop (jmp0 first)⟩

end Comp
end SkaModel
end Formalization
