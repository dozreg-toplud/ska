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

/-- **`+sure-at`** (line 7682); `none` is a crash (`+cell-sure` on `%void`, `+cap` of `0`). -/
def sureAt (axe : Nat) (sur : NeedOrd) (k : Sock) : Option Bool :=
  if h1 : axe = 1 then cellSure sur k else
  if h0 : axe = 0 then none else
  if cap axe = 2 then sureAt (mas axe) (ordHed sur) (So.hed k)
  else sureAt (mas axe) (ordTel sur) (So.tel k)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- The fetch of a head or tail in `+soft-cut`: nothing when that side has nothing. -/
def softSide (p : Pole) (ops : List Pole) (tops : List (List Nat × Nat × Need)) : List Pole :=
  if ops = [] ∧ tops = [] then [] else p :: ops

/-- **`+soft-at`**: the need at `axe` of a need, if there is a node there.  The outer `none` is a crash (`+cap`
of `0` at a cell node). -/
def softAt (ned : Need) (axe : Nat) : Option (Option Need) :=
  if _h1 : axe = 1 then some (some ned) else
  match ned with
  | Need.none => some Option.none
  | Need.this _ => some Option.none
  | Need.pair h t => if _h0 : axe = 0 then Option.none else softAt (if cap axe = 2 then h else t) (mas axe)
  | Need.both _ h t => if _h0 : axe = 0 then Option.none else softAt (if cap axe = 2 then h else t) (mas axe)
termination_by axe
decreasing_by all_goals exact mas_lt axe (by omega)

/-- **`+soft-same`**: the need of a noun agrees with the need `cal` of the callee at a place of the noun: where
both have a register, that of `cal` is of the kin of that of the need (`softAkin` over the moves `mov` of the
bond's blocks), and where the need ends in a register, `cal` takes nothing apart.  Asserted by `softPart`. -/
def softSame (mov : List (Nat × Nat)) : Need → Need → Bool
  | Need.none, _ => true
  | Need.this r, cal => (match cal with
    | Need.none => true
    | Need.this c => (softAkin mov r).contains c
    | _ => false)
  | Need.pair h t, cal => (match cal with
    | Need.none => true
    | Need.this _ => true
    | Need.pair ch ct => softSame mov h ch && softSame mov t ct
    | Need.both _ ch ct => softSame mov h ch && softSame mov t ct)
  | Need.both r h t, cal => (match cal with
    | Need.none => true
    | Need.this c => (softAkin mov r).contains c
    | Need.pair ch ct => softSame mov h ch && softSame mov t ct
    | Need.both c ch ct => (softAkin mov r).contains c && softSame mov h ch && softSame mov t ct)

/-- `(lien at |=(a (sure-at a sur k)))`: the callee reads the noun first thing at one of its places.  `none` is a
crash of `sureAt`, at a place before the first that answers yes. -/
def softSureAny (sur : NeedOrd) (k : Sock) : List Nat → Option Bool
  | [] => some false
  | a :: l => match sureAt a sur k with
    | Option.none => Option.none
    | some true => some true
    | some false => softSureAny sur k l

/-- **`+soft-full`**: the need leaves out no register of the need `cal` of the callee at a place of the noun, but
those of `far`: where the need has nothing, `cal` has no other register. -/
def softFull (far : List Nat) : Need → Need → Bool
  | Need.none, cal => (flattenNeed cal).all fun r => far.contains r
  | Need.this _, _ => true
  | Need.pair h t, cal => (match cal with
    | Need.pair ch ct => softFull far h ch && softFull far t ct
    | Need.both _ ch ct => softFull far h ch && softFull far t ct
    | _ => true)
  | Need.both _ h t, cal => (match cal with
    | Need.pair ch ct => softFull far h ch && softFull far t ct
    | Need.both _ ch ct => softFull far h ch && softFull far t ct
    | _ => true)

/-- The answer of `+soft-part`. -/
inductive SoftKind where
  /-- this function's own: fetched with a crash -/
  | hard
  /-- tried, with no place in the callee's subject -/
  | try
  /-- a part of the callee's subject at the places `q`: tried -/
  | part (q : List Nat)
  deriving DecidableEq, Repr

/-- **`+soft-part`**: what the cell need `ned`, seated by `softSeat` (`sit`: `own`, `at`, `fat`), is the need of.
`hard`: a noun of this function's own, or one that sits nowhere in the callee's subject.  Else the noun came down
to its places `at` whole: its need agrees with the callee's there (`softSame`) and leaves out only what went
around a fork (`softFull` with `far`), else the compiler crashes.  At a place of `fat` the noun stands for the
callee's only if its need leaves nothing out (`softSame`, `softFull` with no `far`); if it does not, a part that
came down whole must sit at the place or over it (`alt`): then, with no place of its own, the noun is tried
(`try`), and with no such part the answer is `hard`.  A part with places is tried unless the callee reads it first
thing at one of them (`sureAt`): then `hard`.  `none` is a crash: of `softAt`, of `sureAt`, or of the assertions
(a place with no node, the agreement at `at`, the callee takes a cell apart at one of the places). -/
def softPart (s : SoftCall) (mov : List (Nat × Nat)) (alt : List Nat) (ned : Need)
    (sit : Bool × List Nat × List Nat) : Option SoftKind :=
  if sit.1 then some SoftKind.hard else
  let cal : Nat → Option Need := fun a => (softAt s.ned a).bind id
  match sit.2.1.mapM cal with
  | Option.none => Option.none
  | some cs =>
    if !(cs.all fun c => softSame mov ned c && softFull s.far ned c) then Option.none else
    match sit.2.2.mapM (fun a => (cal a).map fun c => (a, c)) with
    | Option.none => Option.none
    | some fs =>
      let fit := (fs.filter fun (_, c) => softSame mov ned c && softFull [] ned c).map (·.1)
      let out := sit.2.2.filter fun a => !fit.contains a
      if !(out.all fun a => alt.any fun x =>
          Hoon.metF 0 a ≥ Hoon.metF 0 x && x == a / 2 ^ (Hoon.metF 0 a - Hoon.metF 0 x)) then some SoftKind.hard else
      let q := sit.2.1 ++ fit
      if q.isEmpty then some (if out.isEmpty then SoftKind.hard else SoftKind.try) else
      match q.mapM cal with
      | Option.none => Option.none
      | some qs =>
        if !(qs.any fun c => match c with
            | Need.pair _ _ => true
            | Need.both _ _ _ => true
            | _ => false) then Option.none else
        (softSureAny s.sur s.b.less q).map fun b => if b then SoftKind.hard else SoftKind.part q

/-- **`+soft-alts`**: the places of the parts under a need that came down whole (`softPart` with no `alt`: a noun
that is not such a part is taken apart there, or has no such place).  `none` is a crash of `softSeat` or
`softPart`. -/
def softAlts (s : SoftCall) (axs : List (Nat × Nat)) (via : List (Nat × Nat) × List Nat) : Need → Option (List Nat)
  | Need.none => some []
  | Need.this _ => some []
  | Need.pair h t =>
    if flattenNeed (Need.pair h t) = [] then some [] else
    (softSeat axs s.cut s.far via (Need.pair h t)).bind fun sit =>
    (softPart s via.1 [] (Need.pair h t) sit).bind fun k =>
    match k with
    | SoftKind.part _ => if sit.2.1.isEmpty then some [] else some sit.2.1
    | SoftKind.try => some []
    | SoftKind.hard => (softAlts s axs via h).bind fun a => (softAlts s axs via t).map fun b => a ++ b
  | Need.both r h t =>
    if flattenNeed (Need.both r h t) = [] then some [] else
    (softSeat axs s.cut s.far via (Need.both r h t)).bind fun sit =>
    (softPart s via.1 [] (Need.both r h t) sit).bind fun k =>
    match k with
    | SoftKind.part _ => if sit.2.1.isEmpty then some [] else some sit.2.1
    | SoftKind.try => some []
    | SoftKind.hard => (softAlts s axs via h).bind fun a => (softAlts s axs via t).map fun b => a ++ b

/-- **`+soft-cut`**: `[ops tops]` for the requirement `[src ned]` of the soft call `s`; `axs` is `softAxes` of its
need, `via` the moves and the other reads of the blocks of its bond (`softViasF`), `alt` the places of the parts
that came down whole (`softAlts` of every requirement).  A cell that sits in the callee's subject, with nothing in
it that this function fetches for itself (`softSeat`, `softPart`), is a part of the callee's subject, with the list
of its places: tried, unless the callee reads it first thing; a cell that went around a fork under such a part is
tried with no place; any other cell is this function's own, fetched with a crash.  A pair with no register asks
nothing. -/
def softCutM (s : SoftCall) (axs : List (Nat × Nat)) (via : List (Nat × Nat) × List Nat) (alt : List Nat) :
    Nat → Need → CM Map (List Pole × List (List Nat × Nat × Need))
  | _, Need.none => pure ([], [])
  | src, Need.this r => match axs.lookup r with
    | some q => pure ([], [([q], src, Need.this r)])
    | none => if src = r then crashM else pure ([Pole.mov src r], [])
  | src, Need.pair h t =>
    let go : CM Map (List Pole × List (List Nat × Nat × Need)) := do
      let rh ← re
      let rt ← re
      let (oh, th) ← softCutM s axs via alt rh h
      let (ot, tt) ← softCutM s axs via alt rt t
      pure (Pole.cel src :: (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)
    if flattenNeed (Need.pair h t) = [] then pure ([], []) else
    match softSeat axs s.cut s.far via (Need.pair h t) with
    | none => crashM
    | some sit => (match softPart s via.1 alt (Need.pair h t) sit with
      | none => crashM
      | some (SoftKind.part q) => pure ([], [(q, src, Need.pair h t)])
      | some SoftKind.try => pure ([], [([], src, Need.pair h t)])
      | some SoftKind.hard => go)
  | src, Need.both r h t =>
    let go : CM Map (List Pole × List (List Nat × Nat × Need)) :=
      if src = r then crashM else do
      let rh ← re
      let rt ← re
      let (oh, th) ← softCutM s axs via alt rh h
      let (ot, tt) ← softCutM s axs via alt rt t
      pure (Pole.mov src r :: Pole.cel src ::
        (softSide (Pole.hed src rh) oh th ++ softSide (Pole.tal src rt) ot tt), th ++ tt)
    match softSeat axs s.cut s.far via (Need.both r h t) with
    | none => crashM
    | some sit => (match softPart s via.1 alt (Need.both r h t) sit with
      | none => crashM
      | some (SoftKind.part q) => pure ([], [(q, src, Need.both r h t)])
      | some SoftKind.try => pure ([], [([], src, Need.both r h t)])
      | some SoftKind.hard => go)

/-- The loop of `+soft-emit` over `req.s`. -/
def softCutsM (s : SoftCall) (axs : List (Nat × Nat)) (via : List (Nat × Nat) × List Nat) (alt : List Nat) :
    List (Nat × Need) → List Pole × List (List Nat × Nat × Need) →
      CM Map (List Pole × List (List Nat × Nat × Need))
  | [], acc => pure acc
  | (src, ned) :: rest, acc => do
    let (o, t) ← softCutM s axs via alt src ned
    softCutsM s axs via alt rest (o ++ acc.1, t ++ acc.2)

/-- `tries` (line 5350): the `tops` entries that are cells, a `%both` as its pair. -/
def softTriesP (tops : List (List Nat × Nat × Need)) : List (List Nat × Nat × Need) :=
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
def softFlagLoop (f0 : Nat) : List (List Nat × Nat × Need) → List Nat → Nat → CM Map (Nat × Nat)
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
def softFlag (s : SoftCall) (ops : List Pole) (tries : List (List Nat × Nat × Need)) (ht lt : Jmp)
    (fail : Nat) : CM Map Nat := do
  let f0 ← re
  let fla ← reN tries.length
  let (first, f) ← softFlagLoop f0 tries.reverse fla.reverse ht.there
  emir s.head ⟨[], ops ++ [Pole.imm (A 0) f0], Termin.hop (jmp0 first)⟩
  emir s.last ⟨[], [], Termin.brz f lt (jmp0 fail)⟩
  pure f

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

/-- **`+soft-emit`** (line 5324), the ring `rin.s` a parameter of the subject-version call of
`%tail` and `%call`: `jumpOpR` / `callOpR` of it (`%jsp` / `%cal` / `%csl` without a ring, `%jsf` /
`%caf` / `%csf` with one, lines 5435 to 5453); the kind `%mean` (2, track I9) by `softEmitMean`.  The places of
the parts are read by `softCutsM` from the entry (`cut`) and from the blocks of the bond (`softViasF`); a part is
whole in its register at each of its places (`tom`). -/
def softEmit [HoonMapKeys Map] (o : Nat) (s : SoftCall) : CM Map Unit :=
  if s.req = [] then pure () else do
  let g0 ← get
  match softViasF g0.blocks s.last (softFuel g0.blocks) [o] [] ([], []) with
  | none => crashM
  | some via => do
  match s.req.mapM (fun (q : Nat × Need) => softAlts s (softAxes s.ned 1 []) via q.2) with
  | none => crashM
  | some alts => do
  let (opsC, topsC) ← softCutsM s (softAxes s.ned 1 []) via alts.flatten s.req ([], [])
  let ops := opsC ++ softMoves topsC
  let tries := softTriesP topsC
  let (hed, ht) ← hopOf s.head true
  let ops := hed.body ++ ops
  if tries = [] then emir s.head ⟨[], ops, hed.fin⟩ else do
  let (_, lt) ← hopOf s.last false
  let tom := (topsC.flatMap fun (q, r, _) => q.map fun a => (a, r)).reverse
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
