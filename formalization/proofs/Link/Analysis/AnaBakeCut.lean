import proofs.Link.Analysis.AnaBakeBase

/-!
# The cut of `+bake-graph`, `+norm-sock`, `+uni-sock` and `+know`

The parts between the markers were found by shape, the batteries of the inner
cores were checked against the arm table, and the theorem of a part `X` whose name ends in
`_eq`, where there is one, writes it down to the parts cut out of it.

The end of the worklist is a print (`bgEnd_eq`: `psF`, `proofs/Link/Analysis/SkaCallgraph.lean`):
its trap `bgPrTrap` quotes the types of the state (more than 10^6 cells) and
is never run (`ps_run`), so it has no equation; the nouns that hold it
(`bgArm`, `bgBat`, `bgWork`, `bgEnd`) are named, never written out.

The links are in `AnaBakeLink.lean`, `AnaBakeTouch.lean` (the
touched gate), `AnaBakeKnow.lean` (`+know`), `AnaBakeStep.lean` (the
step, the worklist) and `AnaBakeGate.lean` (the final pass, the gate).
-/

namespace Formalization
/-! The declarations are in the namespace `AnaR`. -/

namespace Compiler
namespace AnaR

open Nock Pill Hoon

/-- One test `=(tag t)` of `?=(hint-free tag)`, the tag at axis `ax`. -/
def hfT (t ax : Nat) : Noun := C (A 5) (C (C (A 1) (A t)) (C (A 0) (A ax)))

/-- The tags that a test `?=(?(%a %b ..) tag)` asks for, the tag at axis `ax`.  The Hoon compiler writes such a
test as a tree of `[6 x [1 0] y]` ("`x`, or else `y`") over the leaves `[5 [1 t] [0 ax]]` (`hfT`); `hfTags` reads
the leaves of that tree from left to right, and is `none` on any other noun.  The ORDER of the leaves and the
nesting of the tree are the compiler's choice and have moved from one pill to the next with no change of the Hoon
of the test: in the pill of `93224bef4` the test of `+know` was
`[6 [6 hunk [1 0] [6 hand [1 0] [6 mean [1 0] [6 lose [1 0] spot]]]] [1 0] [6 fast [1 0] memo]]`, in the pill of
`43113203c` it is one chain `fast, memo, hunk, hand, mean, lose, spot`.  So nothing here writes the tree down: the
pill's two tests are read by `hfTags`, and `hfSame` compares the tags as a set. -/
def hfTags (ax : Nat) : Noun → Option (List Nat)
  | .cell (.atom 5) (.cell (.cell (.atom 1) (.atom t)) (.cell (.atom 0) (.atom a))) => if a = ax then some [t] else none
  | .cell (.atom 6) (.cell x (.cell (.cell (.atom 1) (.atom 0)) y)) =>
    match hfTags ax x, hfTags ax y with
    | some l, some r => some (l ++ r)
    | _, _ => none
  | _ => none

/-- The tags of `hint-free`, `?(hint-safe %fast %memo)` with `hint-safe` being `?(%hunk %hand %lose %mean %spot)`
(Hoon 1042), in the order of the Hoon text; the order is not used. -/
def hfList : List Nat :=
  [SkaModel.Tag.hunk, SkaModel.Tag.hand, SkaModel.Tag.lose, SkaModel.Tag.mean, SkaModel.Tag.spot,
    SkaModel.Tag.fast, SkaModel.Tag.memo]

/-- The formula `f` is a test of the tag at `ax` (`hfTags`) for exactly the tags of `hint-free`, in any order and
any nesting.  The meaning of such a formula is `hf_run` (`AnaBakeKnow.lean`). -/
def hfSame (ax : Nat) (f : Noun) : Bool :=
  match hfTags ax f with
  | some l => l.all (fun t => hfList.contains t) && hfList.all (fun t => l.contains t)
  | none => false

-- BEGIN gen bakecut
/-- the arm `+bake-graph`: its gate under `~%`, more than 10^6 cells (it holds the print's trap). -/
def bgArm : Noun := armtab.«s8/bake-graph».arm
/-- the arm `+norm-sock`: its gate under `~%`, 141 cells. -/
def nmArm : Noun := armtab.«s8/norm-sock».arm
/-- the arm `+uni-sock`: its gate under `~%`, 210 cells. -/
def usArm : Noun := armtab.«s8/uni-sock».arm
/-- the arm `+know`: its gate under `~%`, 2133 cells. -/
def kwArm : Noun := armtab.«s8/know».arm
/-- the arm `+val:by`: its trap, run, 36 cells. -/
def bvArm : Noun := armtab.«s15/by/val».arm
/-- the arm `+map`: its builder under the default molds, 138 cells. -/
def mapArm : Noun := armtab.«s15/map».arm
/-- the arm `+tree`: its builder under the default mold, 110 cells. -/
def treeArm : Noun := armtab.«s16/tree».arm
/-- the arm `+pair`: its builder under the default molds, 76 cells. -/
def pairArm : Noun := armtab.«s16/pair».arm
/-- the battery of the gate, more than 10^6 cells (it holds the print's trap): axis `109` of `bgArm`. -/
def bgBat : Noun := (slot? 109 bgArm).getD (A 0)
/-- the battery of the gate `pick`, 138 cells: axis `493` of `bgBat`. -/
def bgPickBat : Noun := (slot? 493 bgBat).getD (A 0)
/-- the battery of the gate `idc`, 1 cells: axis `2029` of `bgBat`. -/
def bgIdcBat : Noun := (slot? 2029 bgBat).getD (A 0)
/-- `(~(put by bak.st) root less.root)`, 23 cells: axis `65525` of `bgBat`. -/
def bgBak0 : Noun := (slot? 65525 bgBat).getD (A 0)
/-- `(~(put in fix.st) root)`, 21 cells: axis `262133` of `bgBat`. -/
def bgFix0 : Noun := (slot? 262133 bgBat).getD (A 0)
/-- the battery of the worklist `|-`, more than 10^6 cells (it holds the print's trap): axis `4194301` of `bgBat`. -/
def bgWork : Noun := (slot? 4194301 bgBat).getD (A 0)
/-- `(huge:so less.c k)`, 19 cells: axis `6` of `bgPickBat`. -/
def bgPkFit : Noun := (slot? 6 bgPickBat).getD (A 0)
/-- `~(rep in (~(get ju vars) c))`, 35 cells: axis `58` of `bgPickBat`. -/
def bgPkDoor : Noun := (slot? 58 bgPickBat).getD (A 0)
/-- the battery of the gate of the `rep`, 59 cells: axis `122749` of `bgPickBat`. -/
def bgPkGB : Noun := (slot? 122749 bgPickBat).getD (A 0)
/-- `(~(get ju vars) c)`, 24 cells: axis `253` of `bgPkDoor`. -/
def bgPkGet : Noun := (slot? 253 bgPkDoor).getD (A 0)
/-- `(huge:so less.v k)`, 19 cells: axis `6` of `bgPkGB`. -/
def bgPgFit : Noun := (slot? 6 bgPkGB).getD (A 0)
/-- `(huge:so less.u.best less.v)`, 19 cells: axis `478` of `bgPkGB`. -/
def bgPgMore : Noun := (slot? 478 bgPkGB).getD (A 0)
/-- the end `?~ q`: the print and the final pass, more than 10^6 cells (it holds the print's trap): axis `62` of `bgWork`. -/
def bgEnd : Noun := (slot? 62 bgWork).getD (A 0)
/-- one evaluation of the worklist, 1029 cells: axis `63` of `bgWork`. -/
def bgStep : Noun := (slot? 63 bgWork).getD (A 0)
/-- the trap of the print (`sell !>`), never run, more than 10^6 cells (it holds the print's trap): axis `28605` of `bgEnd`. -/
def bgPrTrap : Noun := (slot? 28605 bgEnd).getD (A 0)
/-- the final pass: `res` and the `~(rep by bak.st)`, 374 cells: axis `253` of `bgEnd`. -/
def bgFin : Noun := (slot? 253 bgEnd).getD (A 0)
/-- the battery of the gate `res` of the final pass, 48 cells: axis `493` of `bgFin`. -/
def bgResBat : Noun := (slot? 493 bgFin).getD (A 0)
/-- `~(rep by bak.st)`, 12 cells: axis `506` of `bgFin`. -/
def bgFinDoor : Noun := (slot? 506 bgFin).getD (A 0)
/-- the bunt of the sample of the final gate, 125 cells: axis `260062` of `bgFin`. -/
def bgFinBunt : Noun := (slot? 260062 bgFin).getD (A 0)
/-- the battery of the final gate, 157 cells: axis `1040253` of `bgFin`. -/
def bgFinGB : Noun := (slot? 1040253 bgFin).getD (A 0)
/-- the battery of the mold `[=nomm calls=(set bell) seek=cape]`, 70 cells: axis `442109` of `bgFinBunt`. -/
def bgVarMold : Noun := (slot? 442109 bgFinBunt).getD (A 0)
/-- `(need (dat t))`, 24 cells: axis `6` of `bgFinGB`. -/
def bgFgNeed : Noun := (slot? 6 bgFinGB).getD (A 0)
/-- `(know nomm.d s dat res)`, 18 cells: axis `30` of `bgFinGB`. -/
def bgFgKnow : Noun := (slot? 30 bgFinGB).getD (A 0)
/-- `(~(put by out) v [nomm (silt (turn sites ..)) seek.d])`, 82 cells: axis `254` of `bgFinGB`. -/
def bgFgOut : Noun := (slot? 254 bgFinGB).getD (A 0)
/-- `(~(put ju vars) t v)`, 23 cells: axis `510` of `bgFinGB`. -/
def bgFgVars : Noun := (slot? 510 bgFinGB).getD (A 0)
/-- the battery of the gate `|=(site (res b k))` of the `turn` over the sites, 12 cells: axis `68174085885` of `bgFgOut`. -/
def bgFgTurnGB : Noun := (slot? 68174085885 bgFgOut).getD (A 0)
/-- `(~(del in qs) cur)`, 21 cells: axis `1013` of `bgStep`. -/
def bgDelQs : Noun := (slot? 1013 bgStep).getD (A 0)
/-- `(know nomm:(need (dat cur)) (~(got by bak.st) cur) dat idc)`, 70 cells: axis `8187` of `bgStep`. -/
def bgSites : Noun := (slot? 8187 bgStep).getD (A 0)
/-- the `roll` over the sites, 109 cells: axis `524286` of `bgStep`. -/
def bgNewRoll : Noun := (slot? 524286 bgStep).getD (A 0)
/-- `~(key by new)`, 12 cells: axis `2097150` of `bgStep`. -/
def bgKey : Noun := (slot? 2097150 bgStep).getD (A 0)
/-- `(~(gut by out.st) cur ~)`, 26 cells: axis `8388606` of `bgStep`. -/
def bgPrev : Noun := (slot? 8388606 bgStep).getD (A 0)
/-- `(~(put by out.st) cur new-bells)`, 23 cells: axis `268435445` of `bgStep`. -/
def bgOutPut : Noun := (slot? 268435445 bgStep).getD (A 0)
/-- `(~(uni in prev) new-bells)`, 21 cells: axis `134217726` of `bgStep`. -/
def bgTouched : Noun := (slot? 134217726 bgStep).getD (A 0)
/-- the `roll` over the touched callees, 614 cells: axis `8589934587` of `bgStep`. -/
def bgTouchRoll : Noun := (slot? 8589934587 bgStep).getD (A 0)
/-- the tail: `fresh`, and `work` again, 86 cells: axis `2147483647` of `bgStep`. -/
def bgTail : Noun := (slot? 2147483647 bgStep).getD (A 0)
/-- the battery of the gate of the `roll` over the sites, 81 cells: axis `32509` of `bgNewRoll`. -/
def bgNewGB : Noun := (slot? 32509 bgNewRoll).getD (A 0)
/-- `~(tap in touched)`, 15 cells: axis `506` of `bgTouchRoll`. -/
def bgTap : Noun := (slot? 506 bgTouchRoll).getD (A 0)
/-- the bunt of the sample of the touched gate: `*bell`, `*(list bell)`, `st`, 33 cells: axis `8126` of `bgTouchRoll`. -/
def bgTouchBunt : Noun := (slot? 8126 bgTouchRoll).getD (A 0)
/-- the battery of the gate of the `roll` over the touched callees, 546 cells: axis `32509` of `bgTouchRoll`. -/
def bgTouchGB : Noun := (slot? 32509 bgTouchRoll).getD (A 0)
/-- `(~(gut by inn.st) c ~)`, 26 cells: axis `6` of `bgTouchGB`. -/
def bgTgGut : Noun := (slot? 6 bgTouchGB).getD (A 0)
/-- the new `m`: `cur` dropped or put, 74 cells: axis `245` of `bgTouchGB`. -/
def bgTgUpd : Noun := (slot? 245 bgTouchGB).getD (A 0)
/-- `(~(put by inn.st) c m)`, 23 cells: axis `1013` of `bgTouchGB`. -/
def bgTgInn : Noun := (slot? 1013 bgTouchGB).getD (A 0)
/-- `=? fix.st (jetted c) (~(put in fix.st) c)`, 35 cells: axis `32757` of `bgTouchGB`. -/
def bgTgFix : Noun := (slot? 32757 bgTouchGB).getD (A 0)
/-- the rest of the touched gate: the bake of `c`, against the old one, kept if it changed, 358 cells: axis `4095` of `bgTouchGB`. -/
def bgTgRest : Noun := (slot? 4095 bgTouchGB).getD (A 0)
/-- the bake of `c`, 199 cells: axis `6` of `bgTgRest`. -/
def bgTgBake : Noun := (slot? 6 bgTgRest).getD (A 0)
/-- `(~(get by bak.st) c)`, 21 cells: axis `30` of `bgTgRest`. -/
def bgTgOld : Noun := (slot? 30 bgTgRest).getD (A 0)
/-- the bake against the old one, with `grew.st`, 71 cells: axis `2043` of `bgTgRest`. -/
def bgTgRebake : Noun := (slot? 2043 bgTgRest).getD (A 0)
/-- `(~(put by bak.st) c bake)`, 23 cells: axis `1048573` of `bgTgRest`. -/
def bgTgPut : Noun := (slot? 1048573 bgTgRest).getD (A 0)
/-- `(~(has in fix.st) c)`, 21 cells: axis `222` of `bgTgBake`. -/
def bgTgHasFix : Noun := (slot? 222 bgTgBake).getD (A 0)
/-- `(zing ~(val by m))`, 26 cells: axis `62` of `bgTgBake`. -/
def bgTgKs : Noun := (slot? 62 bgTgBake).getD (A 0)
/-- `(norm-sock less.c)`, 12 cells: axis `510` of `bgTgBake`. -/
def bgTgFloor : Noun := (slot? 510 bgTgBake).getD (A 0)
/-- the `roll` of `purr:so` over `t.ks`, 50 cells: axis `2046` of `bgTgBake`. -/
def bgTgMeet : Noun := (slot? 2046 bgTgBake).getD (A 0)
/-- `(norm-sock (uni-sock less.c meet))`, 28 cells: axis `8190` of `bgTgBake`. -/
def bgTgBoth : Noun := (slot? 8190 bgTgBake).getD (A 0)
/-- `(huge:so less.c both)`, 19 cells: axis `32766` of `bgTgBake`. -/
def bgTgGuard : Noun := (slot? 32766 bgTgBake).getD (A 0)
/-- the bunt of the sample of the meet gate: `*sock`, `i.ks`, 10 cells: axis `8126` of `bgTgMeet`. -/
def bgMeetBunt : Noun := (slot? 8126 bgTgMeet).getD (A 0)
/-- the battery of the gate `|=([k=sock acc=_i.ks] (purr:so k acc))`, 19 cells: axis `32509` of `bgTgMeet`. -/
def bgMeetGB : Noun := (slot? 32509 bgTgMeet).getD (A 0)
/-- `(skip changed ~(has in qs))`, 28 cells: axis `126` of `bgTail`. -/
def bgFresh : Noun := (slot? 126 bgTail).getD (A 0)
/-- `(weld rest fresh)`, 14 cells: axis `4093` of `bgTail`. -/
def bgWeld : Noun := (slot? 4093 bgTail).getD (A 0)
/-- `(~(gas in qs) fresh)`, 21 cells: axis `16381` of `bgTail`. -/
def bgGas : Noun := (slot? 16381 bgTail).getD (A 0)
/-- the battery of `+norm-sock`, 124 cells: axis `109` of `nmArm`. -/
def nmBat : Noun := (slot? 109 nmArm).getD (A 0)
/-- the battery of `+uni-sock`, 191 cells: axis `109` of `usArm`. -/
def usBat : Noun := (slot? 109 usArm).getD (A 0)
/-- the battery of `+know`, 2085 cells: axis `109` of `kwArm`. -/
def kwBat : Noun := (slot? 109 kwArm).getD (A 0)
/-- the battery of the trap of `+know` (its `loop`), 2042 cells: axis `4093` of `kwBat`. -/
def kwTrap : Noun := (slot? 4093 kwBat).getD (A 0)
/-- the case `[^ *]` of `+know`, 161 cells: axis `254` of `kwTrap`. -/
def kwCons : Noun := (slot? 254 kwTrap).getD (A 0)
/-- the case `[%0 *]` of `+know`, 112 cells: axis `2046` of `kwTrap`. -/
def kwN0 : Noun := (slot? 2046 kwTrap).getD (A 0)
/-- the case `[%1 *]` of `+know`, 9 cells: axis `16382` of `kwTrap`. -/
def kwN1 : Noun := (slot? 16382 kwTrap).getD (A 0)
/-- the case `[%2 *]` of `+know`, 192 cells: axis `131070` of `kwTrap`. -/
def kwN2 : Noun := (slot? 131070 kwTrap).getD (A 0)
/-- in the case `[%2 *]`, the product of a call with a value `e`: from the cache `par`, or by `+sock-of` and `+spring-of`: axis `8589934559` of `kwN2`. -/
def kwN2Val : Noun := (slot? 8589934559 kwN2).getD (A 0)
/-- the case `[%3 *]` of `+know`, 106 cells: axis `1048574` of `kwTrap`. -/
def kwN3 : Noun := (slot? 1048574 kwTrap).getD (A 0)
/-- the case `[%4 *]` of `+know`, 117 cells: axis `8388606` of `kwTrap`. -/
def kwN4 : Noun := (slot? 8388606 kwTrap).getD (A 0)
/-- the case `[%5 *]` of `+know`, 185 cells: axis `67108862` of `kwTrap`. -/
def kwN5 : Noun := (slot? 67108862 kwTrap).getD (A 0)
/-- the case `[%6 *]` of `+know`, 201 cells: axis `536870910` of `kwTrap`. -/
def kwN6 : Noun := (slot? 536870910 kwTrap).getD (A 0)
/-- the case `[%7 *]` of `+know`, 115 cells: axis `4294967294` of `kwTrap`. -/
def kwN7 : Noun := (slot? 4294967294 kwTrap).getD (A 0)
/-- the case `[%10 *]` of `+know`, 199 cells: axis `34359738366` of `kwTrap`. -/
def kwN10 : Noun := (slot? 34359738366 kwTrap).getD (A 0)
/-- the case `[%11 *]` of `+know`, 307 cells: axis `274877906942` of `kwTrap`. -/
def kwN11 : Noun := (slot? 274877906942 kwTrap).getD (A 0)
/-- the case `[%12 *]` of `+know`, 68 cells: axis `2199023255550` of `kwTrap`. -/
def kwN12 : Noun := (slot? 2199023255550 kwTrap).getD (A 0)
/-- the case `[%mean *]` of `+know`, 110 cells: axis `2199023255551` of `kwTrap`. -/
def kwMean : Noun := (slot? 2199023255551 kwTrap).getD (A 0)
/-- the case `[%11 @ *]` of `+know`: a static hint, 126 cells: axis `14` of `kwN11`. -/
def kwN11s : Noun := (slot? 14 kwN11).getD (A 0)
/-- the case `[%11 ^ *]` of `+know`: a dynamic hint, 171 cells: axis `15` of `kwN11`. -/
def kwN11d : Noun := (slot? 15 kwN11).getD (A 0)
/-- the test `?=(hint-free p.nomm)` of a static hint, 52 cells: axis `65498` of `kwN11s`. -/
def kwHfS : Noun := (slot? 65498 kwN11s).getD (A 0)
/-- the test `?=(hint-free p.p.nomm)` of a dynamic hint, 52 cells: axis `16777178` of `kwN11d`. -/
def kwHfD : Noun := (slot? 16777178 kwN11d).getD (A 0)
/-- the end of the case `[%0 *]`, with `prod` pushed: the read of a fully known part is a literal, 50 cells: axis `63` of `kwN0`. -/
def kwN0Fold : Noun := (slot? 63 kwN0).getD (A 0)
/-- the case `[%6 *]` when the condition is not known: both branches and `+double-int`, 78 cells: axis `4095` of `kwN6`. -/
def kwN6Gen : Noun := (slot? 4095 kwN6).getD (A 0)
/-- the `lit=(unit)` of the case `[%10 *]`: the edit of two literals, by `+mole`, 69 cells: axis `524286` of `kwN10`. -/
def kwN10Lit : Noun := (slot? 524286 kwN10).getD (A 0)
/-- the end of the case `[%10 *]`, with `lit` pushed, 74 cells: axis `524287` of `kwN10`. -/
def kwN10Rest : Noun := (slot? 524287 kwN10).getD (A 0)
/-- the `(mole |.(..))` of the case `[%10 *]`: `+mole` of layer 4 slammed on the trap, 31 cells: axis `14` of `kwN10Lit`. -/
def kwN10Mole : Noun := (slot? 14 kwN10Lit).getD (A 0)
/-- the battery of the trap `|.(.*([don rec] [%10 [ax %0 2] %0 3]))` of the `+mole`, 14 cells: axis `4061` of `kwN10Mole`. -/
def kwMoleTrap : Noun := (slot? 4061 kwN10Mole).getD (A 0)
/-- the battery of the trap of `+val:by`, 27 cells: axis `61` of `bvArm`. -/
def bvLoop : Noun := (slot? 61 bvArm).getD (A 0)
/-- the battery of the builder of `+map`, 100 cells: axis `29` of `mapArm`. -/
def mapBuilder : Noun := (slot? 29 mapArm).getD (A 0)
/-- the battery of the mold `(map key value)`, 94 cells: axis `29` of `mapBuilder`. -/
def mapMold : Noun := (slot? 29 mapBuilder).getD (A 0)
/-- the battery of the builder of `+tree`, 89 cells: axis `29` of `treeArm`. -/
def treeBuilder : Noun := (slot? 29 treeArm).getD (A 0)
/-- the battery of the mold `(tree node)`, 83 cells: axis `29` of `treeBuilder`. -/
def treeMold : Noun := (slot? 29 treeBuilder).getD (A 0)
/-- the battery of the builder of `+pair`, 38 cells: axis `29` of `pairArm`. -/
def pairBuilder : Noun := (slot? 29 pairArm).getD (A 0)
/-- the battery of the mold `(pair p q)`, 30 cells: axis `29` of `pairBuilder`. -/
def pairMold : Noun := (slot? 29 pairBuilder).getD (A 0)

theorem bgArm_eq : bgArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (C (C (A 0) (A 15)) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0)))) (C (C (C (A 0) (A 15)) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0)))) (A 0))))) (C (C (A 1) bgBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x68706172672d656b6162) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem nmArm_eq : nmArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 1) nmBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6b636f732d6d726f6e) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem usArm_eq : usArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 1) (A 0)) (C (A 1) (A 0)))) (C (C (A 1) usBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x6b636f732d696e75) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem kwArm_eq : kwArm = (C (A 7) (C (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (C (C (A 1) (A 0)) (C (C (C (A 0) (A 15)) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0)))) (C (C (C (A 0) (A 15)) (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0))) (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 0)))))) (A 0)))))) (C (C (A 1) kwBat) (C (A 0) (A 1))))) (C (A 11) (C (C (A 0x74736166) (C (A 1) (C (A 0x776f6e6b) (C (C (A 0) (A 4095)) (A 0))))) (C (A 0) (A 1)))))) := by kernel_rfl
theorem bvArm_eq : bvArm = (C (A 8) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 1) bvLoop) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))) := by kernel_rfl
theorem mapArm_eq : mapArm = (C (A 8) (C (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1))))) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1)))))) (C (C (A 1) mapBuilder) (C (A 0) (A 1))))) := by kernel_rfl
theorem treeArm_eq : treeArm = (C (A 8) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1))))) (C (C (A 1) treeBuilder) (C (A 0) (A 1))))) := by kernel_rfl
theorem pairArm_eq : pairArm = (C (A 8) (C (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1))))) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 8) (C (C (A 0) (A 6)) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6))))))) (C (A 0) (A 1)))))) (C (C (A 1) pairBuilder) (C (A 0) (A 1))))) := by kernel_rfl
theorem bgBat_eq : bgBat = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0)))) (C (C (A 1) bgPickBat) (C (A 0) (A 1))))) (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0)))) (C (C (A 1) bgIdcBat) (C (A 0) (A 1))))) (C (A 8) (C (C (A 1) (A 1)) (C (A 8) (C (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (C (A 7) (C (C (A 10) (C (C (A 4) bgBak0) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 10) bgFix0) (C (A 0) (A 1)))) (C (A 8) (C (C (C (A 0) (A 252)) (C (A 1) (A 0))) (C (A 8) (C (C (C (A 0) (A 508)) (C (A 1) (C (A 0) (A 0)))) (C (A 8) (C (C (A 1) bgWork) (C (A 9) (C (A 2) (C (A 0) (A 1)))))))))))))))))))))))) := by kernel_rfl
theorem bgPickBat_eq : bgPickBat = (C (A 6) (C bgPkFit (C (C (A 8) (C bgPkDoor (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (A 0))) (C (C (A 1) bgPkGB) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))) (C (A 1) (A 0))))) := by kernel_rfl
theorem bgIdcBat_eq : bgIdcBat = (C (A 0) (A 12)) := by kernel_rfl
theorem bgBak0_eq : bgBak0 = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 508)) (C (A 0) (A 1016)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFix0_eq : bgFix0 = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 26))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgWork_eq : bgWork = (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C bgEnd bgStep))))) := by kernel_rfl
theorem bgPkFit_eq : bgPkFit = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 127)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgPkDoor_eq : bgPkDoor = (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 383) (C (A 10) (C (C (A 6) bgPkGet) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgPkGB_eq : bgPkGB = (C (A 6) (C bgPgFit (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 13)))) (C (C (C (A 1) (A 0)) (C (A 0) (A 12))) (C (A 6) (C bgPgMore (C (C (C (A 1) (A 0)) (C (A 0) (A 12))) (C (A 0) (A 13)))))))) (C (A 0) (A 13))))) := by kernel_rfl
theorem bgPkGet_eq : bgPkGet = (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0x1ffff)))) (C (A 9) (C (A 46) (C (A 10) (C (C (A 6) (C (A 0) (A 503))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem bgPgFit_eq : bgPgFit = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 0) (A 125)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgPgMore_eq : bgPgMore = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 118)) (C (A 0) (A 56)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgStep_eq : bgStep = (C (A 8) (C (C (A 0) (A 28)) (C (A 8) (C (C (A 0) (A 61)) (C (A 7) (C (C (A 10) (C (C (A 30) bgDelQs) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) bgSites)) (C (A 7) (C (C (A 10) (C (C (A 16319) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 10) (C (C (A 8158) (C (A 4) (C (A 0) (A 8158)))) (C (A 0) (A 1)))) (C (A 8) (C bgNewRoll (C (A 8) (C bgKey (C (A 8) (C bgPrev (C (A 7) (C (C (A 10) (C (C (A 16374) bgOutPut) (C (A 0) (A 1)))) (C (A 8) (C bgTouched (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) bgTouchRoll)) bgTail)))))))))))))))))))))))))))))) := by kernel_rfl
theorem bgFin_eq : bgFin = (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0)))) (C (C (A 1) bgResBat) (C (A 0) (A 1))))) (C (A 7) (C (C (A 8) (C bgFinDoor (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C bgFinBunt (C (C (A 1) bgFinGB) (C (A 0) (A 1)))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 2)) (C (A 0) (A 6))))))))) := by kernel_rfl
theorem bgResBat_eq : bgResBat = (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 1020))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 0) (A 57))) (C (A 0) (A 5))))))) := by kernel_rfl
theorem bgFinDoor_eq : bgFinDoor = (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 767) (C (A 10) (C (C (A 6) (C (A 0) (A 252))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFinBunt_eq : bgFinBunt = (C (C (C (A 7) (C (C (A 9) (C (A 766) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 7) (C (C (A 9) (C (A 23) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 0) (A 1))))))) (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 12198) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 766) (C (A 0) (A 4095)))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (A 0) (A 0)) (C (A 0) (A 1)))) (C (C (A 1) bgVarMold) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 0) (A 16375)) (C (A 0) (A 4031))))) := by kernel_rfl
theorem bgFinGB_eq : bgFinGB = (C (A 8) (C bgFgNeed (C (A 8) (C bgFgKnow (C (A 8) (C (C (C (A 0) (A 121)) (C (A 0) (A 241))) (C bgFgOut (C bgFgVars (C (A 0) (A 27)))))))))) := by kernel_rfl
theorem bgVarMold_eq : bgVarMold = (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 46) (C (A 0) (A 4095)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 6098) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 766) (C (A 0) (A 4095))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 9) (C (A 22) (C (A 0) (A 0x3fff)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem bgFgNeed_eq : bgFgNeed = (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 0x7ffa)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFgKnow_eq : bgFgKnow = (C (A 8) (C (C (A 9) (C (A 43774) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (C (A 0) (A 121)) (C (C (A 0) (A 0x1fffa)) (C (C (A 0) (A 62)) (C (A 0) (A 247))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFgOut_eq : bgFgOut = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 506))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 12)) (C (C (A 8) (C (C (A 9) (C (A 767) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 0xbef7e) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0)))) (C (C (A 1) bgFgTurnGB) (C (A 0) (A 1))))))))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 478)))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFgVars_eq : bgFgVars = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 760) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 4) (C (A 10) (C (C (A 6) (C (A 0) (A 1014))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 504)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFgTurnGB_eq : bgFgTurnGB = (C (A 8) (C (C (A 0) (A 510)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgDelQs_eq : bgDelQs = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 94) (C (A 10) (C (C (A 6) (C (A 0) (A 62))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgSites_eq : bgSites = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 43774) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 1502) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 16378)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 6)))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 508))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (C (A 0) (A 32762)) (C (C (A 0) (A 1022)) (C (A 0) (A 16319))))))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 10)) (C (A 0) (A 11))))) := by kernel_rfl
theorem bgNewRoll_eq : bgNewRoll = (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (C (C (C (A 1) (A 0)) (C (A 0) (A 0))) (C (A 1) (A 0))) (A 0))) (C (C (A 1) bgNewGB) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgKey_eq : bgKey = (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 188) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgPrev_eq : bgPrev = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 0x3ff6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgOutPut_eq : bgOutPut = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 0x7ff6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 254)) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTouched_eq : bgTouched = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0xfffffff)))) (C (A 9) (C (A 174) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTouchRoll_eq : bgTouchRoll = (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x1fffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C bgTap (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C bgTouchBunt (C (C (A 1) bgTouchGB) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTail_eq : bgTail = (C (A 7) (C (C (A 10) (C (C (A 8190) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C bgFresh (C (A 9) (C (A 2) (C (A 10) (C (C (A 14) bgWeld) (C (A 10) (C (C (A 6) bgGas) (C (A 0) (A 1023)))))))))))))) := by kernel_rfl
theorem bgNewGB_eq : bgNewGB = (C (A 8) (C (C (A 8) (C (C (A 0) (A 8190)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 0) (A 57)))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 0) (A 25)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 56)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 29))))))) := by kernel_rfl
theorem bgTap_eq : bgTap = (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x1fffffff)))) (C (A 9) (C (A 186) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) := by kernel_rfl
theorem bgTouchBunt_eq : bgTouchBunt = (C (C (A 7) (C (C (A 9) (C (A 766) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (C (A 7) (C (C (A 8) (C (C (A 9) (C (A 1407) (C (A 0) (A 0x3fffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 766) (C (A 0) (A 0x3ffff))))))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 4094)))) := by kernel_rfl
theorem bgTouchGB_eq : bgTouchGB = (C (A 8) (C bgTgGut (C (A 7) (C (C (A 10) (C (C (A 2) bgTgUpd) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 958) bgTgInn) (C (A 0) (A 1)))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 28)) (C (A 0) (A 0x1ffffc)))) (C (C (C (A 0) (A 58)) (C (A 0) (A 59))) (C (A 7) (C (C (A 10) (C (C (A 238) bgTgFix) (C (A 0) (A 1)))) bgTgRest))))))))))) := by kernel_rfl
theorem bgTgGut_eq : bgTgGut = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 958))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgUpd_eq : bgTgUpd = (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffffffff)))) (C (A 9) (C (A 190) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 8190))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8190)) (C (A 0) (A 13)))) (C (A 0) (A 2))))))))))))) := by kernel_rfl
theorem bgTgInn_eq : bgTgInn = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 1982))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgFix_eq : bgTgFix = (C (A 6) (C (C (A 8) (C (C (A 0) (A 0x7ffff6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 84) (C (A 10) (C (C (A 6) (C (A 0) (A 494))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) (C (A 0) (A 238))))) := by kernel_rfl
theorem bgTgRest_eq : bgTgRest = (C (A 8) (C bgTgBake (C (A 8) (C bgTgOld (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) bgTgRebake)) (C (A 7) (C (C (A 10) (C (C (A 0x7efe) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (C (A 1) (A 0)) (C (A 0) (A 2))) (C (A 0) (A 6)))) (C (C (C (A 0) (A 506)) (C (A 0) (A 507))) (C (C (C (A 0) (A 252)) (C (A 0) (A 506))) (C (A 10) (C (C (A 2) bgTgPut) (C (A 0) (A 507)))))))))))))))))))) := by kernel_rfl
theorem bgTgBake_eq : bgTgBake = (C (A 6) (C (C (A 6) (C (C (A 0) (A 0xfffe)) (C (C (A 1) (A 0)) (C (A 6) (C bgTgHasFix (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 0) (A 56)) (C (A 8) (C bgTgKs (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C bgTgFloor (C (A 8) (C bgTgMeet (C (A 8) (C bgTgBoth (C (A 6) (C bgTgGuard (C (C (A 0) (A 2)) (C (A 8) (C (C (A 9) (C (A 3054) (C (A 0) (A 0x7fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1016))) (C (A 0) (A 2))))))))))))))))))))))) := by kernel_rfl
theorem bgTgOld_eq : bgTgOld = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1ffffffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 502))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 124))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgRebake_eq : bgTgRebake = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (C (A 0) (A 6)) (C (A 0) (A 16126))) (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 13)))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 6)) (C (A 0) (A 16126))) (C (C (A 8) (C (C (A 9) (C (A 3054) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 43) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 0) (A 13)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) (C (A 4) (C (A 0) (A 16126)))))))))) := by kernel_rfl
theorem bgTgPut_eq : bgTgPut = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x7ffffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 2038))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 508)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgHasFix_eq : bgTgHasFix = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 494))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 60))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgKs_eq : bgTgKs = (C (A 8) (C (C (A 9) (C (A 0x17defa) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0xffffffff)))) (C (A 9) (C (A 702) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgFloor_eq : bgTgFloor = (C (A 8) (C (C (A 9) (C (A 3054) (C (A 0) (A 0x1fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 248))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgMeet_eq : bgTgMeet = (C (A 8) (C (C (A 9) (C (A 0x2fbdfc) (C (A 0) (A 0x1ffffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C bgMeetBunt (C (C (A 1) bgMeetGB) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgBoth_eq : bgTgBoth = (C (A 8) (C (C (A 9) (C (A 3054) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 375) (C (A 0) (A 0x3fffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 504)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgTgGuard_eq : bgTgGuard = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 84) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1016)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgMeetBunt_eq : bgMeetBunt = (C (C (A 7) (C (C (A 9) (C (A 23) (C (A 0) (A 0xffffff)))) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 0) (A 4))) := by kernel_rfl
theorem bgMeetGB_eq : bgMeetGB = (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 43) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 29)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgFresh_eq : bgFresh = (C (A 8) (C (C (A 9) (C (A 0xbef7f5f) (C (A 0) (A 0x3fffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x3fffffff)))) (C (A 9) (C (A 381) (C (A 10) (C (C (A 6) (C (A 0) (A 4094))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgWeld_eq : bgWeld = (C (A 8) (C (C (A 9) (C (A 0xbef7f4) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 1022)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem bgGas_eq : bgGas = (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 0x7fffffff)))) (C (A 9) (C (A 187) (C (A 10) (C (C (A 6) (C (A 0) (A 8190))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem nmBat_eq : nmBat = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 0) (A 6)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 1) (C (A 1) (A 0))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 12)))) (C (C (A 0) (A 6)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 24)) (C (A 0) (A 26)))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 57)) (C (A 0) (A 59)))) (C (A 0) (A 3)))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 12)))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (C (A 1) (A 0))) (C (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 0) (A 12)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))))) (C (C (A 0) (A 13)) (C (A 0) (A 5))))))) (C (A 0) (A 0)))))))))))))))))))) := by kernel_rfl
theorem usBat_eq : usBat = (C (A 6) (C (C (A 5) (C (C (A 0) (A 12)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 12)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0x64696f76)) (C (A 0) (A 13)))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 56))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 12)) (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 31)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 24)))) (C (C (A 0) (A 13)) (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 26)))) (C (C (A 0) (A 12)) (C (A 11) (C (C (A 0x6f6d656d) (C (A 1) (A 0))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 170) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 686) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 31)))) (C (A 9) (C (A 94) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 0) (A 1)))))))))) (C (A 0) (A 2))))))))))))))))))))))))))))))) := by kernel_rfl
theorem kwBat_eq : kwBat = (C (A 8) (C (C (C (A 1) (A 0)) (C (A 0) (A 111))) (C (A 8) (C (C (C (A 0) (A 58)) (C (A 1) (A 1))) (C (A 8) (C (C (A 1) (A 0)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 1) kwTrap) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 0) (A 1)))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 0) (A 4)) (C (C (A 0) (A 124)) (C (A 0) (A 125)))))))))))))))))))))) := by kernel_rfl
theorem kwTrap_eq : kwTrap = (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 3) (C (A 0) (A 504))) (C (A 1) (A 1))))) (C kwCons (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN0 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN1 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 2)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN2 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 3)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN3 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 4)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN4 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 5)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN5 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 6)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN6 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 7)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN7 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 10)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN10 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 11)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN11 (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 12)) (C (A 0) (A 504)))) (C (A 1) (A 1))))) (C kwN12 kwMean)))))))))))))))))))))))))))))))))))))))) := by kernel_rfl
theorem kwCons_eq : kwCons = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 504))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1017))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 8)))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (C (A 0) (A 25)) (C (A 0) (A 9))) (C (C (C (A 1) (A 1)) (C (A 0) (A 2))) (C (C (C (A 1) (A 0)) (C (A 0) (A 2))) (C (A 1) (A 0)))))) (C (C (A 8) (C (C (C (A 0) (A 12)) (C (A 0) (A 4))) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 2044)))) (C (C (A 0) (A 2044)) (C (A 0) (A 2))))))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 2047)))) (C (A 9) (C (A 170) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 26)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 86) (C (A 0) (A 2047)))) (C (A 9) (C (A 86) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 59)) (C (A 0) (A 27)))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 126))))))))))))))))))) := by kernel_rfl
theorem kwN0_eq : kwN0 = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 505)))) (C (C (C (C (A 0) (A 252)) (C (A 1) (C (A 0x64696f76) (A 0)))) (C (A 0) (A 30))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 505)))) (C (C (A 0) (A 14)) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 511)))) (C (A 9) (C (A 342) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 1017)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 86) (C (A 0) (A 511)))) (C (A 9) (C (A 87) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 61)) (C (A 0) (A 1017)))) (C (A 0) (A 2)))))))))))) kwN0Fold))))) := by kernel_rfl
theorem kwN1_eq : kwN1 = (C (C (C (A 0) (A 252)) (C (C (C (A 1) (A 0)) (C (A 0) (A 505))) (C (A 1) (A 0)))) (C (A 0) (A 30))) := by kernel_rfl
theorem kwN2_eq : kwN2 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1010))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4070))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 8167)))) (C (C (C (C (C (A 1) (A 2)) (C (C (A 0) (A 12)) (C (C (A 0) (A 4)) (C (A 1) (A 0))))) (C (A 7) (C (C (A 0) (A 7)) (C (A 1) (C (C (A 1) (A 0)) (A 0)))))) (C (A 0) (A 126))) (C (A 8) (C (C (A 0) (A 26)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 8182)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 0x1ff9e))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 0x7fe7f))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 7) (C (C (A 0) (A 31)) (C (A 1) (C (C (A 1) (A 0)) (A 0))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 0) (A 5)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))))) (C (A 0) (A 14)))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 4)) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 86) (C (A 0) (A 16383)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 13)) (C (A 0) (A 507)))) (C (A 0) (A 2)))))))))))))) (C (A 0) (A 1021))) kwN2Val))))) (C (A 7) (C (C (A 10) (C (C (A 2045) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 0) (A 65518)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x7ff9e)) (C (A 0) (A 30)))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 4092) (C (C (C (A 0) (A 0x7ff9e)) (C (A 0) (A 30))) (C (A 0) (A 4092)))) (C (A 0) (A 1)))) (C (C (C (C (A 1) (A 2)) (C (C (A 0) (A 252)) (C (C (A 0) (A 124)) (C (C (A 1) (A 0)) (C (C (A 0) (A 2)) (C (C (A 0) (A 0xfff3e)) (C (C (A 0) (A 30)) (C (A 0) (A 0x1ffe7f))))))))) (C (A 0) (A 6))) (C (A 0) (A 2046)))))))))))))))))))))))))))))))))))))) := by kernel_rfl
theorem kwN2Val_eq : kwN2Val = (C (A 8) (C (C (A 0) (A 0xffcff)) (C (A 8) (C (C (C (A 0) (A 2)) (C (C (A 0) (A 14)) (C (A 0) (A 251)))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 12217) (C (A 0) (A 0x1ffffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x3ffffff)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 16381))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 380) (C (A 0) (A 32767)))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 254)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))))))))) (C (A 0) (A 2)))))) (C (A 8) (C (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 2)) (C (A 9) (C (A 20) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 86) (C (A 0) (A 0x3ffff)))) (C (A 9) (C (A 23) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 2)) (C (A 9) (C (A 170) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 126))) (C (A 0) (A 2)))))))))) (C (A 0) (A 8187)))) (C (A 0) (A 2))))))))) (C (C (A 0) (A 2)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 0x1fffffff)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 0x1fffd))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 126)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))))) (C (C (A 0) (A 5)) (C (A 0) (A 16381)))))))))))))) := by kernel_rfl
theorem kwN3_eq : kwN3 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 505))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 1023)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 52))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 3) (C (A 0) (A 21))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 2))) (C (C (C (A 1) (A 0)) (C (A 0) (A 2))) (C (A 1) (A 0)))) (C (A 0) (A 126))))) (C (C (C (C (A 1) (A 3)) (C (A 0) (A 4))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (C (A 1) (A 0)) (A 0)))))) (C (A 0) (A 62)))))))))))))) := by kernel_rfl
theorem kwN4_eq : kwN4 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 505))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 1023)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 52))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 21))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 4) (C (A 0) (A 21))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 2))) (C (C (C (A 1) (A 0)) (C (A 0) (A 2))) (C (A 1) (A 0)))) (C (A 0) (A 126))))) (C (C (C (C (A 1) (A 4)) (C (A 0) (A 4))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (C (A 1) (A 0)) (A 0)))))) (C (A 0) (A 62)))))))))))))) := by kernel_rfl
theorem kwN5_eq : kwN5 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1010))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2035))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 6) (C (C (A 3) (C (A 0) (A 26))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 2047)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 116))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 2047)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 52))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 53)) (C (A 0) (A 21)))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 2))) (C (C (C (A 1) (A 0)) (C (A 0) (A 2))) (C (A 1) (A 0)))) (C (A 0) (A 254))))) (C (C (C (C (A 1) (A 5)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (A 7) (C (C (A 0) (A 7)) (C (A 1) (C (C (A 1) (A 0)) (A 0)))))) (C (A 0) (A 126)))))))))))))))))))))) := by kernel_rfl
theorem kwN6_eq : kwN6 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1010))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 6) (C (C (A 3) (C (A 0) (A 10))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 1023)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 52))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 21)))) (C (C (A 1) (A 0)) (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 21))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 21)))) (C (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4070))) (C (A 0) (A 3)))))) (C (A 11) (C (C (A 0x73736f74) (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 21))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4071))) (C (A 0) (A 3))))))))))) kwN6Gen))))))))))) := by kernel_rfl
theorem kwN7_eq : kwN7 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1010))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2035))) (C (A 10) (C (C (A 14) (C (A 0) (A 5))) (C (A 0) (A 3)))))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 8)))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (C (A 0) (A 4)) (C (C (C (A 1) (A 0)) (C (A 0) (A 9))) (C (A 1) (A 0)))) (C (A 0) (A 126))) (C (C (C (C (A 1) (A 7)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (A 0) (A 5))) (C (A 0) (A 126)))))))))))))))))))))) := by kernel_rfl
theorem kwN10_eq : kwN10 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2021))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2035))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C kwN10Lit kwN10Rest)))))))))))))))))) := by kernel_rfl
theorem kwN11_eq : kwN11 = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 1010))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C kwN11s kwN11d))) := by kernel_rfl
theorem kwN12_eq : kwN12 = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1010))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2035))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 12)) (C (C (A 0) (A 12)) (C (A 0) (A 4)))) (C (A 7) (C (C (A 0) (A 7)) (C (A 1) (C (C (A 1) (A 0)) (A 0)))))) (C (A 0) (A 126))))))))))))))))))) := by kernel_rfl
theorem kwMean_eq : kwMean = (C (A 11) (C (C (A 0x73736f74) (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 5) (C (C (A 1) (A 0x6e61656d)) (C (A 0) (A 504)))) (C (A 1) (A 1)))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 1010))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 0) (A 10)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 8174)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 0x3fe6)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 10) (C (C (A 508) (C (C (C (A 0) (A 0x3fe6)) (C (A 0) (A 6))) (C (A 0) (A 508)))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 0x7fce))) (C (A 0) (A 15)))))))) (C (A 7) (C (C (A 10) (C (C (A 510) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 0x6e61656d)) (C (C (A 0) (A 60)) (C (C (A 0) (A 6)) (C (C (A 0) (A 4)) (C (C (A 0) (A 0x1ff9e)) (C (A 0) (A 0x1ff9f))))))) (C (A 0) (A 5))) (C (A 0) (A 510))))))))))))))))))))))))))) := by kernel_rfl
theorem kwN11s_eq : kwN11s = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2022))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 6) (C kwHfS (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 8)))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (C (A 0) (A 4)) (C (C (C (A 1) (A 0)) (C (A 0) (A 9))) (C (A 1) (A 0)))) (C (A 0) (A 62))) (C (C (C (C (A 1) (A 11)) (C (C (A 0) (A 2034)) (C (C (A 0) (A 4)) (C (A 0) (A 4071))))) (C (A 0) (A 5))) (C (A 0) (A 62)))))))))))))) := by kernel_rfl
theorem kwN11d_eq : kwN11d = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 2021))) (C (A 0) (A 1)))))))) (C (A 7) (C (C (A 10) (C (C (A 62) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4070))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 6) (C kwHfD (C (C (A 6) (C (C (A 8) (C (C (A 9) (C (A 0x5576) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 8)))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (C (A 0) (A 4)) (C (C (C (A 1) (A 0)) (C (A 0) (A 9))) (C (A 1) (A 0)))) (C (A 0) (A 126))) (C (C (C (C (A 1) (A 11)) (C (C (C (A 0) (A 8164)) (C (A 0) (A 12))) (C (C (A 0) (A 4)) (C (A 0) (A 8167))))) (C (A 0) (A 5))) (C (A 0) (A 126)))))))))))))))))))))) := by kernel_rfl
theorem kwN0Fold_eq : kwN0Fold = (C (A 6) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 42) (C (A 0) (A 1023)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 24))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (C (C (C (A 1) (A 1)) (C (A 0) (A 9))) (C (C (A 0) (A 4)) (C (A 1) (A 0)))) (C (A 0) (A 62))) (C (C (C (A 0) (A 508)) (C (A 0) (A 2))) (C (A 0) (A 62)))))) := by kernel_rfl
theorem kwN6Gen_eq : kwN6Gen = (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 4070))) (C (A 0) (A 3)))))))) (C (A 7) (C (C (A 10) (C (C (A 126) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 252) (C (A 0) (A 8167))) (C (A 0) (A 7)))))))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (C (A 1) (A 6)) (C (C (A 0) (A 28)) (C (C (A 0) (A 12)) (C (A 0) (A 4))))) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 29)) (C (A 0) (A 13)))) (C (A 0) (A 2))))))))) (C (A 0) (A 254))))))))))))))))))) := by kernel_rfl
theorem kwN10Lit_eq : kwN10Lit = (C (A 6) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 12))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 24)))) (C (A 1) (A 1))))) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 4))) (C (C (A 5) (C (C (A 1) (A 1)) (C (A 0) (A 8)))) (C (A 1) (A 1))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C kwN10Mole (C (A 1) (A 0))))) := by kernel_rfl
theorem kwN10Rest_eq : kwN10Rest = (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (C (C (C (A 1) (A 10)) (C (C (C (A 0) (A 0x3fe4)) (C (A 0) (A 28))) (C (A 0) (A 12)))) (C (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 11) (C (A 0) (A 4095)))) (C (A 9) (C (A 22) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (C (A 0) (A 0x7fe4)) (C (A 0) (A 122))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 9) (C (A 86) (C (A 0) (A 4095)))) (C (A 9) (C (A 4) (C (A 0) (A 1)))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 59)) (C (C (A 0) (A 0x7fe4)) (C (A 0) (A 123))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 254))) (C (C (C (C (A 1) (A 1)) (C (A 0) (A 5))) (C (C (C (A 1) (A 0)) (C (A 0) (A 5))) (C (A 1) (A 0)))) (C (A 0) (A 254)))))) := by kernel_rfl
theorem kwN10Mole_eq : kwN10Mole = (C (A 8) (C (C (A 9) (C (A 2811) (C (A 0) (A 0x7ffff)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) kwMoleTrap) (C (A 0) (A 1)))))) (C (A 0) (A 2)))))))) := by kernel_rfl
theorem kwMoleTrap_eq : kwMoleTrap = (C (A 2) (C (C (C (A 0) (A 57)) (C (A 0) (A 25))) (C (C (A 1) (A 10)) (C (C (C (A 0) (A 0x3fe4)) (C (A 1) (C (A 0) (A 2)))) (C (A 1) (C (A 0) (A 3))))))) := by kernel_rfl
theorem bvLoop_eq : bvLoop = (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 30)))) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 123))) (C (A 10) (C (C (A 6) (C (C (A 0) (A 121)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 30) (C (A 0) (A 122))) (C (A 0) (A 1)))))))) (C (A 0) (A 1))))))))))) := by kernel_rfl
theorem mapBuilder_eq : mapBuilder = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) mapMold) (C (A 0) (A 1))))) := by kernel_rfl
theorem mapMold_eq : mapMold = (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1404) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 348) (C (A 0) (A 15)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 29)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 127)))) (C (A 9) (C (A 3060) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 1))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 2)) (C (A 0) (A 0))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem treeBuilder_eq : treeBuilder = (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) treeMold) (C (A 0) (A 1))))) := by kernel_rfl
theorem treeMold_eq : treeMold = (C (A 8) (C (C (A 6) (C (C (A 3) (C (A 0) (A 6))) (C (C (C (A 8) (C (C (A 0) (A 30)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1404) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 7) (C (C (A 0) (A 7)) (C (A 8) (C (C (A 9) (C (A 1404) (C (A 0) (A 7)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 59))) (C (A 0) (A 2)))))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 1) (A 0)) (C (A 0) (A 0)))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
theorem pairBuilder_eq : pairBuilder = (C (A 8) (C (C (C (A 0) (A 50)) (C (A 0) (A 54))) (C (C (A 1) pairMold) (C (A 0) (A 1))))) := by kernel_rfl
theorem pairMold_eq : pairMold = (C (A 8) (C (C (C (A 8) (C (C (A 0) (A 60)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 61)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2))))))))) (C (A 8) (C (C (A 5) (C (C (A 0) (A 14)) (C (A 0) (A 2)))) (C (A 0) (A 6)))))) := by kernel_rfl
/-- The two tests `?=(hint-free ..)` of `+know` ask for the tags of `hint-free`, whatever their order in the
pill (the tag is at axis 2034 of the subject in the static case, at 8164 in the dynamic one). -/
theorem kwHfS_tags : hfSame 2034 kwHfS = true := by kernel_rfl
theorem kwHfD_tags : hfSame 8164 kwHfD = true := by kernel_rfl
theorem bgEnd_eq : bgEnd = psF 131070 0 bgPrTrap bgFin := by kernel_rfl
theorem ana_bgArm : slot? armtab.«s8/bake-graph».cax ana = some bgArm := by kernel_rfl
theorem ana_nmArm : slot? armtab.«s8/norm-sock».cax ana = some nmArm := by kernel_rfl
theorem ana_usArm : slot? armtab.«s8/uni-sock».cax ana = some usArm := by kernel_rfl
theorem ana_kwArm : slot? armtab.«s8/know».cax ana = some kwArm := by kernel_rfl
theorem layer2_mapArm : slot? armtab.«s15/map».cax layer2 = some mapArm := by kernel_rfl
theorem layer1_treeArm : slot? armtab.«s16/tree».cax layer1 = some treeArm := by kernel_rfl
theorem layer1_pairArm : slot? armtab.«s16/pair».cax layer1 = some pairArm := by kernel_rfl
-- END gen bakecut

end AnaR
end Compiler
end Formalization
