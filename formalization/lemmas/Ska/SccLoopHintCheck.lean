import lemmas.Ska.SccLoopSoftTryCheck
import lemmas.Ska.SccLoopHintData
import lemmas.Ska.SofModel
import lemmas.Ska.CompRingRunH
import lemmas.Ska.CompEnvCongr
import lemmas.Ska.TabModel
import lemmas.Ska.SoftShape

/-! # The soft model `finishLFCS2` at HINTED n-ary members, against the real compiler (track I8)

Finding F3 (track I7): the n-ary reference models had no hint case, so they were `none` at an SCC
member whose `+inlined` nomm holds a hint, where the compiler returns a straight.  Since track I8
`runLCS2` has the hint cases of `+run` (`tools/gen/runlch.py`, the text of `runLCHR` at `mono`
`|`).  Here: the 47 `%done` compiles of the 14 cases of `HINT` (`tools/hoon/sccreal.py OUT --hint`,
dump `tools/hoon/scchintdump.txt`, data `SccLoopHintData.lean` by the MANIFEST row `hintdata`):

* `hs1`, `hs2`: `!:` (a `%spot` at every node, a dynamic hint with a constant clue; one loop, and
  a two-member SCC);
* `hm1`: `~|  %boom` (`%mean` with a constant clue: a `%11`, not deferred);
* `hm2`: `~_` of a constant trap (the nomm `%mean`, `+mean-konst` gives its product: `%hcp` / `%hce`);
* `hy1`: a scry (`%12`);
* `hm3`: `~_` of a trap that reads the sample (the nomm `%mean` with NO constant);
* `ho1`: under `!:` a gate that calls another gate once, no loop (one-bell SCCs, no self call);
* (track I9) `hm4`, `hm5`, `hm6`: the deferred `%mean` whose trap takes a part of the sample apart
  (the parts come as arguments: the soft entry makes no try); `hm7`, `hm8`: whose trap takes the
  PRODUCT OF A CALL apart (a try: the `%mean` branch of `+soft-emit`, `softEmitMean`);
* (track I9) `ho2`, `ho3`: with no hint a gate that calls a gate around a loop (one-bell SCCs with
  no self call whose nomm holds a direct call).

`+sound` is `soundFar` at depth 3 on the dumped code table (`sndT`), the purity that `+mean-konst`
reads is the table's, the need of the trap's arm (`+callee-need`, read by the deferred `%mean`) the
dumped `nary.cache` entry (`out`).  Since track I9 the DEFERRED `%mean` is in the model (`runLCS2`:
`%hmp` / `%hme` on the need of the trap's arm, `softNew` of kind `%mean` with `aux` where `+sound`
fails; `softEmit`: `softEmitMean`), and the model gives the compiler's straight (need, `n-args`,
every block) at ALL 47 compiles; until then the member of `hm3` (index 16) was `2` (`none`). -/

namespace Formalization.SkaModel.SccLoop.HintCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck

/-- The dumped code table: `[bell nomm pure]`. -/
def codeTab : List (Noun × Nomm × Bool) := HintData.codes.filterMap fun s =>
  match nounOfStr s with
  | Noun.cell k (Noun.cell n p) => (nommOf n).map fun nm => (k, nm, p == A 0)
  | _ => none

def codN (b : Bell) : Option Nomm := (codeTab.find? (·.1 == b.toNoun)).map (·.2.1)

/-- `+sound`: `+sound-far` at depth 3 on the dumped code table. -/
def sndT (n : Nomm) (d : NeedOrd) : Bool := (soundFar codN 3 n d).getD false

/-- The environment of a dumped compile, the purity from the code table where it has the bell
(the trap of a `%mean` is no callee, so the views do not hold it). -/
def envT (r : DoneRec) (d : Dec) : CallEnv :=
  let e := sofOf r (envOf d.mem d.out)
  { e with pure := fun b => match codeTab.find? (·.1 == b.toNoun) with
      | some x => x.2.2
      | none => e.pure b }

/-- `0` agrees; `1` decode, `2` `finishLFCS2` fails, `3` need, `4` `n-args`, `5` blocks. -/
def finOkH (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Nat :=
  match decode r with
  | none => 1
  | some d =>
    match finishLFCS2 (S := LS) (Map := FM) (envT r d) snd tapFM d.nm d.ord d.cape
        (fun ned => bakeNeed ned (Sock.mk d.cape d.data)) with
    | none => 2
    | some st => if st.need.toNoun != nounOfStr r.zneed then 3 else if st.nargs != r.znargs then 4 else
        if blockList st.blocks != blockDump r then 5 else 0

/-- The hints of a nomm that `+run` keeps: `[%spot, other dynamic, static, %mean nomm, %12]`. -/
def hintsOf : Nomm → List Nat
  | Nomm.cons p q => add5 (hintsOf p) (hintsOf q)
  | Nomm.n2 p q _ => add5 (hintsOf p) (hintsOf q)
  | Nomm.n3 p => hintsOf p
  | Nomm.n4 p => hintsOf p
  | Nomm.n5 p q => add5 (hintsOf p) (hintsOf q)
  | Nomm.n6 p q r => add5 (hintsOf p) (add5 (hintsOf q) (hintsOf r))
  | Nomm.n7 p q => add5 (hintsOf p) (hintsOf q)
  | Nomm.n10 _ v q => add5 (hintsOf v) (hintsOf q)
  | Nomm.n11s tag q _ => add5 [0, 0, if hintStatic tag then 1 else 0, 0, 0] (hintsOf q)
  | Nomm.n11d tag h q _ =>
    add5 [if tag = Tag.spot then 1 else 0, if tag ≠ Tag.spot ∧ hintDynamic tag = true then 1 else 0, 0, 0, 0]
      (add5 (hintsOf h) (hintsOf q))
  | Nomm.mean p _ q _ _ => add5 [0, 0, 0, 1, 0] (add5 (hintsOf p) (hintsOf q))
  | Nomm.n12 p q => add5 [0, 0, 0, 0, 1] (add5 (hintsOf p) (hintsOf q))
  | _ => [0, 0, 0, 0, 0]
where add5 (a b : List Nat) : List Nat := List.zipWith (· + ·) a b

/-- The soft entries of kind `%mean` after `+coerce-lazy` (the dump `csoft`): `[entries, those that
make a try]` (a requirement that is not `%none` / `%this`: `+soft-emit` reaches its `%mean` branch). -/
def meanSoft (r : DoneRec) : List Nat :=
  let ms := r.csoft.filterMap fun s => match nounOfStr s with
    | Noun.cell _ (Noun.cell (Noun.atom 1851876717) (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _
        (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ (Noun.cell _ req))))))))))) => some req
    | _ => none
  let rec tn : Nat → Noun → Bool
    | 0, _ => true
    | n + 1, Noun.cell (Noun.cell _ (Noun.cell (Noun.atom t) _)) rest =>
        (t == 1701736302 || t == 1936287860) && tn n rest
    | _ + 1, Noun.cell _ _ => false
    | _ + 1, _ => true
  [ms.length, (ms.filter fun q => !tn 64 q).length]

#guard HintData.recs.map (·.cs) = ["hs1", "hs1", "hs1", "hs2", "hs2", "hs2", "hm1", "hm1", "hm1", "hm2", "hm2",
  "hm2", "hy1", "hy1", "hy1", "hm3", "hm3", "hm3", "hm3", "ho1", "ho1", "hm4", "hm4", "hm4", "hm4", "hm5", "hm5",
  "hm5", "hm5", "hm6", "hm6", "hm6", "hm6", "ho2", "ho2", "ho2", "ho3", "ho3", "ho3", "hm7", "hm7", "hm7", "hm7",
  "hm8", "hm8", "hm8", "hm8"]
#guard codeTab.length == HintData.codes.length
-- the hints that `+run` keeps, per compile: 8 / 1 / 1 `%spot`s in `hs1`, 8 / 5 in the two members of
-- `hs2`, a dynamic `%mean` in `hm1`, the nomm `%mean` in `hm2` and `hm3`, a `%12` in `hy1`, 15 `%spot`s
-- in the first compile of `ho1`
#guard (HintData.recs.map fun r => ((decode r).map fun d => hintsOf d.nm).getD []) = [[8, 0, 0, 0, 0], [1, 0, 0, 0,
  0], [1, 0, 0, 0, 0], [8, 0, 0, 0, 0], [5, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0,
  0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [15, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0,
  0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0,
  0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0,
  0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0]]
-- hints and soft calls meet: the run leaves a soft call at 17 of the compiles (in `hs1` under the
-- `%spot`s, in `hm3` two, one of them the deferred `%mean`)
#guard HintData.recs.map (·.soft.length) = [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1, 0, 1, 0, 2, 1,
  1, 0, 2, 1, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 2, 1, 1, 0, 2, 1, 1]
-- the soft entries of kind `%mean` after `+coerce-lazy`, and those that make a try: one entry at the
-- member of `hm3` to `hm8`; in `hm7`, `hm8` (indices 40, 44) it makes a try, so `finOkH = 0` there
-- compares the `%mean` branch of `+soft-emit` (`softEmitMean`) with the compiler's blocks (the pill
-- link of that branch is `tm_mean`, track I10; until then the proved gate `FinGateS2` asked that no
-- `%mean` entry makes a try, which holds at the other four only)
#guard HintData.recs.map meanSoft = [[0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0],
  [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [1, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [1, 0], [0, 0],
  [0, 0], [0, 0], [1, 0], [0, 0], [0, 0], [0, 0], [1, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0], [0, 0],
  [0, 0], [0, 0], [1, 1], [0, 0], [0, 0], [0, 0], [1, 1], [0, 0], [0, 0]]
-- THE CHECK: the soft model with the hint cases gives the compiler's straight at EVERY compile (track
-- I9: the member of `hm3`, index 16, the deferred `%mean`, was `2`)
#guard HintData.recs.map (finOkH sndT) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
-- `+sound` is read: with `+sound` always `|` the blocks of `+past-if` differ at every kept hint (and
-- the push of every `%mean` is soft)
#guard HintData.recs.map (finOkH fun _ _ => false) = [5, 5, 5, 5, 5, 0, 5, 0, 0, 5, 0, 0, 0, 0, 0, 0, 5, 0, 0, 5, 0,
  0, 5, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 5, 0, 0]

/-! ## The plain n-ary run `runLC` at a hinted one-bell callee (a question of the glue track)

`Compiler.OneCalleeA` (`CompSccOfOneAny.lean`, the only disjunct of `CalleeHSDSw` at a callee alone
in its SCC with no self call) asks `CompOne`: the plain run `runLC` on the callee's nomm, and
`finishLFC`.  `runLC` has no hint case (the hint cases went into the SOFT run `runLCS2` only), so it
is `none` at every compile of the corpus whose nomm holds a kept hint, among them the two one-bell
SCCs of `hs1` with no self call that the compiler compiles on the way (indices 1 and 2: the gate and
the trap around the loop, a `%spot` each). -/

/-- One member, and the nomm does not call it. -/
def oneNoSelf (r : DoneRec) : Bool :=
  match decode r with
  | none => false
  | some d => d.mem.length == 1 && !(callInfos d.nm).any fun i => d.mem.any fun m => m.bell == i.1.toNoun

/-- One member that the nomm does not call, a direct call in the nomm, and no hint that `+run`
keeps: what `SixOk` (of `OneCalleeA`) excludes without any hint. -/
def dirNoHint (r : DoneRec) : Bool :=
  match decode r with
  | none => false
  | some d => oneNoSelf r && !(callInfos d.nm).isEmpty && (hintsOf d.nm).all (· == 0)

/-- The plain run `runLC` (of `CompOne`) fails. -/
def plainNone (r : DoneRec) : Bool :=
  match decode r with
  | none => false
  | some d => (runLC (S := LS) (Map := FM) (envT r d) Option.none d.nm CGoalL.done [] gen0).isNone

/-- The hinted run through rings at `mono` `|` (`runLCHR env snd false`, no soft call) answers. -/
def hardSome (r : DoneRec) : Bool :=
  match decode r with
  | none => false
  | some d => (runLCHR (S := LS) (Map := FM) (envT r d) sndT false Option.none d.nm CGoalL.done [] gen0).isSome

-- one-bell SCCs with no self call: 13 of the 21 compiles
#guard HintData.recs.map oneNoSelf = [false, true, true, false, false, true, false, true, true, false, true, true,
  false, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true,
  false, true, true, false, true, true, false, true, true, true, false, true, true, true, false, true, true]
-- the plain run answers where the compile has no kept hint and no soft call
#guard HintData.recs.map plainNone = [true, true, true, true, true, true, true, true, true, true, true, true, true,
  true, true, false, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true,
  true, true, false, false, false, false, false, false, false, true, true, true, false, true, true, true]
-- the hinted run with no soft call answers where the compile leaves no soft call
#guard HintData.recs.map hardSome = [false, false, false, true, false, false, false, false, false, false, false,
  false, false, false, false, true, false, false, false, true, false, true, false, false, false, true, false, false,
  false, true, false, false, false, true, true, true, true, true, true, true, false, false, false, true, false,
  false, false]
-- one-bell SCCs with no self call whose nomm holds a direct call and NO kept hint (what `SixOk` of
-- `OneCalleeA` excludes): the compiler compiles them and the soft model gives the straight
#guard HintData.recs.map dirNoHint = [false, false, false, false, false, true, false, true, true, false, true, true,
  false, true, true, false, false, true, true, false, true, false, false, true, true, false, false, true, true,
  false, false, true, true, false, true, true, false, true, true, false, false, true, true, false, false, true,
  true]
-- THE WITNESS (index 19, the first compile of `ho1`): a one-bell SCC, no self call, no soft call,
-- `%spot`s in the nomm; the compiler compiles it and the soft model gives its straight (`finOkH`
-- is `0` above), the hinted run answers, the plain run `runLC` of `CompOne` is `none`
#guard (HintData.recs[19]?.map fun r => oneNoSelf r && r.soft.isEmpty && plainNone r && hardSome r &&
  finOkH sndT r == 0 && r.zblocks.length > 0) == some true

/-! ## The conjuncts of `Compiler.OneCalleeS`, one by one (track I11, a debt of I10)

`OneCalleeS` (`Compiler/CompSccOfSoft.lean`, a disjunct of the gate record's `table`) asks, of a
callee alone in its SCC with no self call, the model's facts of its compile one by one, not only the
straight of `finishLFCS2` (`finOkH` above).  Here each is compared with what the compiler computed
at the same compile (the dump's `laz`, `o`, `ord`, `ned-final`, `sur`, `soft.gen` after the run), at
all 47 compiles, 33 of them of a one-bell SCC with no self call (`oneNoSelf`; with a hint: indices 1,
2, 19; with a soft call: 1, 2, 5, 7, 8, ..).  What only the compiler can say (the `sccs` entry, the
cache after the run and after the compile, the code entry) is the Hoon test `sccreal.py OUT --hint
--one`, output `tools/hoon/onecallee.txt`.

FINDING (I11): the conjunct "the `code` entry of the bell holds the nomm `nm`" was FALSE at 14 of the
33 one-bell compiles: `nm` is the nomm `+inlined` returns (`OneRunS` says so), and `+inlined` puts a
small one-bell callee in (`[%2 p q info]` becomes `[%7 p m]`, line 3352), so `nm` is not the `nomm`
of `code.long-ska` there (`inCode` below; on the compiler `=(nomm nomm:(~(got by code.long-ska) b))`
is `|`, column 3 of `onecallee.txt`).  The conjunct was not used by any proof and is removed from
`OneCalleeS`. -/

/-- Per compile: the run `runLCS2` answers; its `laz` and `o` are the compiler's; `shapeCol` (fuel
64) of its `laz` is the compiler's `+shape-collapse`; no argument is left; `needOrdAllocRegs` gives
the compiler's `ned-final`; `+sure-of` gives the compiler's raw `sur`; the soft map after the run is
the compiler's `soft.gen`. -/
def oneConj (r : DoneRec) : List Bool :=
  match decode r with
  | none => []
  | some d =>
    match runLCS2 (S := LS) (Map := FM) (envT r d) sndT Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | none => [false]
    | some (nex, g1) =>
      [true, lazyN nex.laz == lazyN d.laz, nex.th.there == r.o, shapeCol 64 nex.laz d.cape == some d.ord,
       nex.th.args.isEmpty, ((needOrdAllocRegs d.ord g1.g).map (·.1)) == some d.nedF,
       sureOfS (needToOrd nex.laz.sure.ned) nex.laz.sure.lok d.cape == some d.sur, softList g1.soft == softDump r]

/-- The nomm of the compile (what `+inlined` returned) is the nomm of some entry of the code table. -/
def inCode (r : DoneRec) : Bool :=
  match decode r with
  | none => false
  | some d => codeTab.any fun x => x.2.1.toNoun == d.nm.toNoun

#guard (HintData.recs.filter oneNoSelf).length = 33
-- every conjunct of the model's side, at every compile
#guard HintData.recs.all fun r => oneConj r == [true, true, true, true, true, true, true, true]
-- the need the callers read (`env.need b = some st.need`): the dumped views of the outside callees
-- (`out`, the keys of `nary.cache`) are read by `envT`, and `finOkH = 0` above compares `st.need`
-- with the need of the compiler's straight; that `nary.cache` and `sure.cache` hold them after the
-- case is columns 6 and 7 of `onecallee.txt`
-- THE FINDING: at 14 of the 33 one-bell compiles the nomm of `+inlined` is in no code entry
#guard (HintData.recs.zipIdx.filter fun (r, _) => oneNoSelf r && !inCode r).map (·.2) =
  [1, 7, 10, 13, 17, 23, 27, 31, 34, 35, 37, 38, 41, 45]
#guard (HintData.recs.filter fun r => !oneNoSelf r).all inCode

/-! ## The static facts of the direct calls of a one-bell callee (track K25)

`Compiler.oneRunS_of_calls` (`Compiler/CompSccOfSoftCall.lean`) gives `OneRunS` at a one-bell callee
whose nomm holds a direct call from static facts of each call `[%2 p q [~ c key]]` of the nomm
(`OneCallOk`, `SofAtTest .. false`, under hints too, at the `sup` its run gets).  Here they are evaluated on
the dump at every direct call of the 47 compiles, the environment `envT` as above (its `sof` is
the COMPILER's: true at the callees of the dumped soft entries): the callee has a code entry
(`CodePure`); its flag in the views is the entry's (`envb.cod c = some (envb.pure c)`); it has no
ring (so `RinAt`'s "no hot driver" asks nothing); it is not a member of the SCC in progress (what
`ht c < ht b` says on a table whose heights are constant on SCCs); its need is known (`K c`, and
the `nary.cache` entry `D c` stands for); **`SofIsTest`**: with no key, the compiler's `sof` at the
callee IS the model's test `sofTest` with `+sound-far` at depth 3 on the dumped code table, the
flags and the sure needs of the views; `sof` is `|` (no soft event); the call has no memo key.
What the dump cannot say: that the views are the caller's (`envb.need c = env.need c`, the views
ARE the cache's entries), and the table's `D` and `ht`. -/

/-- The direct calls of a nomm, under hints too, each with the `sup` its run gets (the recursion of
`Compiler.HintAll`): `(sup, p, q, callee, key)`. -/
def dirCallsL : Option Nomm → Nomm → List (Option Nomm × Nomm × Nomm × Bell × Option Noun)
  | ms, Nomm.cons p q => dirCallsL ms p ++ dirCallsL ms q
  | ms, Nomm.n2 p q Option.none => dirCallsL ms p ++ dirCallsL ms q
  | ms, Nomm.n2 p q (some (b, k)) => (ms, p, q, b, k) :: (dirCallsL ms p ++ dirCallsL ms q)
  | ms, Nomm.n3 p => dirCallsL ms p
  | ms, Nomm.n4 p => dirCallsL ms p
  | ms, Nomm.n5 p q => dirCallsL ms p ++ dirCallsL ms q
  | ms, Nomm.n6 p q r => dirCallsL ms p ++ dirCallsL ms q ++ dirCallsL ms r
  | ms, Nomm.n7 p q => dirCallsL ms p ++ dirCallsL (some p) q
  | ms, Nomm.n10 _ v q => dirCallsL ms v ++ dirCallsL ms q
  | ms, Nomm.n11s _ q _ => dirCallsL ms q
  | ms, Nomm.n11d _ h q _ => dirCallsL ms h ++ dirCallsL ms q
  | ms, Nomm.n12 p q => dirCallsL ms p ++ dirCallsL ms q
  | ms, Nomm.mean p _ q _ _ => dirCallsL ms p ++ dirCallsL ms q
  | _, _ => []

/-- Per direct call of the compile's nomm: `[code entry, flag, no ring, not a member, need known,
SofIsTest, sof is |, no memo key, less.callee is not %void, the call is [%2 [%0 1] [%1 f] ..],
the callee is not pure]`
(the last two since track K28: what the soft tail call of the class `SoftChainOk2` asks), and
(track K30) `the callee is not pure` (what the class asks of a soft call under another goal than
`%done`: such a call is never dropped). -/
def callConj (r : DoneRec) : List (List Bool) :=
  match decode r with
  | none => []
  | some d =>
    let e := envT r d
    (dirCallsL Option.none d.nm).map fun (ms, p, q, c, k) =>
      [ (codeTab.find? (·.1 == c.toNoun)).isSome,
        e.cod c == some (e.pure c),
        (e.ring c).isNone,
        !(d.mem.any (·.bell == c.toNoun)),
        (e.need c).isSome,
        match k, e.need c with
        | Option.none, some nb => e.sof (made p ms) p q c nb == sofTest sndT e.cod e.sure (made p ms) p q c nb
        | _, _ => true,
        match k, e.need c with
        | Option.none, some nb => !(e.sof (made p ms) p q c nb)
        | _, _ => true,
        k.isNone,
        c.less != Sock.void,
        match p, q with
        | Nomm.n0 1, Nomm.n1 _ => true
        | _, _ => false,
        !(e.pure c) ]

-- the direct calls: 40 at the 47 compiles, one at most per compile
#guard HintData.recs.map (fun r => (callConj r).length) = [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0,
  1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]
-- the one-bell compiles with a direct call and no soft event (K20's census): four
#guard (HintData.recs.zipIdx.filter fun (r, _) => oneNoSelf r && r.soft.isEmpty && !(callConj r).isEmpty).map (·.2)
  = [34, 35, 37, 38]
-- THE CHECK: there every static fact of `oneRunS_of_calls` holds at the direct call
#guard (HintData.recs.filter fun r => oneNoSelf r && r.soft.isEmpty).all fun r =>
  (callConj r).all (·.take 8 == [true, true, true, true, true, true, true, true])
-- at EVERY direct call of the corpus (soft calls and calls of a member too): the code entry, the flag,
-- no ring, the need, no key, and the compiler's `sof` is the model's test (`true` at the 33 soft
-- calls: the test is read both ways)
#guard HintData.recs.all fun r => (callConj r).all fun l =>
  l.take 3 == [true, true, true] && (l.drop 4).take 2 == [true, true] && (l.drop 7).take 2 == [true, true]
#guard ((HintData.recs.map callConj).flatten.filter fun l => (l.drop 6).take 1 == [false]).length = 33
-- the callee is outside the SCC at every one-bell compile, a member at the 14 loop compiles
#guard HintData.recs.all fun r => (callConj r).all fun l => (l.drop 3).take 1 == [oneNoSelf r]

/-! ## The static facts of the soft call of a one-bell callee of the soft class (track K28)

`Compiler.oneRunS_of_soft` (`Compiler/CompSccOfSoftCall.lean`) gives `OneRunS` at a one-bell callee
whose nomm has the SHAPE of the class `SoftChainOk2 .. true ..` (`softShape true`,
`Ska/SoftShape.lean`: the very function the theorem takes; track K30: `softForm true true` with the
kept `%11` cell tags, the function `Compiler.softChainOk2_of_shape` takes) from static facts of its soft call
`[%2 [%0 1] [%1 f] [~ c ~]]`, the soft twin of the facts above (K26's 5.2).  Here they are evaluated
on the dump, at the same environment `envT` (its `sof` is the COMPILER's), with `callConj`: the
callee has a code entry and its flag is the entry's (`CodePure`), it has no ring, it is outside the
SCC in progress, its need is known, `SofIsTest` (the compiler's `sof` is the model's test), `sof`
is `&`, there is no memo key, `less.c` is not `%void` (`+need-soft` does not crash), and the call
is the tail form.  What the dump cannot say is said by the Hoon run `tools/hoon/softcall.py`
(K26): the need and the sure need the call reads are the cache's after the case (`envb` reads what
`env` reads), at all 20. -/

/-- A one-bell compile with a soft event whose nomm has the shape of the soft class (track K30:
with the kept `%11` cell tags, `softForm true`). -/
def softCls (r : DoneRec) : Bool :=
  match decode r with
  | none => false
  | some d => oneNoSelf r && !r.soft.isEmpty && softForm true true d.nm

-- the one-bell compiles with a soft event: 22; of the shape of the class: 22 of 22 (`softclass.txt`,
-- here by the function `softForm` itself; track K30: the gate and the trap of `hs1`, 1 and 2, hold
-- the soft call beneath a kept `%spot`)
#guard (HintData.recs.filter fun r => oneNoSelf r && !r.soft.isEmpty).length = 22
#guard (HintData.recs.zipIdx.filter fun (r, _) => softCls r).map (·.2) =
  [1, 2, 5, 7, 8, 10, 11, 13, 14, 17, 18, 20, 23, 24, 27, 28, 31, 32, 41, 42, 45, 46]
#guard (HintData.recs.zipIdx.filter fun (r, _) => oneNoSelf r && !r.soft.isEmpty && !softCls r).map (·.2) = []
-- without the kept clause (`softShape`, K28's shape, the premise of `oneRunS_of_soft`): the 20
#guard (HintData.recs.zipIdx.filter fun (r, _) =>
    softCls r && ((decode r).map fun d => softShape true d.nm) == some true).map (·.2) =
  [5, 7, 8, 10, 11, 13, 14, 17, 18, 20, 23, 24, 27, 28, 31, 32, 41, 42, 45, 46]
-- THE CHECK: each of the 22 has ONE direct call, the soft call, and every static fact of
-- `oneRunS_of_soft` holds at it (the seventh column, "`sof` is `|`", is false: `sof` is `&`), and
-- the callee is NOT pure (the last column: what `softChainOk2_of_shape` asks at `kp = true`, `hK`)
#guard (HintData.recs.filter softCls).all fun r =>
  callConj r == [[true, true, true, true, true, true, false, true, true, true, true]]
-- the flag is read by `%6` alone since track K38 (until then also by the call: none of the 22 passed
-- at `false`): none of the 22 holds a `%6`, so each is of the shape under any goal too
#guard (HintData.recs.filter softCls).all fun r => ((decode r).map fun d => softForm true false d.nm) == some true
-- `less.callee` is not `%void` at every direct call of the corpus
#guard HintData.recs.all fun r => (callConj r).all fun l => (l.drop 8).take 1 == [true]

end Formalization.SkaModel.SccLoop.HintCheck
