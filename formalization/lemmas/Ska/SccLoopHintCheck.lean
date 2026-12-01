import lemmas.Ska.SccLoopSoftTryCheck
import lemmas.Ska.SccLoopHintData
import lemmas.Ska.SofModel
import lemmas.Ska.CompRingRunH
import lemmas.Ska.CompEnvCongr

/-! # The soft model `finishLFCS2` at HINTED n-ary members, against the real compiler (track I8)

Finding F3 (track I7): the n-ary reference models had no hint case, so they were `none` at an SCC
member whose `+inlined` nomm holds a hint, where the compiler returns a straight.  Since track I8
`runLCS2` has the hint cases of `+run` (`tools/gen/runlch.py`, the text of `runLCHR` at `mono`
`|`).  Here: the 21 `%done` compiles of the 7 cases of `HINT` (`tools/hoon/sccreal.py OUT --hint`,
dump `tools/hoon/scchintdump.txt`, data `SccLoopHintData.lean` by the MANIFEST row `hintdata`):

* `hs1`, `hs2`: `!:` (a `%spot` at every node, a dynamic hint with a constant clue; one loop, and
  a two-member SCC);
* `hm1`: `~|  %boom` (`%mean` with a constant clue: a `%11`, not deferred);
* `hm2`: `~_` of a constant trap (the nomm `%mean`, `+mean-konst` gives its product: `%hcp` / `%hce`);
* `hy1`: a scry (`%12`);
* `hm3`: `~_` of a trap that reads the sample (the nomm `%mean` with NO constant);
* `ho1`: under `!:` a gate that calls another gate once, no loop (one-bell SCCs, no self call).

`+sound` is `soundFar` at depth 3 on the dumped code table (`sndT`), the purity that `+mean-konst`
reads is the table's.  The model gives the compiler's straight (need, `n-args`, every block) at 20
of the 21 compiles.  The one left is the member of `hm3`: the DEFERRED `%mean` (`%hmp` / `%hme`
on the need of the trap's arm, `+soft-new` of kind `%mean`) is not modelled (`none`, as in
`runLCH` at `mono` `|`): the residue of F3, an exact input. -/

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

#eval HintData.recs.map (·.cs)
#guard codeTab.length == HintData.codes.length
-- the hints that `+run` keeps, per compile: 8 / 1 / 1 `%spot`s in `hs1`, 8 / 5 in the two members of
-- `hs2`, a dynamic `%mean` in `hm1`, the nomm `%mean` in `hm2` and `hm3`, a `%12` in `hy1`, 15 `%spot`s
-- in the first compile of `ho1`
#eval (HintData.recs.map fun r => ((decode r).map fun d => hintsOf d.nm).getD [])
-- hints and soft calls meet: the run leaves a soft call at 17 of the compiles (in `hs1` under the
-- `%spot`s, in `hm3` two, one of them the deferred `%mean`)
#eval HintData.recs.map (·.soft.length)
#eval HintData.recs.map meanSoft
-- THE CHECK: the soft model with the hint cases gives the compiler's straight at every compile but
-- the member of `hm3` (index 16: the deferred `%mean`, not modelled: `2`)
#eval HintData.recs.map (finOkH sndT)
-- `+sound` is read: with `+sound` always `|` the blocks of `+past-if` differ at every kept hint, and
-- the trap of the constant `%mean` is not run (`2`)
#eval HintData.recs.map (finOkH fun _ _ => false)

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
#eval HintData.recs.map oneNoSelf
-- the plain run answers at ONE compile only (index 15: no hint and no soft call)
#eval HintData.recs.map plainNone
-- the hinted run with no soft call answers where the compile leaves no soft call: 3, 15, 19
#eval HintData.recs.map hardSome
#eval HintData.recs.map dirNoHint
-- THE WITNESS (index 19, the first compile of `ho1`): a one-bell SCC, no self call, no soft call,
-- `%spot`s in the nomm; the compiler compiles it and the soft model gives its straight (`finOkH`
-- is `0` above), the hinted run answers, the plain run `runLC` of `CompOne` is `none`
#guard (HintData.recs[19]?.map fun r => oneNoSelf r && r.soft.isEmpty && plainNone r && hardSome r &&
  finOkH sndT r == 0 && r.zblocks.length > 0) == some true

end Formalization.SkaModel.SccLoop.HintCheck
