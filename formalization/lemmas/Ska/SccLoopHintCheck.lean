import lemmas.Ska.SccLoopSoftTryCheck
import lemmas.Ska.SccLoopHintData
import lemmas.Ska.SofModel

/-! # The soft model `finishLFCS2` at HINTED n-ary members, against the real compiler (track I8)

Finding F3 (track I7): the n-ary reference models had no hint case, so they were `none` at an SCC
member whose `+inlined` nomm holds a hint, where the compiler returns a straight.  Since track I8
`runLCS2` has the hint cases of `+run` (`tools/gen/runlch.py`, the text of `runLCHR` at `mono`
`|`).  Here: the 19 `%done` compiles of the 6 cases of `HINT` (`tools/hoon/sccreal.py OUT --hint`,
dump `tools/hoon/hintdump.txt`, data `SccLoopHintData.lean` by the MANIFEST row `hintdata`):

* `hs1`, `hs2`: `!:` (a `%spot` at every node, a dynamic hint with a constant clue; one loop, and
  a two-member SCC);
* `hm1`: `~|  %boom` (`%mean` with a constant clue: a `%11`, not deferred);
* `hm2`: `~_` of a constant trap (the nomm `%mean`, `+mean-konst` gives its product: `%hcp` / `%hce`);
* `hy1`: a scry (`%12`);
* `hm3`: `~_` of a trap that reads the sample (the nomm `%mean` with NO constant).

`+sound` is `soundFar` at depth 3 on the dumped code table (`sndT`), the purity that `+mean-konst`
reads is the table's.  The model gives the compiler's straight (need, `n-args`, every block) at 18
of the 19 compiles.  The one left is the member of `hm3`: the DEFERRED `%mean` (`%hmp` / `%hme`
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

#guard HintData.recs.map (·.cs) = ["hs1", "hs1", "hs1", "hs2", "hs2", "hs2", "hm1", "hm1", "hm1", "hm2", "hm2", "hm2",
  "hy1", "hy1", "hy1", "hm3", "hm3", "hm3", "hm3"]
#guard codeTab.length == HintData.codes.length
-- the hints that `+run` keeps, per compile: 8 / 1 / 1 `%spot`s in `hs1`, 8 / 5 in the two members of
-- `hs2`, a dynamic `%mean` in `hm1`, the nomm `%mean` in `hm2` and `hm3`, a `%12` in `hy1`
#guard (HintData.recs.map fun r => ((decode r).map fun d => hintsOf d.nm).getD []) =
  [[8, 0, 0, 0, 0], [1, 0, 0, 0, 0], [1, 0, 0, 0, 0], [8, 0, 0, 0, 0], [5, 0, 0, 0, 0], [0, 0, 0, 0, 0],
   [0, 1, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 1], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 0],
   [0, 0, 0, 0, 0]]
-- hints and soft calls meet: the run leaves a soft call at 15 of the compiles (in `hs1` under the
-- `%spot`s, in `hm3` two, one of them the deferred `%mean`)
#guard HintData.recs.map (·.soft.length) = [1, 1, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 2, 1, 1]
-- THE CHECK: the soft model with the hint cases gives the compiler's straight at every compile but
-- the member of `hm3` (index 16: the deferred `%mean`, not modelled: `2`)
#guard HintData.recs.map (finOkH sndT) = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]
-- `+sound` is read: with `+sound` always `|` the blocks of `+past-if` differ at every kept hint, and
-- the trap of the constant `%mean` is not run (`2`)
#guard HintData.recs.map (finOkH fun _ _ => false) = [5, 5, 5, 5, 5, 0, 5, 0, 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0]

end Formalization.SkaModel.SccLoop.HintCheck
