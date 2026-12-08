import checks.Ska.RawInvRegCheck
import lemmas.Glue.SoftHintBr

/-!
# The weaker bracket `TrimBrE`, EXECUTED (track SH1, 2026-12-09, TEST ONLY; README Gaps SH1)

On the 1,076 raw straights of `RawInvRegCheck` (the registered corpus): `∃ K, TrimBrE E bl K`
(`Glue/SoftHintBr.lean`) through the twin of `∃ K, TrimBr` (`RawInvRegCheck.trimBrB`) on the bodies
read by `eraseOp E`, which is the definition of `TrimBrE`, at two `E`:

* the keys `+trim-trace-hints` keeps (`keptW` at the `topo` of `bbTopo` and its `+rev-cfg`; the walk's
  counts are closures, so on the straights of at most 130 blocks of the 12 and all of at most 60 here,
  all 1,076 in `tools/hoon/softhintbr.py`);
* `softMeanE`: every `%defer` key and the `%clue %mean` keys of a register that is a parameter or a jump
  argument (the frames of `+soft-emit`'s deferred `%mean`).

And INSIDE the model's `+optimize` (`OptRingCheck.run`, the passes `ReadsCheck.P0`): the same passes
with a trim pass that returns nothing unless, at its call, `TrimBrE` holds at the kept keys and at
`softMeanE` and every `softMeanE` key of an op is kept (`trimChk`); the run returns, and equals the
plain run, on the straights of the 12 with at most 130 blocks and on every straight of at most 60.
-/

namespace Formalization
namespace SkaModel
namespace SoftHintBrCheck

open Nock Compiler Opt Glue RawInvRegCheck

/-- `∃ K, TrimBrE E` on a block list: `trimBrB` of the bodies read by `eraseOp E`. -/
def trimBrEB (E : TKey → Bool) (l : List (Nat × Blob)) : Bool :=
  trimBrB (mkBlk (l.map fun p => (p.1, { p.2 with body := p.2.body.map (eraseOp E) })))

/-- The frames of `+soft-emit`'s deferred `%mean`: every `%defer` key, a `%clue %mean` key of a parameter
or of a jump argument. -/
def softMeanE (l : List (Nat × Blob)) (k : TKey) : Bool :=
  match k with
  | TKey.defer .. => true
  | TKey.clue n r => n == Tag.mean &&
      l.any fun p => p.2.par.contains r || (getJmps p.2.fin).any fun j => j.args.contains (some r)
  | _ => false

def toLM (l : List (Nat × Blob)) : LM Blob := ⟨l⟩

/-- The block list of a list map, without the shadowed entries. -/
def listOf (m : LM Blob) : List (Nat × Blob) :=
  (MapKeys.keys m).filterMap fun k => (HoonMap.get m k).map fun b => (k, b)

/-- Every key of `E` that an op holds is kept. -/
def subKept (E kept : TKey → Bool) (l : List (Nat × Blob)) : Bool :=
  l.all fun p => p.2.body.all fun op =>
    match traceKey op with
    | some (_, k) => !E k || kept k
    | none => true

/-- The test at a call of the trim pass. -/
def chk (bl : LM Blob) (topo : List Nat) (rev : LM (List Nat)) : Bool :=
  let l := listOf bl
  let kept := keptW bl topo rev
  trimBrEB kept l && trimBrEB (softMeanE l) l && subKept (softMeanE l) kept l

/-- The trim pass that returns nothing where the test fails. -/
def trimChk (bl : LM Blob) (topo : List Nat) (rev : LM (List Nat)) : Option (LM Blob) :=
  if chk bl topo rev then trimTraceHints bl topo rev else none

def P1 : Passes LM := ⟨ReadsCheck.P0.alias, trimChk, ReadsCheck.P0.switch⟩

def runChk (nargs : Nat) (l : List (Nat × Blob)) : Option (List (Nat × Blob)) :=
  (optimizeF 200 P1 (⟨NeedOrd.this, nargs, ⟨l⟩⟩ : Straight LM)).map fun s => OptRingCheck.norm s.blocks

/-- At the raw straight: (TrimBr, TrimBrE at `softMeanE`), array twins only. -/
def rawMean (c : Case) : Bool × Bool :=
  (trimBrB (mkBlk c.blks), trimBrEB (softMeanE c.blks) c.blks)

/-- At the raw straight, with the walk of the pass (whose counts are closures: small straights only):
(TrimBrE at the kept keys, every `softMeanE` key kept). -/
def rawKept (c : Case) : Bool × Bool :=
  let m := toLM c.blks
  match bbTopo 200 m with
  | none => (false, false)
  | some topo =>
    let kept := keptW m topo (revCfg m topo)
    (trimBrEB kept c.blks, subKept (softMeanE c.blks) kept c.blks)

def tallyMean (cs : List Case) : Nat × Nat × Nat :=
  let rs := cs.map rawMean
  (cs.length, (rs.filter (·.1)).length, (rs.filter (·.2)).length)

def tallyKept (cs : List Case) : Nat × Nat × Nat :=
  let rs := cs.map rawKept
  (cs.length, (rs.filter (·.1)).length, (rs.filter (·.2)).length)

-- `TrimBrE` at `softMeanE`: on the 12 of FINDING 1 (where `TrimBr` fails) and on every raw straight
#guard tallyMean (fails 8) == (12, 0, 12)
#guard tallyMean data == (1076, 1064, 1076)

-- `TrimBrE` at the kept keys, and every `softMeanE` key kept: the 12 with at most 130 blocks, all of at most 60
-- (all 1,076 in `tools/hoon/softhintbr.py`)
#guard ((fails 8).filter fun c => c.blks.length ≤ 130).map (fun c => (c.idx, rawKept c)) ==
  [(268, (true, true)), (328, (true, true)), (550, (true, true)), (800, (true, true)), (984, (true, true))]
#guard tallyKept (data.filter fun c => c.blks.length ≤ 60) == (901, 901, 901)

-- inside the model's `+optimize`: at every call of the trim pass the test holds, and the run is the plain one
#guard ((fails 8).filter fun c => c.blks.length ≤ 130).map (fun c => (c.idx, runChk c.nargs c.blks == OptRingCheck.run c.nargs c.blks, (runChk c.nargs c.blks).isSome)) ==
  [(268, true, true), (328, true, true), (550, true, true), (800, true, true), (984, true, true)]
#guard (let small := data.filter fun c => c.blks.length ≤ 60
  (small.length, (small.filter fun c => (runChk c.nargs c.blks).isSome && runChk c.nargs c.blks == OptRingCheck.run c.nargs c.blks).length)) == (901, 901)

end SoftHintBrCheck
end SkaModel
end Formalization
