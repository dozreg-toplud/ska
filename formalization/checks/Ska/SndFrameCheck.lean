import checks.Sweep
import checks.Ska.SoftAgreeCheck

/-! # `SndFrame` (LEDGER 10.2 rows 9 and 10), EXECUTED on the models (track X1, 2026-12-04)

`SndFrame Ar inl` (`Glue/LeafStable.lean`): after a `+ska-poke`, the finishers that read `+sound`
give the same code with `+sound` of the NEW table as with `+sound` of the old one, on the nomm of
an OLD bell, at every environment:
* `mono` (row 9): the hinted whole-subject model `finishLUCH env snd nm` on the table's hinted nomm;
* `nary` (row 10): the n-ary soft model `finishLFCS2 env snd .. nm ord cape bake pes` on the nomm
  `+inlined` gives, at every shape and finish.
Nothing is proved here.  Both sides are EVALUATED on the tables of the 31 runs of several pokes of
`tabdump.py` (`TabModelSeqData.lean`): for every two consecutive tables `ks`, `ks'` of a run (121
steps) and every key of `ks` (778 old keys, 60 of them hinted), `+sound` is `sndT ks'` on one side
and `sndT ks` on the other (`+sound-far` at depth 3 on the table's nomms), at seven environments:
the compiler's at the old table (`envK ks`), the compiler's at the new table, and five that are
NOT the compiler's (every callee need `[%this ~]`, a pair, a `%both` over a pair with every sure
need `[%this ~]`, the test `sof` constant true, `sof` constant false with a need of depth 2); for
`nary` at two finishes (none, and the pessimized finish at the key's entry or `[%this ~]`), the
shape the compiler's `ord`, the nomm the compiler's `inl.cache` entry.

RESULT: no difference.  `nary`: 10,892 comparisons, both sides answer and give the SAME straight
at 7,156, neither answers at 3,736 (track L2: before the author's patch of `+coerce-lazy` 7,138 and
3,754: 18 comparisons where neither side answered now answer on both sides, with the same
straight; the patched `sure-loop` reads a part from `.up` where it crashed).  `mono`: 420 comparisons, the same straight at 413, neither
answers at 7.

LIVENESS: with `+sound` constant false on the old side, 572 `nary` comparisons (and 6,584 the same) and 371 `mono`
comparisons FAIL (the blocks differ, or one side does not answer): the runs do read `+sound`. -/

namespace Formalization.SkaModel.SccLoop.SndFrameCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck

/-- The n-ary soft model at a key, with `+sound` of the table `ksS`. -/
def naryAt (snd : Nomm → NeedOrd → Bool) (env : CallEnv) (k : Key) (ord : NeedOrd)
    (pes : Option (Bell × NeedOrd)) : Option (Straight FM) :=
  match k.bell.less with
  | Sock.mk cape data =>
    finishLFCS2 (S := LS) (Map := FM) env snd tapFM k.inl ord cape (fun n => bakeNeed n (Sock.mk cape data)) pes
  | Sock.void => none

def monoAt (snd : Nomm → NeedOrd → Bool) (env : CallEnv) (k : Key) : Option (Straight FM) :=
  finishLUCH (S := LS) (Map := FM) env snd k.nm

def P2 : NeedOrd := NeedOrd.pair NeedOrd.this NeedOrd.this
def B2 : NeedOrd := NeedOrd.both NeedOrd.this NeedOrd.this

/-- The environments a key is tried at: the compiler's at the old table, at the new table, and four
that are not the compiler's (every callee need `this`, a pair, a `%both` of a pair; `sof` constant). -/
def envs (ks ks' : List Key) (k : Key) : List CallEnv :=
  let e := envK ks true k.bell
  [e, envK ks' true k.bell,
   { e with need := fun c => (e.need c).map fun _ => NeedOrd.this },
   { e with need := fun c => (e.need c).map fun _ => P2 },
   { e with need := fun c => (e.need c).map fun _ => NeedOrd.both P2 NeedOrd.this, sure := fun _ => NeedOrd.this },
   { e with sof := fun _ _ _ _ _ => true },
   { e with sof := fun _ _ _ _ _ => false, need := fun c => (e.need c).map fun _ => NeedOrd.pair P2 B2 }]

def pess (k : Key) : List (Option (Bell × NeedOrd)) :=
  [none, some (k.bell, (k.pes.getD NeedOrd.this))]

/-- Codes of `cmp` at every (environment, finish) of an old key: the new table's `+sound` against `snd`. -/
def naryKey (ks ks' : List Key) (snd : Nomm → NeedOrd → Bool) (k : Key) : List Nat :=
  (envs ks ks' k).flatMap fun e => (pess k).map fun p => cmp (naryAt (sndT ks') e k k.ord p) (naryAt snd e k k.ord p)

def monoKey (ks ks' : List Key) (snd : Nomm → NeedOrd → Bool) (k : Key) : List Nat :=
  (envs ks ks' k).map fun e => cmp (monoAt (sndT ks') e k) (monoAt snd e k)

/-- The consecutive tables of a run. -/
def steps (p : CaseRec × List Nat) : List (List Key × List Key) :=
  (p.2.zip p.2.tail).filterMap fun (n, n') =>
    match decCase (cutCase p.1 n), decCase (cutCase p.1 n') with
    | some ks, some ks' => some (ks, ks')
    | _, _ => none

def allSteps : List (List Key × List Key) := seqs.flatMap steps

#guard allSteps.length = 121
#guard (allSteps.map fun s => s.1.length).sum = 778
#guard (allSteps.map fun s => (s.1.filter fun k => !k.nm.noHint).length).sum = 60
-- THE CHECK, row 10 (`SndFrame.nary`): the same straight (code 0) or no answer on both sides (code 10)
-- (The four tallies on all 121 steps, 125 s: `[(0, 7156), (10, 3736)]`, `[(0, 413), (10, 7)]`, and with `+sound`
-- false `[(0, 6584), (5, 572), (10, 3736)]`, `[(0, 42), (5, 357), (10, 7), (12, 14)]`, are in
-- `tools/sweeps/SndFrameCheck.lean`, track T5, 2026-12-07, last run: all same; here every 8th step.)
#guard tally ((Sweep.stride 8 allSteps).flatMap fun s => s.1.flatMap (naryKey s.1 s.2 (sndT s.1))) = [(0, 904), (10, 552)]
-- THE CHECK, row 9 (`SndFrame.mono`), at the hinted old keys
#guard tally ((Sweep.stride 8 allSteps).flatMap fun s => (s.1.filter fun k => !k.nm.noHint).flatMap (monoKey s.1 s.2 (sndT s.1))) =
  [(0, 70), (10, 7)]

/-! ## Liveness: `+sound` constant false on the old side -/

#guard tally ((Sweep.stride 8 allSteps).flatMap fun s => s.1.flatMap (naryKey s.1 s.2 (fun _ _ => false))) =
  [(0, 818), (5, 86), (10, 552)]
#guard tally ((Sweep.stride 8 allSteps).flatMap fun s => (s.1.filter fun k => !k.nm.noHint).flatMap (monoKey s.1 s.2 (fun _ _ => false))) =
  [(0, 14), (5, 49), (10, 7), (12, 7)]

end Formalization.SkaModel.SccLoop.SndFrameCheck
