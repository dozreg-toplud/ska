import checks.Ska.TabModelCheck
import lemmas.Ska.SccLoopHintCheck
import lemmas.Ska.SccLoopSoftFlagCheck
import lemmas.Ska.CompRingRunEq
import lemmas.Ska.CompRingCheck
import lemmas.Ska.CompMemoCheck

/-! # `SoftAgree` (LEDGER 10.2 row 19), EXECUTED (track X1, 2026-12-04)

`SoftAgree Ar D I17` (`Glue/SccLeaf.lean`): at a bell where the final pass does not pessimize
(`D.pes = none`), where the ring reference `refR D .. b false` (`finishLFCR`, the run `runLCMR env
false`) answers `x` and the soft model `softR D .. b false` (`finishLFCS2`, the run `runLCS2`) answers
`s`, the two straights are `SameO`.  Nothing is proved here.  The two models are EVALUATED on the
compiler's own data, in two corpora:

* the tables of `tabdump.py` (`TabModelData.lean`, 73 one-poke tables, 241 keys; `TabModelSeqData.lean`,
  the last tables of 31 runs of up to 6 pokes, 355 keys).  The environment is `envD T` of
  `Glue/Instance17.lean` at the `T` the COMPILER ended with: the need of the `nary.cache` entry and the
  `sure.cache` entry of every bell the key reaches through `calls`, `pure` of the code table, a ring at
  the bells of `call.cole`, and the test `sof` the table model uses (`tstC`: `sofMask` at those sure
  needs).  The nomm is the compiler's `inl.cache` entry, the shape its `ord`, the bake `bakeNeed` at
  `less.b`;
* the `%done` compiles of `sccreal.py` (65 of the default corpus, 24 of `--extra`, 87 of `--flag`, 47
  of `--hint`), at the environment the compile read (the dumped views), where the dump also has the
  compiler's straight.

Per key the answer is a code: `0` both answer and the straights are EQUAL (then `SameO` holds by
`sameO_refl`, with no appeal to `OptRing`); `1` both answer, equal after ring erasure only
(`RingSameN`: `SameO` then needs `OptRing`); `3` / `4` / `5` both answer and the need / `n-args` / the
blocks differ beyond rings (a COUNTEREXAMPLE to the raw form; `SameO` would then have to be decided
on the compiler's `+optimize`); `10` neither answers, `11` only the soft model, `12` only the ring
model (the hypothesis is vacuous at all three); `9` decode.

* the 8 ring roots of `ringdump.hoon` and the 10 memo roots of `memodump.hoon` (the only inputs of
  the corpora where both models answer AND the code holds a ring op or a memo op).

RESULT: no key, no compile and no root gives `1`, `3`, `4`, `5` or `12`.  Where both models answer
(87 + 191 keys, 79 compiles, 18 roots) they give the SAME straight, so `SameO` holds there by
reflexivity; the ring model never answers alone.

LIVENESS (the last section): the same comparison FAILS when one side is deliberately broken (the
soft model at an environment with another callee need: code `5` / `12`; without the rings: code `1`). -/

namespace Formalization.SkaModel.SccLoop.SoftAgreeCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData

/-- The blocks of a straight with the rings erased, sorted by label. -/
def blockListE (m : FM Blob) : List Noun :=
  (m.ks.eraseDups.mergeSort).filterMap fun k => (m.f k).map fun b => C (A k) (eraseB b).toNoun

/-- The comparison of the two answers (the codes of the header). -/
def cmp (x s : Option (Straight FM)) : Nat :=
  match x, s with
  | none, none => 10
  | none, some _ => 11
  | some _, none => 12
  | some x, some s =>
    if x.need.toNoun != s.need.toNoun then 3 else if x.nargs != s.nargs then 4 else
    if blockList x.blocks == blockList s.blocks then 0 else
    if blockListE x.blocks == blockListE s.blocks then 1 else 5

/-! ## The tables of `tabdump.py` -/

section Table

variable (ks : List Key)

/-- The ring noun given to a bell of `call.cole` (the dump has only the fact; any noun does). -/
def ringN : Noun := C (C (A 103) (A 0)) (A 2)

/-- **`envD T` at the compiler's final data**: need, sure need, `pure` and the code entry at the
bells `b` reaches, the ring of the bells in `call.cole`, the table's test `sof`. -/
def envK (ring : Bool) (b : Bell) : CallEnv :=
  let rs := reachOf ks b
  let r : Bell → Bool := fun c => match idx ks c with | some j => rs.contains j | none => false
  let sure : Bell → NeedOrd := fun c => if r c then ((key? ks c).map (·.sure)).getD NeedOrd.none else NeedOrd.none
  { need := fun c => if r c then (key? ks c).map (·.need) else none
    sure := sure
    pure := fun c => if r c then ((key? ks c).map (·.pure)).getD false else false
    ring := fun c => if ring && ((key? ks c).map (·.ring)).getD false then some ringN else none
    cod := fun c => if r c then (key? ks c).map (·.pure) else none
    sof := tstC ks rs sure }

/-- The ring reference at a key. -/
def refK (env : CallEnv) (k : Key) : Option (Straight FM) :=
  match k.bell.less with
  | Sock.mk cape data => finishLFCR (S := LS) (Map := FM) env k.inl k.ord cape (fun n => bakeNeed n (Sock.mk cape data))
  | Sock.void => none

/-- The soft model at a key (no pessimized finish). -/
def softK (env : CallEnv) (k : Key) : Option (Straight FM) :=
  match k.bell.less with
  | Sock.mk cape data =>
    finishLFCS2 (S := LS) (Map := FM) env (sndT ks) tapFM k.inl k.ord cape (fun n => bakeNeed n (Sock.mk cape data))
  | Sock.void => none

/-- **`SoftAgree` at a key.** -/
def agreeK (k : Key) : Nat := cmp (refK (envK ks true k.bell) k) (softK ks (envK ks true k.bell) k)

/-- The soft model answers and its need is the compiler's `nary.cache` need (the environment and
the shape are the right ones: the model reproduces the entry's need). -/
def softNeedK (k : Key) : Bool :=
  match softK ks (envK ks true k.bell) k with
  | some s => s.need == k.need
  | none => false

end Table

/-- Per key of a case with no pessimized finish: the code. -/
def caseAgree (c : CaseRec) : List Nat :=
  match decCase c with
  | none => [9]
  | some ks => (ks.filter (·.pes.isNone)).map (agreeK ks)

def tally (l : List Nat) : List (Nat × Nat) :=
  [0, 1, 3, 4, 5, 9, 10, 11, 12].filterMap fun c => let n := (l.filter (· == c)).length; if n == 0 then none else some (c, n)

-- THE CHECK, one-poke tables: 237 keys with no pessimized finish; both models answer at 87 and
-- give the SAME straight at all of them; at 150 only the soft model answers (a soft call or a hint)
#guard tally (cases.map caseAgree).flatten = [(0, 87), (11, 150)]
-- the soft model at this environment has the need of the compiler's entry at every one of them
#guard cases.all fun c => match decCase c with
  | some ks => (ks.filter (·.pes.isNone)).all (softNeedK ks)
  | none => false
-- THE CHECK, the last tables of the 31 runs of several pokes: 351 keys with no pessimized finish
#guard tally (seqs.map fun p => caseAgree p.1).flatten = [(0, 191), (11, 160)]
-- every table of every run (152 tables, 1133 keys of which 1127 with no pessimized finish)
#guard tally (seqs.map fun p => (p.2.map fun n => caseAgree (cutCase p.1 n)).flatten).flatten = [(0, 617), (11, 510)]
-- NO key where both answer calls a bell with a ring (the 3 ringed bells of this corpus are called
-- by hinted or pessimized members only): the ring ops are compared at the roots of the next section
#guard ((cases.filterMap decCase).map fun ks =>
  ((ks.filter fun k => k.pes.isNone && agreeK ks k == 0).filter fun k =>
    (callInfos k.inl).any fun i => ((key? ks i.1).map (·.ring)).getD false).length).sum = 0

/-! ## The `%done` compiles of `sccreal.py` -/

/-- Per compile with `need-pessimized = need-new`: the code, and whether the ring reference, where
it answers, gives the COMPILER's straight (need, `n-args`, every block). -/
def doneAgree (env : RealData.DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : RealData.DoneRec) : Nat × Bool :=
  match decode r with
  | none => (9, false)
  | some d =>
    let bake := fun ned => bakeNeed ned (Sock.mk d.cape d.data)
    let x := finishLFCR (S := LS) (Map := FM) (env r d) d.nm d.ord d.cape bake
    let s := finishLFCS2 (S := LS) (Map := FM) (env r d) snd tapFM d.nm d.ord d.cape bake
    (cmp x s, match x with
      | some st => st.need.toNoun == nounOfStr r.zneed && st.nargs == r.znargs && blockList st.blocks == blockDump r
      | none => true)

def envR (r : RealData.DoneRec) (d : Dec) : CallEnv := sofOf r (envOf d.mem d.out)

def notPess (r : RealData.DoneRec) : Bool := match decode r with | some d => d.np == d.nn | none => false

#guard RealData.recs.all notPess && MedeData.recs.all notPess && FlagData.recs.all notPess && HintData.recs.all notPess
-- the default corpus: 59 of 65 compiles have no soft call; same straight, and it is the compiler's
#guard tally (RealData.recs.map fun r => (doneAgree envR (fun _ _ => true) r).1) = [(0, 59), (11, 6)]
#guard RealData.recs.all fun r => (doneAgree envR (fun _ _ => true) r).2
-- `--extra` (the `+mede` cases): 2 of 24
#guard tally (MedeData.recs.map fun r => (doneAgree envR (fun _ _ => true) r).1) = [(0, 2), (11, 22)]
#guard MedeData.recs.all fun r => (doneAgree envR (fun _ _ => true) r).2
-- `--flag`: 6 of 87
#guard tally (FlagData.recs.map fun r => (doneAgree envR (fun _ _ => true) r).1) = [(0, 6), (11, 81)]
#guard FlagData.recs.all fun r => (doneAgree envR (fun _ _ => true) r).2
-- `--hint`, with `+sound` on the dumped table: 12 of 47 (no kept hint and no soft call)
#guard tally (HintData.recs.map fun r => (doneAgree HintCheck.envT HintCheck.sndT r).1) = [(0, 12), (11, 35)]
#guard HintData.recs.all fun r => (doneAgree HintCheck.envT HintCheck.sndT r).2

/-! ## Direct calls through rings, and memo-keyed calls

The 8 roots of `tools/hoon/ringdump.hoon` (a core registered by `%fast` before any compile: every
direct call goes through a ring, `%caf` / `%jmf`) and the 10 roots of `tools/hoon/memodump.hoon`
(memo-keyed calls, `%cam` / `%csm`), at the inlined nomm, need and cape the compiler dumped
(`Ska/CompRingCheck.lean`, `Ska/CompMemoCheck.lean`, where `finishLFCR` is compared with the
compiler's `+compiled-nary`). -/

def ordNT : NeedOrd := NeedOrd.pair NeedOrd.none NeedOrd.this
def capeR (c : Cape) : Cape := Cape.cell (Cape.cell Cape.yes c) Cape.no

/-- `[env, inlined nomm, ord, cape]` of the roots. -/
def roots : List (String × CallEnv × Nomm × NeedOrd × Cape) :=
  [("rt", env_rt, inl_rt, ordNT, capeR Cape.no), ("rn", env_rn, inl_rn, ordNT, capeR Cape.no),
   ("rc", env_rc, inl_rc, NeedOrd.both NeedOrd.none NeedOrd.this, capeR Cape.no),
   ("rk", env_rk, inl_rk, NeedOrd.both NeedOrd.none NeedOrd.this, capeR Cape.no),
   ("rp", env_rp, inl_rp, ordNT, capeR Cape.no), ("rb", env_rb, inl_rb, ordNT, capeR Cape.no),
   ("rm", env_rm, inl_rm, ordNT, capeR (Cape.cell Cape.yes Cape.no)),
   ("rx", env_rx, inl_rx, ordNT, capeR (Cape.cell Cape.yes Cape.yes)),
   ("ma", env_ma, inl_ma, NeedOrd.this, Cape.no), ("mn", env_mn, inl_mn, NeedOrd.this, Cape.no),
   ("mc", env_mc, inl_mc, NeedOrd.this, Cape.no), ("mb", env_mb, inl_mb, NeedOrd.this, Cape.no),
   ("mp", env_mp, inl_mp, NeedOrd.this, Cape.no),
   ("mt", env_mt, inl_mt, NeedOrd.pair NeedOrd.this NeedOrd.this, Cape.no),
   ("mk", env_mk, inl_mk, NeedOrd.this, Cape.no), ("mj", env_mj, inl_mj, NeedOrd.this, Cape.no),
   ("ms", env_ms, inl_ms, NeedOrd.this, Cape.no), ("mu", env_mu, inl_mu, NeedOrd.this, Cape.no)]

def rootAgree (snd : Nomm → NeedOrd → Bool) (envS : CallEnv → CallEnv) (x : String × CallEnv × Nomm × NeedOrd × Cape) : Nat :=
  cmp (finishLFCR (S := LS) (Map := FM) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (fun ned => (ned, [])))
    (finishLFCS2 (S := LS) (Map := FM) (envS x.2.1) snd tapFM x.2.2.1 x.2.2.2.1 x.2.2.2.2 (fun ned => (ned, [])))

/-- The ring ops and ends of a straight. -/
def ringOps (s : Straight FM) : Nat :=
  ((s.blocks.ks.eraseDups.filterMap s.blocks.f).map fun b =>
    (b.body.filter fun p => eraseP p != p).length + (if eraseT b.fin != b.fin then 1 else 0)).sum

-- THE CHECK: the same straight at all 18 roots, whatever `+sound` answers
#guard roots.map (rootAgree (fun _ _ => true) id) = List.replicate 18 0
#guard roots.map (rootAgree (fun _ _ => false) id) = List.replicate 18 0
-- the ring roots do hold ring ops: 1, 1, 1, 1, 1, 1, 1, 2 (the memo roots none)
#guard (roots.map fun x => ((finishLFCR (S := LS) (Map := FM) x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (fun ned => (ned, []))).map
  ringOps).getD 99) = [1, 1, 1, 1, 1, 1, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-! ## Liveness: the comparison fails on a broken side -/

/-- The soft model at an environment whose callee needs are all `[%this ~]`. -/
def brokenNeed (ks : List Key) (k : Key) : Nat :=
  let e := envK ks true k.bell
  cmp (refK e k) (softK ks { e with need := fun c => (e.need c).map fun _ => NeedOrd.this } k)

-- another callee need on one side: of the 87 agreeing keys 48 now DIFFER in their blocks and at 32
-- the soft model no longer answers; 7 (with no direct call left) stay equal
#guard tally ((cases.filterMap decCase).map fun ks =>
  (ks.filter fun k => k.pes.isNone && agreeK ks k == 0).map (brokenNeed ks)).flatten = [(0, 7), (5, 48), (12, 32)]
-- the rings dropped on one side, at the roots: the 8 ring roots are equal up to rings ONLY (code `1`)
#guard roots.map (rootAgree (fun _ _ => true) CallEnv.noRing) = List.replicate 8 1 ++ List.replicate 10 0

end Formalization.SkaModel.SccLoop.SoftAgreeCheck
