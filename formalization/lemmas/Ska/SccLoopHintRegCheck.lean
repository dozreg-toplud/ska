import lemmas.Ska.SccLoopHintCheck
import lemmas.Ska.SccLoopHintRegData
import lemmas.Ska.SccLoopPessCheck

/-! # The soft model at the REGISTERED corpus, against the real compiler (track X7, TEST ONLY)

`SccLoopHintCheck.lean` compares the soft model with the compiler at the `%done` compiles of a
corpus whose `call.cole` is EMPTY (the cases of `HINT`, no registered core): there no callee has a
ring, and the environment's ring is a placeholder (`envOut`: `some (A 0)` where the dump's jet flag
is set, never set there).  So `OneCalleeS` (the disjunct of the gate record's `table` at a callee
alone in its SCC with no self call) and `hT.fin`'s model half (`finOkH`: the whole straight of
`finishLFCS2`) were never evaluated at a RINGED bell (track X6, finding 7.1).

Here the same functions at the dump of the registered corpus (`tools/hoon/sccreal.py OUT --hint
--one --reg regsmall`, dump `tools/hoon/regscchintdump.txt`, data `SccLoopHintRegData.lean` by the
MANIFEST row `hintregdata`): the boot poke of hoon.hoon (analysed: it registers hoon.hoon's layers
in `call.cole`), the 20 gates of `regport.py`'s `regsmall` poked through their arm by `+poke %full`,
then every key of the code table compiled as a poke's root is (cases `k0`, `k1`, ..: `table` asks
of the callees of EVERY key), the caches emptied before each case.  The environment is
`HintCheck.envT` with two parameters: the code table of THIS dump (`+sound-far` at depth 3 and the
purity read it), and the RINGS of `call.cole` that the dump prints (`[%dr ..]`) in place of the
placeholder: the ring a call block holds (`%jmf` / `%caf`) and a soft entry's `rin` are the
compiler's.  At `HintData` with no rings the generalized functions ARE `HintCheck`'s (checked
below).  The containers fold in the pill's order (`LS`, `FM` since I21's cure, X7 aim 0).

Result: NOTHING FAILS.  At all 257 compiles (111 one-bell with no self call, 48 of them ringed,
14 ringed with a kept hint; the 12 callees of X6's 26 witnesses, `dec` first) every conjunct of
`oneConj` holds and `finishLFCS2` gives the compiler's straight.  The rings are read: with the
placeholder ring the blocks differ at 99 compiles.  The Hoon half (`sccreal.py --one-check`,
`tools/hoon/regonecallee.txt`): at the 111 the `sccs` entry, `inl.cache`, no `nary` / `sure`
entry after the run, and the need and sure need the callers read hold at all; the code entry
holds `+inlined`'s nomm at 75 (I11's removed conjunct). -/

namespace Formalization.SkaModel.SccLoop.HintRegCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck
open Formalization.SkaModel.SccLoop.HintCheck (hintsOf oneNoSelf)
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)

/-- The code table `[bell nomm pure]` of a dump (`HintCheck.codeTab` at any dump). -/
def tabOf (codes : List String) : List (Noun × Nomm × Bool) := codes.filterMap fun s =>
  match nounOfStr s with
  | Noun.cell k (Noun.cell n p) => (nommOf n).map fun nm => (k, nm, p == A 0)
  | _ => none

/-- `+sound`: `+sound-far` at depth 3 on a code table (`HintCheck.sndT` at any table). -/
def sndOf (tab : List (Noun × Nomm × Bool)) (n : Nomm) (d : NeedOrd) : Bool :=
  (soundFar (fun b => (tab.find? (·.1 == b.toNoun)).map (·.2.1)) 3 n d).getD false

/-- The rings of a record: `[bell ring]` of its members and outside callees that have one. -/
def ringsOf (g : RegRec) : List (Noun × Noun) := g.rings.filterMap fun s =>
  match nounOfStr s with
  | Noun.cell b r => some (b, r)
  | _ => none

/-- `HintCheck.envT` at the code table `tab`; with `rg = some l` the ring of a callee is its ring
in `l` (the dump's `call.cole`), with `none` the placeholder of `envOut`.  `sof` is PER CALL
(track X9, 2026-12-05): the model's test `sofTest` at the call (`+sound` of this table, `+hinted`
on the flags, `+need-soft` on the sure needs), as the compiler's `sof` (lines 4001 to 4008) is.
It was `sofOf r`, true at every call of a callee of a soft entry, which made one soft entry too
many where a callee is soft at one call and not at another (K44's case `y6`, `regcorpus.py` `m6`:
11 of 541 records; the same at every record of the committed data).

`cod` (the flag `+hinted` reads, line 7848: `!pure:(~(got by cod) b.u.info.nomm)` with `cod` the
WHOLE `code.long-ska`, called by `+past`, line 5729) is read from the code table as `pure` is (track
X11, 2026-12-05).  It was `envOut`'s, the flags of the record's own callees only: a callee whose
only call `+run` DROPS (pure, the product unused, line 3966) is in no `mem`/`out` entry, so `cod`
had no flag there, `pastL` gave `none` and `oneConjG` was `[false]` (track K50's `v5`, `v6`, track
X11's `d1`, `d3`). -/
def envR (tab : List (Noun × Nomm × Bool)) (rg : Option (List (Noun × Noun))) (r : DoneRec) (d : Dec) :
    CallEnv :=
  let e := sofOf r (envOf d.mem d.out)
  let e : CallEnv := { e with
      pure := fun b => match tab.find? (·.1 == b.toNoun) with
        | some x => x.2.2
        | none => e.pure b
      cod := fun b => match tab.find? (·.1 == b.toNoun) with
        | some x => some x.2.2
        | none => e.cod b }
  let e : CallEnv := { e with sof := sofTest (sndOf tab) e.cod e.sure }
  match rg with
  | Option.none => e
  | some l => { e with ring := fun b => (l.find? (·.1 == b.toNoun)).map (·.2) }

/-- `HintCheck.finOkH` at the environment `env`: `0` agrees; `1` decode, `2` `finishLFCS2` fails,
`3` need, `4` `n-args`, `5` blocks.

Track X10 (2026-12-05): over the compiler's TREAPS, `Map := TreapMap mugF` and `tapS :=
TreapMap.tap`, the instance the proved link `Compiler.finGateS2` (`FinGateS2`) is stated at.  It
was `FM` with `tapFM`, the keys in the list's order, which walks the soft map in another order than
`~(tap by soft.gen)` (`+soft-done`, line 5327).  That order shows only where two or more soft
entries ALLOCATE registers or labels in `+soft-emit`: the case `z3` of track X10 (two calls of one
callee, labels `3` and `27`; the pill and the treap walk `3` first, `FM` walks `27` first), where
the old check gave `5`. -/
def finOkG (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Nat :=
  match decode r with
  | Option.none => 1
  | some d =>
    match finishLFCS2 (S := LS) (Map := Formalization.Compiler.TreapMap Formalization.Hoon.mugF) (env r d) snd
        Formalization.Compiler.TreapMap.tap d.nm d.ord d.cape
        (fun ned => bakeNeed ned (Sock.mk d.cape d.data)) with
    | Option.none => 2
    | some st => if st.need.toNoun != nounOfStr r.zneed then 3 else if st.nargs != r.znargs then 4 else
        if PessCheck.blockListT st.blocks != blockDump r then 5 else 0

/-- `HintCheck.oneConj` at the environment `env`. -/
def oneConjG (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => []
  | some d =>
    match runLCS2 (S := LS) (Map := FM) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [false]
    | some (nex, g1) =>
      [true, lazyN nex.laz == lazyN d.laz, nex.th.there == r.o, shapeCol 64 nex.laz d.cape == some d.ord,
       nex.th.args.isEmpty, ((needOrdAllocRegs d.ord g1.g).map (·.1)) == some d.nedF,
       sureOfS (needToOrd nex.laz.sure.ned) nex.laz.sure.lok d.cape == some d.sur, softList g1.soft == softDump r]

/-! ## The generalization is `HintCheck`'s at its own dump -/

def tabH : List (Noun × Nomm × Bool) := tabOf HintData.codes

#guard tabH.length = HintCheck.codeTab.length
#guard HintData.recs.all fun r =>
  finOkG (envR tabH Option.none) (sndOf tabH) r == HintCheck.finOkH HintCheck.sndT r
#guard HintData.recs.all fun r =>
  oneConjG (envR tabH Option.none) (sndOf tabH) r == HintCheck.oneConj r

/-! ## The registered dump -/

def tab : List (Noun × Nomm × Bool) := tabOf HintRegData.codes
def snd : Nomm → NeedOrd → Bool := sndOf tab
def regs : List RegRec := HintRegData.regs

/-- The environment with the dump's rings. -/
def envG (g : RegRec) : DoneRec → Dec → CallEnv := envR tab (some (ringsOf g))

/-- The bell has a ring in `call.cole`. -/
def ringed (g : RegRec) : Bool := g.rin != "0"

/-- The nomm holds a hint that `+run` keeps (`hintsOf`: `%spot`, other dynamic, static, the nomm
`%mean`, `%12`). -/
def hinted (g : RegRec) : Bool :=
  match decode g.d with
  | Option.none => false
  | some d => (hintsOf d.nm).any (· != 0)

/-- The two prints agree: a view or outside callee has the jet flag of `%dn` iff `%dr` gives it a
ring. -/
def ringFlagOk (g : RegRec) : Bool :=
  match decode g.d with
  | Option.none => false
  | some d => (d.mem ++ d.out).all fun e => e.jet == (ringsOf g).any (·.1 == e.bell)

/-- The direct calls of a compile (under hints too, `HintCheck.dirCallsL`) whose callee has a ring. -/
def ringCalls (g : RegRec) : Nat :=
  match decode g.d with
  | Option.none => 0
  | some d => ((HintCheck.dirCallsL Option.none d.nm).filter fun (_, _, _, c, _) =>
      (ringsOf g).any (·.1 == c.toNoun)).length

#guard regs.length = 257
#guard tab.length = HintRegData.codes.length
-- the two prints agree: the jet flag of `%dn` is set exactly at the bells `%dr` gives a ring
#guard regs.all ringFlagOk
-- one-bell SCCs with no self call: 111 of the 257 compiles; 48 of them ringed, 18 with a kept
-- hint, 14 both
#guard (regs.filter fun g => oneNoSelf g.d).length = 111
#guard (regs.filter fun g => oneNoSelf g.d && ringed g).length = 48
#guard (regs.filter fun g => oneNoSelf g.d && hinted g).length = 18
#guard (regs.zipIdx.filter fun (g, _) => oneNoSelf g.d && ringed g && hinted g).map (·.2) =
  [2, 71, 79, 91, 121, 135, 156, 160, 169, 176, 221, 222, 235, 252]

/-! ## Aim 1: the conjuncts of `OneCalleeS` with rings (X6, finding 7.1)

X6's 26 witnesses (`onecall.hoon` on `regsmall`: a miss callee alone in its SCC, no self call,
compiled by the run, whose nomm holds a direct call; one per key and poke, so a callee repeats)
are 12 callees; each is compiled here (the first record with its bell, found by the callee's
formula).  `dec` first: record 2, the `$` of `++dec` (ring `/dec/one/k135 2`), whose nomm is the
`%mean` of `~_  leaf+"decrement-underflow"` around the call of its loop.  Ringed: 8 of the 12;
with a hint `+run` keeps: `dec` only (X6's `noh` counted every `%11`, so it also called the
callees of `k1` and `k4` hinted). -/

#guard [2, 13, 16, 19, 22, 25, 30, 67, 75, 85, 94, 139].map (fun i =>
    (regs[i]?.map fun g => (g.d.cs, oneNoSelf g.d, ringed g, hinted g))) =
  [some ("dec", true, true, true), some ("mul", true, true, false), some ("lent", true, true, false),
   some ("flop", true, true, false), some ("weld", true, true, false), some ("turn", true, false, false),
   some ("sum", true, false, false), some ("u3c", true, false, false), some ("u5", true, true, false),
   some ("k1", true, true, false), some ("k4", true, false, false), some ("k20", true, true, false)]
-- THE CHECK (aim 1): every conjunct of the model's side holds at EVERY compile, with the rings: the
-- 111 one-bell compiles, the 14 ringed and hinted among them, the 12 callees of X6's witnesses
#guard regs.all fun g => oneConjG (envG g) snd g.d == [true, true, true, true, true, true, true, true]

/-! ## Aim 2: `hT.fin`'s model half, `finOkH` with rings

`finishLFCS2` (the run, `+shape-collapse`, the final pass with `+coerce-lazy`, `+soft-done`,
`+to-straight`) gives the compiler's straight, need, `n-args` and every block, at every compile. -/

-- THE CHECK (aim 2): at all 257
#guard regs.all fun g => finOkG (envG g) snd g.d == 0
-- the rings are read: with the placeholder ring of `envOut` the blocks differ (`5`) at 99 compiles,
-- each of them with a ringed member or callee (143 compiles have one)
#guard (regs.filter fun g => finOkG (envR tab Option.none) snd g.d != 0).length = 99
#guard (regs.filter fun g => finOkG (envR tab Option.none) snd g.d != 0).all fun g =>
  finOkG (envR tab Option.none) snd g.d == 5 && !(ringsOf g).isEmpty
#guard (regs.filter fun g => !(ringsOf g).isEmpty).length = 143

/-! ## A count that changed (not a refutation)

`HintCheck`'s `callConj` found NO ring at any direct call of its corpus (column 3), the static fact
that makes `RinAt`'s "no hot driver" of `OneCallOk` (`Compiler/CompSccOfSoftCall.lean`) trivial.
Here 106 direct calls go to a ringed callee, at 24 one-bell compiles with no self call, 13 of them
with no soft event (the class of `oneRunS_of_calls`; 90 compiles).  `OneCallOk` asks of a ring
only that `jets-hot` has no driver for it (`getF mugF u JH = some (A 0)`), and `jets-hot` is empty
in these runs (`onecall.hoon`'s `%hot0`, X6): the premise holds, it is no longer vacuous. -/

#guard (regs.map ringCalls).foldl (· + ·) 0 = 106
#guard (regs.zipIdx.filter fun (g, _) => oneNoSelf g.d && ringCalls g > 0).map (·.2) =
  [5, 8, 35, 51, 52, 61, 63, 72, 74, 75, 94, 99, 112, 113, 116, 122, 130, 187, 205, 206, 212, 231, 241, 248]
#guard (regs.zipIdx.filter fun (g, _) => oneNoSelf g.d && g.d.soft.isEmpty && ringCalls g > 0).map (·.2) =
  [5, 35, 51, 52, 72, 94, 99, 112, 113, 116, 122, 187, 231]
#guard (regs.filter fun g => oneNoSelf g.d && g.d.soft.isEmpty).length = 90

end Formalization.SkaModel.SccLoop.HintRegCheck
