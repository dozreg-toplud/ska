import checks.Ska.DownParEmitCheck

/-! # The premises of `+soft-done`'s steps that are not run facts, EXECUTED (track C6, TEST ONLY)

`Ska/DownParVEmit.lean` proves `+soft-emit`'s step of `DS` (C5's state fact) from facts of the model
and from premises about the compiler's state that it does not prove (`SoftDonePre`: `ArgLt`, and
`EmitPre`'s `head ≠ last`, `hl`, `MeanRub`; `hl` is C4's, `DownParEmitCheck`).  Here they are executed at
every `+soft-emit` of a call with a `req`, along `finishLFCS2` at `pes = ~` on the registered corpus
(the three sets of `RawStGenCheck`), in the walk of `DownParEmitCheck` (`V` the `softV` of the soft
map where `+soft-done` starts, `g` the state where the call's `+soft-emit` starts):
* `hne`: `head ≠ last` (`flag` and the free path re-end `head`, then `last`);
* `%mean`'s `rub` in the pre-state form (C5 7.1): at a `%mean` call with tries, `softCutsM` from `g`,
  then `softConsM` (the model's order, `hopOf` changes no state), answering `rub` in `g5`:
  `rl` `rub < g5.re`, and `rs` if `rub` is old (`rub < g.re`) then `rub` is safe below `out` in `g`
  (no label `out` reaches has `rub` as a parameter or a virtual parameter);
* `al`: `ArgLt` of `g` (every jump argument below `re`), the premise of `softDoneDP_of` where
  `+soft-done` starts: the first call with a `req` starts there (a call without one changes nothing),
  and later calls give more (`ds_softDoneL` keeps it).

Per call the list `[tri, hne, mt, rl, ro, rs, al]`: `tri` the call has tries, `mt` a `%mean` with
tries, `ro` its `rub` is old.  The `rub` facts are computed at every call with tries (`rub` is the
callee's subject for `%call` / `%tail` too), not only at `%mean`.

**Result** (the guards): calls with a `req` 35 / 76 / 34, with tries 14 / 42 / 6 (`%call` 3 / 30 / 6,
`%tail` 11 / 12 / 0, `%mean` 0 / 0 / 0).  `head ≠ last` and `ArgLt` at every call with a `req`.  At
every call with tries `rub < g5.re` and `rub` is NOT old (`g.re ≤ rub`: fresh from `softCutsM` or `softConsM`),
so the safety clause holds vacuously; and no `%mean` call has tries, so `softEmitMean` never runs on
the corpus (the 8 `%mean` calls of C4 take the no-tries path). -/

namespace Formalization.SkaModel.Raw.DownParDistCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.SccLoop.HintRegData (RegRec)
open Formalization.SkaModel.RawInvRegCheck (Blk mkBlk getB blocks)
open Formalization.SkaModel.DownParV (virtSoft vArr)
open Formalization.SkaModel.Raw.DownParCondCheck (reachFrom safeAt)
open Formalization.SkaModel.Raw.DownParEmitCheck (stagesE)

/-- The facts `[tri, hne, mt, rl, ro, rs, al]` at the `+soft-emit` of `s` from `g`. -/
def distFacts (V : List (Nat × List Nat)) (g _g' : Comp.Gen TM) (s : SoftCall) : List Bool :=
  let a := mkBlk (Formalization.Compiler.TreapMap.tap g.blocks)
  let va := vArr a.size V
  match (softCutsM (softAxes s.ned 1 []) s.sur s.b.less s.req ([], []) :
      CM TM (List Pole × List (Nat × Nat × Need))) g with
  | Option.none => [false, false, false, false, false, false, false]
  | some ((_, topsC), g1) =>
    let tri := !(softTriesP topsC).isEmpty
    let mt := tri && s.kin == 2
    let tom := (topsC.map fun (q, r, _) => (q, r)).reverse
    let (rl, ro, rs) : Bool × Bool × Bool := if !tri then (true, false, true) else
      match (softConsM tom s.ned 1 s.b.less : CM TM (List Pole × Nat)) g1 with
      | Option.none => (false, false, false)
      | some ((_, rub), g5) => (decide (rub < g5.re), decide (rub < g.re),
          !(decide (rub < g.re)) || safeAt a va [rub] (reachFrom a s.out))
    let al := (blocks a).all fun (_, b) => (Opt.getJmps b.fin).all fun j => (Opt.jmpRegs j).all (· < g.re)
    [tri, s.head != s.last, mt, rl, ro, rs, al]

/-- Per set: records, finishes that return, calls with a `req`, of them with tries, `head = last` at
calls with a `req` and at calls with tries, failures of `al`, then per kind (`%call`, `%tail`, `%mean`)
the calls with tries, the failures of `rl`, the old `rub`s, the failures of `rs`. -/
def tallyD (rs : List RegRec) (env : RegRec → DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) :
    List Nat × List (List Nat) :=
  let xs := rs.filterMap fun g => match decode g.d with
    | Option.none => Option.none
    | some d => stagesE distFacts (env g g.d d) snd d.nm d.ord d.cape
  let cs := xs.flatten
  let bit (c : List Bool) (i : Nat) := c.getD i false
  ([rs.length, xs.length, cs.length, (cs.filter (bit ·.2 0)).length, (cs.filter (!bit ·.2 1)).length,
    (cs.filter fun c => bit c.2 0 && !bit c.2 1).length, (cs.filter (!bit ·.2 6)).length],
   (List.range 3).map fun k =>
    let ck := (cs.filter fun c => c.1 == k && bit c.2 0).map (·.2)
    [ck.length, (ck.filter (!bit · 3)).length, (ck.filter (bit · 4)).length, (ck.filter (!bit · 5)).length])

-- THE CHECK, per set: `head = last` at no call with a `req`, `ArgLt` everywhere; at every call with tries `rub < g5.re`,
-- and `rub` is never old (so `rs` holds); NO `%mean` call has tries (the `%mean` path of
-- `softEmitMean` is not reached on the corpus: its `rub` premise is vacuous here)
#guard tallyD Formalization.SkaModel.SccLoop.HintRegCheck.regs Formalization.SkaModel.SccLoop.HintRegCheck.envG
    Formalization.SkaModel.SccLoop.HintRegCheck.snd =
  ([257, 257, 35, 14, 0, 0, 0], [[3, 0, 0, 0], [11, 0, 0, 0], [0, 0, 0, 0]])
#guard tallyD Formalization.SkaModel.SccLoop.HintSoftCheck.regs Formalization.SkaModel.SccLoop.HintSoftCheck.envG
    Formalization.SkaModel.SccLoop.HintSoftCheck.snd =
  ([171, 171, 76, 42, 0, 0, 0], [[30, 0, 0, 0], [12, 0, 0, 0], [0, 0, 0, 0]])
#guard tallyD Formalization.SkaModel.SccLoop.HintSoftCheck.regsM Formalization.SkaModel.SccLoop.HintSoftCheck.envM
    Formalization.SkaModel.SccLoop.HintSoftCheck.sndM =
  ([55, 55, 34, 6, 0, 0, 0], [[6, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]])

end Formalization.SkaModel.Raw.DownParDistCheck
