import checks.Ska.SoftAgreeCheck
import checks.Ska.BakeRun
import lemmas.Ska.CompHintXBNC

/-! # The bake at the reference's n-ary straights, EXECUTED (track B1, 2026-12-07, TEST FIRST)

T7 (`InFragBakeCheck`, on branch `formalization-ska-j`) found `inFrag` at `FN15` false at 69 of the 87
keys where the no-ring reference answers: there `bakeNeed · less` bakes a register of SOME need
(`nedOf cape`), and every part of `FN15` asks `∀ ned, bake ned = (ned, [])`.  Here, at the same 241 keys
of the 73 one-poke tables (`TabModelData`, the compiler's final data, as `SoftAgreeCheck`):

* the table's shape `ord` is a fixed point of `+bake-need-ord` under the bell's sock at ALL 241 keys
  (`bakeNeedOrd ord less = ord`), so the reference's final pass (`needOrdAllocRegs ord`, then
  `bakeNeed · less`) bakes NOTHING at the need it compiles (`Glue.bakeGo_fix`): at all 87 keys where the
  reference answers its straight is the one of the empty bake (`refK0`, compared block for block by
  `SoftAgreeCheck.cmp`);
* T7's test still bakes at 69 of them (the universal premise of `FN15` is what fails, not the code);
* the raw n-ary contract (`BellContract`, `BakeRun`) agrees with `+mink` at every run where both
  answer: 87 keys × 10 subjects, 534 agree, no code `1`, `2` or `3`;
* `inFrag` at the new pair (`FN16` = `FN15` with the sock's bake admitted, `Glue/BakeClass.lean`): the
  inlined nomm is in `FragX` (`fragXB`, at most 255 `%6`) at 7 keys; the other 80 have a DIRECT CALL
  (`hasDir`), which no n-ary part of `FN15` admits at any bake (`PlainCallsN` asks `PlainN`).  So after
  the bake the next obstruction to `inFragN` on real code is the direct call (the n-ary class
  `CallTreeDNB` has its raw contract, `rawNaryD_callTreeDN`, but no `OptIn`, entry or totality). -/

namespace Formalization.SkaModel.SccLoop.BakeTabCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.SkaModel.SccLoop.SoftFinCheck Formalization.SkaModel.SccLoop.TabCheck
open Formalization.SkaModel.SccLoop.TabData Formalization.SkaModel.SccLoop.SoftAgreeCheck
open Formalization.SkaModel.BakeRun

/-- The reference at a key with the empty bake. -/
def refK0 (env : CallEnv) (k : Key) : Option (Straight FM) :=
  match k.bell.less with
  | Sock.mk cape _ => finishLFCR (S := LS) (Map := FM) env k.inl k.ord cape (fun n => (n, []))
  | Sock.void => none

/-- The table's shape is a fixed point of `+bake-need-ord` under the bell's sock. -/
def fixK (k : Key) : Bool :=
  match k.bell.less with
  | Sock.mk c d => bakeNeedOrd k.ord (Sock.mk c d) == k.ord
  | Sock.void => false

/-- T7's need: a register at every leaf of the cape. -/
def nedOf : Cape → Need
  | Cape.cell p q => Need.pair (nedOf p) (nedOf q)
  | _ => Need.this 0

structure Row where
  nam : String
  same : Bool
  t7 : Bool
  fragX : Bool
  dir : Bool
  runs : List Nat

/-- Per key where the no-ring reference answers. -/
def rowK (nam : String) (ks : List Key) (k : Key) : Option Row :=
  let env := envK ks false k.bell
  match refK env k, k.bell.less with
  | some s, Sock.mk cape data =>
    some ⟨nam, cmp (some s) (refK0 env k) == 0, !(bakeNeed (nedOf cape) (Sock.mk cape data)).2.isEmpty,
      fragXB k.inl && sixCount k.inl ≤ 255, hasDir k.inl, runAll env.need k.bell.fol cape data s⟩
  | _, _ => none

def keys : List (String × List Key) := cases.filterMap fun c => (decCase c).map fun ks => (c.nam, ks)
def rows : List Row := (keys.map fun (nam, ks) => ks.filterMap (rowK nam ks)).flatten

-- the table's shape is a bake fixed point at every key
#guard ((keys.map (·.2.length)).sum, (keys.map fun (_, ks) => (ks.filter fixK).length).sum) = (241, 241)
-- 87 answer; at all 87 the straight is the empty bake's; T7's test bakes at 69; 7 in `FragX`; 80 direct
#guard (rows.length, (rows.filter (·.same)).length, (rows.filter (·.t7)).length,
  (rows.filter (·.fragX)).length, (rows.filter (·.dir)).length) = (87, 87, 69, 7, 80)
#guard (rows.filter fun r => !r.dir).all (·.fragX)
#guard (rows.filter fun r => !r.dir).map (·.nam) = ["hm2", "hm3", "hm4", "hm5", "hm6", "hm7", "hm8"]
-- the contract: 870 runs (87 keys, 10 subjects), 534 agree, none disagrees, none answers on one side only
-- (139 reach a call the oracle cannot rebuild, 197 subjects `split` refuses)
#guard BakeRun.tally (rows.map (·.runs)).flatten = [534, 0, 0, 0, 0, 139, 197]
-- at the 7 keys in `FN16` (`FragX`): 45 agree, 25 subjects `split` refuses
#guard BakeRun.tally ((rows.filter (·.fragX)).map (·.runs)).flatten = [45, 0, 0, 0, 0, 0, 25]

end Formalization.SkaModel.SccLoop.BakeTabCheck
