import checks.Ska.DoneFinCheck

/-! # `+coerce-lazy` of the finish: the allocated need covers every sure need (track W13, TEST ONLY)

`+coerce-lazy` of `finishLFCS2` runs `sure-loop` (`sureLoopS`) with the allocated need `nedF`
(`+need-ord-alloc-regs` of the collapse's `ord`) as the source and, at every node of the run's lazy
need, the target `tgt` that `+sure-require-look` makes of the node's sure need with the looks
`+coerce-lazy` keeps (`coerceLok`).  `sure-loop` crashes where the source is `%none` and the target
is not, or where the source is a `%pair` and the target a `%this` or a `%both` (`CovOrd`,
`Ska/RunTotalFin.lean`).  Executed here at the 501 `%done` runs of `DoneFinCheck.lean` (the
registered corpus: 257 + 171 + 55 + 18): at every node, `coerceLok` answers, `+sure-require-look`
answers, `covB (needToOrd nedF) (needToOrd tgt)`, and the stronger climb order
`ordLeB (needToOrd tgt) ord` (`OrdLe`, `Ska/ShapeColKept.lean`); and `needToOrd nedF = ord`.

Result: NOTHING FAILS.  At the 2250 nodes (1502 with a target that is not `%none`), `coerceLok`
and `+sure-require-look` answer and the cover `covB` holds; `needToOrd nedF = ord` at every run.
The climb order `OrdLe` FAILS at 2 nodes, both a `%both` of the allocated need over a `%this` of the
target (the sure need takes the whole noun where the collapse keeps the noun and its parts): the
collapse fact `+coerce-lazy` needs is the cover `CovOrd`, not `OrdLe`.  Track L2: `covB` is now
`covB true false` (`CovNode` since the author's patch of `+coerce-lazy`: a part the collapse leaves
out under a `%both` is read from the `%both`'s register); the old cover `covB false false` is the
last fact of `nodeFacts`.  Same result at the 2250 nodes; at W14's witness below the new cover holds
at every node, the old one fails at one. -/

namespace Formalization.SkaModel.SccLoop.FinCoverCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- `CovOrd fb u` as a `Bool`: what `sure-loop` accepts of (source, target) shapes (`fb`: a part
may be read from the register of a `%both` above, as since the author's patch of `+coerce-lazy`;
`u`: such a register is above). -/
def covB (fb u : Bool) : NeedOrd → NeedOrd → Bool
  | NeedOrd.none, t => u || t == NeedOrd.none
  | NeedOrd.this, _ => true
  | NeedOrd.pair _ _, NeedOrd.none => true
  | NeedOrd.pair p q, NeedOrd.pair a b => covB fb u p a && covB fb u q b
  | NeedOrd.pair _ _, _ => u
  | NeedOrd.both _ _, NeedOrd.none => true
  | NeedOrd.both _ _, NeedOrd.this => true
  | NeedOrd.both p q, NeedOrd.pair a b => covB fb fb p a && covB fb fb q b
  | NeedOrd.both p q, NeedOrd.both a b => covB fb fb p a && covB fb fb q b

/-- `OrdLe` as a `Bool`. -/
def ordLeB : NeedOrd → NeedOrd → Bool
  | NeedOrd.none, _ => true
  | _, NeedOrd.this => true
  | NeedOrd.pair p q, NeedOrd.pair a b => ordLeB p a && ordLeB q b
  | NeedOrd.pair p q, NeedOrd.both a b => ordLeB p a && ordLeB q b
  | NeedOrd.both p q, NeedOrd.both a b => ordLeB p a && ordLeB q b
  | _, _ => false

mutual
def lzList : Lazy LS → List (Sure LS)
  | Lazy.mk s f b => s :: (lzListF f ++ lzListB b)
def lzListF : List ((Nat × Lazy LS) × (Nat × Lazy LS)) → List (Sure LS)
  | [] => []
  | ((_, y), (_, n)) :: r => lzList y ++ lzList n ++ lzListF r
def lzListB : List (Nat × Lazy LS) → List (Sure LS)
  | [] => []
  | (_, i) :: r => lzList i ++ lzListB r
end

/-- At one node: [coerceLok answers, sure-require-look answers, covB (`CovNode`: `fb` true, no
register above the root), ordLeB, tgt not none, the old cover `covB false false`]. -/
def nodeFacts (nedF : Need) (ord : NeedOrd) (cape : Cape) (g : Comp.Gen (TreapMap mugF)) (s : Sure LS) : List Bool :=
  match coerceLok s.lok cape nedF with
  | Option.none => [false]
  | some lok' =>
    match (sureRequireLook (Map := TreapMap mugF) (⟨s.ned, lok'⟩ : Sure LS)) g with
    | Option.none => [true, false]
    | some (tgt, _) =>
      [true, true, covB true false (needToOrd nedF) (needToOrd tgt), ordLeB (needToOrd tgt) ord,
       needToOrd tgt != NeedOrd.none, covB false false (needToOrd nedF) (needToOrd tgt)]

/-- Per record: (nodes, nodes failing a cover fact, nodes failing `OrdLe`, nodes with a target,
`needToOrd nedF = ord`). -/
def recFacts (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : Nat × Nat × Nat × Nat × Bool :=
  match decode r with
  | Option.none => (0, 1, 0, 0, false)
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => (0, 1, 0, 0, false)
    | some (nex, g1) =>
      match shapeColT nex.laz d.cape with
      | Option.none => (0, 1, 0, 0, false)
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | Option.none => (0, 1, 0, 0, false)
        | some (nedF, g2) =>
          let fs := (lzList nex.laz).map (nodeFacts nedF ord d.cape g2)
          (fs.length, (fs.filter fun l => l.take 3 != [true, true, true]).length,
           (fs.filter fun l => l.getD 3 false == false).length,
           (fs.filter fun l => l.getD 4 false).length, needToOrd nedF == ord)

def sumF (l : List (Nat × Nat × Nat × Nat × Bool)) : Nat × Nat × Nat × Nat × Bool :=
  l.foldl (fun (a, b, c, e, f) (a', b', c', e', f') => (a + a', b + b', c + c', e + e', f && f')) (0, 0, 0, 0, true)

def allF : Nat × Nat × Nat × Nat × Bool :=
  sumF ((HintRegCheck.regs.map fun g => recFacts (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
    (HintSoftCheck.regs.map fun g => recFacts (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
    (HintSoftCheck.regsM.map fun g => recFacts (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
    (HintSoftCheck.regsO.map fun g => recFacts (HintSoftCheck.envO g) HintSoftCheck.sndO g.d))

-- (nodes, nodes where a cover fact fails, nodes where `OrdLe` fails, nodes with a target, `needToOrd nedF = ord`)
#guard allF = (2250, 0, 2, 1502, true)

/-- The nodes where `OrdLe` fails: (`ord`, the target's shape). -/
def leFails (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List (NeedOrd × NeedOrd) :=
  match decode r with
  | Option.none => []
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => []
    | some (nex, g1) =>
      match shapeColT nex.laz d.cape with
      | Option.none => []
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | Option.none => []
        | some (nedF, g2) =>
          (lzList nex.laz).filterMap fun s =>
            match coerceLok s.lok d.cape nedF with
            | Option.none => Option.none
            | some lok' =>
              match (sureRequireLook (Map := TreapMap mugF) (⟨s.ned, lok'⟩ : Sure LS)) g2 with
              | Option.none => Option.none
              | some (tgt, _) => if ordLeB (needToOrd tgt) ord then Option.none else some (ord, needToOrd tgt)

-- the two nodes where `OrdLe` fails: a `%both` of the allocated need over a `%this` of the target
#guard ((HintRegCheck.regs.map fun g => leFails (HintRegCheck.envG g) HintRegCheck.snd g.d).flatten ++
  (HintSoftCheck.regs.map fun g => leFails (HintSoftCheck.envG g) HintSoftCheck.snd g.d).flatten ++
  (HintSoftCheck.regsM.map fun g => leFails (HintSoftCheck.envM g) HintSoftCheck.sndM g.d).flatten ++
  (HintSoftCheck.regsO.map fun g => leFails (HintSoftCheck.envO g) HintSoftCheck.sndO g.d).flatten) =
  [(NeedOrd.pair NeedOrd.none (NeedOrd.pair (NeedOrd.pair NeedOrd.this (NeedOrd.both NeedOrd.this NeedOrd.this)) NeedOrd.none),
    NeedOrd.pair NeedOrd.none (NeedOrd.pair (NeedOrd.pair NeedOrd.none NeedOrd.this) NeedOrd.none)),
   (NeedOrd.pair NeedOrd.none (NeedOrd.pair (NeedOrd.both NeedOrd.this (NeedOrd.pair (NeedOrd.pair NeedOrd.this NeedOrd.none) NeedOrd.none)) NeedOrd.none),
    NeedOrd.pair NeedOrd.none (NeedOrd.pair NeedOrd.this NeedOrd.none))]

/-! ## W14's witness: the collapse leaves a part out; the whole register covers it (track L2)
Before the author's patch of `+coerce-lazy` (track L2) `CovNode` was FALSE here (track W14):

The root needs the whole subject; fork A's yes branch needs `[X1 X2]` (4 and 3 registers), fork C's
yes branch `[~ Y]` (6 registers), both no branches nothing; the cape is cells down to `[& |]`.
The fixed point is `%this` at the root (A and C each cap under the parent's `%both`: 1 + 7 > 6).
`+inter2-orig` then caps fork A (`msgOne none [X1 X2]`, 7 > 6: `%this`) but not fork C
(`msgOne none [~ Y]`, 6: the cell), and `+uni-need-ord` of `%this` with `[~ Y]` is `[%both ~ Y]`,
whose head `%none` does not cover `X1`: `sure-loop` crashes at fork A's yes node.  The SAME `ord`
and the SAME crash (`?>  ?=(%none -.ned-target)` with the target `X1`) on the real compiler:
`formalization-keep/scratch-2026-12-06/track-w14/hoon/covnode3.hoon` (`+ska-poke` of the bell, then
`+compile-scc-in`: exit 1; instrumented copy `lib-w14.hoon`, output `covnode5.out`).  Since the
patch `sure-loop` reads `X1` from the register of the root `%both` (its `.up`), so the cover with the
fallback (`covB true false`, `CovNode`) holds at every node, and the patched compiler compiles it. -/
namespace W14

def T (r : Nat) : Need := Need.this r
def P (a b : Need) : Need := Need.pair a b
def X1 : Need := P (P (T 1) (T 2)) (P (T 3) (T 4))
def X2 : Need := P (P (T 5) (T 6)) (P (T 7) Need.none)
def Y : Need := P (P (P (T 11) (T 12)) (P (T 13) (T 14))) (P (P (T 15) (T 16)) Need.none)
def lz (n : Need) : Lazy LS := Lazy.mk ⟨n, ⟨[]⟩⟩ [] []
def c5 : Cape := Cape.cell Cape.yes Cape.no
def c4 : Cape := Cape.cell c5 c5
def capeW : Cape :=
  Cape.cell (Cape.cell (Cape.cell c5 c5) (Cape.cell c5 c5)) (Cape.cell (Cape.cell c4 c4) (Cape.cell c4 c4))
def lazW : Lazy LS :=
  Lazy.mk ⟨T 0, ⟨[]⟩⟩ [((0, lz (P X1 X2)), (0, lz Need.none)), ((0, lz (P Need.none Y)), (0, lz Need.none))] []

/-- The facts at the nodes (root, A yes, A no, C yes, C no): [`coerceLok`, `+sure-require-look`,
`covB true false` (`CovNode` since the author's patch), the old cover `covB false false`]. -/
def factsW : List (List Bool) :=
  match shapeColT lazW capeW with
  | some ord =>
    match needOrdAllocRegs (Map := TreapMap mugF) ord gen0 with
    | some (nedF, g2) => (lzList lazW).map fun s =>
        let f := nodeFacts nedF ord capeW g2 s
        f.take 3 ++ [f.getD 5 false]
    | Option.none => []
  | Option.none => []

-- the collapse is `[%both ~ Y]`, as the compiler's `+shape-collapse` of the real run
#guard shapeColT lazW capeW = some (NeedOrd.both NeedOrd.none (needToOrd Y))
-- the new cover (`CovNode`, the whole register of the `%both` above) holds at every node; the old
-- one (the compiler before the patch crashed) fails at fork A's yes node only
#guard factsW = [[true, true, true, true], [true, true, true, false], [true, true, true, true],
  [true, true, true, true], [true, true, true, true]]

end W14

/-! ## No block leads to the entry of the finish (track W15)

`+to-straight` moves the block at the `%done` run's entry `o` to `0` and deletes it at `o`, and
`+chase` `got`s the block of every jump: a block that leads to `o` makes it crash (`NoInto`,
`StraightAt`, `Ska/RunTotalSix.lean`; `finPes_of`, `Ska/RunTotalFin.lean`).  Executed at the 501
`%done` runs: [no block leads to the entry after the run (`g1`), the finish reaches the answer of
`+soft-done` (`g3'`), no block leads to the entry there, every jump's block is there].

Result: all four hold at all 501 runs. -/

/-- The labels a terminator leads to (`finTs`). -/
def tgts : Termin → List Nat
  | Termin.clq _ z o => [z.there, o.there]
  | Termin.eqq _ _ z o => [z.there, o.there]
  | Termin.brn _ z o => [z.there, o.there]
  | Termin.brz _ z o => [z.there, o.there]
  | Termin.lti _ _ z o => [z.there, o.there]
  | Termin.hop t => [t.there]
  | Termin.bom (some x) => [x]
  | _ => []

def noIntoB (g : Comp.Gen (TreapMap mugF)) (x : Nat) : Bool :=
  (HoonMapKeys.keys g.blocks).all fun k => match HoonMap.get g.blocks k with
    | some b => (tgts b.fin).all fun t => t != x
    | Option.none => true

def presB (g : Comp.Gen (TreapMap mugF)) : Bool :=
  (HoonMapKeys.keys g.blocks).all fun k => match HoonMap.get g.blocks k with
    | some b => (tgts b.fin).all fun t => (HoonMap.get g.blocks t).isSome
    | Option.none => true

def entFacts (env : DoneRec → Dec → CallEnv) (snd : Nomm → NeedOrd → Bool) (r : DoneRec) : List Bool :=
  match decode r with
  | Option.none => [false]
  | some d =>
    match runLCS2 (S := LS) (Map := TreapMap mugF) (env r d) snd Option.none d.nm CGoalL.done [] (GenSf.ofGen gen0) with
    | Option.none => [false]
    | some (nex, g1) =>
      let a := noIntoB g1.g nex.th.there
      match shapeColT nex.laz d.cape with
      | Option.none => [a, false]
      | some ord =>
        match needOrdAllocRegs ord g1.g with
        | Option.none => [a, false]
        | some (nedF, g2) =>
          match coerceLazyLS nedF d.cape nex.th.there nex.laz (⟨g2, g1.soft⟩ : GenSf (TreapMap mugF)) with
          | Option.none => [a, false]
          | some (_, g3) =>
            match softDone softEmit TreapMap.tap g3 with
            | Option.none => [a, false]
            | some g3' => [a, true, noIntoB g3' nex.th.there, presB g3']

def entAll : List (List Bool) :=
  (HintRegCheck.regs.map fun g => entFacts (HintRegCheck.envG g) HintRegCheck.snd g.d) ++
    (HintSoftCheck.regs.map fun g => entFacts (HintSoftCheck.envG g) HintSoftCheck.snd g.d) ++
    (HintSoftCheck.regsM.map fun g => entFacts (HintSoftCheck.envM g) HintSoftCheck.sndM g.d) ++
    (HintSoftCheck.regsO.map fun g => entFacts (HintSoftCheck.envO g) HintSoftCheck.sndO g.d)

-- (runs, runs where all four hold)
#guard (entAll.length, (entAll.filter (· == [true, true, true, true])).length) = (501, 501)

end Formalization.SkaModel.SccLoop.FinCoverCheck
