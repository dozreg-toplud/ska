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
collapse fact `+coerce-lazy` needs is the cover `CovOrd`, not `OrdLe`. -/

namespace Formalization.SkaModel.SccLoop.FinCoverCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealData Formalization.SkaModel.SccLoop.RealCheck
open Formalization.SkaModel.SccLoop.SoftCheck
open Formalization.Compiler (TreapMap)
open Formalization.Hoon (mugF)

/-- `CovOrd` as a `Bool`: what `sure-loop` accepts of (source, target) shapes. -/
def covB : NeedOrd → NeedOrd → Bool
  | NeedOrd.none, t => t == NeedOrd.none
  | NeedOrd.this, _ => true
  | NeedOrd.pair _ _, NeedOrd.none => true
  | NeedOrd.pair p q, NeedOrd.pair a b => covB p a && covB q b
  | NeedOrd.pair _ _, _ => false
  | NeedOrd.both _ _, NeedOrd.none => true
  | NeedOrd.both _ _, NeedOrd.this => true
  | NeedOrd.both p q, NeedOrd.pair a b => covB p a && covB q b
  | NeedOrd.both p q, NeedOrd.both a b => covB p a && covB q b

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

/-- At one node: [coerceLok answers, sure-require-look answers, covB, ordLeB, tgt not none]. -/
def nodeFacts (nedF : Need) (ord : NeedOrd) (cape : Cape) (g : Comp.Gen (TreapMap mugF)) (s : Sure LS) : List Bool :=
  match coerceLok s.lok cape nedF with
  | Option.none => [false]
  | some lok' =>
    match (sureRequireLook (Map := TreapMap mugF) (⟨s.ned, lok'⟩ : Sure LS)) g with
    | Option.none => [true, false]
    | some (tgt, _) =>
      [true, true, covB (needToOrd nedF) (needToOrd tgt), ordLeB (needToOrd tgt) ord,
       needToOrd tgt != NeedOrd.none]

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

end Formalization.SkaModel.SccLoop.FinCoverCheck
