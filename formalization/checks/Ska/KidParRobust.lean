import checks.Ska.KidParCheck

/-! # The parameter rule, ROBUST variant (track O48b, TEST ONLY: definitions, no guards)

The parameter rule (`checks/Ska/KidParCheck.lean`, `knowM`'s `pv`) asks that SOME kept edge into the join
`J` passes a register at the parameter `k`.  That is what `+param-info` needs to give a fact, but only for
the edges the walk of `+alias` still lists in `rev.gen J` at `J`'s turn: the walk may drop every value edge
into `J` for reasons the level's excluded edges do not record, and then `+param-info` meets the `~` edges
alone and gives nothing.  The same clause makes the rule not monotone in the excluded edges (excluding
every value edge switches it off), which `kidAt_mono` / `exN_succ` / `kidAt_sup` need.

The ROBUST form (`coverR`) covers a bad block by the old form, or by the parameter rule AND, for every join
parameter with a kept `~` edge and a kept value edge (`sigJoins`), again when the value edges of that
parameter are excluded (`veOf`, recursively, `fuel` deep): the walk's two cases at `J` (some value edge
listed: `+param-info` gives the fact; none listed: they are gone, as excluded edges are). -/

namespace Formalization
namespace SkaModel
namespace KidParRobust

open Nock Compiler Opt RawInvRegCheck RawInvRegFold RawInvRegGated KidGateCheck KidLoopWitness KidSrcCheck KidPassCheck
  KidSigCheck KidRubWitness KidKeptCheck KidMeetTwinWitness KidSearchCheck KidParCheck

/-- The value edges into `J` at the parameter `k` (over `c`'s kept edges). -/
def veOf (c : Ctx) (J k : Nat) : List (Nat × Nat) :=
  (insAt c.a c.pr J k).filterMap fun (E, u) => u.map fun _ => (E, J)

/-- The join parameters `(J, k)`, `J ≠ 0`, with a kept `~` edge and a kept value edge. -/
def sigJoins (c : Ctx) : List (Nat × Nat) :=
  (blocks c.a).flatMap fun (J, b) => if J == 0 then [] else (List.range b.par.length).filterMap fun k =>
    let ins := insAt c.a c.pr J k
    if ins.any (·.2.isNone) && ins.any (·.2.isSome) then some (J, k) else none

/-- `levelsK`'s verdict at the context `ck` (`pz`: with the parameter rule): no kept path reaches `B`, or
a kept dominator of `B` is an ORPHAN or a kid. -/
def verdict (pz : Bool) (c0 ck : Ctx) (B : Nat) (cp : Bool := false) : Bool :=
  let kv := knT (mkTab mkOne ck pz cp) mkOne ck pz cp
  let (dk, rk) := keptDl ck
  let R := reach c0.a
  !rk.getD B false || (dk.getD B []).any fun K =>
    (K != 0 && R.getD K false && (ck.pr.getD K []).isEmpty) || kidG kv ck 2 K B != 0

/-- ROBUST, memoized on the (sorted) set `xs` of join parameters whose value edges (at `ck0`) are excluded:
the old form, or the parameter rule and again, per `sigJoins` parameter, with its value edges excluded too
(`fuel` deep; at `0` only the old form).  A parameter leaves `sigJoins` once its value edges are excluded,
so `fuel` is `4 - xs.length` at every key. -/
partial def coverM (c0 ck0 : Ctx) (fuel : Nat) (xs : List (Nat × Nat)) (B : Nat) (cp : Bool := false) :
    StateM (Std.HashMap (List (Nat × Nat)) Bool) Bool := do
  match (← get)[xs]? with
  | some r => return r
  | none =>
    let ck := liveCtx ck0 fun P Y => xs.any fun (J, k) => (veOf ck0 J k).contains (P, Y)
    let r ← if verdict false c0 ck B cp then pure true
      else if fuel == 0 then pure false
      else if !verdict true c0 ck B cp then pure false
      else (sigJoins ck).allM fun jk =>
        coverM c0 ck0 (fuel - 1) ((jk :: xs).mergeSort fun a b => a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)) B cp
    modify (·.insert xs r)
    return r

/-- `coverM` from no exclusion. -/
def coverR (c0 : Ctx) (fuel : Nat) (ck : Ctx) (B : Nat) (cp : Bool := false) : Bool :=
  ((coverM c0 ck fuel [] B cp).run' {}).run

/-- The last level's context (`levelsK`'s with `pz`: exclusions from the old knowledge).  `tw` (track O50):
twin-free levels (`true`, O48b's execution) or the levels with twins (`false`, the Prop's `ExN`).  `cp` (track
O50e): the levels with COPY decisions (`Opt.Src.copy`, the Prop's `ExN _ _ true`).  `ge` (track O50k): and the
COPY guard as an edge (`Opt.GuardEdge`, the Prop's `ExN _ _ _ true`). -/
def lastCtx (kmax : Nat) (l : List (Nat × Blob)) (tw : Bool := true) (cp : Bool := false) (ge : Bool := false) :
    Option Ctx :=
  ((ctxsK tw mkOne 2 kmax l cp ge).getLast?).map (·.1)

/-- Per raw bad block `(B, plain parameter rule, robust)` at the last level `kmax`. -/
def levelsR (kmax fuel n : Nat) (l : List (Nat × Blob)) (tw : Bool := true) (cp : Bool := false)
    (ge : Bool := false) : List (Nat × Bool × Bool) :=
  let c0 := mkCtx l
  let bad := badBlocks n c0.a (reach c0.a)
  if bad.isEmpty then [] else
  match lastCtx kmax l tw cp ge with
  | none => []
  | some ck => bad.map fun B => (B, verdict false c0 ck B cp || verdict true c0 ck B cp, coverR c0 fuel ck B cp)

/-- Where the robust form fails at `B`: the chain of `sigJoins` parameters whose excluded world fails
(first failing one per depth; `[]` if the parameter rule itself fails). -/
def whyR (c0 : Ctx) : Nat → Ctx → Nat → List (Nat × Nat)
  | 0, _, _ => []
  | fuel + 1, ck, B =>
    match (sigJoins ck).find? fun (J, k) =>
        !coverR c0 fuel (liveCtx ck fun P Y => (veOf ck J k).contains (P, Y)) B with
    | some (J, k) => (J, k) :: whyR c0 fuel (liveCtx ck fun P Y => (veOf ck J k).contains (P, Y)) B
    | none => []

-- O44's four real straights, raw and after every pass: the robust form holds wherever the plain one does
-- (both everywhere); `sigJoins` at the last level: 3, 3, 1, 1
#guard realNoKid.all fun p => (maps (blks p)).all fun l => (levelsR 3 4 p.1 l).all fun x => x.2.1 && x.2.2
#guard realNoKid.map (fun p => ((lastCtx 3 (blks p)).map fun ck => (sigJoins ck).length).getD 0) == [3, 3, 1, 1]
-- `wits10`, raw and after every pass: robust exactly where plain, and both exactly where `aliasReads` holds
#guard wits10.all fun (l, n) => (maps l).all fun l' => let r := levelsR 3 4 n l'; r.all (·.2.1) == r.all (·.2.2)
#guard wits10.map (fun (l, n) => (levelsR 3 4 n l).all (·.2.2)) == wits10.map fun (l, n) => aliasReads n l

end KidParRobust
end SkaModel
end Formalization
