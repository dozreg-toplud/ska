import core.Nock
import lemmas.Run.Model.Compiler.CompSetTreapKeys
import lemmas.Run.Model.Compiler.TreapList
import lemmas.Run.Model.Compiler.TreapMap
import lemmas.Run.Model.Fuel
import lemmas.Run.Model.Hoon.Axis
import lemmas.Run.Model.Hoon.Bits
import lemmas.Run.Model.Hoon.Canon
import lemmas.Run.Model.Hoon.DelBy
import lemmas.Run.Model.Hoon.MapModel
import lemmas.Run.Model.Hoon.Maps
import lemmas.Run.Model.Hoon.Mug
import lemmas.Run.Model.Hoon.Muk
import lemmas.Run.Model.Hoon.RepBy
import lemmas.Run.Model.Hoon.TapBy
import lemmas.Run.Model.Hoon.Treap
import lemmas.Run.Model.Ska.CollapseSpecSoft
import lemmas.Run.Model.Ska.CompCall
import lemmas.Run.Model.Ska.CompDirectM
import lemmas.Run.Model.Ska.CompLazy
import lemmas.Run.Model.Ska.CompLazyArms
import lemmas.Run.Model.Ska.CompLazyRun
import lemmas.Run.Model.Ska.CompLeap
import lemmas.Run.Model.Ska.CompModel
import lemmas.Run.Model.Ska.CompRingCall
import lemmas.Run.Model.Ska.CompStraightMap
import lemmas.Run.Model.Ska.CompTop
import lemmas.Run.Model.Ska.CompUnproxy
import lemmas.Run.Model.Ska.Contract
import lemmas.Run.Model.Ska.FolLoop
import lemmas.Run.Model.Ska.Interp
import lemmas.Run.Model.Ska.MedeSpec
import lemmas.Run.Model.Ska.Mink
import lemmas.Run.Model.Ska.NommSem
import lemmas.Run.Model.Ska.Sock
import lemmas.Run.Model.Ska.Types
import lemmas.Run.Model.Spec

/-! Definitions moved from `lemmas/Ska/CoerceSoft.lean` by `tools/run/split.py` (track RN1, 2026-12-10): the declarations that
the statements of `lemmas/Run` depend on, with no proof about them. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- `$soft-walk` (Hoon line 5849, the round of 2026-12-20): a noun to walk on the cold path of a soft call: its
register `src`, the need of the callee there, what the callee's bell knows there, the register `res` of the
result. -/
abbrev SoftWalk := Nat × Need × Sock × Nat

/-- **`+need-has-none`** (Hoon line 5853): the need has a part with nothing in it.  A `%this` and a `%both` take
their noun whole (and a `%lax` is no part of a callee's need). -/
def needHasNone : Need → Bool
  | Need.none => true
  | Need.pair h t => needHasNone h || needHasNone t
  | _ => false

/-- **`+soft-cons`** (Hoon line 5818): the callee's subject from `tom`, the need and the sock.  A noun of `tom`
is handed on as it is where the need below it has no part with nothing in it; else it is walked first
(`softWalkM`), into a fresh register, and the walk is produced in the first component (the round of
2026-12-20: the cold path builds the same noun whatever was taken apart before the call). -/
def softConsM (tom : List (Nat × Nat)) : Need → Nat → Sock → CM Map (List SoftWalk × List Pole × Nat)
  | ned, axe, k => match tom.lookup axe with
    | some r =>
      if needHasNone ned then do
        let res ← re
        pure ([(r, ned, k, res)], [], res)
      else pure ([], [], r)
    | none => match ned with
      | Need.this r => pure ([], [], r)
      | Need.both r _ _ => pure ([], [], r)
      | Need.none => do
        let r ← re
        match k with
        | Sock.mk _ d => pure ([], [Pole.imm d r], r)
        | Sock.void => crashM
      -- `%lax-in-a-shape`: the need of a callee holds no `%lax`
      | Need.lax _ _ _ _ => crashM
      | Need.pair h t => do
        let (wh, oh, rh) ← softConsM tom h (Hoon.pegF axe 2) (So.hed k)
        let (wt, ot, rt) ← softConsM tom t (Hoon.pegF axe 3) (So.tel k)
        let r ← re
        pure (wh ++ wt, oh ++ ot ++ [Pole.con rh rt r], r)

/-- **`+soft-walk-emit`** (Hoon line 5878): the blocks that put into `res` the noun of `src` as the callee gets
it on the cold path, then go on to `nxt`; produces the block to enter.  Along the callee's need a cell goes on
into its halves (a `%clq` test; the halves meet in the block `mer`, whose parameter is `res`) and an atom is
whole; where the need has nothing, what the callee's bell knows.  Where no part of the need has nothing there is
no block (and `res` is `src`: `softConsM` sees to that).  A `%this`, `%both` or `%lax` with `needHasNone` is
`!!` in the Hoon and cannot be. -/
def softWalkM : Nat → Need → Sock → Nat → Nat → CM Map Nat
  | src, ned, k, res, nxt =>
    if !needHasNone ned then pure nxt else
    match ned with
    | Need.none => (match k with
      | Sock.mk _ d => emit ⟨[], [Pole.imm d res], Termin.hop (jmp0 nxt)⟩
      | Sock.void => crashM)
    | Need.pair h t => do
      let mer ← emit ⟨[res], [], Termin.hop (jmp0 nxt)⟩
      let atm ← emit ⟨[], [], Termin.hop ⟨[some src], mer⟩⟩
      let rh ← re
      let rt ← re
      let ph ← (if needHasNone h then re else pure rh : CM Map Nat)
      let pt ← (if needHasNone t then re else pure rt : CM Map Nat)
      let c ← re
      let con ← emit ⟨[], [Pole.con ph pt c], Termin.hop ⟨[some c], mer⟩⟩
      let wt ← softWalkM rt t (So.tel k) pt con
      let wh ← softWalkM rh h (So.hed k) ph wt
      let cel ← emit ⟨[], (if h = Need.none then [] else [Pole.hed src rh]) ++
        (if t = Need.none then [] else [Pole.tal src rt]), Termin.hop (jmp0 wh)⟩
      emit ⟨[], [], Termin.clq src (jmp0 cel) (jmp0 atm)⟩
    | _ => crashM

/-- **`+soft-walks`** (Hoon line 5862): the walks in front of the block `nxt`, the last one emitted first, so
that they run in the order of the list; produces the block to enter. -/
def softWalksM (wal : List SoftWalk) (nxt : Nat) : CM Map Nat :=
  wal.foldrM (fun (j : SoftWalk) n => softWalkM j.1 j.2.1 j.2.2.1 j.2.2.2 n) nxt

end Comp
end SkaModel
end Formalization
