import lemmas.Ska.CompRingCall
import lemmas.Ska.CompStraightMap

/-! # `+coerce-soft`: the entry of a function finished with a pessimized need (LEDGER 10 `scc`)

On the final (`%done`) pass `member` of `+compile-scc-in` (`desk/lib/nock-compilation.hoon`, the
end of `member`) puts ``(finish `need-pessimized)`` when the kept join of `need-new` with the
entry's need is not `need-new`: `finish` then ends in `+coerce-soft` (line 6706) and the straight
has the pessimized need.  It happens on real code (8 of the 839 n-ary functions of `ream`,
`tools/hoon/pessreal.hoon`).

* `softConsM`: `+soft-cons` (line 5665), also used by `+soft-emit`.
* `coerceSoftW`: the walk of `+coerce-soft` over the pessimized need and the code's need: the
  entry need (registers by `re` where the pessimized need is wider) and `req`, the registers to
  take apart by tries with their needs.
* `coerceSoftM`: the arm: with a `req`, the subject by `+soft-cons` from the entry registers
  into the subject version of the bell itself (`%jsp`, `%jsf` with its ring) as `fail`, then one
  `+mono-try-call` per `req` entry in front of the block.
* `finPes`: the end of `finish` at `pessimized`: `+to-straight` of the block (`~`), or of what
  `+coerce-soft` returns.  The finishers (`finishLFCR`, `finishLFCS2`) end in it; at `none` it is
  `toStraightF` by `rfl` (`finPes_none`).

Checked against the compiler in `Ska/SccLoopPessCheck.lean`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]

/-- **`+soft-cons`** (line 5665): the callee's subject from `tom`, the need and the sock. -/
def softConsM (tom : List (Nat × Nat)) : Need → Nat → Sock → CM Map (List Pole × Nat)
  | ned, axe, k => match tom.lookup axe with
    | some r => pure ([], r)
    | none => match ned with
      | Need.this r => pure ([], r)
      | Need.both r _ _ => pure ([], r)
      | Need.none => do
        let r ← re
        match k with
        | Sock.mk _ d => pure ([Pole.imm d r], r)
        | Sock.void => crashM
      | Need.pair h t => do
        let (oh, rh) ← softConsM tom h (Hoon.pegF axe 2) (So.hed k)
        let (ot, rt) ← softConsM tom t (Hoon.pegF axe 3) (So.tel k)
        let r ← re
        pure (oh ++ ot ++ [Pole.con rh rt r], r)

/-- **The walk of `+coerce-soft`** (line 6706) at `need-pessimized` and `ned.nex`: the entry need
and `req`. -/
def coerceSoftW : NeedOrd → Need → List (Nat × Need) → CM Map (Need × List (Nat × Need))
  | NeedOrd.none, ned, req => if ned = Need.none then pure (Need.none, req) else crashM
  | NeedOrd.this, ned, req => match ned with
    | Need.this r => pure (Need.this r, req)
    | Need.none => do
      let r ← re
      pure (Need.this r, req)
    | n => do
      let r ← re
      pure (Need.this r, (r, n) :: req)
  | NeedOrd.pair p q, ned, req =>
    let go (h t : Need) : CM Map (Need × List (Nat × Need)) := do
      let (hed, req1) ← coerceSoftW p h req
      let (tel, req2) ← coerceSoftW q t req1
      if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.pair hed tel, req2)
    match ned with
    | Need.none => go Need.none Need.none
    | Need.pair h t => go h t
    | _ => crashM
  | NeedOrd.both p q, ned, req =>
    let go (r : Nat) (h t : Need) : CM Map (Need × List (Nat × Need)) := do
      let (hed, req1) ← coerceSoftW p h req
      let (tel, req2) ← coerceSoftW q t req1
      if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, req2)
    match ned with
    | Need.none => do
      let r ← re
      go r Need.none Need.none
    | Need.this r => go r Need.none Need.none
    | Need.pair h t => do
      let r ← re
      go r h t
    | Need.both r h t => go r h t

/-- **`+coerce-soft`** (line 6706) of `[need-pessimized [%next [[ned ~] ~ ~] ~ o]]` in the door of
the bell `b` whose ring in `call.cole` is `rin`: the entry need and the first block. -/
def coerceSoftM (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) : CM Map (Need × Nat) := do
  let (nd, req) ← coerceSoftW np ned []
  let g ← get
  if req = [] ∨ g.drop = true then pure (nd, o) else do
  let (kon, rub) ← softConsM [] nd 1 b.less
  let fail ← emit ⟨[], kon, jumpOpR b rin (some rub) []⟩
  let first ← req.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) o
  pure (nd, first)

/-- **The end of `finish` at `pessimized`** (`member` of `+compile-scc-in`): `+to-straight` of the
block at `~`, and of the product of `+coerce-soft` at a pessimized need (with the bell: the
subject version it falls to is its own, and `+soft-cons` reads its sock). -/
def finPes [HoonMapKeys Map] (ring : Bell → Option Noun) (pes : Option (Bell × NeedOrd)) (ned : Need) (o : Nat)
    (g : Gen Map) : Option (Straight Map) :=
  match pes with
  | Option.none => toStraightF g.cond g.blocks ned o
  | some (b, np) => (coerceSoftM b (ring b) np ned o g).bind fun ((nd, first), g') =>
      toStraightF g'.cond g'.blocks nd first

@[simp] theorem finPes_none [HoonMapKeys Map] (ring : Bell → Option Noun) (ned : Need) (o : Nat) (g : Gen Map) :
    finPes ring Option.none ned o g = toStraightF g.cond g.blocks ned o := rfl

end Comp
end SkaModel
end Formalization
