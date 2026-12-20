import lemmas.Run.Model.Ska.CoerceSoft
import lemmas.Run.Model.Ska.ToStraight

/-! # The arm `+coerce-soft` and the end of `finish` (track MOD, 2026-12-17)

The model of the arm `+coerce-soft` (Hoon line 6673 of `desk/lib/nock-compilation.hoon`): the entry of a function
whose shape is wider than its code wants.  `coerceSoftW` is its walk over the pessimized shape and the code's need
(6679 to 6726), `coerceSoftM` the arm (with `+soft-cons`, `softConsM`, and `+mono-try-call`, `monoTryCall`, of the
tree that builds), `finPes` the end of `finish` in `member` of `+compile-scc-in` (3603 to 3608): `+to-straight` of
the block at `~`, of the product of `+coerce-soft` at a pessimized shape.  The text was `lemmas/Ska/CoerceSoft.lean`
(behind the old chain, which does not build); it was read against the Hoon again.

Crash sites (each is `none` here, at the same place):
* `+coerce-soft`: `%lax-in-a-shape` (6681, 6711); `?>  ?=(%none -.ned.nex)` (6683); `?@  -.ned.nex  !!` (6696);
  `?<  &(?=(%none -.hed) ?=(%none -.tel))` (6705, 6724); and the sites of `+soft-cons` (5808: the sock is `%void`
  where the need is `%none`, `%lax-in-a-shape`) and of `+mono-try-call` (7330: `%lax-in-a-shape`, `?<  =(r r.ned)`),
  which are in their models. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]


/-- **The walk of `+coerce-soft`** (Hoon line 6673) at `need-pessimized` and `ned.nex`: the entry need
and `req`. -/
def coerceSoftW : NeedOrd → Need → List (Nat × Need) → CM Map (Need × List (Nat × Need))
  | NeedOrd.none, ned, req => if ned = Need.none then pure (Need.none, req) else crashM
  | NeedOrd.lax _ _, _, _ => crashM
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
    | Need.lax _ _ _ _ => crashM
    | Need.both r h t => go r h t

/-- **`+coerce-soft`** (Hoon line 6772) of `[need-pessimized [%next [[ned ~] ~ ~] ~ o]]` in the door of
the bell `b` whose ring in `call.cole` is `rin`: the entry need and the first block. -/
def coerceSoftM (b : Bell) (rin : Option Noun) (np : NeedOrd) (ned : Need) (o : Nat) : CM Map (Need × Nat) := do
  let (nd, req) ← coerceSoftW np ned []
  let g ← get
  if req = [] ∨ g.drop = true then pure (nd, o) else do
  -- no noun of this function's is in the subject: the list of walks is empty and is ignored (Hoon 6903)
  let (_, kon, rub) ← softConsM [] nd 1 b.less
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

end Comp
end SkaModel
end Formalization
