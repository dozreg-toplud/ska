import proofs.Model.Ska.CoerceSoft
import proofs.Model.Ska.CoerceLazy
import proofs.Model.Ska.ToStraight
import proofs.Model.Ska.CompRets

/-! # The arm `+coerce-soft` and the end of `finish`

The model of the arm `+coerce-soft` (`desk/lib/nock-compilation.hoon`): the entry of a function
whose shape is wider than its code wants.  `coerceSoftW` is its walk over the pessimized shape and the code's need
(with `kon`: where the pessimized shape has a noun in parts alone, `+held-out`, and the code wants it whole, the
noun is consed on entry by `+whole-need` and moved to the register the code reads it from),
`coerceSoftM` the arm (with `+soft-cons`, `softConsM`, and `+mono-try-call`, `monoTryCall`, of the
tree that builds), `finPes` the end of `finish` in `member` of `+compile-scc-in` (3690 to 3695): `+to-straight` of the
block at `~`, of the product of `+coerce-soft` at a pessimized shape.

Crash sites (each is `none` here, at the same place):
* `+coerce-soft`: `%lax-in-a-shape`; `?>  ?=(%none -.ned.nex)`;
  `?<  &(?=(%none -.hed) ?=(%none -.tel))` (twice); `?>  ?=(%both -.bot)` and the sites of `+whole-need`
  (`%whole-need-none`, `%whole-need-top`); and the sites of `+soft-cons` (5902: the sock is `%void`
  where the need is `%none`, `%lax-in-a-shape`) and of `+mono-try-call` (7424: `%lax-in-a-shape`, `?<  =(r r.ned)`),
  which are in their models. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {Map : Type → Type} [HoonMap Map]


/-- **The walk of `+coerce-soft`** at `need-pessimized` and `ned.nex`: the entry need, `req`
and `kon`.  At a cell of the pessimized shape against a register `w` of the code (`%this` or `%both`): the
noun is consed of the parts of the entry need (`+whole-need`, which gives a `%both`: `?>  ?=(%both -.bot)`)
and moved to `w`; the entry need keeps the plain cell. -/
def coerceSoftW : NeedOrd → Need → List (Nat × Need) → List Pole →
    CM Map (Need × List (Nat × Need) × List Pole)
  | NeedOrd.none, ned, req, kon => if ned = Need.none then pure (Need.none, req, kon) else crashM
  | NeedOrd.lax _ _, _, _, _ => crashM
  | NeedOrd.this, ned, req, kon => match ned with
    | Need.this r => pure (Need.this r, req, kon)
    | Need.none => do
      let r ← re
      pure (Need.this r, req, kon)
    | n => do
      let r ← re
      pure (Need.this r, (r, n) :: req, kon)
  | NeedOrd.pair p q, ned, req, kon =>
    let go (w : Option Nat) (h t : Need) : CM Map (Need × List (Nat × Need) × List Pole) := do
      let (hed, req1, kon1) ← coerceSoftW p h req kon
      let (tel, req2, kon2) ← coerceSoftW q t req1 kon1
      if hed = Need.none ∧ tel = Need.none then crashM else
      match w with
      | Option.none => pure (Need.pair hed tel, req2, kon2)
      | some w => do
        let (bot, ops) ← wholeNeed (Need.pair hed tel)
        match bot with
        | Need.both r _ _ => pure (Need.pair hed tel, req2, kon2 ++ ops ++ [Pole.mov r w])
        | _ => crashM
    match ned with
    | Need.lax _ _ _ _ => crashM
    | Need.none => go Option.none Need.none Need.none
    | Need.this r => go (some r) Need.none Need.none
    | Need.pair h t => go Option.none h t
    | Need.both r h t => go (some r) h t
  | NeedOrd.both p q, ned, req, kon =>
    let go (r : Nat) (h t : Need) : CM Map (Need × List (Nat × Need) × List Pole) := do
      let (hed, req1, kon1) ← coerceSoftW p h req kon
      let (tel, req2, kon2) ← coerceSoftW q t req1 kon1
      if hed = Need.none ∧ tel = Need.none then crashM else pure (Need.both r hed tel, req2, kon2)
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

/-- **`+coerce-soft`** of `[need-pessimized [%next [[ned ~] ~ ~] ~ o]]` in the door of
the bell `b` whose ring in `call.cole` is `rin`: the entry need and the first block.  The conses `kon` of the
walk are a block of their own in front of `o` (`body`), past the tries.  `mine` is `mine.gen`, the shape this
function returns in: the block `fail` is `+soft-back` (a jump by subject at the shape `~`, else the call by
subject with `+conv` and `%dox` behind it). -/
def coerceSoftM (mine : Rets) (b : Bell) (rin : Option Ring) (np : NeedOrd) (ned : Need) (o : Nat) :
    CM Map (Need × Nat) := do
  let (nd, req, kon) ← coerceSoftW np ned [] []
  let g ← get
  let body ← (if kon = [] ∨ g.drop = true then pure o else emit ⟨[], kon, Termin.hop (jmp0 o)⟩ : CM Map Nat)
  if req = [] ∨ g.drop = true then pure (nd, body) else do
  -- no noun of this function's is in the subject: the list of walks is empty and is ignored
  let (_, kon', rub) ← softConsM [] nd 1 b.less
  let fail ← softBack mine kon' b rin rub
  let first ← req.foldlM (fun nxt (r, n) => monoTryCall n nxt r fail) body
  pure (nd, first)

/-- **The end of `finish` at `pessimized`** (`member` of `+compile-scc-in`): `+to-straight` of the
block at `~`, and of the product of `+coerce-soft` at a pessimized need (with the bell: the
subject version it falls to is its own, and `+soft-cons` reads its sock). -/
def finPes [HoonMapKeys Map] (ring : Bell → Option Ring) (mine : Rets) (pes : Option (Bell × NeedOrd)) (ned : Need)
    (o : Nat) (g : Gen Map) : Option (Straight Map) :=
  match pes with
  | Option.none => toStraightF g.cond g.blocks ned o
  | some (b, np) => (coerceSoftM mine b (ring b) np ned o g).bind fun ((nd, first), g') =>
      toStraightF g'.cond g'.blocks nd first

end Comp
end SkaModel
end Formalization
