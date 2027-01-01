import proofs.Model.Ska.CollapseSpecSoft
import proofs.Model.Ska.CompCall

/-! Definitions only (products in parts): the arms of `+comp` that give and receive a product in parts,
`+rets-mine`, `+callee-rets`, `+rets-need`, `+rets-regs`, `rtls`, `+done-next`, `+simple-next`, `+spread`,
`+whole-of` and `+conv` of `nock-compilation.hoon`, arm for arm.  Nothing is proved here.  The laws are in
`proofs/Sound/Run`.

A crash of the Hoon is `none`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- `+rets-mine`: the shape the function that is compiled returns its product in; a function of its whole
subject (`mono` `&`) returns one noun. -/
def retsMine (mono : Bool) (env : CallEnv) : Rets := if mono then Rets.one else env.mine

/-- `+callee-rets`: the shape a callee returns its product in.  A memoized call produces one noun.  `none` is
the crash `%rets-missing-callee`. -/
def calleeRets (env : CallEnv) (b : Bell) (key : Option Noun) : Option Rets :=
  match key with
  | some _ => some Rets.one
  | Option.none => env.rets b

/-- `+rets-need`: registers for the parts of a product, as a need. -/
def retsNeed : Rets → CM Map Need
  | Rets.one => do
      let r ← re
      pure (Need.this r)
  | Rets.pair p q => do
      let h ← retsNeed p
      let t ← retsNeed q
      pure (Need.pair h t)

/-- The loop of `+rets-regs`: `n` fresh registers, in the order they are made. -/
def regsN : Nat → CM Map (List Nat)
  | 0 => pure []
  | n + 1 => do
      let r ← re
      let rs ← regsN n
      pure (r :: rs)

/-- `+rets-regs`: fresh registers for a shape, in the order of its registers. -/
def retsRegs (ret : Rets) : CM Map (List Nat) := regsN ret.size

/-- The loop of `rtls`, from the index `i`. -/
def rtlsFrom : Nat → List Nat → List Pole
  | _, [] => []
  | i, r :: rs => Pole.rtl i r :: rtlsFrom (i + 1) rs

/-- `rtls`: the parts of the product of a call after the first, into their registers: the ops that follow the
call. -/
def rtls (regs : List Nat) : List Pole := rtlsFrom 1 regs

/-- `+done-next`: the goal of a product that is returned, in one register (`%don`) or in the parts of the
shape (`%dox`).  The crash on a shape without a register (`?>  ?=(^ v)`) is `none`. -/
def doneNext : Rets → CM Map (NextL S)
  | Rets.one => do
      let r ← re
      let o ← emit ⟨[], [], Termin.don r⟩
      pure ⟨ofSure ⟨Need.this r, HoonSet.empty⟩, jmp0 o⟩
  | Rets.pair p q => do
      let ned ← retsNeed (Rets.pair p q)
      let v := flattenNeed ned
      if v = [] then fun _ => Option.none else do
      let o ← emit ⟨[], [], Termin.dox v (Rets.pair p q)⟩
      pure ⟨ofSure ⟨ned, HoonSet.empty⟩, jmp0 o⟩

/-- `+simple-next` of a function that returns in the shape `mine`: `+done-next` at `%done`.  At the shape `~`
it is `simpleNextL` (by `rfl`). -/
def simpleNextM (mine : Rets) (goal : CGoalL S) : CM Map (NextL S) :=
  match mine with
  | Rets.one => simpleNextL goal
  | Rets.pair p q =>
    match goal with
    | CGoalL.done => doneNext (Rets.pair p q)
    | g => simpleNextL g

/-- `+spread`: a product received in parts.  The lazy need of the product is split along the shape of the
callee as that of an autocons is (`+split`), the tail first, and each part is collapsed to one register
(`+kerf`).  The registers of the parts and the block to go to. -/
def spread : NextL S → Rets → CM Map (List Nat × Nat)
  | nex, Rets.one => do
      let (o, r) ← kerf nex
      pure ([r], o)
  | nex, Rets.pair p q => do
      let (hed, tel, o) ← splitL nex
      let (rt, ot) ← spread ⟨tel, jmp0 o⟩ q
      let (rh, oh) ← spread ⟨hed, jmp0 ot⟩ p
      pure (rh ++ rt, oh)

/-- `+spread` reading `soft.gen` and `sofp.gen` (`splitLS`, `kerfS`). -/
def spreadS : NextL S → Rets → CMS Map (List Nat × Nat)
  | nex, Rets.one => do
      let (o, r) ← kerfS nex
      pure ([r], o)
  | nex, Rets.pair p q => do
      let (hed, tel, o) ← splitLS nex
      let (rt, ot) ← spreadS ⟨tel, jmp0 o⟩ q
      let (rh, oh) ← spreadS ⟨hed, jmp0 ot⟩ p
      pure (rh ++ rt, oh)

/-- `+whole-of`: the ops that cons the parts `v` of a product of the shape `ret`, and the register of the
product.  The crash on an empty list at a leaf (`?>  ?=(^ v)`) is `none`. -/
def wholeOf : Rets → List Nat → CM Map (List Pole × Nat)
  | Rets.one, [] => fun _ => Option.none
  | Rets.one, r :: _ => pure ([], r)
  | Rets.pair p q, v => do
      let (op, dp) ← wholeOf p (v.take p.size)
      let (oq, dq) ← wholeOf q (v.drop p.size)
      let d ← re
      pure (op ++ oq ++ [Pole.con dp dq d], d)

/-- `+conv`: the ops that take the noun in `r` apart into the registers `v` by the shape `ret`.  The crash on an
empty list at a leaf (`?>  ?=(^ v)`) is `none`. -/
def conv : Nat → Rets → List Nat → CM Map (List Pole)
  | _, Rets.one, [] => fun _ => Option.none
  | r, Rets.one, x :: _ => pure [Pole.mov r x]
  | r, Rets.pair p q, v => do
      let h ← re
      let t ← re
      let op ← conv h p (v.take p.size)
      let oq ← conv t q (v.drop p.size)
      pure (Pole.cel r :: Pole.hed r h :: Pole.tal r t :: (op ++ oq))

/-- The head and the rest of a list of registers that is not empty (`?>  ?=(^ regs)`). -/
def lest (regs : List Nat) : CM Map (Nat × List Nat) :=
  match regs with
  | [] => fun _ => Option.none
  | r :: rs => pure (r, rs)

/-- **The block of a call whose product is received in the parts of `ret`** (case `%2` of `+run`, `mono` `|`):
`+simple-next`, `+spread` on its need, and the call `op` into the first register with the `%rtl` of the others
behind it, then on to the block of `+spread`.  The label of the block, the registers and the block of `+spread`. -/
def recvBlock (mine ret : Rets) (op : Nat → Pole) (goal : CGoalL S) : CM Map (Nat × List Nat × Nat) := do
  let nex ← simpleNextM mine goal
  let (regs, out) ← spread nex ret
  let (r0, rest) ← lest regs
  let o ← emit ⟨[], op r0 :: rtls rest, Termin.hop (jmp0 out)⟩
  pure (o, regs, out)

/-- `recvBlock` reading `soft.gen` and `sofp.gen` (`spreadS`). -/
def recvBlockS (mine ret : Rets) (op : Nat → Pole) (goal : CGoalL S) : CMS Map (Nat × List Nat × Nat) := do
  let nex ← liftS (simpleNextM mine goal)
  let (regs, out) ← spreadS nex ret
  let (r0, rest) ← liftS (lest regs)
  let o ← liftS (emit ⟨[], op r0 :: rtls rest, Termin.hop (jmp0 out)⟩)
  pure (o, regs, out)

/-- `+soft-back`: a block that does `kon` and then runs the subject version of `b` on the subject in `rub`, in
place of the rest of this function.  The subject version returns one noun.  Where this function returns its
product in parts (`mine`), the subject version is called, not jumped to, and its product is taken apart for them
(`+conv`), then returned by `%dox`. -/
def softBack (mine : Rets) (kon : List Pole) (b : Bell) (rin : Option Ring) (rub : Nat) : CM Map Nat :=
  match mine with
  | Rets.one => emit ⟨[], kon, match rin with
      | Option.none => Termin.jsp b rub
      | some u => Termin.jsf b rub u⟩
  | Rets.pair p q => do
      let w ← re
      let v ← retsRegs (Rets.pair p q)
      let _ ← lest v
      let ops ← conv w (Rets.pair p q) v
      emit ⟨[], kon ++ [match rin with
        | Option.none => Pole.csl b rub w
        | some u => Pole.csf b rub w u] ++ ops, Termin.dox v (Rets.pair p q)⟩

/-- The moves `[%mov a b]` of `+soft-emit` over the registers `mer` and `pros.s`, pair by pair.  `none` is the
crash where `pros.s` is the shorter list (`?>  ?=(^ b)`). -/
def movsOf : List Nat → List Nat → Option (List Pole)
  | [], _ => some []
  | _ :: _, [] => Option.none
  | a :: as, b :: bs => (movsOf as bs).map fun l => Pole.mov a b :: l

end Comp
end SkaModel
end Formalization
