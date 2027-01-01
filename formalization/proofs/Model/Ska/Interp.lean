import core.Nock
import proofs.Model.Fuel
import proofs.Model.Ska.Mink
import proofs.Model.Ska.Types
import proofs.Model.Spec

/-! Definitions only: the declarations that the statements of `proofs/Sound/Run` depend on, with no proof
about them.  They were taken out of `proofs/Sound/Interpreter/Interp.lean`, which holds the declarations that go with them. -/

namespace Formalization
namespace SkaModel

open Nock

/-- What a function asks of the core around it: a call of a bell (`mono` tells whether the
subject goes whole, in one register) on argument values with the caller's
trace, and an indirect call `.*(u f)`, which both take the scry gate; and the shape that a state
has for a bell, `(~(get by rets.cache.state) a)`, which `+eval-blob` reads behind a call of a
function that returns its product in parts. -/
structure Oracle (σ : Type) where
  call : σ → Bell → Bool → List Noun → Trace → Noun → Option (Tone × σ)
  nok : σ → Noun → Noun → Noun → Option (Tone × σ)
  rets : σ → Bell → Option Rets

section
variable {Map : Type → Type} [HoonMap Map]

/-- `+read`: `(~(got by regs) r)`, which must be a value: a crash if the
register is not there or is poisoned. -/
def read (r : Nat) (regs : Map (Option Noun)) : Option Noun :=
  match HoonMap.get regs r with
  | some (some v) => some v
  | _ => none

/-- `+store`: `(~(put by regs) r `v)`. -/
def store (r : Nat) (v : Noun) (regs : Map (Option Noun)) : Map (Option Noun) :=
  HoonMap.put regs r (some v)

/-- `+move`: `(~(put by regs) d (~(got by regs) s))`, which copies a value or
poison, and crashes if `s` is not there. -/
def move (s d : Nat) (regs : Map (Option Noun)) : Option (Map (Option Noun)) :=
  (HoonMap.get regs s).map fun u => HoonMap.put regs d u

/-- `(~(put by regs) p ~)`: the register `p` is poisoned. -/
def poison (p : Nat) (regs : Map (Option Noun)) : Map (Option Noun) := HoonMap.put regs p none

/-- The loop of `+eval-pass`: an argument `~` poisons its parameter, a
register is moved to it. -/
def evalPassLoop : List (Option Nat) → List Nat → Map (Option Noun) → Option (Map (Option Noun))
  | [], par, regs => if par = [] then some regs else none
  | _ :: _, [], _ => none
  | a :: args, p :: par, regs =>
      (match a with
       | none => some (poison p regs)
       | some r => move r p regs).bind (evalPassLoop args par)

/-- `+eval-pass`: the arguments of a jump to the parameters of a block.  It
checks that no argument is a parameter. -/
def evalPass (args : List (Option Nat)) (par : List Nat) (regs : Map (Option Noun)) :
    Option (Map (Option Noun)) :=
  if args.all (fun a => match a with | none => true | some r => !par.contains r) then
    evalPassLoop args par regs
  else none

/-- `pop`: `+.trace`, a crash on an empty trace. -/
def popTrace : Trace → Option Trace
  | [] => none
  | _ :: t => some t

variable {σ : Type}

/-- After a call: `%0` stores the product, `%1` and `%2` end the block. -/
def afterCall (st : σ) (regs : Map (Option Noun)) (trace : Trace) (d : Nat) :
    Tone → Option (Tone × Map (Option Noun) × Trace × σ)
  | Tone.zero p => some (Tone.zero (A 0), store d p regs, trace, st)
  | Tone.one b => some (Tone.one b, regs, trace, st)
  | Tone.two tr => some (Tone.two tr, regs, trace, st)

/-- The ops of `+eval-pole` that do not leave the function: they change the
registers and the trace only.  `fine` is `[%0 ~]`, `boom` is `[%2 trace]`; a
crash of the Hoon (a register that is not there, the head of an atom, a pop
of an empty trace, a scry gate that crashes) is `none`.  The ops that leave
the function, `%nok` and the calls, are not local; `execPole` runs them. -/
def localPole (lib : Lib) (scry : Noun) (pole : Pole) (regs : Map (Option Noun)) (trace : Trace) :
    Option (Tone × Map (Option Noun) × Trace) :=
  let fine := fun (regs : Map (Option Noun)) (trace : Trace) => some (Tone.zero (A 0), regs, trace)
  let boom := some (Tone.two trace, regs, trace)
  match pole with
  | Pole.imm n d => fine (store d n regs) trace
  | Pole.mov s d => (move s d regs).bind fun r => fine r trace
  | Pole.inc s d => (read s regs).bind fun v =>
      match v with
      | Noun.cell _ _ => boom
      | Noun.atom a => fine (store d (A (a + 1)) regs) trace
  | Pole.con h t d => (read h regs).bind fun vh => (read t regs).bind fun vt =>
      fine (store d (C vh vt) regs) trace
  | Pole.hed s d => (read s regs).bind fun v =>
      match v with
      | Noun.cell x _ => fine (store d x regs) trace
      | Noun.atom _ => none
  | Pole.tal s d => (read s regs).bind fun v =>
      match v with
      | Noun.cell _ y => fine (store d y regs) trace
      | Noun.atom _ => none
  | Pole.cel p => (read p regs).bind fun v =>
      match v with
      | Noun.atom _ => boom
      | Noun.cell _ _ => fine regs trace
  | Pole.lob p => (read p regs).bind fun v =>
      if v = A 0 ∨ v = A 1 then fine regs trace else boom
  | Pole.equ l r => (read l regs).bind fun _ => (read r regs).bind fun _ => fine regs trace
  | Pole.hsp _ _ => fine regs trace
  | Pole.hse _ _ => fine regs trace
  | Pole.hdp _ _ _ => fine regs trace
  | Pole.hde _ _ _ => fine regs trace
  | Pole.htp n p _ => (read p regs).bind fun v => fine regs ((n.toNat, v) :: trace)
  | Pole.hmp a v _ => (v.mapM (read · regs)).bind fun vs =>
      fine regs ((Tag.meaf, C a.toNoun (listNoun id vs)) :: trace)
  | Pole.hcp n _ => fine regs ((Tag.meac, n) :: trace)
  | Pole.hte => (popTrace trace).bind fun t => fine regs t
  | Pole.spy e p d =>
      if scry = A 0 then boom else
      (read e regs).bind fun ref => (read p regs).bind fun pax =>
        (lib.slam scry (C ref pax)).bind fun res => (scryDecode res).bind fun dr =>
          match dr with
          | ScryRes.block => some (Tone.one pax, regs, trace)
          | ScryRes.hunk =>
              some (Tone.two ((Tag.hunk, C ref pax) :: trace), regs, (Tag.hunk, C ref pax) :: trace)
          | ScryRes.val v => fine (store d v regs) trace
  | _ => none

/-- `+eval-pole`: one op.  `%nok` is `+eval-top` (the oracle's `nok`) with
an empty trace, whose trace on a crash goes on top of ours; the calls are the
oracle's `call`.  The other ops are `localPole`. -/
def execPole (lib : Lib) (O : Oracle σ) (scry : Noun) (st : σ) (pole : Pole)
    (regs : Map (Option Noun)) (trace : Trace) : Option (Tone × Map (Option Noun) × Trace × σ) :=
  match pole with
  | Pole.nok u f d => (read u regs).bind fun vu => (read f regs).bind fun vf =>
      (O.nok st vu vf scry).bind fun (ton, st') =>
        match ton with
        | Tone.zero p => some (Tone.zero (A 0), store d p regs, trace, st')
        | Tone.one b => some (Tone.one b, regs, trace, st')
        | Tone.two tr => some (Tone.two (tr ++ trace), regs, trace, st')
  | Pole.cal a v d => (v.mapM (read · regs)).bind fun vs =>
      (O.call st a false vs trace scry).bind fun (ton, st') => afterCall st' regs trace d ton
  | Pole.caf a v d _ => (v.mapM (read · regs)).bind fun vs =>
      (O.call st a false vs trace scry).bind fun (ton, st') => afterCall st' regs trace d ton
  | Pole.cam a v d _ => (v.mapM (read · regs)).bind fun vs =>
      (O.call st a false vs trace scry).bind fun (ton, st') => afterCall st' regs trace d ton
  | Pole.csl a s d => (read s regs).bind fun vs =>
      (O.call st a true [vs] trace scry).bind fun (ton, st') => afterCall st' regs trace d ton
  | Pole.csf a s d _ => (read s regs).bind fun vs =>
      (O.call st a true [vs] trace scry).bind fun (ton, st') => afterCall st' regs trace d ton
  | Pole.csm a s d _ => (read s regs).bind fun vs =>
      (O.call st a true [vs] trace scry).bind fun (ton, st') => afterCall st' regs trace d ton
  | _ => (localPole lib scry pole regs trace).map fun (ton, regs', trace') => (ton, regs', trace', st)

/-! ## The parts of a product behind a call

The body loop of `+eval-blob`, behind an op that returned `%0`.  If the op is a `%cal` or a `%caf` of the bell
`a`, the loop reads `sap = (~(gut by rets.cache.state) a ~)` in the state the call left.  With `sap` other than `~`
the register of the call holds the product whole; the loop takes it apart by `sap` (`+eval-parts`), puts part 0
in that register, gives part `i` to each `[%rtl i r]` that stands right behind, and goes on behind them.  A
`%rtl` met anywhere else is a crash of `+eval-pole` (`localPole` gives `none`). -/

/-- The loop over the `%rtl` ops right behind a call: each takes its part (`snag`, a crash past the last part).
Gives the registers and the ops left. -/
def rtlLoop (parts : List Noun) : Map (Option Noun) → List Pole → Option (Map (Option Noun) × List Pole)
  | regs, Pole.rtl i d :: bod => (parts[i]?).bind fun v => rtlLoop parts (store d v regs) bod
  | regs, bod => some (regs, bod)

/-- Behind a call into the register `d` of a callee of the shape `sap`.  With `~` nothing is done.  Else the
product is read from `d` and taken apart (`+eval-parts`, a crash on an atom where the shape has a pair), part 0
is stored in `d`, and the `%rtl` ops right behind take theirs. -/
def takeCall (sap : Rets) (d : Nat) (regs : Map (Option Noun)) (bod : List Pole) :
    Option (Map (Option Noun) × List Pole) :=
  match sap with
  | Rets.one => some (regs, bod)
  | Rets.pair _ _ => (read d regs).bind fun w => (sap.parts w).bind fun parts =>
      (parts[0]?).bind fun v => rtlLoop parts (store d v regs) bod

/-- Behind the op `p` that returned `%0`, with `R` the entries of `rets.cache` in the state it left: the
registers and the ops of the body that the loop goes on with.  Only `%cal` and `%caf` take a product apart; a
memoized call and a call by the whole subject leave it whole. -/
def takeParts (R : Bell → Option Rets) (p : Pole) (regs : Map (Option Noun)) (bod : List Pole) :
    Option (Map (Option Noun) × List Pole) :=
  match p with
  | Pole.cal a _ d => takeCall ((R a).getD Rets.one) d regs bod
  | Pole.caf a _ d _ => takeCall ((R a).getD Rets.one) d regs bod
  | _ => some (regs, bod)

/-- `?=([%11 %bare *] f)`: a formula under a `%bare` hint. -/
def isBare : Noun → Bool
  | Noun.cell (Noun.atom 11) (Noun.cell (Noun.atom t) _) => t == Tag.bare
  | _ => false

end

end SkaModel
end Formalization
