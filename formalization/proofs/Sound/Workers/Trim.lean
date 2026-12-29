import proofs.Model.Ska.CutInput
import proofs.Model.Ska.CompUnproxy
import proofs.Sound.Optimizer.OptDead

/-!
# Backward walk of `+trim-worker`

Sets of registers are represented by lists with membership semantics, as in
`Opt.deadBody`. At the boundary the live mask of an absent (driver) entry
is constantly true. The walk reads the original blocks for every jump.
-/

namespace Formalization.SkaModel.Worker
open Opt Comp

abbrev Masks := Bell → Nat → Bool

def actuals (live : Masks) (b : Bell) := @select Nat (live b) 0

def trimPole (live : Masks) : Pole → Pole
  | .cal b v d => .cal b (actuals live b v) d
  | .caf b v d r => .caf b (actuals live b v) d r
  | .cam b v d k => .cam b (actuals live b v) d k
  | .hmp b v f => .hmp b (actuals live b v) f
  | .hme b v f => .hme b (actuals live b v) f
  | op => op

def observed (saw : List Nat) (i : Nat) := decide (i ∈ saw)

/-- Fold over reversed poles. Even if the output is dead, only an
assignment classified by `safeAssign` is eligible for deletion. -/
def body (live : Masks) : List Pole → List Pole → List Nat → List Pole × List Nat
  | [], acc, saw => (acc, saw)
  | op :: ops, acc, saw =>
    if (safeAssign op).any (fun d => !observed saw d) then body live ops acc saw
    else
      let p := trimPole live op
      body live ops (p :: acc) (poleRegs p ++ saw)

variable {Map : Type → Type} [HoonMap Map]

def edge (bl : Map Blob) (saw : List Nat) (j : Jmp) : Option Jmp := do
  let dest ← HoonMap.get bl j.there
  let args ← keptBy (observed saw) j.args dest.par
  return { j with args := args }

def finish (live : Masks) (bl : Map Blob) (saw : List Nat) : Termin → Option Termin
  | .jmp b v => some (.jmp b (actuals live b v))
  | .jmf b v r => some (.jmf b (actuals live b v) r)
  | .hop t => .hop <$> edge bl saw t
  | .clq s z o => return .clq s (← edge bl saw z) (← edge bl saw o)
  | .eqq l r z o => return .eqq l r (← edge bl saw z) (← edge bl saw o)
  | .brn s z o => return .brn s (← edge bl saw z) (← edge bl saw o)
  | .brz s z o => return .brz s (← edge bl saw z) (← edge bl saw o)
  | f => some f

def walk (live : Masks) (bl : Map Blob) :
    List Nat → Map Blob → List Nat → Option (Map Blob × List Nat)
  | [], out, saw => some (out, saw)
  | k :: ks, out, saw => do
    let b ← HoonMap.get bl k
    let f ← finish live bl saw b.fin
    let (ops, saw') := body live b.body.reverse [] (finRegs f ++ saw)
    let b' : Blob := ⟨b.par.filter (observed saw'), ops, f⟩
    walk live bl ks (HoonMap.put out k b') saw'

/-- Input keys of a successful worker walk, in the original numbering. -/
def demand (width : Nat) (saw : List Nat) (i : Nat) :=
  decide (i < width) && observed saw i

end Formalization.SkaModel.Worker
