import proofs.Model.Ska.NommSem
import proofs.Sound.Analysis.AppMask

/-!
# The answer of the abstract evaluator `+ev`

`fol-loop` tries a direct call with `+eval:ev`.  `EvEnd` is what the run answers (`+$ev-end`), and `EvOK` is what the
proof asks of an answer.  The answers of the model of `+eval:ev` have it: `evalM_sound` (`proofs/Total/EvSound.lean`).

`EvOK` is about the nouns that reach the call (`RSub`), not about every noun that fits the sock of the call's subject:
`+ev` takes a part for a cell because its provenance says that the caller made it, and does not pin it.
-/

namespace Formalization
namespace SkaModel

open Nock

/-- **What holds of a noun `z` that a run reaches** from the subject `X'`
of the code requirement `app:ca W bus`, with the sock-annotated noun `a`. -/
structure RP (bus : Sock) (W : Cape) (a : Anno) (X' z : Noun) : Prop where
  req : Fits (Ca.app W bus) X'
  prov : ProvR X' a.sock a.src z
  stat : StatOK bus a.sock a.src

/-- The nouns that a run reaches with the sock-annotated noun `a`. -/
def RSub (bus : Sock) (W : Cape) (a : Anno) : Noun → Prop := fun z => ∃ X', RP bus W a X' z

/-- `+sock-of:ev`: what is known of the value `v`, where `suk` is what is known of the subject that the fold
began with.  `none` is a crash (`+pull:so` at axis 0). -/
def evSockOf (suk : Sock) : EvVal → Option Sock
  | EvVal.konst n => some (Sock.mk Cape.yes n)
  | EvVal.rest a => So.pull suk a
  | EvVal.pair h t => (evSockOf suk h).bind fun h => (evSockOf suk t).map fun t => So.knit h t

/-- `+spring-of:ev`: where the value `v` is from in the subject that the fold began with. -/
def evSpringOf : EvVal → Noun
  | EvVal.konst _ => A 0
  | EvVal.rest a => A a
  | EvVal.pair h t => Pi.cons (evSpringOf h) (evSpringOf t)

/-- No part of the value is at the axis 0 of the subject. -/
def EvVal.NoAx0 : EvVal → Prop
  | EvVal.konst _ => True
  | EvVal.rest a => a ≠ 0
  | EvVal.pair h t => h.NoAx0 ∧ t.NoAx0

/-- `+$ev-end`: the run ended in a noun known whole, in one known in part, or nowhere.  `rid` is what it read of the
subject, `fas` are the registrations it made, latest first, and `used` is its fuel. -/
inductive EvEnd where
  | full (pro : Noun) (rid : Cape) (fas : List (Sock × Sock)) (used : Nat)
  | part (val : EvVal) (sok : Sock) (src : Noun) (rid : Cape) (fas : List (Sock × Sock)) (used : Nat)
  | fail (used : Nat)

/-- **An answer of `+eval` for a call of `f` on `sub` is right**, at every place the call can stand: in a function with
the subject sock `bus` whose pins `W` cover what the run read.

* `full`: the formula returns `pro` on every noun that reaches the call, and the runs end at the same fuels.
* `part`: every product of the formula there is what `val` denotes, and the sock and the provenance of the answer are
  those of `val`. -/
def EvOK (sub : Anno) (f : Noun) : EvEnd → Prop
  | EvEnd.full pro rid _ _ => ∀ lib bus W, WellFormed bus → (∀ q, (distribute rid sub.src).Has q → W.Has q) →
      (∀ y gul, RSub bus W sub y → Mink lib gul [] y f (Tone.zero pro)) ∧ FuelSame lib (RSub bus W sub) f
  | EvEnd.part val sok src rid _ _ =>
      (∀ lib bus W, WellFormed bus → (∀ q, (distribute rid sub.src).Has q → W.Has q) →
        ∀ y gul z, RSub bus W sub y → Mink lib gul [] y f (Tone.zero z) → val.denote y = some z) ∧
      val.NoAx0 ∧ evSockOf sub.sock val = some sok ∧ src = evSpringOf val ∧ sok ≠ Sock.void
  | EvEnd.fail _ => True

end SkaModel
end Formalization
