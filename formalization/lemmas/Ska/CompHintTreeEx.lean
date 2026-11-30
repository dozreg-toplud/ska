import lemmas.Ska.CompHintTree
import lemmas.Ska.CompHintFlat

/-!
# Instances of `CallTreeH` (README Gaps 24.12)

The contract at the top for three formulas with hints inside the class, and
`#guard`s that the model compiles them (`finishLUCH` is `some`, with the
environment of the dump, `envH`, `sndH`), so the contracts are not vacuous:

* `exNs`: `[11 %foo [2 [0 3] [0 2]]]` (a static hint not kept around an
  indirect call);
* `exCons`: `[[11 %foo [2 [0 3] [0 2]]] [0 3]]` (the hint as the head of a
  cons: hinted, so `+past` parks the tail's need);
* `exSeven`: `[7 [0 3] [11 [%foo [1 7]] [2 [0 1] [0 1]]]]` (a dynamic hint
  not kept, with a safe clue, as the `q` of `[7 p q]`).

None of the 39 dumped formulas is in the class: their hints not kept sit
around pure formulas (`[11 %foo [4 [0 3]]]`, `[11 [%foo [1 7]] [4 [0 3]]]`),
and the others are kept (`%bout`, `%xray`, `%spot`, `%hunk`, `%mean`, `%12`).
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

/-- `[1 k]` is a safe clue. -/
theorem ClueSafe.quote (lib : Lib) (P : Noun → Prop) (k : Noun) : ClueSafe lib P (C (A 1) k) :=
  ⟨fun _ h => ⟨k, quote_hq1 h⟩, fun _ => ⟨k, quote_hq2⟩⟩

/-- `%foo`, a tag neither `hint-static` nor `hint-dynamic`. -/
def tagFoo : Nat := 0x6f6f66

def indN (a b : Nat) : Nomm := Nomm.n2 (Nomm.n0 a) (Nomm.n0 b) Option.none

def exNs : Nomm := Nomm.n11s tagFoo (indN 3 2) (A 0)
def exCons : Nomm := Nomm.cons exNs (Nomm.n0 3)
def exSeven : Nomm := Nomm.n7 (Nomm.n0 3) (Nomm.n11d tagFoo (Nomm.n1 (A 7)) (indN 1 1) (A 0))

#guard (finishLUCH (S := LS) (Map := FM) envH sndH exNs).isSome
#guard (finishLUCH (S := LS) (Map := FM) envH sndH exCons).isSome
#guard (finishLUCH (S := LS) (Map := FM) envH sndH exSeven).isSome

section
variable {lib : Lib} {env : CallEnv} {N : Needs}

end

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

end Comp
end SkaModel
end Formalization
