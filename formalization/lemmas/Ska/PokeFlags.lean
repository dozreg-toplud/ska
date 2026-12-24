import lemmas.Ska.Know
import lemmas.Ska.EvalFin

/-!
# The flags of `code`: `+eval-finalized` and the SCC loop of `+ska-poke`

An entry of `code.lon` is `[nomm pure total]`.  The flags are written by the
SCC loop at the end of `+ska-poke` (README Gaps 23, P1): for each SCC of the
new bells, callees' SCCs first, every member is put with `[| |]`, then each
member in the order of `~(rep in scc)` gets `(eval-finalized b acc)`, which
reads the flags written so far (`+got:by` on `acc`, a crash on a bell that
is not there).

* `haveAx`, `haveO`, `efGo`, `meanKonstF` are in `lemmas/Ska/EvalFin.lean` since the round of
  2026-12-22 (track RN1: the model of the driver's environment reads `+mean-konst` and must not import the
  analysis);
* `haveAx`: the arm `+have` of `+eval-finalized` (its assert `axe ≠ 0` is
  `haveO`);
* `efGo`: the trap `nomm-loop` on the sock `sub`, `[s pure total]`; the
  `?&` of the `%2` and `%5` cases stop at the first `|` (the later parts are
  not run, so their crashes do not count), the other conjunctions are of
  values already computed;
* `evalFin`: `+eval-finalized` on a nomm table and a flag table;
* `sccStep`, `sccLoop`: the SCC loop on a list of SCCs, each the list of
  its members in `~(rep in scc)` order;
* `flagNoun`: the noun `[pure total]` (`&` is `0`).

The models are computable over functions (`Bell → Option _`), so the
`#guard`s of `PokeFlagsCheck.lean` run them on the tables the real compiler
made.
-/

namespace Formalization
namespace SkaModel
namespace PokeF

open Nock Bake

/-- **`+eval-finalized`**: the flags of `b` from its nomm (`nm`, the nomms
of `acc`) and the flags written so far (`ft`, the flags of `acc`). -/
def evalFin (nm : Bell → Option Nomm) (ft : FlagTab) (b : Bell) : Option (Bool × Bool) :=
  (nm b).bind fun n => (efGo ft b.less n).map (·.2)

/-- One SCC of the loop: its members at `[| |]`, then each, in order, set
to `+eval-finalized` of the table so far. -/
def sccStep (nm : Bell → Option Nomm) (ft : FlagTab) (scc : List Bell) : Option FlagTab :=
  let ft1 : FlagTab := fun c => if c ∈ scc then some (false, false) else ft c
  scc.foldl (fun acc b => acc.bind fun f => (evalFin nm f b).map fun pt =>
    fun c => if c = b then some pt else f c) (some ft1)

/-- **The SCC loop** over a list of SCCs (callees first). -/
def sccLoop (nm : Bell → Option Nomm) (ft : FlagTab) : List (List Bell) → Option FlagTab
  | [] => some ft
  | s :: l => (sccStep nm ft s).bind fun ft' => sccLoop nm ft' l

/-- The noun `[pure total]` of a code entry's flags. -/
def flagNoun (p : Bool × Bool) : Noun := C (A (if p.1 then 0 else 1)) (A (if p.2 then 0 else 1))

end PokeF
end SkaModel
end Formalization
