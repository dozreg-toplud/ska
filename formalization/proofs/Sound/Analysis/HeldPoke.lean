import proofs.Sound.Analysis.PokeBake
import proofs.Sound.Analysis.HeldHalt

/-!
# The write of `held.long-ska` in `+ska-poke`

`+ska-poke` runs `+held-graph` on the map `baked` of `+bake-graph`, from the root bell, and stores what it found for
the bells that are new in the poke, where what the sites hold is a cell (`=.  held.lon`).  `skaPokeB` (`PokeBake.lean`) is the
poke up to the code table and does not hand `baked` back, so `pokeHeld` runs the same analysis and the same bake
once more and takes `baked` from there: the model is a function, and the second run is the first.

`pokeHeld` is at the fuel `heldFuel` of the queue of `+held-graph`, a fuel at which the queue returns
(`heldFuel_spec`, `HeldHalt.lean`).
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Held

variable {M : Type → Type → Type} [Treap M] {R : Type}

/-- **`held.lon` after a poke**: `helds` is `(held-graph root-bell baked)`, and the roll over `new-code` puts the
entry of each new bell that is a cell.  The arguments are those of `Bake.skaPokeB`, and `held` is `held.lon`
before the poke.  `none`: the analysis, `+bake-graph` or `+held-graph` does not return. -/
noncomputable def pokeHeld (env : Env R) (jet : (Bell → Option Datum) → R → Bell → Bool) (fold frozen : Bool)
    (n : Nat) (bf : Bake.BEnv M → Nat) (root : Ident) (L : Bake.LongB M) (reg : R) (held : M Bell (Cape × Cape)) :
    Option (M Bell (Cape × Cape)) :=
  (skaPoke env n root L.memo reg).bind fun r =>
  let E := Bake.pokeEnv (jet (Bake.pokeDat r.2.1 r.2.2.1) r.2.2.2.2) fold frozen L.vars root r.2.1 r.2.2.1 r.2.2.2.1
  (Bake.bakeGraph E (bf E)).bind fun bg =>
  (heldGraph E.root bg.1 (heldFuel E.root bg.1)).map fun helds =>
  heldAdd helds (Bake.newCode L.code bg.1) held

end Held

end SkaModel
end Formalization
