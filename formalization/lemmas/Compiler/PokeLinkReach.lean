import lemmas.Compiler.PokeLinkJet

/-!
# The image of `enc` after a `%full` poke, and the flags (P1, option (b))

`SkaLink fl A ska` asks the core `+ska-poke` returns to be `enc fl` of the
model's new state, flags included: the flags `[pure total]` the SCC loop of
`+ska-poke` writes with `+eval-finalized` for each new bell must be
`fl newTable b`.  Here that part is split off as ONE named hypothesis on the
product of the pill's `+ska-poke`:

* `SkaLinkU fl A ska`: `SkaLink` up to the flags (the new core is `enc fl'`
  of the model's new state for SOME flags `fl'`);
* `SkaFlags fl A ska`: in that product the flags of every bell of the new
  table are `fl`'s (`fl' newTable b = fl newTable b` for each key `b`);
* `skaLink_of_flags`: `SkaLinkU` and `SkaFlags` give `SkaLink`
  (`enc_flags_congr`: `enc` reads the flags of the table's keys only);
* `full_step_enc`: the `poke` case of `PokeReachEnc` for a `%full` ovum: from
  an encoded state, with the links and the two facts of the model at the
  state that `pokeModel_fullG` takes, the core the pill returns is `enc fl`
  of the model's new state.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeM

/-- `codeNoun` reads the flags of the table's keys only. -/
theorem codeNoun_congr {fl fl' : Flags} {code : FinMap Bell (VarEntry FinMap)}
    (h : ∀ b, code.1 b ≠ none → fl code b = fl' code b) : codeNoun fl code = codeNoun fl' code := by
  unfold codeNoun
  congr 1
  apply Subtype.ext
  funext k
  simp only [FinMap.mapK]
  cases e : code.1 k with
  | none => rfl
  | some v => simp [h k (by simp [e])]

section Ska

variable (fl : Flags) (Ar : Arms FinMap (TreapMap mugF) Noun Noun (Noun × Noun))

/-! ## The `poke` case of `PokeReachEnc` for `%full` -/

end Ska

end Compiler
end Formalization
