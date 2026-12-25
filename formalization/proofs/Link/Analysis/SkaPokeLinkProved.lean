import proofs.Link.Analysis.SkaPokeBaking
import proofs.Link.Analysis.AnaBakeFinal

/-!
# The link of `+ska-poke`, with no hypothesis

`+ska-poke` has two halves.  The analysis half runs `+ska-callgraph` and `+prune-callgraph`.  The baking half
(Hoon 1905 to 2008) bakes the result of the analysis into code: the gates `dat` and `jetted`, `+bake-graph`,
`+tarjan`, the loop over `+eval-finalized`, `+ska-cole-update`.

`SkaPokeLink.lean` proves the link of the arm from the link of the baking half
(`skaPokeLink_of_bakingLink : SkaPokeBakingLink → SkaPokeLink`).  `SkaPokeBaking.lean` proves the link of
the baking half from the link of its first pushes
(`skaPokeBakingLink_of_bakeGraphLink : BakeGraphLink → SkaPokeBakingLink`).  `AnaBakeFinal.lean` proves that
last statement (`bakeLinkAt`).  Here the three meet:

* `bakeGraphLink : BakeGraphLink`;
* `skaPokeBakingLink : SkaPokeBakingLink`, the link of the baking half against the model's scan `scanX`.  It
  is one-way: where the model returns, the Nock returns the same;
* **`skaPokeLink : SkaPokeLink`**, the link of `+ska-poke`.  The final theorem uses it.
-/

namespace Formalization.Link

open Formalization.Compiler.AnaR

/-- **The link of the first pushes of the baking half** (the gates `dat`, `jetted`, the root bell,
`+bake-graph`): `bakeLinkAt` of `AnaBakeFinal.lean`. -/
theorem bakeGraphLink : BakeGraphLink :=
  fun st pend sub f₁ f₂ codeN callsN seekN n gr ra hinv hgr hra =>
    bakeLinkAt st pend sub f₁ f₂ codeN callsN seekN n gr ra hinv hgr hra

/-- **The link of the baking half of `+ska-poke`.** -/
theorem skaPokeBakingLink : SkaPokeBakingLink := skaPokeBakingLink_of_bakeGraphLink bakeGraphLink

/-- **The link of `+ska-poke`**, with no hypothesis. -/
theorem skaPokeLink : SkaPokeLink := skaPokeLink_of_bakingLink skaPokeBakingLink

end Formalization.Link
