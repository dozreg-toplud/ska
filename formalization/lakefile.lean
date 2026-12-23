import Lake
open Lake DSL

package formalization where
  version := v!"0.2.0"

/-- The trusted part: the Nock specification, `cue`, the pill and the
statements.  It has no proofs and imports nothing from `lemmas`. -/
@[default_target]
lean_lib core where
  globs := #[.submodules `core]

/-- Everything else: models, tactics and proofs. -/
@[default_target]
lean_lib lemmas where
  globs := #[.submodules `lemmas]

/-- The heavy `#guard` files and audits that no proof imports (enumerated-input
checks of invariants, model-against-dump checks): about 80 minutes of CPU.
NOT a default target: `lake build` skips them, `lake build checks` builds them
(the coordinator does, at every merge).  They import `lemmas`; nothing in
`lemmas` may import them. -/
lean_lib checks where
  globs := #[.submodules `checks]

/-- The readers of the WHOLE-DUMP TABLE of the pill link (`wide/Table.lean`,
`wide/Links.lean`).  They import `lemmas.Link.Gen.Wide.*`, about 62 MB of
generated Lean that is NOT committed: `tools/linkgen/wide.sh all` regenerates
it from the tree, checks it against `tools/linkgen/wide.manifest` and builds
this library under a memory cap (the largest stage peaks at 17 GB).
NOT a default target; nothing in `lemmas` or `checks` may import it. -/
lean_lib wide where
  globs := #[.submodules `wide]
