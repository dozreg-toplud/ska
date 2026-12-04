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
