import Lake
open Lake DSL

package formalization where
  version := v!"0.2.0"

/-- The trusted part: the Nock specification, `cue`, the pill and the
statements.  It has no proofs and imports nothing from `proofs`. -/
@[default_target]
lean_lib core where
  globs := #[.submodules `core]

/-- Everything else: models, tactics and proofs. -/
@[default_target]
lean_lib proofs where
  globs := #[.submodules `proofs]

/-- The statement of the final theorem with no proof: the challenge that
`lake comparator` judges `proofs.Top.Full` against (`comparator.json`).  Not a
default target. -/
lean_lib Challenge
