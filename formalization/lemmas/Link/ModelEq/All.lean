import lemmas.Link.ModelEq.Enc
import lemmas.Link.ModelEq.Comp
import lemmas.Link.ModelEq.Shape
import lemmas.Link.ModelEq.Gate

/-! # Track L2M: the model-side equations and lemmas of the pill link

What a generated layer two (`lemmas/Link/Gen/*/L2.lean`) needs of the MODEL to close, in files of their own: the
model restated in the Hoon's order of tests and with the Hoon's recursion (`X_eq`), encoders by constructor, the
ported definitions.  Nothing here speaks of Nock; `lemmas/Run/Model/**` is not changed.  Build:
`lake build lemmas.Link.ModelEq.All`. -/
