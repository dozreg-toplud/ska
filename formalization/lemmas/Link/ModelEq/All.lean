import lemmas.Link.ModelEq.Tac
import lemmas.Link.ModelEq.Enc
import lemmas.Link.ModelEq.Comp
import lemmas.Link.ModelEq.Shape
import lemmas.Link.ModelEq.Gate
import lemmas.Link.ModelEq.Bits
import lemmas.Link.ModelEq.Regs
import lemmas.Link.ModelEq.Drv
import lemmas.Link.ModelEq.Jets
import lemmas.Link.ModelEq.SoftTab

/-! # Track L2M: the model-side equations and lemmas of the pill link

What a generated layer two (`lemmas/Link/Gen/*/L2.lean`) needs of the MODEL to close, in files of their own:

* `Tac`: the tactic `l2_opt` (the hypotheses of a partial model taken apart).
* `Enc`: encoders by constructor (`l2_termin`, `l2_ordeq`, `capeNoun_inj_iff`), the `unit` encoder for `grind`.
* `Comp`, `Shape`: the model restated in the Hoon's order of tests and with the Hoon's recursion (`X_eq`).
* `Gate`: gates whose model is the gate's inner loop (`axeInNeed`).
* `Bits`: facts of the library's model that side conditions ask for (`metF_mono`, `if_lt_of_le`).
* `SoftTab`: the soft tables as maps: twins on `HoonMap` of the model functions that keep a table as an
  association list (`softAxesT`, `softConsT`), each with the theorem relating it to the list model (`MapOf`).
* `Regs`: `+get-regs`, one arm with two model functions (`getRegs` on the sum).
* `Drv`, `Jets`: arms whose text the model writes out in a caller (`calleeSure`, `calleeCompiled`, `coleRestore`),
  each with the equation to the caller's text.  These two import `lemmas/Fin` and `lemmas/Total`.

`lemmas/Run/Model/**` is not changed.  Nothing was ported: `msgCa` (`lemmas/Ska/RunStep.lean`) and `capeSize`
(`lemmas/Compiler/CapeSize.lean`) build where they are.  Build: `lake build lemmas.Link.ModelEq.All`. -/
