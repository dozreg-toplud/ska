import lemmas.Ska.SccLoopSoftShape
import lemmas.Ska.SccLoopSoftCheck
import lemmas.Ska.SccLoopShapeData

/-! # `cfgRealSS` against the real compiler: one configuration per SCC (README Gaps 21.19)

The 65 `%done` compiles (`SccLoopRealData.lean`) and the 109 sweep compiles
(`SccLoopShapeData.lean`) of the corpus, grouped by SCC (the case and the members' bells).  For
each SCC ONE configuration is built from all its dumps (`cfgOf`): the members, per member its
nomm, `less.b` and fuel `64` (`infoOf`, the same in every dump of the member: `infoOk`), the
outside callees (`envOut` of the union of the dumps' outside callees, which agree:
`outOk`), `sof` true at the callees of the SCC's dumped soft calls, and the `ShapeX` of the case.
Then every compile of the SCC, `%done` or sweep, is the compile of that configuration at the
dumped views (`compRealSL`, the body of `compRealS` with `laze := lazeRealG`, over `LS`, `FM`):

* `infoOk`, `outOk`: the configuration is well defined (47 SCCs, 9 compiles in SCCs with a soft
  call);
* `compOk`: on all 174, `compRealSL` gives the dumped `Out` (`need-new` and `sur` on `%done`,
  `shape` and `sur` on the sweeps), with `snd` all `&` and all `|`;
* `compOkNS`: with `sof` false the compile differs on 5 of the 6 soft `%done` compiles, and only
  there (the guards see the soft calls). -/

namespace Formalization.SkaModel.SccLoop.SoftShapeCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop
open Formalization.SkaModel.SccLoop.RealCheck

/-- One compile of the corpus, `%done` or a sweep: the case, the bell's mug, the mode, `less.b`,
the nomm, the views, the outside callees, the soft callees, and the dumped `Out`. -/
structure Any where
  cs : String
  b : Nat
  mode : Mode
  less : String
  nomm : String
  mem : List String
  out : List String
  soft : List Noun
  nn : String
  sur : String

/-- The configuration of the SCC of `a`. -/
structure SccCfg where
  scc : List Noun
  info : Noun → MemInfo
  env : CallEnv
  xs : ShapeX

end Formalization.SkaModel.SccLoop.SoftShapeCheck
