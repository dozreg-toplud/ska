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
import lemmas.Link.ModelEq.SoftCut
import lemmas.Link.ModelEq.SoftCuts
import lemmas.Link.ModelEq.WaysKid
import lemmas.Link.ModelEq.TopoSet
import lemmas.Link.ModelEq.MiddleJug
import lemmas.Link.ModelEq.AliasEq
import lemmas.Link.ModelEq.KTree
import lemmas.Link.ModelEq.AliasJoin
import lemmas.Link.ModelEq.AliasLink
import lemmas.Link.ModelEq.AliasJoinLink
import lemmas.Link.ModelEq.AliasWalkLink
import lemmas.Link.ModelEq.JabLink
import lemmas.Link.ModelEq.JabLens
import lemmas.Link.ModelEq.PoleBunt
import lemmas.Link.ModelEq.SoftCutGate
import lemmas.Link.ModelEq.AliasGateLink
import lemmas.Link.ModelEq.AliasLEq
import lemmas.Link.ModelEq.SwitchC
import lemmas.Link.ModelEq.MiddleLink
import lemmas.Link.ModelEq.ReadersLink
import lemmas.Link.ModelEq.RevHops
import lemmas.Link.Lib.AnyBy

/-! # Track L2M: the model-side equations and lemmas of the pill link

What a generated layer two (`lemmas/Link/Gen/*/L2.lean`) needs of the MODEL to close, in files of their own:

* `Tac`: the tactic `l2_opt` (the hypotheses of a partial model taken apart).
* `Enc`: encoders by constructor (`l2_termin`, `l2_ordeq`, `capeNoun_inj_iff`), the `unit` encoder for `grind`.
* `Comp`, `Shape`: the model restated in the Hoon's order of tests and with the Hoon's recursion (`X_eq`).
* `Gate`: gates whose model is the gate's inner loop (`axeInNeed`).
* `Bits`: facts of the library's model that side conditions ask for (`metF_mono`, `if_lt_of_le`).
* `SoftTab`: the soft tables as maps: twins on `HoonMap` of the model functions that keep a table as an
  association list (`softAxesT`, `softConsT`), each with the theorem relating it to the list model (`MapOf`).
* `SoftCut`: `+soft-cut` with `got` a map and `chk` a set of PAIR keys, on the class `Treap` (`softCutT`,
  `softCutT_rel`).
* `SoftCuts`: `+soft-fits` on a map (`softFitsT_eq`), the loop of `+soft-emit` over the requests on the maps
  (`softCutsT_eq`), and the head of `+soft-emit` on the maps for every continuation (`softEmit_tables`).
* `WaysKid`: `+ways-to-inter1` with its inner table `kid` as a map (`waysScanT`, `waysToI1T`, `waysToI1T_eq`).
* `TopoSet`: `+bb-topo` with `saw` as a set (`dfsT`, `bbTopoT`; `dfsT_rel`, `bbTopoT_eq`: equal to the model).
* `MiddleJug`: `+remove-empty-middle` with `readers` as a jug (any `Treap`) and `sub` as a map (`rewriteHopT`,
  `readersT`, `removeEmptyMiddleT`; `removeEmptyMiddleT_eq`: equal to the model, no condition).
* `KTree`: a treap as a tree with keys of any encoded type (`KTr`), its bridge to `FinMap` and `TreapMap
  mugF`, and the loop of `join-info` / `join-imms` on it (`KTr.join`, `joinF_spec`).
* `RevHops`: `+rev-cfg` with `topo-set` a set (`revCfgT`, `revCfgT_eq` at the set of the list, no side
  condition; `revCfgC` with `+get-jmps` as the Nock answers at `%lti`) and `+remove-hops` with `saw` a set
  (`removeHopsT`, `removeHopsT_eq`, no side condition).
* `MiddleLink`: what the entries of the bells of `+remove-empty-middle` name: the library links of the jug and of
  `del:in` at atom keys (`getJuA_l2`, `putJuA_l2`, `delInA_l2`), the test of the gate of `+levy` (`rdTestT`,
  `rdTest_if`, `rdTest_tap`), `passArg_noun`.
* `ReadersLink`: `readers` of `+remove-empty-middle` as the Nock builds it over `+get-regs` (`rdOpL`, `rdBlockH`,
  `readersH` on helper k5's `getRegsH`; `rdBlockH_eq`, `rdFoldH_eq`: the twin where no block ends in `%lti`).
* `AliasJoin`: the two joins of `+alias` DEFINED at the treaps of the pill link (`joinInfoT`, `joinImmsT`), their
  laws with no hypothesis, and `aliasT_eq_pill`: the twin with the Hoon's joins IS the model `aliasM (pickR
  FinMap)`.
* `AliasT`, `AliasRel`, `AliasBody`, `AliasEnds`, `AliasEq`: `+alias` typed as the Hoon's state (`aliasT`: maps
  of `info-reg` with sets, jugs for `imms` and `rev`; `join-info` and `join-imms` are parameters), the relations
  to the model's functions and lists, and `aliasT_eq`: equal to the model `aliasM (pickT M)` for joins under
  `JoinLaw` / `JoinImmsLaw` and a set whose `tap` lists no key twice (three facts about the instance).
* `AliasLEq`: the link model of `+alias` (`aliasL` of `AliasGateLink`, what the pill's Nock computes) IS the
  driver's pass: `aliasL_eq : Opt.NoLti bl → aliasL nargs bl rev topo = (Total.passesH sfuel).alias nargs bl rev
  topo`, by the walk `aliasWalkL_eq` against the twin's walk and `aliasT_eq_pill` (run seven).
* `SwitchC`: `+switch-chains` in the shape the Nock computes (`switchChainsC`: `uses` one map built by `+rep:by`,
  `saw` and `done` sets, `+sort` total, the crash of `ned`, `nex` over the tap of the key set, `+bb-topo` and
  `+rev-cfg` as their links state them) and `switchChainsC_eq : Opt.NoLti bl → switchChainsC sfuel bl =
  (Total.passesH sfuel).switch bl` (run seven; this file imports `lemmas/Link/Mold/OptOnceEq.lean`).
* (`lemmas/Link/Lib/AnyBy.lean`, imported here so that this root builds it: the link of `+any:by`, `anyBy_l2`,
  `anyByK_l2`, `anyByT_l2`, in track LIB's form.)
* `Regs`: `+get-regs`, one arm with two model functions (`getRegs` on the sum).
* `Drv`, `Jets`: arms whose text the model writes out in a caller (`calleeSure`, `calleeCompiled`, `coleRestore`),
  each with the equation to the caller's text.  These two import `lemmas/Fin` and `lemmas/Total`.

`lemmas/Run/Model/**` is not changed.  Nothing was ported: `msgCa` (`lemmas/Ska/RunStep.lean`) and `capeSize`
(`lemmas/Compiler/CapeSize.lean`) build where they are.  Build: `lake build lemmas.Link.ModelEq.All`. -/
