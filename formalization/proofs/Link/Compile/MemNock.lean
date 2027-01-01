import proofs.Link.Compile.ClassNock
import proofs.Link.Compile.MemStep
import proofs.Link.Support.StdLib

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of `member` at `%done` on the pill's formula

`BodyOne` at a class alone is left with one hypothesis about the Nock, the member step `hF` (`ClassNock.lean`), which
`ifx_step` (`MemStep.lean`) reduces to: the gate of the roll of `final` (`finG csiMemBody ..`) on `[m c]` and `b`
returns `[(put m b str) cache]`.  Here that gate is run on the pill's formula, in plain `nock`, by hand, down to its
CALLEES: `csiMemBody` (the body of the gate `member`, the bell `s6/compile-scc-in/$/^2/$`, 1054 cells) is cut into its
parts by the kernel (`csiMemBody_skel`; the nouns are written by a script from the dump's formula).

Hoon (`desk/lib/nock-compilation.hoon` 4143 to 4291), at `%done`:

```hoon
=/  done=?  ?=(%done mode)
?>  ?=(^ less.b)
=/  comp  (comp scc long-ska jets-hot map-local top b)        ::  memPre_run
=^  =nomm  cache  (inlined b long-ska jets-hot cache)
=|  gen=line-short
=.  cache.gen  cache                                          ::  memGen0
=^  ,res  gen                                                 ::  memRunBr (the other branch: memShapeBr, opaque)
  =.  mode.gen  %run
  =^  nex  gen  (~(run comp gen) | nomm [%done ~] ~)
  =^  [ned-final=need laz=need-lazy o=@uwoo]  gen  (~(collapse-shape comp gen) nex cape.less.b)
  =/  bak=baked  (bake-need ned-final less.b)
  =/  sur  (sure-of [(need-to-ordered ned.sure.laz) lok.sure.laz] cape.less.b)
  [[(need-to-ordered ned.bak) laz ned-final bak o sur] gen]
=.  cache  cache.gen
=/  was=(unit need-ordered)  (~(get by sure.cache) b)         ::  memTailF, memTail_run
=/  sur=need-ordered  ?~(was sur ?.(keep sur ?:(done u.was (meet-sure sur u.was))))
=.  sure.cache  (~(put by sure.cache) b sur)
=/  moved=?  !=(sur (fall was [%none ~]))
=/  finish  |=  pessimized=(unit need-ordered)  ..            ::  memFinishF, memFinish_run
?~  s-previous=(~(get by map-local) b)                        ::  memNoneBr (the other branch: memSomeBr, opaque)
  :+  ?|(moved !?=([%none ~] need-new) !?=([%none ~] (~(gut by top) b [%none ~])))   ::  memChgF, memChg_run
    (~(put by map-local) b (finish ~))
  cache
..
```

* **`memPre_run`**: the front, an equation of `Option Noun`: where the door of `comp`, `+inlined`, `+run`,
  `+collapse-shape`, `+bake-need`, `+need-to-ordered` (twice) and `+sure-of` return, the whole is the tail
  `memTailF` on the subject with `res` and `gen` pushed and `cache` set to `cache.gen`.
* **`memFinish_run`**: the body of `finish` at `%done` with `pessimized` `~`: `+coerce-lazy`, `+soft-done`,
  `+add-ops` of the baked registers (`+turn` over `imm.bak`, by `turn_link`), `+to-straight`.
* **`memChg_run`**: the formula of `chg` returns (`memChgV`), at an empty `top`.
* **`memTail_run`**: the tail at a bell with no entry in `map-local`: `.sur` as it is kept is the model's `keptSur`
  (`proofs/Model/Ska/Member.lean`), written at `b` into `sure.cache` (`sureSet`), and the map gets the straight.
* **`memDone_run`**: the three composed through `finG`.

What is NOT here: the callees.  Each enters `memDone_run` as hypotheses in plain `nock` on nouns (its arm's formula
in its core, the gate the arm builds, the gate's product on the sample `member` hands it).  The branch of a
previous entry (`+msg-need-ord-kept`, `+coerce-soft`; the final pass behind the sweeps) is not opened: a class alone
enters `final` with the empty `map-local`.  The debug assertions are compiled out and `!@  dedicated-shape-pass`
takes its second branch (as the model's file says); the `%done` branch never runs `+run-shape`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Formalization.Link.Gen.CompileScc

noncomputable section MemParts

/-- The part at axis 290536219160924092415 of `csiMemBody` (60 cells), kept whole. -/
noncomputable def memFinSoftBr : Noun := (slot? 290536219160924092415 csiMemBody).getD (A 0)

/-- The part at axis 17732923532771324 of `csiMemBody`. -/
def memChgF : Noun :=
  (C (A 6) (C (C (A 0) (A 14)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 6) (C (C (A 3) (C (A 0) (A 252))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 504)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 505)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 1048542))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65532)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1701736302)) (C (A 0) (A 4)))) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 5)))) (C (A 1) (A 1))))) (C (A 1) (A 1))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))))))

/-- The part at axis 17732923532771245 of `csiMemBody`. -/
def memFinishF : Noun :=
  (C (A 6) (C (C (A 0) (A 4094)) (C (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 24062) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 2038)) (C (C (A 0) (A 8158)) (C (C (A 0) (A 1018)) (C (A 0) (A 262128)))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 5628) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 254) (C (A 8) (C (C (A 8) (C (C (A 0) (A 1022)) (C (A 9) (C (A 382459) (C (A 10) (C (C (A 6) (C (A 0) (A 510))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8158)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 782206) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8157)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 1) (C (A 0) (A 0))) (C (C (A 1) (C (C (A 1) (A 7171433)) (C (C (A 0) (A 13)) (C (A 0) (A 12))))) (C (A 0) (A 1))))))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (C (A 1) (A 1954047342)) (C (C (C (C (A 0) (A 4060)) (C (A 1) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 4062))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 14)))) (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 2046)) (C (A 9) (C (A 764894) (C (A 10) (C (C (A 6) (C (A 0) (A 1022))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) memFinSoftBr))))))))))) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 6)))) (C (C (A 0) (A 252)) (C (A 0) (A 13))))) (C (A 1) (C (A 0) (A 0)))))))

/-- The part at axis 8866461766385663 of `csiMemBody` (119 cells), kept whole. -/
noncomputable def memSomeBr : Noun := (slot? 8866461766385663 csiMemBody).getD (A 0)

/-- The part at axis 8866461766385662 of `csiMemBody`. -/
def memNoneBr : Noun :=
  (C memChgF (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 524270))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65532)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 524255))))

/-- The part at axis 67645734911 of `csiMemBody`. -/
def memTailF : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 536870911)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 1047551))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 2044))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C (C (A 0) (A 223)) (C (A 6) (C (C (A 0) (A 8182)) (C (C (A 6) (C (C (A 0) (A 254)) (C (C (A 0) (A 5)) (C (A 8) (C (C (A 9) (C (A 89980) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 479)) (C (A 0) (A 13)))) (C (A 0) (A 2))))))))))) (C (A 0) (A 223)))))))) (C (A 7) (C (C (A 10) (C (C (A 2096127) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 4193279))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8188)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 8) (C (C (A 9) (C (A 3007) (C (A 0) (A 2147483647)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736302) (A 0))))))) (C (A 0) (A 2)))))))))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 8) (C (C (A 1) (A 0)) (C (C (A 1) memFinishF) (C (A 0) (A 1))))) (C (A 11) (C (C (A 1953718630) (C (A 1) (C (A 9098950351328933757483485054051835578249059) (C (C (A 0) (A 2147483647)) (A 0))))) (C (A 0) (A 1)))))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8589934591)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 262126))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 32764))) (C (A 0) (A 2)))))))) (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C memNoneBr memSomeBr)))))))))))))))))

/-- The part at axis 33822867423 of `csiMemBody` (134 cells), kept whole. -/
noncomputable def memShapeBr : Noun := (slot? 33822867423 csiMemBody).getD (A 0)

/-- The part at axis 33822867422 of `csiMemBody`. -/
def memRunBr : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 46) (C (A 1) (A 7239026))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 12287) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 1)))) (C (C (A 0) (A 14)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736292) (A 0))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 30)) (C (A 9) (C (A 6134) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 14) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 195322) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 12)) (C (A 0) (A 8184)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 179962) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (A 8) (C (C (A 9) (C (A 22484) (C (A 0) (A 65535)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 232))) (C (A 0) (A 2)))))))) (C (A 0) (A 105))))) (C (A 0) (A 32752)))) (C (A 0) (A 2)))))))) (C (C (C (A 8) (C (C (A 9) (C (A 22484) (C (A 0) (A 131071)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 28))) (C (A 0) (A 2)))))))) (C (C (A 0) (A 58)) (C (C (A 0) (A 28)) (C (C (A 0) (A 6)) (C (C (A 0) (A 59)) (C (A 0) (A 2))))))) (C (A 0) (A 62)))))))))))))))))))))))))

/-- The part at axis 1 of `csiMemBody`. -/
def memSkel : Noun :=
  (C (A 8) (C (C (A 5) (C (C (A 1) (A 1701736292)) (C (A 0) (A 26)))) (C (A 6) (C (C (A 3) (C (A 0) (A 56))) (C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 1531) (C (A 10) (C (C (A 6) (C (A 0) (A 32727))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1) (A 1))))))) (C (A 0) (A 2)))))))) (C (C (C (A 0) (A 240)) (C (A 0) (A 4))) (C (A 0) (A 5))))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 22494) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 4092)) (C (C (A 0) (A 8186)) (C (C (A 0) (A 16374)) (C (C (A 0) (A 1006)) (C (C (A 0) (A 2014)) (C (A 0) (A 124)))))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1526) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 252)) (C (C (A 0) (A 16378)) (C (C (A 0) (A 32758)) (C (A 0) (A 4063)))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 4063) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 1) (C (A 0) (C (A 1) (C (A 0) (C (A 7239026) (C (A 0) (C (A 0) (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0)))))) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))))))) (C (A 7) (C (C (A 10) (C (C (A 766) (C (A 0) (A 8159))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 6143) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 268435455)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 261630))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1020))) (C (A 0) (A 2))))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 6) (C (C (A 0) (A 62)) (C memRunBr memShapeBr))))) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 10) (C (C (A 16351) (C (A 0) (A 1790))) (C (A 0) (A 1)))) memTailF)))))))))))))))))))))))))))))) (C (A 0) (A 0)))))))

end MemParts

/-- The formula of `member` is the skeleton (kernel). -/
theorem csiMemBody_skel : csiMemBody = memSkel := by kernel_rfl

/-- **The body of `finish` at `%done` with no pessimized shape** (Hoon 4247 to 4256), on its core: where the four
arms of the door return, the straight of `+to-straight`. -/
theorem memFinish_run {outC bat pay : Noun} (hl2 : slot? 65535 outC = some layer2)
    (fb movedN surN' wasN nnewN lazN nedFN bnedN oN surN gen2N nmN s0 lfN mb modeN keepN mlN topN c3N capeN datN folN
      dn kd F sam : Noun) (imm : List (Nat × Noun)) (strN : Noun)
    {clA clF clS gen3N sdA gen4N aoA aoF aoS gen5N tsA tsF tsS : Noun}
    (hl1 : ∀ x, slot? 24062 (C bat x) = some clA)
    (hl2' : ∀ g, nock (C bat (C g pay)) clA = some (C clF (C clS (C bat (C g pay)))))
    (hl3 : nock (C clF (C (C nedFN (C oN (C lazN capeN))) (C bat (C gen2N pay)))) clF = some gen3N)
    (hd1 : ∀ x, slot? 5628 (C bat x) = some sdA)
    (hd3 : nock (C bat (C gen3N pay)) sdA = some gen4N)
    (ha1 : ∀ x, slot? 382459 (C bat x) = some aoA)
    (ha2 : ∀ g, nock (C bat (C g pay)) aoA = some (C aoF (C aoS (C bat (C g pay)))))
    (ha3 : nock (C aoF (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (C bat (C gen4N pay)))) aoF = some gen5N)
    (ht1 : ∀ x, slot? 764894 (C bat x) = some tsA)
    (ht2 : ∀ g, nock (C bat (C g pay)) tsA = some (C tsF (C tsS (C bat (C g pay)))))
    (ht3 : nock (C tsF (C (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))) (C bat (C gen5N pay)))) tsF =
      some strN) :
    nock (C fb (C (A 0) (C movedN (C surN' (C wasN (C (C nnewN (C lazN (C nedFN
        (C (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)) (C oN surN)))))
      (C gen2N (C nmN (C (C bat (C s0 pay)) (C lfN (C (A 0) (C mb (C (C (C (C capeN datN) folN)
        (C modeN (C keepN (C mlN (C topN c3N))))) (memCtxN dn kd F sam outC)))))))))))))) memFinishF = some strN := by
  have hturn : ∀ bc, nock (C turn.battery (C (C (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)
      (C (C (C (A 1) (A 7171433)) (C (C (A 0) (A 13)) (C (A 0) (A 12)))) (C (C (A 0) (A 0)) bc))) layer2)) turn.battery =
      some (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm) := fun bc =>
    nock_of_minkR (turn_link rpLib (fun x : Nat × Noun => C (A x.1) x.2)
      (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm _ _ bc (A 0) []
      (fun x _ => by simp [nock_exec]))
  unfold memFinishF memCtxN
  generalize listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm = immN at *
  generalize listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm = opsN at *
  simp [nock_exec, hl2, hl1, hl2', hl3, hd1, hd3, ha1, ha2, ha3, ht1, ht2, ht3, turn.arm_at, turn_arm, hturn]


/-- The bunt of `gen` (`line-short`) with `cache.gen` and `mine.gen` set. -/
def memGen0 (c1N mineN : Noun) : Noun :=
  C (A 0) (C (A 1) (C (A 0) (C (A 7239026) (C (A 0) (C (A 0) (C (A 0) (C c1N (C (A 0) (C (A 0) (C (A 0) mineN))))))))))

/-- **The front of `member` at `%done`** (Hoon 4152 to 4214): the door of `comp`, `+inlined`, the bunt of `gen`,
`+run`, `+collapse-shape`, `+bake-need`, `+sure-of`, the record `res`, and `cache` set to `cache.gen`.  `[helN freN]`
is the entry of the member in `held.long-ska` (hearsay, `[| |]` where it has none), `mineN` its entry in `rets.cache` behind
`+inlined`.  Where the callees return, the whole is the tail on the subject with `res` and `gen` pushed. -/
theorem memPre_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (capeN datN folN keepN mlN cN dn kd F scN lsN jhN crest0 : Noun)
    {compA compF compS compC bat s0 pay inlA inlF inlS inlC nmN c1N runA runF runS nexN gen1N colA colF colS nedFN
      snedN slokN lazR oN g1 g2 g3 g4 g5 g6 g7 c2N gR bakA bakF bakS bakC bnedN immN ntoA ntoF ntoS ntoC sordN nnewN
      surA surF surS surC surN heldN helN freN retsN mineN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C capeN datN) folN) (C (A 1) (A 1))) (C by.battery (C heldN layer2))))
      by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C capeN datN) folN) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hc1 : slot? 22494 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C lsN (C jhN (C mlN (C (A 0) (C (C capeN datN) folN)))))) compC)) compF =
      some (C bat (C s0 pay)))
    (hi1 : slot? 1526 outC = some inlA) (hi2 : nock outC inlA = some (C inlF (C inlS inlC)))
    (hi3 : nock (C inlF (C (C (C (C capeN datN) folN) (C lsN (C jhN cN))) inlC)) inlF = some (C nmN c1N))
    (hr1 : ∀ x, slot? 12287 (C bat x) = some runA)
    (hr2 : ∀ g, nock (C bat (C g pay)) runA = some (C runF (C runS (C bat (C g pay)))))
    (hr3 : nock (C runF (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
      (C bat (C (memGen0 c1N mineN) pay)))) runF = some (C nexN gen1N))
    (hk1 : ∀ x, slot? 6134 (C bat x) = some colA)
    (hk2 : ∀ g, nock (C bat (C g pay)) colA = some (C colF (C colS (C bat (C g pay)))))
    (hk3 : nock (C colF (C (C nexN (C (C capeN helN) freN)) (C bat (C gen1N pay)))) colF =
      some (C (C nedFN (C (C (C snedN slokN) lazR) oN))
        (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR))))))))))
    (hb1 : slot? 195322 outC = some bakA) (hb2 : nock outC bakA = some (C bakF (C bakS bakC)))
    (hb3 : nock (C bakF (C (C nedFN (C capeN datN)) bakC)) bakF = some (C bnedN immN))
    (hn1 : slot? 22484 outC = some ntoA) (hn2 : nock outC ntoA = some (C ntoF (C ntoS ntoC)))
    (hn3 : nock (C ntoF (C snedN ntoC)) ntoF = some sordN) (hn4 : nock (C ntoF (C bnedN ntoC)) ntoF = some nnewN)
    (hs1 : slot? 179962 outC = some surA) (hs2 : nock outC surA = some (C surF (C surS surC)))
    (hs3 : nock (C surF (C (C (C sordN slokN) capeN) surC)) surF = some surN) :
    nock (C memSkel (C (C (C (C capeN datN) folN) (C (A 1701736292) (C keepN (C mlN (C (A 0) cN)))))
        (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC))) memSkel =
      nock (C (C nnewN (C (C (C snedN slokN) lazR) (C nedFN (C (C bnedN immN) (C oN surN)))))
        (C (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR)))))))) (C nmN (C (C bat (C s0 pay)) (C (C (C capeN helN) freN) (C (A 0)
          (C memSkel (C (C (C (C capeN datN) folN) (C (A 1701736292) (C keepN (C mlN (C (A 0) c2N)))))
            (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC))))))))) memTailF := by
  unfold memGen0 at hr3
  unfold memCtxN
  generalize hM : memSkel = mb
  conv => lhs; arg 2; rw [← hM]
  unfold memSkel memRunBr
  simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, by.got.arm_at, got_arm, hls, hhg,
    hrs, hmn, hc1, hc2, hc3, hi1, hi2, hi3, hr1, hr2, hr3, hk1, hk2, hk3, hb1, hb2, hb3, hn1, hn2, hn3, hn4,
    hs1, hs2, hs3]

/-- `chg` of `member` at no previous entry (Hoon 4269 to 4272), as a noun: `moved`, or a shape that needs
something (`top` is empty in the final pass, so its entry reads `[%none ~]`). -/
def memChgV (movedN nnewN : Noun) : Noun :=
  if movedN = A 0 then A 0 else if nnewN = C (A 1701736302) (A 0) then A 1 else A 0

theorem toNoun_emptyB : FinMap.toNoun NeedOrd.toNoun (Treap.empty : FinMap Bell NeedOrd) = A 0 := by
  first | exact State.toNoun_empty _ | exact State.Dec.toNoun_empty _ | rfl

/-- The formula of `chg` returns, at `top` empty. -/
theorem memChg_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (b : Bell)
    (sprevN finN movedN surN' wasN nnewN resR gen2N nmN D0 lfN dnN mb modeN keepN mlN cacheN dn kd ml0 F sam : Noun)
    (hm : movedN = A 0 ∨ movedN = A 1) :
    nock (C sprevN (C finN (C movedN (C surN' (C wasN (C (C nnewN resR) (C gen2N (C nmN (C D0 (C lfN (C dnN (C mb
      (C (C b.toNoun (C modeN (C keepN (C mlN (C (A 0) cacheN))))) (C dn (C kd (C ml0 (C F (C sam outC))))))))))))))))))
      memChgF = some (memChgV movedN nnewN) := by
  have hgut : nock (C by.gut.battery (C (C b.toNoun (C (A 1701736302) (A 0))) (C by.battery (C (A 0) layer2))))
      by.gut.battery = some (C (A 1701736302) (A 0)) := by
    have h := nock_of_minkR (gutByT_link rpLib NeedOrd.toNoun (Treap.empty : FinMap Bell NeedOrd) b
      (C (A 1701736302) (A 0)) (A 0) [])
    rw [Treap.get_empty] at h
    have e : Treap.toNoun NeedOrd.toNoun (Treap.empty : FinMap Bell NeedOrd) = A 0 := toNoun_emptyB
    rw [e] at h
    exact h
  unfold memChgF memChgV
  generalize b.toNoun = bN at *
  rcases hm with rfl | rfl
  · simp [nock_exec]
  · rcases nnewN with a | ⟨t, r⟩
    · simp [nock_exec]
    · by_cases ht : t = A 1701736302
      · by_cases hr : r = A 0
        · subst ht hr
          simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut]
        · subst ht
          simp [nock_exec, eqCode_self, eqCode, hr, Ne.symm hr]
      · simp [nock_exec, eqCode, ht, Ne.symm ht]

/-- The formula `[chg put cache]` is a cons whose head is `memChgF`. -/
theorem memChg_cons (s d : Noun) : nock s (C memChgF d) =
    (nock s memChgF).bind fun left => (nock s d).bind fun right => some (C left right) := by
  unfold memChgF
  exact nock_cell _ _ _ _

/-- **The tail of `member` at `%done` with no previous entry of `b` in `map-local`** (Hoon 4215 to 4274): `was`,
`.sur` as it is kept (`keptSur`), the write of `sure.cache` at `b`, `moved`, the gate `finish`, `chg`, and the
put of `(finish ~)` at `b`. -/
theorem memTail_run {outC bat pay : Noun} (hl2 : slot? 65535 outC = some layer2)
    (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (hprev : Treap.get mN b = none) (c2 : CacheX) (sur : NeedOrd)
    (str : Straight TM) (nnewN lazN nedFN bnedN oN gen2N nmN s0 lfN mb dn kd F sam : Noun) (imm : List (Nat × Noun))
    {clA clF clS gen3N sdA gen4N aoA aoF aoS gen5N tsA tsF tsS : Noun}
    (hl1 : ∀ x, slot? 24062 (C bat x) = some clA)
    (hl2' : ∀ g, nock (C bat (C g pay)) clA = some (C clF (C clS (C bat (C g pay)))))
    (hl3 : nock (C clF (C (C nedFN (C oN (C lazN cape.toNoun))) (C bat (C gen2N pay)))) clF = some gen3N)
    (hd1 : ∀ x, slot? 5628 (C bat x) = some sdA)
    (hd3 : nock (C bat (C gen3N pay)) sdA = some gen4N)
    (ha1 : ∀ x, slot? 382459 (C bat x) = some aoA)
    (ha2 : ∀ g, nock (C bat (C g pay)) aoA = some (C aoF (C aoS (C bat (C g pay)))))
    (ha3 : nock (C aoF (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (C bat (C gen4N pay)))) aoF = some gen5N)
    (ht1 : ∀ x, slot? 764894 (C bat x) = some tsA)
    (ht2 : ∀ g, nock (C bat (C g pay)) tsA = some (C tsF (C tsS (C bat (C g pay)))))
    (ht3 : nock (C tsF (C (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))) (C bat (C gen5N pay)))) tsF =
      some (Straight.toNoun str)) :
    ∃ chgN, nock (C (C nnewN (C lazN (C nedFN (C (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm))
        (C oN sur.toNoun))))) (C gen2N (C nmN (C (C bat (C s0 pay)) (C lfN (C (A 0) (C mb (C (C b.toNoun
          (C (A 1701736292) (C (flag keep) (C (mapN mN) (C (A 0) (Frame.cacheNoun c2))))))
            (memCtxN dn kd F sam outC))))))))) memTailF =
      some (C chgN (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur))))) := by
  have hb : b.toNoun = C (C cape.toNoun dat) b.fol := by
    unfold Bell.toNoun
    rw [hless]
    rfl
  have hget : nock (C by.get.battery (C b.toNoun (C by.battery (C (FinMap.toNoun NeedOrd.toNoun c2.rest.sure)
      layer2)))) by.get.battery = some (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b)) :=
    nock_of_minkR (getByT_link rpLib NeedOrd.toNoun c2.rest.sure b (A 0) [])
  have hput : ∀ v : NeedOrd, nock (C by.put.battery (C (C b.toNoun v.toNoun) (C by.battery
      (C (FinMap.toNoun NeedOrd.toNoun c2.rest.sure) layer2)))) by.put.battery =
      some (FinMap.toNoun NeedOrd.toNoun (Treap.put c2.rest.sure b v)) := fun v =>
    nock_of_minkR (putByT_link rpLib NeedOrd.toNoun c2.rest.sure b v (A 0) [])
  have hgetm : nock (C by.get.battery (C b.toNoun (C by.battery (C (mapN mN) layer2)))) by.get.battery =
      some (A 0) := by
    have h := nock_of_minkR (getByT_link rpLib Straight.toNoun mN b (A 0) [])
    rw [hprev] at h
    exact h
  have hputm : nock (C by.put.battery (C (C b.toNoun (Straight.toNoun str)) (C by.battery (C (mapN mN) layer2))))
      by.put.battery = some (mapN (Treap.put mN b str)) :=
    nock_of_minkR (putByT_link rpLib Straight.toNoun mN b str (A 0) [])
  have hfin := fun movedN surN' wasN c3N => memFinish_run hl2 memFinishF movedN surN' wasN nnewN lazN nedFN bnedN oN
    sur.toNoun gen2N nmN s0 lfN mb (A 1701736292) (flag keep) (mapN mN) (A 0) c3N cape.toNoun dat b.fol dn kd F sam imm
    (Straight.toNoun str) hl1 hl2' hl3 hd1 hd3 ha1 ha2 ha3 ht1 ht2 ht3
  have hchg := fun sprevN finN movedN surN' wasN resR cacheN (hm : movedN = A 0 ∨ movedN = A 1) =>
    memChg_run hl2 b sprevN finN movedN surN' wasN nnewN resR gen2N nmN (C bat (C s0 pay)) lfN (A 0) mb (A 1701736292)
      (flag keep) (mapN mN) cacheN dn kd (A 0) F sam hm
  have hput1 := hput sur
  simp only [hb] at hget hput hput1 hgetm hputm hchg
  rw [hb]
  unfold memCtxN at hfin ⊢
  simp only [Frame.cacheNoun, sureSet]
  generalize hwas : Treap.get c2.rest.sure b = was at hget ⊢
  generalize listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm = immN at *
  generalize mapN mN = mlN at *
  generalize FinMap.toNoun NeedOrd.toNoun c2.rest.sure = sureN at *
  unfold memTailF memNoneBr
  cases was with
  | none =>
    by_cases hne : sur.toNoun = C (A 1701736302) (A 0)
    · refine ⟨memChgV (A 1) nnewN, ?_⟩
      have hmv : (sur.toNoun = C (A 1701736302) (A 0)) = True := eq_true hne
      simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, keptSur, hget, hput1, hgetm, hputm, hfin, hchg, hmv,
        memChg_cons]
    · refine ⟨memChgV (A 0) nnewN, ?_⟩
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, keptSur, hget, hput1, hgetm, hputm, hfin, hchg, hne, memChg_cons]
  | some w =>
    have hputw := hput w
    cases keep with
    | false =>
      have hff : flag false = A 1 := rfl
      simp only [hff] at hfin hchg ⊢
      by_cases hne : sur.toNoun = w.toNoun
      · refine ⟨memChgV (A 1) nnewN, ?_⟩
        have hmv : (sur.toNoun = w.toNoun) = True := eq_true hne
        simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, keptSur, flag, hget, hput1, hgetm, hputm, hfin,
          hchg, hmv, memChg_cons]
      · refine ⟨memChgV (A 0) nnewN, ?_⟩
        simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, keptSur, flag, hget, hput1, hgetm, hputm, hfin,
          hchg, hne, memChg_cons]
    | true =>
      have hft : flag true = A 0 := rfl
      simp only [hft] at hfin hchg ⊢
      refine ⟨memChgV (A 1) nnewN, ?_⟩
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, keptSur, flag, hget, hputw, hgetm, hputm, hfin, hchg, memChg_cons]

/-- **The gate of the roll of `final` on the pill's `member`, at a bell with no entry in `map-local`** (Hoon 4143 to
3708 at `%done`, then 3741): where the Nock of each callee returns, the gate returns the map with the straight of
`+to-straight` put at `b`, and the cache of `+collapse-shape`'s `gen` with `.sur` as it is kept (`keptSur`) put at
`b` into `sure.cache`.  Every hypothesis is one callee's Nock in plain `nock`, on nouns: the arm's formula in its
core (`slot?`), the gate the arm builds, the gate's product on the sample that `member` hands it.

`outC` is the core of `+compile-scc-in`'s gate (the arms `comp` 22494, `+inlined` 1526, `+bake-need` 195322,
`+need-to-ordered` 22484, `+sure-of` 179962); `[bat s0 pay]` is the door `comp` makes (the arms `+run` 12287,
`+collapse-shape` 6134, `+coerce-lazy` 24062, `+soft-done` 5628, `+add-ops` 382459, `+to-straight` 764894). -/
theorem memDone_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (hprev : Treap.get mN b = none) (cN : Noun) (c2 : CacheX) (sur : NeedOrd)
    (str : Straight TM) (dn kd F scN lsN jhN crest0 : Noun) (imm : List (Nat × Noun))
    {compA compF compS compC bat s0 pay inlA inlF inlS inlC nmN c1N runA runF runS nexN gen1N colA colF colS nedFN
      snedN slokN lazR oN g1 g2 g3 g4 g5 g6 g7 gR bakA bakF bakS bakC bnedN ntoA ntoF ntoS ntoC sordN nnewN
      surA surF surS surC clA clF clS gen3N sdA gen4N aoA aoF aoS gen5N tsA tsF tsS heldN helN freN retsN mineN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C cape.toNoun dat) b.fol) (C (A 1) (A 1))) (C by.battery
      (C heldN layer2)))) by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C cape.toNoun dat) b.fol) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hc1 : slot? 22494 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C lsN (C jhN (C (mapN mN) (C (A 0) (C (C cape.toNoun dat) b.fol)))))) compC))
      compF = some (C bat (C s0 pay)))
    (hi1 : slot? 1526 outC = some inlA) (hi2 : nock outC inlA = some (C inlF (C inlS inlC)))
    (hi3 : nock (C inlF (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) inlC)) inlF = some (C nmN c1N))
    (hr1 : ∀ x, slot? 12287 (C bat x) = some runA)
    (hr2 : ∀ g, nock (C bat (C g pay)) runA = some (C runF (C runS (C bat (C g pay)))))
    (hr3 : nock (C runF (C (C (A 1) (C nmN (C (C (A 1701736292) (A 0)) (A 0))))
      (C bat (C (memGen0 c1N mineN) pay)))) runF = some (C nexN gen1N))
    (hk1 : ∀ x, slot? 6134 (C bat x) = some colA)
    (hk2 : ∀ g, nock (C bat (C g pay)) colA = some (C colF (C colS (C bat (C g pay)))))
    (hk3 : nock (C colF (C (C nexN (C (C cape.toNoun helN) freN)) (C bat (C gen1N pay)))) colF =
      some (C (C nedFN (C (C (C snedN slokN) lazR) oN))
        (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))))
    (hb1 : slot? 195322 outC = some bakA) (hb2 : nock outC bakA = some (C bakF (C bakS bakC)))
    (hb3 : nock (C bakF (C (C nedFN (C cape.toNoun dat)) bakC)) bakF =
      some (C bnedN (listNoun (fun x : Nat × Noun => C (A x.1) x.2) imm)))
    (hn1 : slot? 22484 outC = some ntoA) (hn2 : nock outC ntoA = some (C ntoF (C ntoS ntoC)))
    (hn3 : nock (C ntoF (C snedN ntoC)) ntoF = some sordN) (hn4 : nock (C ntoF (C bnedN ntoC)) ntoF = some nnewN)
    (hs1 : slot? 179962 outC = some surA) (hs2 : nock outC surA = some (C surF (C surS surC)))
    (hs3 : nock (C surF (C (C (C sordN slokN) cape.toNoun) surC)) surF = some sur.toNoun)
    (hl1 : ∀ x, slot? 24062 (C bat x) = some clA)
    (hl2' : ∀ g, nock (C bat (C g pay)) clA = some (C clF (C clS (C bat (C g pay)))))
    (hl3 : nock (C clF (C (C nedFN (C oN (C (C (C snedN slokN) lazR) cape.toNoun)))
      (C bat (C (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR)))))))) pay)))) clF = some gen3N)
    (hd1 : ∀ x, slot? 5628 (C bat x) = some sdA)
    (hd3 : nock (C bat (C gen3N pay)) sdA = some gen4N)
    (ha1 : ∀ x, slot? 382459 (C bat x) = some aoA)
    (ha2 : ∀ g, nock (C bat (C g pay)) aoA = some (C aoF (C aoS (C bat (C g pay)))))
    (ha3 : nock (C aoF (C (C oN (listNoun (fun x : Nat × Noun => C (A 7171433) (C x.2 (A x.1))) imm))
      (C bat (C gen4N pay)))) aoF = some gen5N)
    (ht1 : ∀ x, slot? 764894 (C bat x) = some tsA)
    (ht2 : ∀ g, nock (C bat (C g pay)) tsA = some (C tsF (C tsS (C bat (C g pay)))))
    (ht3 : nock (C tsF (C (C (A 1954047342) (C (C (C bnedN (A 0)) (A 0)) (C (A 0) oN))) (C bat (C gen5N pay)))) tsF =
      some (Straight.toNoun str)) :
    finG csiMemBody (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC) (flag keep) (C (mapN mN) cN) b.toNoun =
      some (C (mapN (Treap.put mN b str))
        (Frame.cacheNoun (sureSet c2 b (keptSur true keep (Treap.get c2.rest.sure b) sur)))) := by
  have hb : b.toNoun = C (C cape.toNoun dat) b.fol := by
    unfold Bell.toNoun
    rw [hless]
    rfl
  obtain ⟨chgN, hT⟩ := memTail_run hl2 b cape dat hless keep mN hprev c2 sur str nnewN (C (C snedN slokN) lazR)
    nedFN bnedN oN (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR)))))))) nmN s0 (C (C cape.toNoun helN) freN) memSkel dn kd F
    (C scN (C lsN (C jhN crest0))) imm hl1 hl2' hl3 hd1 hd3 ha1 ha2 ha3 ht1 ht2 ht3
  have hP := memPre_run hl2 cape.toNoun dat b.fol (flag keep) (mapN mN) cN dn kd F scN lsN jhN crest0 hls hhg hrs hmn hc1 hc2 hc3 hi1
    hi2 hi3 hr1 hr2 hr3 hk1 hk2 hk3 hb1 hb2 hb3 hn1 hn2 hn3 hn4 hs1 hs2 hs3
  rw [hb] at hT
  unfold finG
  rw [csiMemBody_skel, hb]
  simp only []
  rw [hP, hT]
  simp [nock_exec]

end Formalization.Link
