import lemmas.Link.Drv.MemNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of `member` outside `%done` on the pill's formula (track DRV, run eight)

`member` of `+compile-scc-in` (Hoon 3494 to 3637) at the modes `%may` and `%must`: the `%may` roll and the sweeps
of a class with several members.  Run five ran the gate at `%done` with no previous entry (`MemNock.lean`); the two
parts it kept whole are opened here: the branch of `+run-shape` (`memShapeBr`, the second branch of
`!@  dedicated-shape-pass` behind `?.  done`, Hoon 3539 to 3549) and the branch of a previous entry of `b` in
`map-local` (`memSomeBr`, Hoon 3622 to 3637).  Both are literal nouns written by `S/drv/r5/mk.py` from the dump's
formula (`S/drv/r8/nouns-shape.lean`) and tied to the parts by the kernel (`memShapeBr_eq`, `memSomeBr_eq`).

```hoon
=^  ,res  gen                                                 ::  memShapePre_run
  ?.  done
    =^  l=laze  gen  (~(run-shape comp gen) nomm [%done ~] ~)
    =/  shape
      =/  collapsed=need-ordered
        ?:  ?=(%must mode)  (laze-collapse l cape.less.b)
        (laze-may l cape.less.b)
      (bake-need-ord collapsed less.b)
    :_  gen
    [shape *need-lazy *need *baked `@uwoo`0 (sure-of sure.l cape.less.b)]
  ..
=.  cache  cache.gen
=/  was=(unit need-ordered)  (~(get by sure.cache) b)         ::  memTailS_run
=/  sur=need-ordered  ?~(was sur ?.(keep sur ?:(done u.was (meet-sure sur u.was))))
=.  sure.cache  (~(put by sure.cache) b sur)
=/  moved=?  !=(sur (fall was [%none ~]))
=/  finish  |=  pessimized=(unit need-ordered)  ?.  done  [?~(pessimized need-new u.pessimized) 0 ~]  ..
?~  s-previous=(~(get by map-local) b)
  :+  ?|(moved !?=([%none ~] need-new) !?=([%none ~] (~(gut by top) b [%none ~])))
    (~(put by map-local) b (finish ~))
  cache
=/  need-pessimized  (msg-need-ord-kept need-new need.u.s-previous cape.less.b)
:+  |(moved !=(need-pessimized need.u.s-previous))
  (~(put by map-local) b ?:(=(need-pessimized need-new) (finish ~) (finish `need-pessimized)))
cache
```

* **`memShapePre_run`**: the front at `%may` (`must = false`) or `%must` (`must = true`), an equation of
  `Option Noun`: where the door of `comp`, `+inlined`, `+run-shape`, `+laze-may` or `+laze-collapse`,
  `+bake-need-ord` and `+sure-of` return, the whole is the tail `memTailF` on the subject with `res` and `gen`
  pushed and `cache` set to `cache.gen`.
* **`memTailS_run`**: the tail outside `%done`, with or without a previous entry of `b` in `map-local`: the triple
  `[chg map cache]` of the model's `memberSweep`: `chg` EXACT (a sweep reads it), the map with `[need 0 ~]` put at
  `b` (`holdS`), the cache with `.sur` as it is kept (`keptSur false keep`) put at `b` into `sure.cache`.
* **`memSweep_run`**: the two composed: the gate `member` on `[b mode keep m top c]`.

Every callee is a hypothesis in plain `nock` on nouns, as in `MemNock.lean`.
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
open Formalization.Link.Gen.Drv

section ShapeParts

/-- The part at axis 554153860399103 of `csiMemBody`. -/
def memSomeL : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 358254) (C (A 0) (A 262143)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 508)) (C (C (A 0) (A 26)) (C (A 0) (A 131056))))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 17179869183)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 524270))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 65532)) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 508)))) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))) (C (A 0) (A 2))))))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 524255))))))))

/-- The part at axis 2113929183 of `csiMemBody`. -/
def memShapeL : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 1531386) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736292) (A 0))))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1953723757)) (C (A 0) (A 1018)))) (C (C (A 8) (C (C (A 9) (C (A 179126) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 4080)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 195325) (C (A 0) (A 8191)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 4080)))) (C (A 0) (A 2))))))))))) (C (A 8) (C (C (A 9) (C (A 22396) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 4088)))) (C (A 0) (A 2)))))))))) (C (C (C (A 0) (A 2)) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 11194) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 8176)))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 14)))))))))))))

end ShapeParts

/-- The branch of `+run-shape` is the literal (kernel). -/
theorem memShapeBr_eq : memShapeBr = memShapeL := by unfold memShapeBr; kernel_rfl

/-- The branch of a previous entry is the literal (kernel). -/
theorem memSomeBr_eq : memSomeBr = memSomeL := by unfold memSomeBr; kernel_rfl

/-- The noun of the mode of a sweep: `%must` or `%may`. -/
def modeN (must : Bool) : Noun := if must then A 1953723757 else A 7954797

/-- The axis, in the core of `+compile-scc-in`, of the arm that collapses the laze: `+laze-collapse` at `%must`,
`+laze-may` at `%may`. -/
def colAx (must : Bool) : Nat := if must then 179126 else 195325

/-- **The front of `member` outside `%done`** (Hoon 3503 to 3561 through the branch of `+run-shape`): the door of
`comp`, `+inlined`, the bunt of `gen`, `+run-shape`, the collapse of the laze, `+bake-need-ord`, `+sure-of`, the
record `res`, and `cache` set to `cache.gen`. -/
theorem memShapePre_run {outC : Noun} (must : Bool) (capeN datN folN keepN mlN topN cN dn kd F scN lsN jhN crest0 : Noun)
    {compA compF compS compC bat s0 pay inlA inlF inlS inlC nmN c1N rsA rsF rsS snedN slokN entsN
      g1 g2 g3 g4 g5 g6 g7 c2N gR lcA lcF lcS lcC colN bkA bkF bkS bkC shapeN surA surF surS surC surN : Noun}
    (hc1 : slot? 1398 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C lsN (C jhN (C mlN (C topN (C (C capeN datN) folN)))))) compC)) compF =
      some (C bat (C s0 pay)))
    (hi1 : slot? 1526 outC = some inlA) (hi2 : nock outC inlA = some (C inlF (C inlS inlC)))
    (hi3 : nock (C inlF (C (C (C (C capeN datN) folN) (C lsN (C jhN cN))) inlC)) inlF = some (C nmN c1N))
    (hr1 : ∀ x, slot? 1531386 (C bat x) = some rsA)
    (hr2 : ∀ g, nock (C bat (C g pay)) rsA = some (C rsF (C rsS (C bat (C g pay)))))
    (hr3 : nock (C rsF (C (C nmN (C (C (A 1701736292) (A 0)) (A 0))) (C bat (C (memGen0 c1N) pay)))) rsF =
      some (C (C (C snedN slokN) entsN) (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR))))))))))
    (hl1 : slot? (colAx must) outC = some lcA) (hl2 : nock outC lcA = some (C lcF (C lcS lcC)))
    (hl3 : nock (C lcF (C (C (C (C snedN slokN) entsN) capeN) lcC)) lcF = some colN)
    (hb1 : slot? 22396 outC = some bkA) (hb2 : nock outC bkA = some (C bkF (C bkS bkC)))
    (hb3 : nock (C bkF (C (C colN (C capeN datN)) bkC)) bkF = some shapeN)
    (hs1 : slot? 11194 outC = some surA) (hs2 : nock outC surA = some (C surF (C surS surC)))
    (hs3 : nock (C surF (C (C (C snedN slokN) capeN) surC)) surF = some surN) :
    nock (C memSkel (C (C (C (C capeN datN) folN) (C (modeN must) (C keepN (C mlN (C topN cN)))))
        (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC))) memSkel =
      nock (C (C shapeN (C (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)) (C (C (A 1701736302) (A 0))
          (C (C (C (A 1701736302) (A 0)) (A 0)) (C (A 0) surN)))))
        (C (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR)))))))) (C nmN (C (C bat (C s0 pay)) (C (A 1)
          (C memSkel (C (C (C (C capeN datN) folN) (C (modeN must) (C keepN (C mlN (C topN c2N)))))
            (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC)))))))) memTailF := by
  unfold memGen0 at hr3
  unfold memCtxN
  generalize hM : memSkel = mb
  conv => lhs; arg 2; rw [← hM]
  unfold memSkel
  rw [memShapeBr_eq]
  unfold memShapeL
  cases must
  · unfold colAx at hl1
    simp only [Bool.false_eq_true, if_false] at hl1
    unfold modeN
    simp [nock_exec, eqCode_self, eqCode, hc1, hc2, hc3, hi1, hi2, hi3, hr1, hr2, hr3, hl1, hl2, hl3, hb1, hb2, hb3,
      hs1, hs2, hs3]
  · unfold colAx at hl1
    simp only [if_true] at hl1
    unfold modeN
    simp [nock_exec, eqCode_self, eqCode, hc1, hc2, hc3, hi1, hi2, hi3, hr1, hr2, hr3, hl1, hl2, hl3, hb1, hb2, hb3,
      hs1, hs2, hs3]

end Formalization.Link

#print axioms Formalization.Link.memShapeBr_eq
#print axioms Formalization.Link.memSomeBr_eq
#print axioms Formalization.Link.memShapePre_run
