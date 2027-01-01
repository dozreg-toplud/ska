import proofs.Link.Compile.MemNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The Nock of `member` outside `%done` on the pill's formula

`member` of `+compile-scc-in` (Hoon 4143 to 4290) at the modes `%may` and `%must`: the `%may` roll and the sweeps of a
class with several members.  `MemNock.lean` runs the gate at `%done` with no previous entry; the two parts it keeps
whole are opened here: the branch of `+run-shape` (`memShapeBr`, the second branch of `!@ dedicated-shape-pass` behind
`?. done`, Hoon 4192 to 4202) and the branch of a previous entry of `b` in `map-local` (`memSomeBr`, Hoon 4275 to
3724).  Both are literal nouns written by a script from the dump's formula and tied to the parts by the kernel
(`memShapeBr_eq`, `memSomeBr_eq`).

```hoon
=^  ,res  gen                                                 ::  memShapePre_run
  ?.  done
    =^  l=laze  gen  (~(run-shape comp gen) nomm [%done ~])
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
open Formalization.Link.Gen.CompileScc

section ShapeParts

/-- The part at axis 8866461766385663 of `csiMemBody`. -/
def memSomeL : Noun :=
  (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6102) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 22486) (C (A 0) (A 524287)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 508)) (C (C (A 0) (A 26)) (C (A 0) (A 8188))))) (C (A 0) (A 2)))))))))) (C (A 0) (A 8189)))) (C (A 0) (A 2)))))))) (C (A 7) (C (C (A 0) (A 1)) (C (C (A 6) (C (C (A 0) (A 30)) (C (C (A 1) (A 0)) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 26)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 1) (A 1)))))))) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 34359738367)))) (C (A 9) (C (A 340) (C (A 10) (C (C (A 6) (C (A 0) (A 1048558))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 131068)) (C (A 7) (C (C (A 0) (A 3)) (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 508)))) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 0)) (C (A 0) (A 2)))))) (C (A 0) (A 2))))))))))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 1048543))))))))

/-- The part at axis 33822867423 of `csiMemBody`. -/
def memShapeL : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 765690) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 14)) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736292) (A 0))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 6) (C (C (A 5) (C (C (A 1) (A 1953723757)) (C (A 0) (A 2042)))) (C (C (A 8) (C (C (A 9) (C (A 22492) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 252)) (C (A 0) (A 253))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 781309) (C (A 0) (A 16383)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (C (A 0) (A 8176)) (C (A 0) (A 253))))) (C (A 0) (A 2))))))))))) (C (A 8) (C (C (A 9) (C (A 89982) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 6)) (C (A 0) (A 8184)))) (C (A 0) (A 2)))))))))) (C (C (C (A 0) (A 2)) (C (C (A 1) (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0))) (C (C (A 1) (C (A 1701736302) (A 0))) (C (C (A 1) (C (C (A 1701736302) (A 0)) (A 0))) (C (C (A 1) (A 0)) (C (A 8) (C (C (A 9) (C (A 179962) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (A 0) (A 16368)))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 14)))))))))))))

end ShapeParts

/-- The branch of `+run-shape` is the literal (kernel). -/
theorem memShapeBr_eq : memShapeBr = memShapeL := by unfold memShapeBr; kernel_rfl

/-- The branch of a previous entry is the literal (kernel). -/
theorem memSomeBr_eq : memSomeBr = memSomeL := by unfold memSomeBr; kernel_rfl

/-- The noun of the mode of a sweep: `%must` or `%may`. -/
def modeN (must : Bool) : Noun := if must then A 1953723757 else A 7954797

/-- The axis, in the core of `+compile-scc-in`, of the arm that collapses the laze: `+laze-collapse` at `%must`,
`+laze-may` at `%may`. -/
def colAx (must : Bool) : Nat := if must then 22492 else 781309

/-- What the arm is given of the leaves of the member: `[cape.less.b hel]` at `%must`, `cape.less.b` at `%may`. -/
def colLe (must : Bool) (capeN helN : Noun) : Noun := if must then C capeN helN else capeN

/-- **The front of `member` outside `%done`** (Hoon 4152 to 4214 through the branch of `+run-shape`): the door of
`comp`, `+inlined`, the bunt of `gen`, `+run-shape`, the collapse of the laze, `+bake-need-ord`, `+sure-of`, the
record `res`, and `cache` set to `cache.gen`. -/
theorem memShapePre_run {outC : Noun} (hl2o : slot? 65535 outC = some layer2) (must : Bool) (capeN datN folN keepN mlN topN cN dn kd F scN lsN jhN crest0 : Noun)
    {compA compF compS compC bat s0 pay inlA inlF inlS inlC nmN c1N rsA rsF rsS snedN slokN entsN
      g1 g2 g3 g4 g5 g6 g7 c2N gR lcA lcF lcS lcC colN bkA bkF bkS bkC shapeN surA surF surS surC surN heldN helN freN retsN mineN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C capeN datN) folN) (C (A 1) (A 1))) (C by.battery (C heldN layer2))))
      by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C capeN datN) folN) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hc1 : slot? 22494 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C lsN (C jhN (C mlN (C topN (C (C capeN datN) folN)))))) compC)) compF =
      some (C bat (C s0 pay)))
    (hi1 : slot? 1526 outC = some inlA) (hi2 : nock outC inlA = some (C inlF (C inlS inlC)))
    (hi3 : nock (C inlF (C (C (C (C capeN datN) folN) (C lsN (C jhN cN))) inlC)) inlF = some (C nmN c1N))
    (hr1 : ∀ x, slot? 765690 (C bat x) = some rsA)
    (hr2 : ∀ g, nock (C bat (C g pay)) rsA = some (C rsF (C rsS (C bat (C g pay)))))
    (hr3 : nock (C rsF (C (C nmN (C (A 1701736292) (A 0))) (C bat (C (memGen0 c1N mineN) pay)))) rsF =
      some (C (C (C snedN slokN) entsN) (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR))))))))))
    (hl1 : slot? (colAx must) outC = some lcA) (hl2 : nock outC lcA = some (C lcF (C lcS lcC)))
    (hl3 : nock (C lcF (C (C (C (C snedN slokN) entsN) (C (colLe must capeN helN) freN)) lcC)) lcF = some colN)
    (hb1 : slot? 89982 outC = some bkA) (hb2 : nock outC bkA = some (C bkF (C bkS bkC)))
    (hb3 : nock (C bkF (C (C colN (C capeN datN)) bkC)) bkF = some shapeN)
    (hs1 : slot? 179962 outC = some surA) (hs2 : nock outC surA = some (C surF (C surS surC)))
    (hs3 : nock (C surF (C (C (C snedN slokN) capeN) surC)) surF = some surN) :
    nock (C memSkel (C (C (C (C capeN datN) folN) (C (modeN must) (C keepN (C mlN (C topN cN)))))
        (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC))) memSkel =
      nock (C (C shapeN (C (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)) (C (C (A 1701736302) (A 0))
          (C (C (C (A 1701736302) (A 0)) (A 0)) (C (A 0) surN)))))
        (C (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR)))))))) (C nmN (C (C bat (C s0 pay)) (C (C (C capeN helN) freN) (C (A 1)
          (C memSkel (C (C (C (C capeN datN) folN) (C (modeN must) (C keepN (C mlN (C topN c2N)))))
            (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC))))))))) memTailF := by
  unfold memGen0 at hr3
  unfold memCtxN
  generalize hM : memSkel = mb
  conv => lhs; arg 2; rw [← hM]
  unfold memSkel
  rw [memShapeBr_eq]
  unfold memShapeL
  cases must
  · unfold colAx at hl1
    unfold colLe at hl3
    simp only [Bool.false_eq_true, ite_false] at hl1 hl3
    unfold modeN
    simp [nock_exec, eqCode_self, eqCode, hl2o, by.arm_at, by_arm, by.gut.arm_at, gut_arm, by.got.arm_at, got_arm, hls,
      hhg, hrs, hmn, hc1, hc2, hc3, hi1, hi2, hi3, hr1, hr2, hr3, hl1, hl2, hl3, hb1, hb2, hb3,
      hs1, hs2, hs3]
  · unfold colAx at hl1
    unfold colLe at hl3
    simp only [ite_true] at hl1 hl3
    unfold modeN
    simp [nock_exec, eqCode_self, eqCode, hl2o, by.arm_at, by_arm, by.gut.arm_at, gut_arm, by.got.arm_at, got_arm, hls,
      hhg, hrs, hmn, hc1, hc2, hc3, hi1, hi2, hi3, hr1, hr2, hr3, hl1, hl2, hl3, hb1, hb2, hb3,
      hs1, hs2, hs3]

/-! ## The tail outside `%done` -/

/-- `[%none ~]` as the formula writes it is the noun of `NeedOrd.none`. -/
theorem noneN_eq : (C (A 1701736302) (A 0) : Noun) = NeedOrd.none.toNoun := rfl

/-- `!=` of two needs, as the Nock computes it on their nouns. -/
theorem flag_bne_noun (a b : NeedOrd) : flag (a != b) = if a.toNoun = b.toNoun then A 1 else A 0 := by
  by_cases h : a = b <;> simp [flag, h]

/-- The straight that `finish` makes outside `%done`: `[need 0 ~]`. -/
theorem holdS_noun (nd : NeedOrd) : Straight.toNoun (holdS nd) = C nd.toNoun (C (A 0) (A 0)) := by
  show C nd.toNoun (C (A 0) (HoonMap.toNoun Blob.toNoun (HoonMap.empty : TM Blob))) = _
  rw [HoonMap.toNoun_empty]

/-- **`finish` outside `%done` at `~`** (Hoon 4247): `[need-new 0 ~]`. -/
theorem memFinishS_nil (fb movedN surN' wasN nnewN resR gen2N nmN D0 lfN rest : Noun) :
    nock (C fb (C (A 0) (C movedN (C surN' (C wasN (C (C nnewN resR) (C gen2N (C nmN (C D0 (C lfN (C (A 1) rest)))))))))))
      memFinishF = some (C nnewN (C (A 0) (A 0))) := by
  unfold memFinishF
  simp [nock_exec, eqCode_self, eqCode]

/-- **`finish` outside `%done` at a pessimized shape** (Hoon 4247): `[u.pessimized 0 ~]`. -/
theorem memFinishS_some (fb npN movedN surN' wasN nnewN resR gen2N nmN D0 lfN rest : Noun) :
    nock (C fb (C (C (A 0) npN) (C movedN (C surN' (C wasN (C (C nnewN resR) (C gen2N (C nmN (C D0 (C lfN (C (A 1) rest)))))))))))
      memFinishF = some (C npN (C (A 0) (A 0))) := by
  unfold memFinishF
  simp [nock_exec, eqCode_self, eqCode]

/-- The subject of `member` behind the record `res` and `gen`, outside `%done`. -/
def memSubj (resN gen2N nmN D0 lfN mb bN mdN keepN mlN topN cacheN ctx : Noun) : Noun :=
  C resN (C gen2N (C nmN (C D0 (C lfN (C (A 1) (C mb (C (C bN (C mdN (C keepN (C mlN (C topN cacheN))))) ctx)))))))

/-- **The tail of `member` outside `%done` up to the test of a previous entry** (Hoon 4215 to 4268): `was`, `.sur`
as it is kept (`keptSur false keep`; `+meet-sure` at `keep` `&`), the write of `sure.cache` at `b`, `moved`, the
gate `finish`, and the read of `map-local` at `b` (`sprevN`).  An equation of `Option Noun`. -/
theorem memTailA_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (b : Bell) (keep : Bool) (c2 : CacheX) (sur : NeedOrd)
    (nnewN lazN nedFN bakN oN gen2N nmN D0 lfN mb mdN mlN topN dn kd F sam sprevN : Noun)
    {msA msF msS msC : Noun}
    (hm1 : slot? 89980 outC = some msA) (hm2 : nock outC msA = some (C msF (C msS msC)))
    (hm3 : ∀ w : NeedOrd, nock (C msF (C (C sur.toNoun w.toNoun) msC)) msF = some (meetSure sur w).toNoun)
    (hgetm : nock (C by.get.battery (C b.toNoun (C by.battery (C mlN layer2)))) by.get.battery = some sprevN) :
    nock (memSubj (C nnewN (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) gen2N nmN D0 lfN mb b.toNoun mdN (flag keep)
        mlN topN (Frame.cacheNoun c2) (memCtxN dn kd F sam outC)) memTailF =
      nock (C sprevN (C (C memFinishF (C (A 0)
          (C (flag (keptSur false keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none))
            (C (keptSur false keep (Treap.get c2.rest.sure b) sur).toNoun
              (C (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b))
                (memSubj (C nnewN (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) gen2N nmN D0 lfN mb b.toNoun mdN
                  (flag keep) mlN topN
                  (Frame.cacheNoun (sureSet c2 b (keptSur false keep (Treap.get c2.rest.sure b) sur)))
                  (memCtxN dn kd F sam outC)))))))
          (C (flag (keptSur false keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none))
            (C (keptSur false keep (Treap.get c2.rest.sure b) sur).toNoun
              (C (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b))
                (memSubj (C nnewN (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) gen2N nmN D0 lfN mb b.toNoun mdN
                  (flag keep) mlN topN
                  (Frame.cacheNoun (sureSet c2 b (keptSur false keep (Treap.get c2.rest.sure b) sur)))
                  (memCtxN dn kd F sam outC)))))))
        (C (A 6) (C (C (A 5) (C (C (A 1) (A 0)) (C (A 0) (A 2)))) (C memNoneBr memSomeBr))) := by
  have hget : nock (C by.get.battery (C b.toNoun (C by.battery (C (FinMap.toNoun NeedOrd.toNoun c2.rest.sure)
      layer2)))) by.get.battery = some (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b)) :=
    nock_of_minkR (getByT_link rpLib NeedOrd.toNoun c2.rest.sure b (A 0) [])
  have hput : ∀ v : NeedOrd, nock (C by.put.battery (C (C b.toNoun v.toNoun) (C by.battery
      (C (FinMap.toNoun NeedOrd.toNoun c2.rest.sure) layer2)))) by.put.battery =
      some (FinMap.toNoun NeedOrd.toNoun (Treap.put c2.rest.sure b v)) := fun v =>
    nock_of_minkR (putByT_link rpLib NeedOrd.toNoun c2.rest.sure b v (A 0) [])
  have hput1 := hput sur
  rw [flag_bne_noun]
  unfold memSubj memCtxN
  simp only [Frame.cacheNoun, sureSet]
  generalize hwas : Treap.get c2.rest.sure b = was at hget ⊢
  generalize b.toNoun = bN at *
  generalize FinMap.toNoun NeedOrd.toNoun c2.rest.sure = sureN at *
  unfold memTailF
  cases was with
  | none =>
    have hk : keptSur false keep (Option.none : Option NeedOrd) sur = sur := rfl
    rw [hk]
    simp only [Option.getD_none, ← noneN_eq]
    by_cases hne : sur.toNoun = C (A 1701736302) (A 0)
    · have hmv : (sur.toNoun = C (A 1701736302) (A 0)) = True := eq_true hne
      cases keep <;>
      simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hmv]
    · cases keep <;>
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
        put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hne]
  | some w =>
    simp only [Option.getD_some]
    cases keep with
    | false =>
      have hk : keptSur false false (some w) sur = sur := rfl
      rw [hk]
      by_cases hne : sur.toNoun = w.toNoun
      · have hmv : (sur.toNoun = w.toNoun) = True := eq_true hne
        simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hmv]
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hput1, hgetm, hne]
    | true =>
      have hk : keptSur false true (some w) sur = meetSure sur w := rfl
      rw [hk]
      have hms := hm3 w
      have hputw := hput (meetSure sur w)
      generalize meetSure sur w = ms at *
      by_cases hne : ms.toNoun = w.toNoun
      · have hmv : (ms.toNoun = w.toNoun) = True := eq_true hne
        simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hputw, hgetm, hmv, hm1, hm2, hms]
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.get.arm_at, get_arm, by.put.arm_at,
          put_arm, fall.arm_at, fall_arm, fallBattery, unitNoun, flag, hget, hputw, hgetm, hne, hm1, hm2, hms]

/-! ## The two branches behind the test of a previous entry -/

/-- `chg` of `member` at no previous entry (Hoon 4269 to 4272), as a noun, with the entry of `top` read. -/
def memChgW (movedN nnewN tvN : Noun) : Noun :=
  if movedN = A 0 then A 0
  else if nnewN = C (A 1701736302) (A 0) then (if tvN = C (A 1701736302) (A 0) then A 1 else A 0) else A 0

/-- The formula of `chg` returns, at any `top` whose `gut:by` at `b` returns. -/
theorem memChgW_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (bN topN tvN sprevN finN movedN surN' wasN nnewN resR gen2N nmN D0 lfN dnN mb mdN keepN mlN cacheN dn kd ml0 F
      sam : Noun)
    (hgut : nock (C by.gut.battery (C (C bN (C (A 1701736302) (A 0))) (C by.battery (C topN layer2))))
      by.gut.battery = some tvN)
    (hm : movedN = A 0 ∨ movedN = A 1) :
    nock (C sprevN (C finN (C movedN (C surN' (C wasN (C (C nnewN resR) (C gen2N (C nmN (C D0 (C lfN (C dnN (C mb
      (C (C bN (C mdN (C keepN (C mlN (C topN cacheN))))) (C dn (C kd (C ml0 (C F (C sam outC))))))))))))))))))
      memChgF = some (memChgW movedN nnewN tvN) := by
  unfold memChgF memChgW
  rcases hm with rfl | rfl
  · simp [nock_exec]
  · rcases nnewN with a | ⟨t, r⟩
    · simp [nock_exec]
    · by_cases ht : t = A 1701736302
      · by_cases hr : r = A 0
        · subst ht hr
          rcases tvN with a | ⟨t2, r2⟩
          · simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut]
          · by_cases ht2 : t2 = A 1701736302
            · by_cases hr2 : r2 = A 0
              · subst ht2 hr2
                simp [nock_exec, eqCode_self, hl2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut]
              · subst ht2
                simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut, hr2,
                  Ne.symm hr2]
            · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.gut.arm_at, gut_arm, hgut, ht2,
                Ne.symm ht2]
        · subst ht
          simp [nock_exec, eqCode_self, eqCode, hr, Ne.symm hr]
      · simp [nock_exec, eqCode, ht, Ne.symm ht]

/-- The noun of `chg` at no previous entry is the model's flag (`memberSweep`). -/
theorem memChgW_flag (mv : Bool) (shape tv : NeedOrd) :
    memChgW (flag mv) shape.toNoun tv.toNoun = flag (mv || shape != NeedOrd.none || tv != NeedOrd.none) := by
  unfold memChgW
  rw [noneN_eq]
  cases mv <;> by_cases h1 : shape = NeedOrd.none <;> by_cases h2 : tv = NeedOrd.none <;> simp [flag, h1, h2]

/-- The subject of `member` at the test of a previous entry: `moved`, `.sur` as kept, `was`, then `memSubj`. -/
def memS3 (movedN surN' wasN subj : Noun) : Noun := C movedN (C surN' (C wasN subj))

/-- **The branch of no previous entry, outside `%done`** (Hoon 4269 to 4274): `chg` of the model, the map with
`[need-new 0 ~]` put at `b`, the cache. -/
theorem memNoneS_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (b : Bell)
    (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd) (shape : NeedOrd) (mv : Bool)
    (surN' wasN resR gen2N nmN D0 lfN mb mdN keepN cacheN dn kd F sam : Noun) :
    nock (C (A 0) (C (C memFinishF (C (A 0)
        (memS3 (flag mv) surN' wasN (memSubj (C shape.toNoun resR) gen2N nmN D0 lfN mb b.toNoun mdN keepN (mapN mN)
          (FinMap.toNoun NeedOrd.toNoun topF) cacheN (memCtxN dn kd F sam outC)))))
        (memS3 (flag mv) surN' wasN (memSubj (C shape.toNoun resR) gen2N nmN D0 lfN mb b.toNoun mdN keepN (mapN mN)
          (FinMap.toNoun NeedOrd.toNoun topF) cacheN (memCtxN dn kd F sam outC))))) memNoneBr =
      some (C (flag (mv || shape != NeedOrd.none || (Treap.get topF b).getD NeedOrd.none != NeedOrd.none))
        (C (mapN (Treap.put mN b (holdS shape))) cacheN)) := by
  have hgut : nock (C by.gut.battery (C (C b.toNoun (C (A 1701736302) (A 0))) (C by.battery
      (C (FinMap.toNoun NeedOrd.toNoun topF) layer2)))) by.gut.battery =
      some ((Treap.get topF b).getD NeedOrd.none).toNoun := by
    have h := nock_of_minkR (gutByT_link rpLib NeedOrd.toNoun topF b (C (A 1701736302) (A 0)) (A 0) [])
    cases hg : Treap.get topF b with
    | none => rw [hg] at h; exact h
    | some v => rw [hg] at h; exact h
  have hputm : nock (C by.put.battery (C (C b.toNoun (C shape.toNoun (C (A 0) (A 0)))) (C by.battery
      (C (mapN mN) layer2)))) by.put.battery = some (mapN (Treap.put mN b (holdS shape))) := by
    have h := nock_of_minkR (putByT_link rpLib Straight.toNoun mN b (holdS shape) (A 0) [])
    rw [holdS_noun] at h
    exact h
  have hchg := fun sprevN finN surN' wasN resR gen2N nmN D0 lfN dnN mb mdN keepN mlN cacheN dn kd ml0 F sam =>
    memChgW_run (outC := outC) hl2 b.toNoun (FinMap.toNoun NeedOrd.toNoun topF)
      ((Treap.get topF b).getD NeedOrd.none).toNoun sprevN finN (flag mv) surN' wasN shape.toNoun resR gen2N nmN D0 lfN
      dnN mb mdN keepN mlN cacheN dn kd ml0 F sam hgut (by cases mv <;> simp [flag])
  rw [← memChgW_flag]
  unfold memS3 memSubj memCtxN
  generalize b.toNoun = bN at *
  generalize mapN mN = mlN at *
  generalize FinMap.toNoun NeedOrd.toNoun topF = topN at *
  unfold memNoneBr
  simp [nock_exec, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, memFinishS_nil, hchg, memChg_cons]

/-- `|(moved !=(np need.u.s-previous))` as the Nock computes it. -/
theorem flag_or_bne (mv : Bool) (a b : NeedOrd) :
    flag (mv || a != b) = if mv then A 0 else if a.toNoun = b.toNoun then A 1 else A 0 := by
  cases mv <;> by_cases h : a = b <;> simp [flag, h]

/-- **The branch of a previous entry, outside `%done`** (Hoon 4275 to 4290): `+msg-need-ord-kept` of the new shape
and the previous one, `chg` of the model, the map with `[need-pessimized 0 ~]` put at `b`, the cache. -/
theorem memSomeS_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (b : Bell) (cape : Cape) (dat : Noun)
    (hless : b.less = Sock.mk cape dat) (mN : FinMap Bell (Straight TM)) (s : Straight TM) (shape np : NeedOrd)
    (mv : Bool) (surN' wasN resR gen2N nmN D0 lorN freN mb mdN keepN topN cacheN dn kd F sam : Noun)
    {mkA mkF mkS mkC hoA hoF hoS hoC kpN : Noun}
    (hk1 : slot? 22486 outC = some mkA) (hk2 : nock outC mkA = some (C mkF (C mkS mkC)))
    (hk3 : nock (C mkF (C (C shape.toNoun (C s.need.toNoun lorN)) mkC)) mkF = some kpN)
    (hh1 : slot? 6102 outC = some hoA) (hh2 : nock outC hoA = some (C hoF (C hoS hoC)))
    (hh3 : nock (C hoF (C (C kpN freN) hoC)) hoF = some np.toNoun) :
    nock (C (C (A 0) (Straight.toNoun s)) (C (C memFinishF (C (A 0)
        (memS3 (flag mv) surN' wasN (memSubj (C shape.toNoun resR) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN keepN (mapN mN)
          topN cacheN (memCtxN dn kd F sam outC)))))
        (memS3 (flag mv) surN' wasN (memSubj (C shape.toNoun resR) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN keepN (mapN mN)
          topN cacheN (memCtxN dn kd F sam outC))))) memSomeBr =
      some (C (flag (mv || np != s.need)) (C (mapN (Treap.put mN b (holdS np))) cacheN)) := by
  have hb : b.toNoun = C (C cape.toNoun dat) b.fol := by
    unfold Bell.toNoun
    rw [hless]
    rfl
  have hputm : nock (C by.put.battery (C (C b.toNoun (C np.toNoun (C (A 0) (A 0)))) (C by.battery
      (C (mapN mN) layer2)))) by.put.battery = some (mapN (Treap.put mN b (holdS np))) := by
    have h := nock_of_minkR (putByT_link rpLib Straight.toNoun mN b (holdS np) (A 0) [])
    rw [holdS_noun] at h
    exact h
  rw [memSomeBr_eq, flag_or_bne]
  obtain ⟨nd, k, bl⟩ := s
  simp only [Straight.toNoun] at hk3 ⊢
  generalize HoonMap.toNoun Blob.toNoun bl = blN
  simp only [hb] at hputm ⊢
  generalize mapN (Treap.put mN b (holdS np)) = outN at *
  generalize mapN mN = mlN at *
  unfold memS3 memSubj memCtxN memSomeL
  cases mv
  · by_cases h1 : np.toNoun = nd.toNoun
    · have h1' : (np.toNoun = nd.toNoun) = True := eq_true h1
      by_cases h2 : np.toNoun = shape.toNoun
      · have h2' : (np.toNoun = shape.toNoun) = True := eq_true h2
        rw [h2] at hputm
        simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          memFinishS_nil, memFinishS_some, flag, h1', h2']
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          memFinishS_nil, memFinishS_some, flag, h1', h2]
    · by_cases h2 : np.toNoun = shape.toNoun
      · have h2' : (np.toNoun = shape.toNoun) = True := eq_true h2
        rw [h2] at hputm
        simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          memFinishS_nil, memFinishS_some, flag, h1, h2']
      · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
          memFinishS_nil, memFinishS_some, flag, h1, h2]
  · by_cases h2 : np.toNoun = shape.toNoun
    · have h2' : (np.toNoun = shape.toNoun) = True := eq_true h2
      rw [h2] at hputm
      simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
        memFinishS_nil, memFinishS_some, flag, h2']
    · simp [nock_exec, eqCode_self, eqCode, hl2, by.arm_at, by_arm, by.put.arm_at, put_arm, hputm, hk1, hk2, hk3, hh1, hh2, hh3,
        memFinishS_nil, memFinishS_some, flag, h2]

/-! ## The gate `member` outside `%done` -/

/-- **`chg` of `member` in a sweep**, as the model's `memberSweep` computes it: `was` is the entry of `sure.cache`
at `b`, `prev` the need of the previous entry of `map-local`, `topB` the entry of `top`, `np` the pessimized
shape. -/
def sweepChg (keep : Bool) (was : Option NeedOrd) (sur shape np : NeedOrd) (prev : Option NeedOrd)
    (topB : NeedOrd) : Bool :=
  match prev with
  | Option.none =>
    keptSur false keep was sur != was.getD NeedOrd.none || shape != NeedOrd.none || topB != NeedOrd.none
  | some p => keptSur false keep was sur != was.getD NeedOrd.none || np != p

/-- **The tail of `member` outside `%done`** (Hoon 4215 to 4290): the triple `[chg map cache]`.  `np` is the need
put into `map-local`: the new shape at no previous entry (`hnp`), the product of `+msg-need-ord-kept` at one
(`hk3`). -/
theorem memTailS_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2)
    (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd) (c2 : CacheX) (shape sur np : NeedOrd)
    (lazN nedFN bakN oN gen2N nmN D0 lorN freN mb mdN dn kd F sam : Noun)
    {msA msF msS msC mkA mkF mkS mkC hoA hoF hoS hoC : Noun}
    (hm1 : slot? 89980 outC = some msA) (hm2 : nock outC msA = some (C msF (C msS msC)))
    (hm3 : ∀ w : NeedOrd, nock (C msF (C (C sur.toNoun w.toNoun) msC)) msF = some (meetSure sur w).toNoun)
    (hk1 : slot? 22486 outC = some mkA) (hk2 : nock outC mkA = some (C mkF (C mkS mkC)))
    (hh1 : slot? 6102 outC = some hoA) (hh2 : nock outC hoA = some (C hoF (C hoS hoC)))
    (hk3 : ∀ s, Treap.get mN b = some s → ∃ kpN,
      nock (C mkF (C (C shape.toNoun (C s.need.toNoun lorN)) mkC)) mkF = some kpN ∧
        nock (C hoF (C (C kpN freN) hoC)) hoF = some np.toNoun)
    (hnp : Treap.get mN b = none → np = shape) :
    nock (memSubj (C shape.toNoun (C lazN (C nedFN (C bakN (C oN sur.toNoun))))) gen2N nmN D0 (C lorN freN) mb b.toNoun mdN
        (flag keep) (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF) (Frame.cacheNoun c2)
        (memCtxN dn kd F sam outC)) memTailF =
      some (C (flag (sweepChg keep (Treap.get c2.rest.sure b) sur shape np ((Treap.get mN b).map (·.need))
          ((Treap.get topF b).getD NeedOrd.none)))
        (C (mapN (Treap.put mN b (holdS np)))
          (Frame.cacheNoun (sureSet c2 b (keptSur false keep (Treap.get c2.rest.sure b) sur))))) := by
  have hgetm : nock (C by.get.battery (C b.toNoun (C by.battery (C (mapN mN) layer2)))) by.get.battery =
      some (unitNoun Straight.toNoun (Treap.get mN b)) :=
    nock_of_minkR (getByT_link rpLib Straight.toNoun mN b (A 0) [])
  rw [memTailA_run hl2 b keep c2 sur shape.toNoun lazN nedFN bakN oN gen2N nmN D0 (C lorN freN) mb mdN (mapN mN)
    (FinMap.toNoun NeedOrd.toNoun topF) dn kd F sam _ hm1 hm2 hm3 hgetm]
  cases hp : Treap.get mN b with
  | none =>
    have hN := memNoneS_run hl2 b mN topF shape
      (keptSur false keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none)
      (keptSur false keep (Treap.get c2.rest.sure b) sur).toNoun
      (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b)) (C lazN (C nedFN (C bakN (C oN sur.toNoun)))) gen2N nmN D0 (C lorN freN)
      mb mdN (flag keep) (Frame.cacheNoun (sureSet c2 b (keptSur false keep (Treap.get c2.rest.sure b) sur))) dn kd F
      sam
    rw [hnp hp]
    unfold memS3 at hN
    simp only [unitNoun, sweepChg, Option.map_none]
    simp only [nock_exec, eqCode_self]
    exact hN
  | some s =>
    obtain ⟨kpN, e1, e2⟩ := hk3 s hp
    have hS := memSomeS_run hl2 b cape dat hless mN s shape np
      (keptSur false keep (Treap.get c2.rest.sure b) sur != (Treap.get c2.rest.sure b).getD NeedOrd.none)
      (keptSur false keep (Treap.get c2.rest.sure b) sur).toNoun
      (unitNoun NeedOrd.toNoun (Treap.get c2.rest.sure b)) (C lazN (C nedFN (C bakN (C oN sur.toNoun)))) gen2N nmN D0 lorN freN
      mb mdN (flag keep) (FinMap.toNoun NeedOrd.toNoun topF)
      (Frame.cacheNoun (sureSet c2 b (keptSur false keep (Treap.get c2.rest.sure b) sur))) dn kd F sam hk1 hk2
      e1 hh1 hh2 e2
    unfold memS3 at hS
    simp only [unitNoun, sweepChg, Option.map_some]
    simp only [nock_exec, eqCode]
    simp
    exact hS

/-- **The gate `member` outside `%done` on the pill's formula** (Hoon 4143 to 4290 at `%may`, `must = false`, or
`%must`): where the Nock of each callee returns, the gate on `[b mode keep map-local top cache]` returns the triple
`[chg ray cache]`: `chg` of the model, the map with `[np 0 ~]` put at `b`, and the cache of the `gen` that
`+run-shape` left (`c2`) with `.sur` as it is kept put at `b` into `sure.cache`.  Every hypothesis is one callee's
Nock in plain `nock`, on nouns.

`outC` is the core of `+compile-scc-in`'s gate (the arms `comp` 22494, `+inlined` 1526, `+laze-collapse` 22492,
`+laze-may` 781309, `+bake-need-ord` 89982, `+sure-of` 179962, `+meet-sure` 89980, `+msg-need-ord-kept` 22486,
`+held-out` 6102);
`[bat s0 pay]` is the door `comp` makes (the arm `+run-shape` 765690). -/
theorem memSweep_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (must : Bool)
    (b : Bell) (cape : Cape) (dat : Noun) (hless : b.less = Sock.mk cape dat) (keep : Bool)
    (mN : FinMap Bell (Straight TM)) (topF : FinMap Bell NeedOrd) (cN : Noun) (c2 : CacheX)
    (col shape sur np : NeedOrd) (dn kd F scN lsN jhN crest0 : Noun)
    {compA compF compS compC bat s0 pay inlA inlF inlS inlC nmN c1N rsA rsF rsS snedN slokN entsN
      g1 g2 g3 g4 g5 g6 g7 gR lcA lcF lcS lcC bkA bkF bkS bkC surA surF surS surC msA msF msS msC mkA mkF mkS
      mkC hoA hoF hoS hoC heldN helN freN retsN mineN : Noun}
    (hls : slot? 15 lsN = some heldN)
    (hhg : nock (C by.gut.battery (C (C (C (C cape.toNoun dat) b.fol) (C (A 1) (A 1))) (C by.battery (C heldN layer2))))
      by.gut.battery = some (C helN freN))
    (hrs : slot? 30 c1N = some retsN)
    (hmn : nock (C by.got.battery (C (C (C cape.toNoun dat) b.fol) (C by.battery (C retsN layer2)))) by.got.battery =
      some mineN)
    (hc1 : slot? 22494 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C lsN (C jhN (C (mapN mN) (C (FinMap.toNoun NeedOrd.toNoun topF)
      (C (C cape.toNoun dat) b.fol)))))) compC)) compF = some (C bat (C s0 pay)))
    (hi1 : slot? 1526 outC = some inlA) (hi2 : nock outC inlA = some (C inlF (C inlS inlC)))
    (hi3 : nock (C inlF (C (C (C (C cape.toNoun dat) b.fol) (C lsN (C jhN cN))) inlC)) inlF = some (C nmN c1N))
    (hr1 : ∀ x, slot? 765690 (C bat x) = some rsA)
    (hr2 : ∀ g, nock (C bat (C g pay)) rsA = some (C rsF (C rsS (C bat (C g pay)))))
    (hr3 : nock (C rsF (C (C nmN (C (A 1701736292) (A 0))) (C bat (C (memGen0 c1N mineN) pay)))) rsF =
      some (C (C (C snedN slokN) entsN)
        (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR))))))))))
    (hl1 : slot? (colAx must) outC = some lcA) (hl2' : nock outC lcA = some (C lcF (C lcS lcC)))
    (hl3 : nock (C lcF (C (C (C (C snedN slokN) entsN) (C (colLe must cape.toNoun helN) freN)) lcC)) lcF = some col.toNoun)
    (hb1 : slot? 89982 outC = some bkA) (hb2 : nock outC bkA = some (C bkF (C bkS bkC)))
    (hb3 : nock (C bkF (C (C col.toNoun (C cape.toNoun dat)) bkC)) bkF = some shape.toNoun)
    (hs1 : slot? 179962 outC = some surA) (hs2 : nock outC surA = some (C surF (C surS surC)))
    (hs3 : nock (C surF (C (C (C snedN slokN) cape.toNoun) surC)) surF = some sur.toNoun)
    (hm1 : slot? 89980 outC = some msA) (hm2 : nock outC msA = some (C msF (C msS msC)))
    (hm3 : ∀ w : NeedOrd, nock (C msF (C (C sur.toNoun w.toNoun) msC)) msF = some (meetSure sur w).toNoun)
    (hk1 : slot? 22486 outC = some mkA) (hk2 : nock outC mkA = some (C mkF (C mkS mkC)))
    (hh1 : slot? 6102 outC = some hoA) (hh2 : nock outC hoA = some (C hoF (C hoS hoC)))
    (hk3 : ∀ s, Treap.get mN b = some s → ∃ kpN,
      nock (C mkF (C (C shape.toNoun (C s.need.toNoun (C cape.toNoun helN))) mkC)) mkF = some kpN ∧
        nock (C hoF (C (C kpN freN) hoC)) hoF = some np.toNoun)
    (hnp : Treap.get mN b = none → np = shape) :
    nock (C csiMemBody (C (C b.toNoun (C (modeN must) (C (flag keep) (C (mapN mN)
        (C (FinMap.toNoun NeedOrd.toNoun topF) cN)))))
        (memCtxN dn kd F (C scN (C lsN (C jhN crest0))) outC))) csiMemBody =
      some (C (flag (sweepChg keep (Treap.get c2.rest.sure b) sur shape np ((Treap.get mN b).map (·.need))
          ((Treap.get topF b).getD NeedOrd.none)))
        (C (mapN (Treap.put mN b (holdS np)))
          (Frame.cacheNoun (sureSet c2 b (keptSur false keep (Treap.get c2.rest.sure b) sur))))) := by
  have hb : b.toNoun = C (C cape.toNoun dat) b.fol := by
    unfold Bell.toNoun
    rw [hless]
    rfl
  have hT := memTailS_run hl2 b cape dat hless keep mN topF c2 shape sur np
    (C (C (C (A 1701736302) (A 0)) (A 0)) (A 0)) (C (A 1701736302) (A 0)) (C (C (A 1701736302) (A 0)) (A 0)) (A 0)
    (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C (Frame.cacheNoun c2) gR)))))))) nmN (C bat (C s0 pay))
    (C cape.toNoun helN) freN memSkel (modeN must) dn kd F (C scN (C lsN (C jhN crest0))) hm1 hm2 hm3 hk1 hk2 hh1 hh2 hk3 hnp
  have hP := memShapePre_run hl2 must cape.toNoun dat b.fol (flag keep) (mapN mN) (FinMap.toNoun NeedOrd.toNoun topF)
    cN dn kd F scN lsN jhN crest0 hls hhg hrs hmn hc1 hc2 hc3 hi1 hi2 hi3 hr1 hr2 hr3 hl1 hl2' hl3 hb1 hb2 hb3 hs1 hs2 hs3
  unfold memSubj at hT
  rw [hb] at hT
  rw [csiMemBody_skel, hb, hP]
  exact hT

end Formalization.Link
