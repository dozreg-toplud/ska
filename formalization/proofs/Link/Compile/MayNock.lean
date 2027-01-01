import proofs.Link.Compile.OrderNock

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The two `%may` sweeps and the start of the sweep loop, on the pill: `ClassLaws.may`

```hoon
=^  top=(map bell need-ordered)  cache
  !@  dedicated-shape-pass  [~ cache]
  =/  sweep  |=([top=(map bell need-ordered) cache=comp-cache] (roll order ..))
  =^  one=(map bell need-ordered)  cache  (sweep ~ cache)
  (sweep one cache)
=/  st=[any=? tick=@ud ned=@ud ran=(map bell @ud) chg=(map bell @ud)]
  [| 0 0 ~ ~]
=/  counter=@ud  0
```

The fixed point is `csiFixF = 8 csiOrderF (7 [0 1] 8 csiMayF csiMayK)` (`ClassNock.lean`), run on the subject
`fixS = [final member done kids map-local F [scc long-ska jets-hot cache] outC]`.

* **`fix_run`**: the Nock of `csiFixF` on `fixS`, where the DFS returned `order`: the roll of `mayG` over
  `order ++ order` from `[~ cache]`, then `fixK` (the trap of the sweep loop on its first core).
* **`classNF_may`** = `ClassLaws.may` of the pill, on the instance `classNF` at the model's order
  `orderM T (tapKeys sc)` (`csiOrder_run`); `classNF_may_compileSccContext`: at the pill's core, no hypothesis about
  the Nock but `RetsNock`, the call of `+rets-scc`.
* **`classNF_laws`**: the whole structure `ClassLaws` at the pill's core, on `classNF` (the tie `hT` of the table's
  `calls` to the state's, the miss, and `RetsNock`).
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
open Gen.CompileScc

/-! ## The fixed point up to the loop -/

/-- **The subject of the fixed point**: `[final member done kids map-local F [scc long-ska jets-hot cache] outC]`. -/
def fixS (FIN MEM dn kd ml F scN lsN jhN cN outC : Noun) : Noun :=
  C FIN (C MEM (C dn (C kd (C ml (C F (C (C scN (C lsN (C jhN cN))) outC))))))

/-- **Behind the two `%may` sweeps**, on their product `[top cache]`: the trap of the sweep loop on its first core
(`counter = 0`, `st = [| 0 0 ~ ~]`, the cache of the second sweep). -/
noncomputable def fixK (ordN FIN MEM dn kd ml F scN lsN jhN outC : Noun) : Noun → Option Noun
  | Noun.cell t c =>
      nock (loopLC csiLoopBody (A 0) (C (A 1) (C (A 0) (C (A 0) (C (A 0) (A 0))))) t ordN FIN MEM dn kd ml F scN
        lsN jhN c outC) csiLoopBody
  | Noun.atom _ => none

/-- A roll over two lists, one after the other. -/
theorem rollB_append (step : Noun → Noun → Option Noun) (l l' : List Bell) (a : Noun) :
    rollB step (l ++ l') a = (rollB step l a).bind (rollB step l') := by
  unfold rollB
  rw [List.foldlM_append]
  rfl

/-- **The fixed point up to the loop**: where the DFS returned `ord`, the Nock of `csiFixF` is the roll of the
gate of `%may` (`mayG` of the gate `member`) over `ord ++ ord` from `[~ cache]`, then `fixK`. -/
theorem fix_run {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (ord : List Bell) (FIN mb mu mcx dn kd ml F scN lsN jhN cN : Noun)
    (hord : nock (fixS FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN cN outC) csiOrderF =
      some (listN (ord.map Bell.toNoun))) :
    nock (fixS FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN cN outC) csiFixF =
      (rollB (mayG mb mcx outC) (ord ++ ord) (C (A 0) cN)).bind
        (fixK (listN (ord.map Bell.toNoun)) FIN (C mb (C mu mcx)) dn kd ml F scN lsN jhN outC) := by
  have hsw := fun t c => csiSweep_run hl2 hbb ord csiSweepBody t c FIN mb mu mcx dn kd ml F (C scN (C lsN (C jhN cN)))
  rw [rollB_append]
  unfold fixS at *
  unfold csiFixF
  simp only [nock_exec, hord]
  unfold csiMayF csiMayTwo
  simp only [nock_exec, hsw]
  cases hr : rollB (mayG mb mcx outC) ord (C (A 0) cN) with
  | none => simp
  | some p =>
    obtain ⟨t, c, rfl⟩ := rollB_may_shape mb mcx outC ord (A 0) cN p hr
    simp only [nock_exec, Option.bind_some, hsw]
    cases hr2 : rollB (mayG mb mcx outC) ord (C t c) with
    | none => simp [nock_exec, hsw, hr2]
    | some p =>
      obtain ⟨t', c', rfl⟩ := rollB_may_shape mb mcx outC ord t c p hr2
      unfold csiMayK
      simp [nock_exec, hsw, hr2, fixK, loopLC]

/-! ## `ClassLaws.may` -/

/-- **`ClassLaws.may` of the pill** (Hoon 4328 to 4393): at a miss, the Nock of `+compile-scc-in` on a class that
is not alone is the roll of the gate of `%may` over the DFS order twice from `[~ cache]`, then `mayK` (the
loop).  The order is the model's `orderM` at a table whose `calls` are the state's (`hT`). -/
theorem classNF_may {outC bb : Noun} (hl2 : slot? 65535 outC = some layer2) (hbb : nock outC csiBellF = some bb)
    (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b)) (sc : FinMap Bell Unit)
    (codeN jetsN heldN jhN : Noun) (c c1 : CacheX)
    (hrets : RetsNock outC (FinMap.setNoun sc) (C codeN (C jetsN (C (callsNoun L) heldN))) jhN c c1)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) (hal : Drv.alone T (tapKeys sc) = false) :
    nock (C formula3 (C (csiSamN L sc codeN jetsN heldN jhN c) outC)) formula3 =
      (rollB (classNF L T sc codeN jetsN heldN jhN outC c1 ((orderM T (tapKeys sc)).getD [])).may
          ((orderM T (tapKeys sc)).getD [] ++ (orderM T (tapKeys sc)).getD []) (C (A 0) (Frame.cacheNoun c1))).bind
        (classNF L T sc codeN jetsN heldN jhN outC c1 ((orderM T (tapKeys sc)).getD [])).mayK := by
  conv => lhs; arg 2; rw [fol3_skel]
  rw [csi_miss_run hl2 L T hT sc formula3 codeN jetsN heldN jhN c c1 hrets hmiss, ite_eq_right (by rw [hal]; decide)]
  have hS0 : slot? 8388607 (fixS (C csiFinBody (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))
      (C (C csiMemBody (C csiMemBunt (memCtxP L T sc formula3 codeN jetsN heldN jhN outC c1)))
        (memCtxP L T sc formula3 codeN jetsN heldN jhN outC c1))))
      (C csiMemBody (C csiMemBunt (memCtxP L T sc formula3 codeN jetsN heldN jhN outC c1)))
      (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) (A 0) formula3 (FinMap.setNoun sc)
      (C codeN (C jetsN (C (callsNoun L) heldN))) jhN (Frame.cacheNoun c1) outC) = some layer2 := by
    simp [fixS, nock_exec, hl2]
  have hord := csiOrder_run hS0 L T hT sc (by simp [fixS, nock_exec]) (by simp [fixS, nock_exec])
  rw [show bellsN ((orderM T (tapKeys sc)).getD []) = listN (((orderM T (tapKeys sc)).getD []).map Bell.toNoun)
    from listNoun_listN _ _] at hord
  have h := fix_run hl2 hbb ((orderM T (tapKeys sc)).getD [])
    (C csiFinBody (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))))))
      (C (C csiMemBody (C csiMemBunt (memCtxP L T sc formula3 codeN jetsN heldN jhN outC c1)))
        (memCtxP L T sc formula3 codeN jetsN heldN jhN outC c1))))
    csiMemBody csiMemBunt (memCtxP L T sc formula3 codeN jetsN heldN jhN outC c1)
    (flag (Drv.alone T (tapKeys sc))) (jugN (kidsJ L sc)) (A 0) formula3 (FinMap.setNoun sc)
    (C codeN (C jetsN (C (callsNoun L) heldN))) jhN (Frame.cacheNoun c1) hord
  refine Eq.trans ?_ (h.trans (congrArg (Option.bind _) (funext fun p => ?_)))
  · rfl
  · rcases p with n | ⟨m, c'⟩ <;> rfl

/-- **`ClassLaws.may` at the pill's core**: no hypothesis about the Nock is left. -/
theorem classNF_may_compileSccContext (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (sc : FinMap Bell Unit) (codeN jetsN heldN jhN : Noun) (c c1 : CacheX)
    (hrets : RetsNock compileSccContext (FinMap.setNoun sc) (C codeN (C jetsN (C (callsNoun L) heldN))) jhN c c1)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) (hal : Drv.alone T (tapKeys sc) = false) :
    nock (C formula3 (C (csiSamN L sc codeN jetsN heldN jhN c) compileSccContext)) formula3 =
      (rollB (classNF L T sc codeN jetsN heldN jhN compileSccContext c1 ((orderM T (tapKeys sc)).getD [])).may
          ((orderM T (tapKeys sc)).getD [] ++ (orderM T (tapKeys sc)).getD []) (C (A 0) (Frame.cacheNoun c1))).bind
        (classNF L T sc codeN jetsN heldN jhN compileSccContext c1 ((orderM T (tapKeys sc)).getD [])).mayK :=
  classNF_may compileSccContext_layer2 csiBell_compileSccContext L T hT sc codeN jetsN heldN jhN c c1 hrets hmiss hal

/-- **ALL the equations `ClassLaws` at the pill's core**, on the instance `classNF` at the model's order: of the
compile of the class `sc` from the cache `c` at a miss, with no hypothesis about the Nock.  `alone` and `finK` are
`csi_alone` and `finKG_law` (`classNF` has the final pass of `classNX`), `loop` is `classNF_loop_compileSccContext`, `may` is `classNF_may_compileSccContext`. -/
theorem classNF_laws (L : LongB FinMap) (T : Drv.Tab) (hT : ∀ b, T.calls b = tapKeys (callsAt L b))
    (sc : FinMap Bell Unit) (codeN jetsN heldN jhN : Noun) (c c1 : CacheX)
    (hrets : RetsNock compileSccContext (FinMap.setNoun sc) (C codeN (C jetsN (C (callsNoun L) heldN))) jhN c c1)
    (hmiss : ((tapKeys sc).all fun p => Treap.has c.nary p) = false) :
    ClassLaws (classNF L T sc codeN jetsN heldN jhN compileSccContext c1 ((orderM T (tapKeys sc)).getD []))
      (nock (C formula3 (C (csiSamN L sc codeN jetsN heldN jhN c) compileSccContext)) formula3) (Frame.cacheNoun c1)
      (Drv.alone T (tapKeys sc)) (tapKeys sc) ((orderM T (tapKeys sc)).getD []) where
  alone := fun hal => csi_alone compileSccContext_layer2 csiBell_compileSccContext L T hT sc codeN jetsN heldN jhN c c1 hrets hmiss hal
  may := fun hal => classNF_may_compileSccContext L T hT sc codeN jetsN heldN jhN c c1 hrets hmiss hal
  loop := fun topN stN mN cN k => classNF_loop_compileSccContext L T sc codeN jetsN heldN jhN c1 _ topN stN mN cN k
  finK := fun m c' => finKG_law m c'

end Formalization.Link
