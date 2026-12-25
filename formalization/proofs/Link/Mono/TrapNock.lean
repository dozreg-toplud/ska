import proofs.Link.Compile.MemLink
import proofs.Link.Compile.CompileUnary
import proofs.Link.Compile.Inlined

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-! # The trap of `+compile-unary`, opened

```hoon
  %-  road-pure  |.
  =^  n-ary-map=(map bell straight)  cache  (compile-scc-in +.args)
  =/  comp  (comp scc long-ska jets-hot n-ary-map ~ func)
  =|  gen=line-short
  =.  cache.gen  cache
  =^  nex=next  gen
    (~(run comp gen) & nomm:(~(got by code.long-ska) func) [%done ~] ~ ~)
  =^  [o=@uwoo sub=@uvre]  gen  (~(kerf comp gen) nex)
  :_  cache.gen
  :-  (~(to-straight comp gen) [%next [[this+sub ~] ~] ~ o])
  n-ary-map
```

The formula of the trap (bell `s6/compile-unary/$/^0/$`, read off the dump of the pill) is `cuTrapL`;
**`cuTrapBat_eq`**: it is the battery `cuTrapBat` of `proofs/Link/Compile/CompileUnary.lean` (a kernel fact).

* **`cuTrap_run`**: on the subject `[TB args gate-core]`, where the five callees return (`+compile-scc-in` on
  `+.args`, the gate `comp`, `+got:by` on the code table, and in the door `+run` at `mono` `&`, `+kerf`,
  `+to-straight`), the trap returns `[[straight n-ary-map] cache.gen]`.  Each callee is a hypothesis in the form
  "the arm is at this axis, it makes this gate, the gate's formula returns this on that sample".
* **`cuTrap_compileSccContext`**: the same at the pill's core `compileSccContext`, with the arm facts proved: what is left is the product of
  each callee's formula on the sample that the trap hands it.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization.Link

open Nock Formalization.Pill Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.RunSpec Formalization.SkaModel.Total
open Formalization.SkaModel.Ana Formalization.SkaModel.Bake Formalization.SkaModel.PokeM
open Formalization.SkaModel.TotOpt
open Formalization.Tarjan Formalization.Hoon
open Gen.CompileScc

/-- The formula of the trap of `+compile-unary`. -/
def cuTrapL : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 1364) (C (A 0) (A 31)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 29))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 1007) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1398) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 506)) (C (C (A 0) (A 1014)) (C (C (A 0) (A 2030)) (C (C (A 0) (A 6)) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 0) (A 252)))))))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 1) (C (A 0) (C (A 1) (C (A 0) (C (A 7239026) (C (A 0) (C (A 0) (C (A 0) (C (C (A 0) (C (A 0) (C (A 0) (C (A 0) (A 0))))) (C (A 0) (C (A 0) (A 0)))))))))))) (C (A 7) (C (C (A 10) (C (C (A 766) (C (A 0) (A 4079))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 6)) (C (A 9) (C (A 12287) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 7) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 8388607)))) (C (A 9) (C (A 701) (C (A 10) (C (C (A 6) (C (A 0) (A 8172))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 1020))) (C (A 0) (A 2)))))))) (C (A 0) (A 2)))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (C (A 1701736292) (A 0))))) (C (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0)))) (C (A 7) (C (C (A 0) (A 3)) (C (A 1) (A 0))))))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 6) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 8) (C (C (A 0) (A 14)) (C (A 9) (C (A 764892) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 14) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (C (C (A 8) (C (C (A 8) (C (C (A 0) (A 30)) (C (A 9) (C (A 764894) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (C (A 1) (A 1954047342)) (C (C (C (C (C (A 1) (A 1936287860)) (C (A 0) (A 5))) (C (A 1) (A 0))) (C (A 1) (A 0))) (C (C (A 1) (A 0)) (C (A 0) (A 4)))))))) (C (A 0) (A 2)))))))) (C (A 0) (A 62))) (C (A 0) (A 3838)))))))))))))))))))))))))))))))))

/-- **The battery of the trap on the pill is `cuTrapL`.** -/
theorem cuTrapBat_eq : cuTrapBat = cuTrapL := by unfold cuTrapBat; kernel_rfl

/-- **The trap of `+compile-unary`, where its callees return.**  `TB` is whatever stands in the place of the
trap's battery in the subject, `gf` in the place of the gate's formula: the trap reads neither. -/
theorem cuTrap_run {outC : Noun} (hl2 : slot? 65535 outC = some layer2) (TB gf funcN scN codeN lsR jhN cN : Noun)
    {csiA csiF csiS csiC nmapN c1N compA compF compS compC bat s0 pay nmN entR runA runF runS nexN gen1N
      kerfA kerfF kerfS oN subN g1 g2 g3 g4 g5 g6 g7 c2N gR tsA tsF tsS strN : Noun}
    (hs1 : slot? 1364 outC = some csiA) (hs2 : nock outC csiA = some (C csiF (C csiS csiC)))
    (hs3 : nock (C csiF (C (C scN (C (C codeN lsR) (C jhN cN))) csiC)) csiF = some (C nmapN c1N))
    (hc1 : slot? 1398 outC = some compA) (hc2 : nock outC compA = some (C compF (C compS compC)))
    (hc3 : nock (C compF (C (C scN (C (C codeN lsR) (C jhN (C nmapN (C (A 0) funcN))))) compC)) compF =
      some (C bat (C s0 pay)))
    (hgot : nock (C by.got.battery (C funcN (C by.battery (C codeN layer2)))) by.got.battery = some (C nmN entR))
    (hr1 : ∀ x, slot? 12287 (C bat x) = some runA)
    (hr2 : ∀ g, nock (C bat (C g pay)) runA = some (C runF (C runS (C bat (C g pay)))))
    (hr3 : nock (C runF (C (C (A 0) (C nmN (C (C (A 1701736292) (A 0)) (C (A 0) (A 0)))))
      (C bat (C (memGen0 c1N) pay)))) runF = some (C nexN gen1N))
    (hk1 : ∀ x, slot? 764892 (C bat x) = some kerfA)
    (hk2 : ∀ g, nock (C bat (C g pay)) kerfA = some (C kerfF (C kerfS (C bat (C g pay)))))
    (hk3 : nock (C kerfF (C nexN (C bat (C gen1N pay)))) kerfF =
      some (C (C oN subN) (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR))))))))))
    (ht1 : ∀ x, slot? 764894 (C bat x) = some tsA)
    (ht2 : ∀ g, nock (C bat (C g pay)) tsA = some (C tsF (C tsS (C bat (C g pay)))))
    (ht3 : nock (C tsF (C (C (A 1954047342) (C (C (C (C (A 1936287860) subN) (A 0)) (A 0)) (C (A 0) oN)))
      (C bat (C (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR)))))))) pay)))) tsF = some strN) :
    nock (C TB (C (C funcN (C scN (C (C codeN lsR) (C jhN cN))))
        (C gf (C (C funcN (C scN (C (C codeN lsR) (C jhN cN)))) outC)))) cuTrapL =
      some (C (C strN nmapN) c2N) := by
  unfold memGen0 at hr3
  unfold cuTrapL
  simp [nock_exec, hl2, by.arm_at, by_arm, by.got.arm_at, got_arm, hgot, hs1, hs2, hs3, hc1, hc2, hc3,
    hr1, hr2, hr3, hk1, hk2, hk3, ht1, ht2, ht3]

/-! ## At the pill's core -/

theorem door_kerf_at (x : Noun) : slot? 764892 (C memBat x) = some (doorArm 502748) :=
  (slot_part (slot2_cons memBat x) (by rfl) (by rfl) (by rfl)).symm.trans
    (doorArm_get 502748 (by unfold memBat; kernel_rfl))

theorem door_kerf_fast : FastArm (doorArm 502748) := by unfold FastArm fastBunt fastBody doorArm memBat; kernel_rfl

/-- The formula of the gate of `+kerf:comp`. -/
noncomputable def kerfFol : Noun := fastBody (doorArm 502748)

/-- **The trap of `+compile-unary` on the pill, where the formulas of its callees return**: `hs`
`+compile-scc-in` on `[scc long-ska ~ cache]`, `hgot` `+got:by` on the code table at `func`, and in the door
`(comp scc long-ska ~ n-ary-map ~ func)`: `hr` `+run` at `mono` `&` from the bunt of `gen` with the cache that
`+compile-scc-in` left, `hk` `+kerf`, `ht` `+to-straight` on `[%next [[this+sub ~] ~] ~ o]`. -/
theorem cuTrap_compileSccContext (funcN scN codeN lsR cN : Noun)
    {nmapN c1N nmN entR nexN gen1N oN subN g1 g2 g3 g4 g5 g6 g7 c2N gR strN : Noun}
    (hs : nock (C (store.env «s6/compile-scc-in/$».row.f) (C (C scN (C (C codeN lsR) (C (A 0) cN))) compileSccContext))
      (store.env «s6/compile-scc-in/$».row.f) = some (C nmapN c1N))
    (hgot : nock (C by.got.battery (C funcN (C by.battery (C codeN layer2)))) by.got.battery = some (C nmN entR))
    (hr : nock (C runFol (C (C (A 0) (C nmN (C (C (A 1701736292) (A 0)) (C (A 0) (A 0)))))
      (memDoorK (memGen0 c1N) scN (C codeN lsR) (A 0) nmapN funcN))) runFol = some (C nexN gen1N))
    (hk : nock (C kerfFol (C nexN (memDoorK gen1N scN (C codeN lsR) (A 0) nmapN funcN))) kerfFol =
      some (C (C oN subN) (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR))))))))))
    (ht : nock (C tsFol (C (C (A 1954047342) (C (C (C (C (A 1936287860) subN) (A 0)) (A 0)) (C (A 0) oN)))
      (memDoorK (C g1 (C g2 (C g3 (C g4 (C g5 (C g6 (C g7 (C c2N gR)))))))) scN (C codeN lsR) (A 0) nmapN funcN)))
      tsFol = some strN) :
    nock (C cuTrapBat (C (C funcN (C scN (C (C codeN lsR) (C (A 0) cN))))
        (C (cuFolOf cuTrapBat) (C (C funcN (C scN (C (C codeN lsR) (C (A 0) cN)))) compileSccContext)))) cuTrapBat =
      some (C (C strN nmapN) c2N) := by
  have h := cuTrap_run compileSccContext_layer2 cuTrapBat (cuFolOf cuTrapBat) funcN scN codeN lsR (A 0) cN
    compileSccContext_csi compileSccContext_csi_gate hs
    compileSccContext_comp (plainArm_nock compArm_plain compileSccContext) (compGate_run _ compileSccContext)
    hgot
    door_run_at (fun _ => fastArm_nock door_run_fast _) hr
    door_kerf_at (fun _ => fastArm_nock door_kerf_fast _) hk
    door_ts_at (fun _ => fastArm_nock door_ts_fast _) ht
  rw [← cuTrapBat_eq] at h
  exact h

end Formalization.Link
