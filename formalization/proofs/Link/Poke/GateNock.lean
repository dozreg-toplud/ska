import proofs.generated.ArmParts.WorkerAxes
import proofs.generated.ArmParts.GateCut
import proofs.generated.Pill.Arms
import proofs.Link.Poke.FastCrashRun
import proofs.Link.Hoon.MapFolds
import proofs.Link.Hoon.Maps

/-!
# The Nock of the gate `s2/poke/$`, down to its callees

`PokeLink` (`proofs/Link/State/PokeLink.lean`) is the link of the gate of `+poke`, formula
`ipokeBat` (`proofs/Link/Interpreter/PokeFrame.lean`; it is `Gen.Entry.formula0` by `Top.ipokeBat_fol0`).  The link
scripts do not cover this gate, so its Nock is walked here by hand, in plain `nock`, in the manner of `memDone_run`
(`proofs/Link/Compile/MemNock.lean`): the formula is cut into its parts by the kernel (`gate_skel`; the parts are
written by workercut.py from the pill), and every callee enters as hypotheses in plain `nock` on nouns: the
arm's formula at its axis of its core, the gate that the arm builds, the product of the gate on the sample that
`+poke` hands it.

The subject of the gate is `[battery ovo ctx]` with `ctx = [b2 b6 state lib]` (`gCtx`): `b2` the battery of the core
of `+poke`, `[b6 state lib]` the core of `+compiled-mono` / `+compiled-nary`, the state at axis 14 of `ctx` (`gSt`:
`[%0 long-ska jets-hot cache]`), `lib` the core of `+validate-ovum`.  Under `lib`: `l3` (the core of
`+finish-ssa`), `ana` (the core of `+ska-poke`,
`+register-template`, `+ska-cole-restore`, `+uni-ju`, `+dif-ju`), `layer2` (the `by` door and `roll`).
`..poke` in the product is `ctx` with the new state.

* **`gate_head`**: `=/  ovo  ~_(.. (validate-ovum ovo))`: where `+validate-ovum` returns `ovo'`, the gate
  is the dispatch `gateSwitch` on `[ovo' battery ovo ctx]`.
* `gate_switch_full`, `gate_switch_fast`, `gate_switch_dire`: the dispatch `?-  -.ovo` on the three issued tags.
* **`gateFull_run`**: `+ska-poke` under `~> %ska`, the write of `long-ska`, the test of the
  jetted root (`gateJetTest`, taken as answering no: `gateJetTest_no`), `+compiled-mono` under `~> %ska`,
  `+finish-ssa` under `~> %ska`.
* **`gateDire_run`**: `+compiled-mono` or `+compiled-nary` by `mono.ovo`,
  `+finish-ssa`.
* **`gateFastU_keep`**, **`gateFastU_reset`** (the `%fast` branch past the roll, `gateFastU` =
  `FastC.fsU`): the four fields of `reg` written to `jets`; with no reset `pend.jets` by `+uni-ju` and `+dif-ju`; on a
  reset `+ska-cole-restore`, and the worker caches emptied when `call.cole` changed.  The branch up to the roll is
  `FastC.fsB_run`, `FastC.fsT_eq` (`proofs/Link/Poke/FastCrashRun.lean`); `gateFast_run` composes them with the roll's
  product as one hypothesis.

What is NOT here: the callees, and the `%jets` branch (`gateJetsF`; `pokeArm` is `none` on a `%jets`) and the
jetted branch of `%full` (`gateJetBr`; dead where `jets-hot` is empty), both kept whole and never run.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option autoImplicit false
set_option maxRecDepth 100000

namespace Formalization.Link.Gate

open Nock Formalization.Pill Formalization.Hoon Formalization.SkaModel Formalization.Compiler
open Formalization.Compiler.FastC

/-- The formula of the gate of `+poke` is the skeleton (kernel). -/
theorem gate_skel : ipokeBat = gateSkel := by kernel_rfl

/-- The `%fast` branch is `FastC.fsB`. -/
theorem gateFastF_fsB : gateFastF = fsB := by kernel_rfl

/-- The `%fast` branch past the roll is `FastC.fsU`. -/
theorem fsU_gateFastU : fsU = gateFastU := by kernel_rfl

/-! ## The nouns of the subject -/

/-- The context of the gate: the core `[b2 b6 state lib]`. -/
def gCtx (b2 b6 stN lib : Noun) : Noun := C b2 (C b6 (C stN lib))

/-- `state-0`: `[%0 long-ska jets-hot cache]`. -/
def gSt (longN jhN cacheN : Noun) : Noun := C (A 0) (C longN (C jhN cacheN))

/-- `jets.long-ska`: `[root core batt arms pend cole=[call back]]`. -/
def gJets (rootN coreN battN armsN pendN callN backN : Noun) : Noun :=
  C rootN (C coreN (C battN (C armsN (C pendN (C callN backN)))))

/-- `long-ska` as far as the gate reads it: `[jets memo code calls rest]`. -/
def gLong (jetsN memoN codeN callsN lrest : Noun) : Noun := C jetsN (C memoN (C codeN (C callsN lrest)))

/-- `comp-cache`: `[nary mono sccs inl sure]`. -/
def gCache (naryN monoN sccsN inlN readsN liveN plansN : Noun) : Noun := C naryN (C monoN (C sccsN (C inlN (C readsN (C liveN plansN)))))

/-! ## The head and the dispatch -/

/-- **`=/  ovo  ~_('ska: malformed ovum' (validate-ovum ovo))`**: where `+validate-ovum` (arm 170 of
`lib`) returns `ovo'` on the sample, the gate is the dispatch on `[ovo' battery ovo ctx]`. -/
theorem gate_head {lib valA valF valS : Noun} (gb ovo b2 b6 stN : Noun) {ovo' : Noun}
    (hv1 : slot? armtab.«s4/validate-ovum».cax lib = some valA) (hv2 : nock lib valA = some (C valF (C valS lib)))
    (hv3 : nock (C valF (C ovo lib)) valF = some ovo') :
    nock (C gb (C ovo (gCtx b2 b6 stN lib))) gateSkel =
      nock (C ovo' (C gb (C ovo (gCtx b2 b6 stN lib)))) gateSwitch := by
  unfold gateSkel gCtx
  simp [nock_exec, hv1, hv2, hv3]

/-- The dispatch on a `%full`. -/
theorem gate_switch_full (t S : Noun) :
    nock (C (C (A 1819047270) t) S) gateSwitch = nock (C (C (A 1819047270) t) S) gateFullF := by
  unfold gateSwitch
  simp [nock_exec, eqCode_atom]

/-- The dispatch on a `%fast`. -/
theorem gate_switch_fast (t S : Noun) :
    nock (C (C (A 1953718630) t) S) gateSwitch = nock (C (C (A 1953718630) t) S) gateFastF := by
  unfold gateSwitch
  simp [nock_exec, eqCode_atom]

/-- The dispatch on a `%dire` (the last branch, under the hint of `?-`). -/
theorem gate_switch_dire (t S : Noun) :
    nock (C (C (A 1701996900) t) S) gateSwitch = nock (C (C (A 1701996900) t) S) gateDireF := by
  unfold gateSwitch
  simp [nock_exec, eqCode_atom]

/-! ## The `%full` branch -/

/-- **The test of the jetted root answers no** (`&(?=(^ rin) (~(has by jets-hot.state) u.rin))`)
where the root has no ring, or `has:by` of `jets-hot` answers no at its ring. -/
theorem gateJetTest_no {lib : Noun} (hl2 : slot? WorkerAxis.s4ToLayer2 lib = some layer2)
    (rinN X ovo' gb ovo b2 b6 longN jhN cacheN : Noun)
    (h : rinN = A 0 ∨ ∃ u, rinN = C (A 0) u ∧
      nock (C by.has.battery (C u (C by.battery (C jhN layer2)))) by.has.battery = some (A 1)) :
    nock (C rinN (C X (C ovo' (C gb (C ovo (gCtx b2 b6 (gSt longN jhN cacheN) lib)))))) gateJetTest = some (A 1) := by
  unfold gateJetTest gCtx gSt
  rcases h with rfl | ⟨u, rfl, hh⟩
  · simp [nock_exec]
  · simp [nock_exec, hl2, by.arm_at, by_arm, by.has.arm_at, has_arm, hh]

/-- At a non-jetted root the scan updates long-ska. The mono gate receives
the root bell in this state, then finish-ssa converts the result. -/
theorem gateFull_run {lib ana l3 : Noun} (hl2 : slot? WorkerAxis.s4ToLayer2 lib = some layer2)
    (hana : slot? WorkerAxis.s4ToAna lib = some ana) (hl3 : slot? WorkerAxis.s4ToS5 lib = some l3)
    (gb ovo b2 b6 subN folN longN jhN naryN monoN sccsN inlN readsN liveN plansN : Noun)
    {keyN skaA skaF skaS funcN newN rootN coreN battN armsN pendN callN backN memoN codeN callsN lrest rinN
      monoA monoF monoS strN cacheN' optA optF optS outN : Noun}
    (hkey : nock (C by.battery (C jhN layer2)) by.key.arm = some keyN)
    (hs1 : slot? armtab.«s8/ska-poke».cax ana = some skaA) (hs2 : nock ana skaA = some (C skaF (C skaS ana)))
    (hs3 : nock (C skaF (C (C (C (C (A 0) subN) folN) (C longN keyN)) ana)) skaF =
      some (C (C funcN newN) (gLong (gJets rootN coreN battN armsN pendN callN backN) memoN codeN callsN lrest)))
    (hget : nock (C by.get.battery (C funcN (C by.battery (C callN layer2)))) by.get.battery = some rinN)
    (hnj : nock (C rinN (C (C funcN newN) (C (C (A 1819047270) (C subN folN)) (C gb (C ovo (gCtx b2 b6
      (gSt (gLong (gJets rootN coreN battN armsN pendN callN backN) memoN codeN callsN lrest) jhN
        (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))))) gateJetTest = some (A 1))
    (hm1 : ∀ x, slot? armtab.«s3/compiled-mono».cax (C b6 x) = some monoA)
    (hm2 : ∀ x, nock (C b6 x) monoA = some (C monoF (C monoS (C b6 x))))
    (hm3 : nock (C monoF (C funcN (C b6 (C (gSt (gLong (gJets rootN coreN battN armsN pendN callN backN)
        memoN codeN callsN lrest) jhN (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))) monoF = some (C strN cacheN'))
    (hp1 : slot? armtab.«s5/finish-ssa».cax l3 = some optA) (hp2 : nock l3 optA = some (C optF (C optS l3)))
    (hp3 : nock (C optF (C strN l3)) optF = some outN) :
    nock (C (C (A 1819047270) (C subN folN)) (C gb (C ovo (gCtx b2 b6
        (gSt longN jhN (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))) gateFullF =
      some (C (C (A 29289) (C funcN (C outN newN))) (gCtx b2 b6
        (gSt (gLong (gJets rootN coreN battN armsN pendN callN backN) memoN codeN callsN lrest) jhN cacheN') lib)) := by
  unfold gCtx gSt gLong gJets gCache at *
  unfold gateFullF
  simp [nock_exec, hl2, hana, hl3, by.arm_at, by_arm, by.key.arm_at, hkey, hs1, hs2, hs3, by.get.arm_at, get_arm,
    hget, hnj, hm1, hm2, hm3, hp1, hp2, hp3]

/-! ## The `%dire` branch -/

/-- Both entry gates receive a bell at the current state. The updated cache
comes from the selected gate before finish-ssa. -/
theorem gateDire_run {lib l3 : Noun} (hl3 : slot? WorkerAxis.s4ToS5 lib = some l3)
    (gb ovo b2 b6 bN : Noun) (m : Bool) (jetsN memoN codeN callsN lrest jhN naryN monoN sccsN inlN readsN liveN plansN : Noun)
    {monoA monoF monoS naryA naryF naryS strN cacheN' optA optF optS outN : Noun}
    (hm1 : ∀ x, slot? armtab.«s3/compiled-mono».cax (C b6 x) = some monoA)
    (hm2 : ∀ x, nock (C b6 x) monoA = some (C monoF (C monoS (C b6 x))))
    (hn1 : ∀ x, slot? armtab.«s3/compiled-nary».cax (C b6 x) = some naryA)
    (hn2 : ∀ x, nock (C b6 x) naryA = some (C naryF (C naryS (C b6 x))))
    (hc3 : nock (C (bif m then monoF else naryF) (C bN (C b6 (C (gSt (gLong jetsN memoN codeN callsN lrest)
        jhN (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))) (bif m then monoF else naryF) = some (C strN cacheN'))
    (hp1 : slot? armtab.«s5/finish-ssa».cax l3 = some optA) (hp2 : nock l3 optA = some (C optF (C optS l3)))
    (hp3 : nock (C optF (C strN l3)) optF = some outN) :
    nock (C (C (A 1701996900) (C bN (flag m))) (C gb (C ovo (gCtx b2 b6
        (gSt (gLong jetsN memoN codeN callsN lrest) jhN (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))) gateDireF =
      some (C (C (A 29289) (C bN (C outN (A 0)))) (gCtx b2 b6
        (gSt (gLong jetsN memoN codeN callsN lrest) jhN cacheN') lib)) := by
  unfold gCtx gSt gLong gCache at *
  unfold gateDireF
  cases m with
  | true =>
    simp only [Bool.cond_true] at hc3
    simp [nock_exec, flag, hl3, hm1, hm2, hc3, hp1, hp2, hp3]
  | false =>
    simp only [Bool.cond_false] at hc3
    simp [nock_exec, flag, hl3, hn1, hn2, hc3, hp1, hp2, hp3]

/-! ## The `%fast` branch past the roll -/

/-- The cache with `nary`, `mono`, `inl` and `sure` emptied; `sccs` stays. -/
def gDrop (sccsN : Noun) : Noun := gCache (A 0) (A 0) sccsN (A 0) (A 0) (A 0) (A 0)

/-- **The `%fast` branch past the roll, with no reset**: the four fields of `reg` are written
to `jets`, `pend.jets` becomes `((uni-ju pend) ((dif-ju core.reg) old))`, `call.cole` is as it was, so the four
caches stay.  Callees: `hd` `+dif-ju` (arm 766 of `ana`: the gate maker on `core.reg`, then its gate on `old`);
`hu` `+uni-ju` (arm 1404 of `ana`: the gate maker on `pend.jets`, then its gate on the difference). -/
theorem gateFastU_keep {lib ana : Noun} (hana : slot? WorkerAxis.s4ToAna lib = some ana)
    (q1 q2 q3 q4 q5 oldN pN gb ovo b2 b6 rootN coreN battN armsN pendN callN backN lrest jhN naryN monoN sccsN inlN readsN liveN plansN : Noun)
    {djA djF djS dgF dgS dgC difN ujA ujF ujS ugF ugS ugC pendN' : Noun}
    (hd1 : slot? armtab.«s8/dif-ju».cax ana = some djA) (hd2 : nock ana djA = some (C djF (C djS ana)))
    (hd3 : nock (C djF (C q2 ana)) djF = some (C dgF (C dgS dgC)))
    (hd4 : nock (C dgF (C oldN dgC)) dgF = some difN)
    (hu1 : slot? armtab.«s8/uni-ju».cax ana = some ujA) (hu2 : nock ana ujA = some (C ujF (C ujS ana)))
    (hu3 : nock (C ujF (C pendN ana)) ujF = some (C ugF (C ugS ugC)))
    (hu4 : nock (C ugF (C difN ugC)) ugF = some pendN') :
    nock (C (C q1 (C q2 (C q3 (C q4 q5)))) (C oldN (C (C (A 1953718630) (C (A 1) pN)) (C gb (C ovo (gCtx b2 b6
        (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN
          (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))))) gateFastU =
      some (C (A 0) (gCtx b2 b6 (gSt (C (gJets q1 q2 q3 q4 pendN' callN backN) lrest) jhN
        (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)) := by
  unfold gCtx gSt gJets gCache at *
  unfold gateFastU
  simp [nock_exec, eqCode_self, hana, hd1, hd2, hd3, hd4, hu1, hu2, hu3, hu4]

/-- **The `%fast` branch past the roll, on a reset**: the four fields of `reg` are written to
`jets`, `long-ska` becomes the product of `+ska-cole-restore`, and the six caches are emptied when `call.cole`
changed.  Callees: `hkey` `key:by` of `jets-hot`; `hc` `+ska-cole-restore` (arm 174 of `ana`). -/
theorem gateFastU_reset {lib ana : Noun} (hl2 : slot? WorkerAxis.s4ToLayer2 lib = some layer2) (hana : slot? WorkerAxis.s4ToAna lib = some ana)
    (q1 q2 q3 q4 q5 oldN pN gb ovo b2 b6 rootN coreN battN armsN pendN callN backN lrest jhN
      naryN monoN sccsN inlN readsN liveN plansN : Noun)
    {keyN crA crF crS k1 k2 k3 k4 k5 callN' backN' lrest' : Noun}
    (hkey : nock (C by.battery (C jhN layer2)) by.key.arm = some keyN)
    (hc1 : slot? armtab.«s8/ska-cole-restore».cax ana = some crA) (hc2 : nock ana crA = some (C crF (C crS ana)))
    (hc3 : nock (C crF (C (C (C (gJets q1 q2 q3 q4 pendN callN backN) lrest) keyN) ana)) crF =
      some (C (gJets k1 k2 k3 k4 k5 callN' backN') lrest')) :
    nock (C (C q1 (C q2 (C q3 (C q4 q5)))) (C oldN (C (C (A 1953718630) (C (A 0) pN)) (C gb (C ovo (gCtx b2 b6
        (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN
          (gCache naryN monoN sccsN inlN readsN liveN plansN)) lib)))))) gateFastU =
      some (C (A 0) (gCtx b2 b6 (gSt (C (gJets k1 k2 k3 k4 k5 callN' backN') lrest') jhN
        (if callN = callN' then gCache naryN monoN sccsN inlN readsN liveN plansN else gDrop sccsN)) lib)) := by
  unfold gDrop gCtx gSt gJets gCache at *
  unfold gateFastU
  by_cases he : callN = callN'
  · subst he
    simp [nock_exec, eqCode_self, hl2, hana, by.arm_at, by_arm, by.key.arm_at, hkey, hc1, hc2, hc3]
  · simp [nock_exec, eqCode, he, hl2, hana, by.arm_at, by_arm, by.key.arm_at, hkey, hc1, hc2, hc3]

/-! ## The `%fast` branch up to the roll -/

set_option maxHeartbeats 2000000 in
/-- **The roll returns the fold of the step gate's Nock** (`FastC.stepN`: the gate of `+register-template` on `[pax
tem ~ reg]`), where the bunt of the step gate's sample returns: the returning side of `FastC.fsRoll_none`. -/
theorem fsRoll_some (S2 reg : Noun) (l : List Noun) {e reg' : Noun} (hA : slot? 0x3fff S2 = some ana)
    (hL : slot? 0x3ffffff S2 = some layer2) (hp : slot? 59 S2 = some (listN l))
    (hb : nock S2 fsBunt = some (C e reg))
    (hfold : l.foldlM (fun acc x => stepN x acc) reg = some reg') : nock S2 fsRoll = some reg' := by
  rw [fsRoll_eq]
  have hr := roll_gate_M layer2 fsStep e reg S2 stepN l (fun x _ acc => fsStep_run x acc S2 hA)
  simp [nock_exec, hL, ← roll_axis, roll.arm_at, roll_arm, fsGate_eq, hb, hr, hp, hfold]

/-- **The `%fast` branch of the gate** from the roll's product and the branch past the
roll: `old` is `core.jets`, `reg` is `*regs` on a reset and `[root core batt arms ~]` else (`FastC.reg0N`). -/
theorem gateFast_run (rs : Bool) (pN gb ovo b2 b6 rootN coreN battN armsN pendN callN backN lrest jhN cacheN lib : Noun)
    {regN' res : Noun}
    (hroll : nock (C (reg0N rs rootN coreN battN armsN) (C coreN (C (C (A 1953718630) (C (flag rs) pN)) (C gb (C ovo
      (gCtx b2 b6 (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN cacheN) lib)))))) fsRoll =
      some regN')
    (hU : nock (C regN' (C coreN (C (C (A 1953718630) (C (flag rs) pN)) (C gb (C ovo
      (gCtx b2 b6 (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN cacheN) lib)))))) gateFastU =
      some res) :
    nock (C (C (A 1953718630) (C (flag rs) pN)) (C gb (C ovo
      (gCtx b2 b6 (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN cacheN) lib)))) gateFastF =
      some res := by
  rw [gateFastF_fsB, fsB_eq]
  unfold gCtx gSt gJets at *
  cases rs <;> simp only [reg0N, flag, Bool.false_eq_true, ite_true, ite_false] at hroll hU <;>
    simp [nock_exec, fsOld_eq, fsReg_eq, fsT_eq, flag, hroll, fsU_gateFastU, hU]

end Formalization.Link.Gate
