import lemmas.Compiler.FastCrashRun
import lemmas.Hoon.MapFolds
import lemmas.Hoon.Maps

/-!
# The Nock of the gate `s2/poke/$`, down to its callees (track GATE, run one, 2026-12-24)

`Top.PokeLink` (`lemmas/Link/State/PokeArm.lean`) is the link of the gate of `+poke` (Hoon 9998 to 10108), formula
`ipokeBat` (`lemmas/Compiler/PokeFrame.lean`; it is `Gen.Entry.fol0` by `Top.ipokeBat_fol0`).  The link scripts
refuse this gate, so its Nock is walked here by hand, in plain `nock`, in the manner of track DRV's `memDone_run`
(`lemmas/Link/Drv/MemNock.lean`): the formula is cut into its parts by the kernel (`gate_skel`; the nouns are
written by `S/drv/r5/mk.py` from the dump's formula, `S/gate/fol-poke.out`), and every callee enters as hypotheses
in plain `nock` on nouns: the arm's formula at its axis of its core, the gate that the arm builds, the product of
the gate on the sample that `+poke` hands it.

The subject of the gate is `[battery ovo ctx]` with `ctx = [b2 b6 state lib]` (`gCtx`): `b2` the battery of the core
of `+poke`, `[b6 state lib]` the core of `+compiled-mono` / `+compiled-nary`, the state at axis 14 of `ctx`
(`gSt`: `[%0 long-ska jets-hot cache]`), `lib` the core of `+validate-ovum`.  Under `lib`: `l3` (axis 3, the core
of `+optimize`), `dk` (axis 7, the core of `+scc-of`; track DRV's `drvK`), `ana` (axis 63, the core of `+ska-poke`,
`+register-template`, `+ska-cole-restore`, `+uni-ju`, `+dif-ju`), `layer2` (axis 262143, the `by` door and `roll`).
`..poke` in the product is `ctx` with the new state.

* **`gate_head`**: `=/  ovo  ~_(.. (validate-ovum ovo))` (Hoon 10001): where `+validate-ovum` returns `ovo'`, the gate
  is the dispatch `gateSwitch` on `[ovo' battery ovo ctx]`.
* `gate_switch_full`, `gate_switch_fast`, `gate_switch_dire`: the dispatch `?-  -.ovo` on the three issued tags.
* **`gateFull_run`** (Hoon 10065 to 10096): `+ska-poke` under `~> %ska`, the write of `long-ska`, the test of the
  jetted root (`gateJetTest`, taken as answering no: `gateJetTest_no`), `+scc-of`, `+compiled-mono` under `~> %ska`,
  `+optimize` under `~> %ska`.
* **`gateDire_run`** (Hoon 10098 to 10107): `+scc-of`, `+compiled-mono` or `+compiled-nary` by `mono.ovo`,
  `+optimize`.
* **`gateFastU_keep`**, **`gateFastU_reset`** (Hoon 10040 to 10063, the `%fast` branch past the roll, `gateFastU` =
  `FastC.fsU`): the four fields of `reg` written to `jets`; with no reset `pend.jets` by `+uni-ju` and `+dif-ju`;
  on a reset `+ska-cole-restore`, and the four caches emptied when `call.cole` changed.  The branch up to the roll
  is track RT's `FastC.fsB_run`, `FastC.fsT_eq` (`lemmas/Compiler/FastCrashRun.lean`); `gateFast_run` composes them
  with the roll's product as one hypothesis.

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

noncomputable section GateParts

/-- The part at axis 33546238 of `ipokeBat` (58 cells), kept whole. -/
noncomputable def gateJetBr : Noun := (slot? 33546238 ipokeBat).getD (A 0)

/-- The part at axis 16773118 of `ipokeBat`. -/
def gateJetTest : Noun :=
  (C (A 6) (C (C (A 3) (C (A 0) (A 2))) (C (C (A 6) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 67108863)))) (C (A 9) (C (A 3061) (C (A 10) (C (C (A 6) (C (A 0) (A 8182))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 13))) (C (A 0) (A 2)))))))) (C (C (A 1) (A 0)) (C (A 1) (A 1))))) (C (A 1) (A 1)))))

/-- The part at axis 32703 of `ipokeBat`. -/
def gateFastU : Noun :=
  (C (A 7) (C (C (A 10) (C (C (A 4084) (C (A 10) (C (C (A 30) (C (A 0) (A 46))) (C (A 10) (C (C (A 14) (C (A 0) (A 22))) (C (A 10) (C (C (A 6) (C (A 0) (A 10))) (C (A 10) (C (C (A 2) (C (A 0) (A 4))) (C (A 0) (A 4084))))))))))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 0) (A 261438)) (C (A 7) (C (C (A 10) (C (C (A 4090) (C (A 6) (C (C (A 0) (A 122)) (C (C (A 8) (C (C (A 9) (C (A 174) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 8186)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 134217727)))) (C (A 9) (C (A 188) (C (A 10) (C (C (A 6) (C (A 0) (A 16374))) (C (A 0) (A 2)))))))))))) (C (A 0) (A 2)))))))) (C (A 10) (C (C (A 94) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 1404) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 523934))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 766) (C (A 0) (A 32767)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 58))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 30))) (C (A 0) (A 2))))))))))) (C (A 0) (A 2))))))))) (C (A 0) (A 4090)))))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 16366) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 523582)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 0) (A 16366)))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 32734) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 523582)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 0) (A 32734)))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 130942) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 523582)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 0) (A 130942)))))) (C (A 0) (A 1)))) (C (A 7) (C (C (A 10) (C (C (A 130943) (C (A 6) (C (C (A 6) (C (C (A 5) (C (C (A 0) (A 2)) (C (A 0) (A 523582)))) (C (C (A 1) (A 1)) (C (A 1) (A 0))))) (C (C (A 1) (A 0)) (C (A 0) (A 130943)))))) (C (A 0) (A 1)))) (C (C (A 1) (A 0)) (C (A 0) (A 127)))))))))))))))))

/-- The part at axis 16383 of `ipokeBat`. -/
def gateDireF : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 6111) (C (A 0) (A 511)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 26)) (C (C (A 0) (A 16302)) (C (A 0) (A 16318))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 16318) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 11) (C (A 6384499) (C (A 6) (C (C (A 0) (A 27)) (C (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))) (C (A 8) (C (C (A 9) (C (A 11) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 58)) (C (A 0) (A 6)))) (C (A 0) (A 2))))))))))))))) (C (A 7) (C (C (A 10) (C (C (A 4087) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 11) (C (A 6384499) (C (A 8) (C (C (A 9) (C (A 2941) (C (A 0) (A 1023)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (C (C (A 1) (A 29289)) (C (C (A 0) (A 122)) (C (C (A 0) (A 2)) (C (A 1) (A 0))))) (C (A 0) (A 127)))))))))))))))))))))

/-- The part at axis 4094 of `ipokeBat`. -/
def gateFullF : Noun :=
  (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 11) (C (A 6384499) (C (A 8) (C (C (A 9) (C (A 20) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 7) (C (C (A 0) (A 3)) (C (C (C (A 1) (A 0)) (C (A 0) (A 10))) (C (A 0) (A 11))))) (C (C (A 0) (A 1018)) (C (A 7) (C (C (A 0) (A 3)) (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 16777215)))) (C (A 9) (C (A 188) (C (A 10) (C (C (A 6) (C (A 0) (A 2038))) (C (A 0) (A 2))))))))))))) (C (A 0) (A 2)))))))))))) (C (A 7) (C (C (A 10) (C (C (A 1018) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 8) (C (C (A 8) (C (C (A 9) (C (A 6103) (C (A 0) (A 33554431)))) (C (A 9) (C (A 764) (C (A 10) (C (C (A 6) (C (A 0) (A 261438))) (C (A 0) (A 2)))))))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 12))) (C (A 0) (A 2)))))))) (C (A 6) (C gateJetTest (C gateJetBr (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 9) (C (A 6111) (C (A 0) (A 2047)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 28)) (C (C (A 0) (A 65454)) (C (A 0) (A 65470))))) (C (A 0) (A 2)))))))))) (C (A 7) (C (C (A 10) (C (C (A 65470) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 7) (C (C (A 0) (A 1)) (C (A 8) (C (C (A 7) (C (C (A 0) (A 1)) (C (A 11) (C (A 6384499) (C (A 8) (C (C (A 9) (C (A 10) (C (A 0) (A 255)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (C (A 0) (A 60)) (C (A 0) (A 6)))) (C (A 0) (A 2)))))))))))) (C (A 7) (C (C (A 10) (C (C (A 16375) (C (A 0) (A 5))) (C (A 0) (A 1)))) (C (A 7) (C (C (C (A 0) (A 4)) (C (A 0) (A 3))) (C (A 8) (C (C (A 11) (C (A 6384499) (C (A 8) (C (C (A 9) (C (A 2941) (C (A 0) (A 4095)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 6))) (C (A 0) (A 2)))))))))) (C (C (C (A 1) (A 29289)) (C (C (A 0) (A 124)) (C (C (A 0) (A 2)) (C (A 0) (A 125))))) (C (A 0) (A 511))))))))))))))))))))))))))))))))))

/-- The part at axis 510 of `ipokeBat` (288 cells), kept whole. -/
noncomputable def gateFastF : Noun := (slot? 510 ipokeBat).getD (A 0)

/-- The part at axis 62 of `ipokeBat` (298 cells), kept whole. -/
noncomputable def gateJetsF : Noun := (slot? 62 ipokeBat).getD (A 0)

/-- The part at axis 7 of `ipokeBat`. -/
def gateSwitch : Noun :=
  (C (A 6) (C (C (A 5) (C (C (A 1) (A 1937007978)) (C (A 0) (A 4)))) (C gateJetsF (C (A 6) (C (C (A 5) (C (C (A 1) (A 1953718630)) (C (A 0) (A 4)))) (C gateFastF (C (A 6) (C (C (A 5) (C (C (A 1) (A 1819047270)) (C (A 0) (A 4)))) (C gateFullF (C (A 11) (C (C (A 1936945012) (C (A 5) (C (C (A 1) (A 1701996900)) (C (A 0) (A 4))))) gateDireF)))))))))))

/-- The part at axis 1 of `ipokeBat`. -/
def gateSkel : Noun :=
  (C (A 8) (C (C (A 11) (C (C (A 1851876717) (C (C (A 1) (C (A 1) (A 2441013665125647850499502136360013400924842867))) (C (A 0) (A 1)))) (C (A 8) (C (C (A 9) (C (A 170) (C (A 0) (A 63)))) (C (A 9) (C (A 2) (C (A 10) (C (C (A 6) (C (A 0) (A 14))) (C (A 0) (A 2)))))))))) gateSwitch))


end GateParts

/-- The formula of the gate of `+poke` is the skeleton (kernel). -/
theorem gate_skel : ipokeBat = gateSkel := by kernel_rfl

/-- The `%fast` branch is the one that track RT cut (`FastC.fsB`). -/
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
def gCache (naryN monoN sccsN inlN sureN : Noun) : Noun := C naryN (C monoN (C sccsN (C inlN sureN)))

/-! ## The head and the dispatch -/

/-- **`=/  ovo  ~_('ska: malformed ovum' (validate-ovum ovo))`** (Hoon 10001): where `+validate-ovum` (arm 170 of
`lib`) returns `ovo'` on the sample, the gate is the dispatch on `[ovo' battery ovo ctx]`. -/
theorem gate_head {lib valA valF valS : Noun} (gb ovo b2 b6 stN : Noun) {ovo' : Noun}
    (hv1 : slot? 170 lib = some valA) (hv2 : nock lib valA = some (C valF (C valS lib)))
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

/-- **The test of the jetted root answers no** (Hoon 10083, 10084: `&(?=(^ rin) (~(has by jets-hot.state) u.rin))`)
where the root has no ring, or `has:by` of `jets-hot` answers no at its ring. -/
theorem gateJetTest_no {lib : Noun} (hl2 : slot? 262143 lib = some layer2)
    (rinN X ovo' gb ovo b2 b6 longN jhN cacheN : Noun)
    (h : rinN = A 0 ∨ ∃ u, rinN = C (A 0) u ∧
      nock (C by.has.battery (C u (C by.battery (C jhN layer2)))) by.has.battery = some (A 1)) :
    nock (C rinN (C X (C ovo' (C gb (C ovo (gCtx b2 b6 (gSt longN jhN cacheN) lib)))))) gateJetTest = some (A 1) := by
  unfold gateJetTest gCtx gSt
  rcases h with rfl | ⟨u, rfl, hh⟩
  · simp [nock_exec]
  · simp [nock_exec, hl2, by.arm_at, by_arm, by.has.arm_at, has_arm, hh]

/-- **The `%full` branch of the gate** (Hoon 10065 to 10096), where the test of the jetted root answers no: where
the Nock of each callee returns, the product `[%ir func out new]` and the core with the new `long-ska` and the new
cache.  Callees: `hkey` `key:by` of `jets-hot`; `hs` `+ska-poke` (arm 20 of `ana`); `hget` `get:by` of
`call.cole.jets`; `hnj` the test; `ho` `+scc-of` (arm 6111 of `dk`); `hm` `+compiled-mono` (arm 10 of the core
`[b6 state lib]`, at the state with the new `long-ska` and the new `sccs`); `hp` `+optimize` (arm 2941 of `l3`). -/
theorem gateFull_run {lib ana dk l3 : Noun} (hl2 : slot? 262143 lib = some layer2)
    (hana : slot? 63 lib = some ana) (hdk : slot? 7 lib = some dk) (hl3 : slot? 3 lib = some l3)
    (gb ovo b2 b6 subN folN longN jhN naryN monoN sccsN inlN sureN : Noun)
    {keyN skaA skaF skaS funcN newN rootN coreN battN armsN pendN callN backN memoN codeN callsN lrest rinN
      sccA sccF sccS sccN sccsN' monoA monoF monoS strN cacheN' optA optF optS outN : Noun}
    (hkey : nock (C by.battery (C jhN layer2)) by.key.arm = some keyN)
    (hs1 : slot? 20 ana = some skaA) (hs2 : nock ana skaA = some (C skaF (C skaS ana)))
    (hs3 : nock (C skaF (C (C (C (C (A 0) subN) folN) (C longN keyN)) ana)) skaF =
      some (C (C funcN newN) (gLong (gJets rootN coreN battN armsN pendN callN backN) memoN codeN callsN lrest)))
    (hget : nock (C by.get.battery (C funcN (C by.battery (C callN layer2)))) by.get.battery = some rinN)
    (hnj : nock (C rinN (C (C funcN newN) (C (C (A 1819047270) (C subN folN)) (C gb (C ovo (gCtx b2 b6
      (gSt (gLong (gJets rootN coreN battN armsN pendN callN backN) memoN codeN callsN lrest) jhN
        (gCache naryN monoN sccsN inlN sureN)) lib)))))) gateJetTest = some (A 1))
    (ho1 : slot? 6111 dk = some sccA) (ho2 : nock dk sccA = some (C sccF (C sccS dk)))
    (ho3 : nock (C sccF (C (C funcN (C callsN sccsN)) dk)) sccF = some (C sccN sccsN'))
    (hm1 : ∀ x, slot? 10 (C b6 x) = some monoA)
    (hm2 : ∀ x, nock (C b6 x) monoA = some (C monoF (C monoS (C b6 x))))
    (hm3 : nock (C monoF (C (C funcN sccN) (C b6 (C (gSt (gLong (gJets rootN coreN battN armsN pendN callN backN)
        memoN codeN callsN lrest) jhN (gCache naryN monoN sccsN' inlN sureN)) lib)))) monoF = some (C strN cacheN'))
    (hp1 : slot? 2941 l3 = some optA) (hp2 : nock l3 optA = some (C optF (C optS l3)))
    (hp3 : nock (C optF (C strN l3)) optF = some outN) :
    nock (C (C (A 1819047270) (C subN folN)) (C gb (C ovo (gCtx b2 b6
        (gSt longN jhN (gCache naryN monoN sccsN inlN sureN)) lib)))) gateFullF =
      some (C (C (A 29289) (C funcN (C outN newN))) (gCtx b2 b6
        (gSt (gLong (gJets rootN coreN battN armsN pendN callN backN) memoN codeN callsN lrest) jhN cacheN') lib)) := by
  unfold gCtx gSt gLong gJets gCache at *
  unfold gateFullF
  simp [nock_exec, hl2, hana, hdk, hl3, by.arm_at, by_arm, by.key.arm_at, hkey, hs1, hs2, hs3, by.get.arm_at, get_arm,
    hget, hnj, ho1, ho2, ho3, hm1, hm2, hm3, hp1, hp2, hp3]

/-! ## The `%dire` branch -/

/-- **The `%dire` branch of the gate** (Hoon 10098 to 10107): where the Nock of each callee returns, the product
`[%ir b out ~]` and the core with the new cache.  Callees: `ho` `+scc-of` (arm 6111 of `dk`); `hc3` `+compiled-mono`
(arm 10 of the core `[b6 state lib]`) when `mono.ovo` is yes, else `+compiled-nary` (arm 11), at the state with the
new `sccs`; `hp` `+optimize` (arm 2941 of `l3`). -/
theorem gateDire_run {lib dk l3 : Noun} (hdk : slot? 7 lib = some dk) (hl3 : slot? 3 lib = some l3)
    (gb ovo b2 b6 bN : Noun) (m : Bool) (jetsN memoN codeN callsN lrest jhN naryN monoN sccsN inlN sureN : Noun)
    {sccA sccF sccS sccN sccsN' monoA monoF monoS naryA naryF naryS strN cacheN' optA optF optS outN : Noun}
    (ho1 : slot? 6111 dk = some sccA) (ho2 : nock dk sccA = some (C sccF (C sccS dk)))
    (ho3 : nock (C sccF (C (C bN (C callsN sccsN)) dk)) sccF = some (C sccN sccsN'))
    (hm1 : ∀ x, slot? 10 (C b6 x) = some monoA)
    (hm2 : ∀ x, nock (C b6 x) monoA = some (C monoF (C monoS (C b6 x))))
    (hn1 : ∀ x, slot? 11 (C b6 x) = some naryA)
    (hn2 : ∀ x, nock (C b6 x) naryA = some (C naryF (C naryS (C b6 x))))
    (hc3 : nock (C (bif m then monoF else naryF) (C (C bN sccN) (C b6 (C (gSt (gLong jetsN memoN codeN callsN lrest)
        jhN (gCache naryN monoN sccsN' inlN sureN)) lib)))) (bif m then monoF else naryF) = some (C strN cacheN'))
    (hp1 : slot? 2941 l3 = some optA) (hp2 : nock l3 optA = some (C optF (C optS l3)))
    (hp3 : nock (C optF (C strN l3)) optF = some outN) :
    nock (C (C (A 1701996900) (C bN (flag m))) (C gb (C ovo (gCtx b2 b6
        (gSt (gLong jetsN memoN codeN callsN lrest) jhN (gCache naryN monoN sccsN inlN sureN)) lib)))) gateDireF =
      some (C (C (A 29289) (C bN (C outN (A 0)))) (gCtx b2 b6
        (gSt (gLong jetsN memoN codeN callsN lrest) jhN cacheN') lib)) := by
  unfold gCtx gSt gLong gCache at *
  unfold gateDireF
  cases m with
  | true =>
    simp only [cond_true] at hc3
    simp [nock_exec, flag, hdk, hl3, ho1, ho2, ho3, hm1, hm2, hc3, hp1, hp2, hp3]
  | false =>
    simp only [cond_false] at hc3
    simp [nock_exec, flag, hdk, hl3, ho1, ho2, ho3, hn1, hn2, hc3, hp1, hp2, hp3]

/-! ## The `%fast` branch past the roll -/

/-- The cache with `nary`, `mono`, `inl` and `sure` emptied (Hoon 10058 to 10061); `sccs` stays. -/
def gDrop (sccsN : Noun) : Noun := gCache (A 0) (A 0) sccsN (A 0) (A 0)

/-- **The `%fast` branch past the roll, with no reset** (Hoon 10040 to 10063): the four fields of `reg` are written
to `jets`, `pend.jets` becomes `((uni-ju pend) ((dif-ju core.reg) old))`, `call.cole` is as it was, so the four
caches stay.  Callees: `hd` `+dif-ju` (arm 766 of `ana`: the gate maker on `core.reg`, then its gate on `old`);
`hu` `+uni-ju` (arm 1404 of `ana`: the gate maker on `pend.jets`, then its gate on the difference). -/
theorem gateFastU_keep {lib ana : Noun} (hana : slot? 63 lib = some ana)
    (q1 q2 q3 q4 q5 oldN pN gb ovo b2 b6 rootN coreN battN armsN pendN callN backN lrest jhN naryN monoN sccsN inlN sureN : Noun)
    {djA djF djS dgF dgS dgC difN ujA ujF ujS ugF ugS ugC pendN' : Noun}
    (hd1 : slot? 766 ana = some djA) (hd2 : nock ana djA = some (C djF (C djS ana)))
    (hd3 : nock (C djF (C q2 ana)) djF = some (C dgF (C dgS dgC)))
    (hd4 : nock (C dgF (C oldN dgC)) dgF = some difN)
    (hu1 : slot? 1404 ana = some ujA) (hu2 : nock ana ujA = some (C ujF (C ujS ana)))
    (hu3 : nock (C ujF (C pendN ana)) ujF = some (C ugF (C ugS ugC)))
    (hu4 : nock (C ugF (C difN ugC)) ugF = some pendN') :
    nock (C (C q1 (C q2 (C q3 (C q4 q5)))) (C oldN (C (C (A 1953718630) (C (A 1) pN)) (C gb (C ovo (gCtx b2 b6
        (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN
          (gCache naryN monoN sccsN inlN sureN)) lib)))))) gateFastU =
      some (C (A 0) (gCtx b2 b6 (gSt (C (gJets q1 q2 q3 q4 pendN' callN backN) lrest) jhN
        (gCache naryN monoN sccsN inlN sureN)) lib)) := by
  unfold gCtx gSt gJets gCache at *
  unfold gateFastU
  simp [nock_exec, eqCode_self, hana, hd1, hd2, hd3, hd4, hu1, hu2, hu3, hu4]

/-- **The `%fast` branch past the roll, on a reset** (Hoon 10040 to 10063): the four fields of `reg` are written to
`jets`, `long-ska` becomes the product of `+ska-cole-restore`, and the four caches are emptied when `call.cole`
changed.  Callees: `hkey` `key:by` of `jets-hot`; `hc` `+ska-cole-restore` (arm 174 of `ana`). -/
theorem gateFastU_reset {lib ana : Noun} (hl2 : slot? 262143 lib = some layer2) (hana : slot? 63 lib = some ana)
    (q1 q2 q3 q4 q5 oldN pN gb ovo b2 b6 rootN coreN battN armsN pendN callN backN lrest jhN
      naryN monoN sccsN inlN sureN : Noun)
    {keyN crA crF crS k1 k2 k3 k4 k5 callN' backN' lrest' : Noun}
    (hkey : nock (C by.battery (C jhN layer2)) by.key.arm = some keyN)
    (hc1 : slot? 174 ana = some crA) (hc2 : nock ana crA = some (C crF (C crS ana)))
    (hc3 : nock (C crF (C (C (C (gJets q1 q2 q3 q4 pendN callN backN) lrest) keyN) ana)) crF =
      some (C (gJets k1 k2 k3 k4 k5 callN' backN') lrest')) :
    nock (C (C q1 (C q2 (C q3 (C q4 q5)))) (C oldN (C (C (A 1953718630) (C (A 0) pN)) (C gb (C ovo (gCtx b2 b6
        (gSt (C (gJets rootN coreN battN armsN pendN callN backN) lrest) jhN
          (gCache naryN monoN sccsN inlN sureN)) lib)))))) gateFastU =
      some (C (A 0) (gCtx b2 b6 (gSt (C (gJets k1 k2 k3 k4 k5 callN' backN') lrest') jhN
        (if callN = callN' then gCache naryN monoN sccsN inlN sureN else gDrop sccsN)) lib)) := by
  unfold gDrop gCtx gSt gJets gCache at *
  unfold gateFastU
  by_cases he : callN = callN'
  · subst he
    simp [nock_exec, eqCode_self, hl2, hana, by.arm_at, by_arm, by.key.arm_at, hkey, hc1, hc2, hc3]
  · simp [nock_exec, eqCode, he, hl2, hana, by.arm_at, by_arm, by.key.arm_at, hkey, hc1, hc2, hc3]

/-! ## The `%fast` branch up to the roll -/

set_option maxHeartbeats 2000000 in
/-- **The roll returns the fold of the step gate's Nock** (`FastC.stepN`: the gate of `+register-template` on
`[pax tem ~ reg]`), where the bunt of the step gate's sample returns: the returning side of track RT's
`FastC.fsRoll_none`. -/
theorem fsRoll_some (S2 reg : Noun) (l : List Noun) {e reg' : Noun} (hA : slot? 0x3fff S2 = some ana)
    (hL : slot? 0x3ffffff S2 = some layer2) (hp : slot? 59 S2 = some (listN l))
    (hb : nock S2 fsBunt = some (C e reg))
    (hfold : l.foldlM (fun acc x => stepN x acc) reg = some reg') : nock S2 fsRoll = some reg' := by
  rw [fsRoll_eq]
  have hr := roll_gate_M layer2 fsStep e reg S2 stepN l (fun x _ acc => fsStep_run x acc S2 hA)
  simp [nock_exec, hL, ← roll_axis, roll.arm_at, roll_arm, fsGate_eq, hb, hr, hp, hfold]

/-- **The `%fast` branch of the gate** (Hoon 10028 to 10063) from the roll's product and the branch past the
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
  cases rs <;> simp only [reg0N, flag, Bool.false_eq_true, if_true, if_false] at hroll hU <;>
    simp [nock_exec, fsOld_eq, fsReg_eq, fsT_eq, flag, hroll, fsU_gateFastU, hU]

end Formalization.Link.Gate

#print axioms Formalization.Link.Gate.fsRoll_some
#print axioms Formalization.Link.Gate.gateFast_run
#print axioms Formalization.Link.Gate.gate_skel
#print axioms Formalization.Link.Gate.gate_head
#print axioms Formalization.Link.Gate.gate_switch_full
#print axioms Formalization.Link.Gate.gate_switch_fast
#print axioms Formalization.Link.Gate.gate_switch_dire
#print axioms Formalization.Link.Gate.gateJetTest_no
#print axioms Formalization.Link.Gate.gateFull_run
#print axioms Formalization.Link.Gate.gateDire_run
#print axioms Formalization.Link.Gate.gateFastU_keep
#print axioms Formalization.Link.Gate.gateFastU_reset
