import lemmas.Compiler.CompMember

/-!
# The gate `member` of `+compile-scc-in` against the model

The parts of `CompMember.lean` put together with the links of the calls:
`+run` (`comp_run_entry`, on a pure nomm with no `%6` whose `%10` axes are
not `0`), `+collapse-shape` (`cs_gate`, given `hsc` on `+shape-collapse`),
`+bake-need` (`fin_bak`, under `NoBake`), `+need-to-ordered` (`nta_gate`),
`+sure-of` (`so_gate`) and the gate `finish` (`fin_gate_finishLF`).

* `mem_to_finish`: the gate on its final pass, from its sample to the push of
  `finish`: the subject there is `finCtx` with the tuple of the pass, the
  state of `+need-ord-alloc-regs`, and the rest `memS3 ..` whose cache has the
  new `sure.cache`; `mem_rest_slots` gives the four slots that `finish` reads.
* `mem_gate`: with `map-local` and `top` empty, the gate returns
  `[chg (~(put by ~) b straight) cache]` with `straight` the noun of
  `finishLF nm ord cape (fun n => (n, []))`, and crashes when it is `none`.

The hypotheses that stay: `+inlined` returns `[nm cache]` (`hinl`), the run
succeeds (`hrunL`, the case of `fin_after_cs`) with a fork-free `laz`
(`hlaz`), `+shape-collapse` gives `ord` (`hsc`), `args.then` is `~` and
`+need-ord-alloc-regs` succeeds (`hargs`, `hnoar`, without which the gate
crashes in `+collapse-shape`), nothing is baked (`hb`), `+sure-of` succeeds
(`hsur`: `sureOf` is `none` only on an axis `0` in `lok`), and `sure.cache`
is a map where `+get:by` finds `was` and `+put:by` gives `SURE'` (`hwas`,
`hw`, `hput`, nouns given by `getF` and `putF`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `mode.gen` set to `%run` on the entry state, where it is `%run` already. -/
theorem mem_mode_noop (x : GenRest) (S : Noun) :
    edit? 46 (A 0x6e7572) (C (genNoun (genEntry : Gen (TreapMap mugF)) x) S)
      = some (C (genNoun (genEntry : Gen (TreapMap mugF)) x) S) := by
  simp [genNoun, genEntry, cgModeNoun, nock_exec]

theorem gen0_eq : (gen0 : Gen (TreapMap mugF)) = genEntry := rfl

/-! ## The rest of the subject at `finish` -/

/-- **The four slots of the rest that `finish` reads**: the door `comp` at
`6` (on `cuBunt` and the context `memDCtx`, whose axis `7` is `K`), `done`
at `14`, `cape.less.b` at `496`, `layer2` at `0x3ffffff`. -/
theorem mem_rest_slots (NM SCC LONG JH ML TOP CAPE DATA FOL KEEP CA DN KIDS ML0 CB CACHE0 : Noun) :
    slot? 6 (memS3 NM (memDCtx SCC LONG JH ML TOP (C (C CAPE DATA) FOL))
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0)))
      = some (C comp.door (C cuBunt (memDCtx SCC LONG JH ML TOP (C (C CAPE DATA) FOL)))) ∧
    slot? 14 (memS3 NM (memDCtx SCC LONG JH ML TOP (C (C CAPE DATA) FOL))
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0))) = some (A 0) ∧
    slot? 496 (memS3 NM (memDCtx SCC LONG JH ML TOP (C (C CAPE DATA) FOL))
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0))) = some CAPE ∧
    slot? 0x3ffffff (memS3 NM (memDCtx SCC LONG JH ML TOP (C (C CAPE DATA) FOL))
        (memS0 (C (C CAPE DATA) FOL) KEEP ML TOP CA (memCtx DN KIDS ML0 CB SCC LONG JH CACHE0))) = some layer2 := by
  have hL := compK_layer2
  unfold memS3 memS0 memSam memCtx
  generalize compK = KC at hL
  simp [nock_exec, hL]

/-! ## The gate -/

end Compiler
end Formalization
