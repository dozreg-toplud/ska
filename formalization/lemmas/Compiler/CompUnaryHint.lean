import lemmas.Compiler.CompUnaryDirG
import lemmas.Compiler.CompRunHintMeanClass

/-!
# The gate of `+compile-unary` at a hinted key, against `finishLUCH` (track K, README Gaps 19 (h))

The trap and the gate of `+compile-unary` are proved once against `finishLUR R` of a run `R` with a
threaded part (`cu_trap_dirTG`, `cu_gate_dirTG`, `CompUnaryDirG.lean`).  The hint-free keys take
`R = runLCMR env true ~` (`comp_run_dirTG`); here the hinted keys take `R = runLCH env snd true ~`,
the part from the hinted class with `%mean` (`comp_run_hint_anaM`, a `PartH`, threaded at
`Y = (· = ·)` by `partRTR_of_partH`).

* `finishLUCH_run`: `finishLUCH` is `finishLUR` at the hinted run.
* **`cu_gate_hintM`**: on a nomm of `HintOkM` whose direct calls (under hints too, at any memo key)
  meet `CallOk` at the start, with `CodeAna` of the code table, the pill's `+compile-unary` is
  `finishLUCH env (sfSnd CODE) n` with the cache of `+compile-scc-in` unchanged.  `CallOk` asks
  `env.ring b = ~` and the `call.cole` entry `~` of every direct callee (`CallNounM.cole`): at
  `env.noRing` the first is free, the second is the ring fact of the gate.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

set_option linter.unusedSectionVars false

/-- `finishLUCH` is `finishLUR` at the hinted run `runLCH env snd true ~`. -/
theorem finishLUCH_run (env : CallEnv) (snd : Nomm → NeedOrd → Bool) (nm : Nomm) :
    finishLUCH (S := CSet) (Map := TreapMap mugF) env snd nm
      = finishLUR (S := CSet) (runLCH env snd true Option.none) nm := rfl

/-- **The gate of `+compile-unary` at a hinted key** (`cu_gate_dirTG` at the hinted run): a nomm of
`HintOkM` whose direct calls meet `CallOk` (`HintCallsM`, the rest predicate `E` true at the start),
the code table with `CodeAna`; the result is `finishLUCH env (sfSnd CODE) n`, the cache after
`+compile-scc-in` kept (no miss). -/
theorem cu_gate_hintM (FUNC SCC CODE LSR JH CACHE NM CA V : Noun) (env : CallEnv) (n : Nomm)
    (hgot : getF mugF FUNC CODE = some (C (A 0) V)) (hv : slot? 2 V = some n.toNoun)
    (hcsi : nock (cuTC (cuSam FUNC SCC CODE LSR JH CACHE)) cuCsi = some (C NM CA))
    (E : GenRest → Prop) (hE0 : E (cuRest CA)) (hn : HintOkM n = true) (hana : CodeAna CODE)
    (hd : HintCallsM env CODE (cuCtx FUNC SCC CODE LSR JH NM) E Option.none n) :
    nock (C cuGB (C (cuSam FUNC SCC CODE LSR JH CACHE) compK)) cuGB
      = (finishLUCH (S := CSet) (Map := TreapMap mugF) env (sfSnd CODE) n).map
          fun st => C (C st.toNoun NM) CA := by
  have h7 : slot? 7 (cuCtx FUNC SCC CODE LSR JH NM) = some compK := rfl
  have hcode : slot? 52 (cuCtx FUNC SCC CODE LSR JH NM) = some CODE := by simp [cuCtx, nock_exec]
  obtain ⟨x', rfl, h⟩ := cu_gate_dirTG FUNC SCC CODE LSR JH CACHE NM CA V env n E (· = ·) (yOk_eq _) hE0
    (partRTR_of_partH (fun _ => rfl) (comp_run_hint_anaM h7 hcode hana env E n hn Option.none [] hd)) hcsi hgot hv
  exact h

end Compiler
end Formalization
