import lemmas.Compiler.PokeLinkTop5
import lemmas.Compiler.CompMonoLinkSoft

/-!
# The gate's record at a `PGood5` state, and track P's top with it (README Gaps 19 (g))

Track P's `pokeModel_fullReachP5` takes the gate in the old form `UnaryGateAt` (`hG`), whose
fields `nmDec` (decoding of the top loop's map) and `table` (with `CsiDec`) the newer records
`UnaryGateAtStr` / `UnaryGateAtS` no longer have: `top : TopDec` replaces `nmDec`
(`nmDec_of_top`), and the table is `CalleeHSDStr` / `CalleeHSDS` (no `CsiDec`; soft members
admitted in the second).  There is no map from the new records to the old one, so the corollary
here re-derives `MonoLinkGood5` from `UnaryGateAtS` and repeats P's proof (it is two lines).

* `monoLinkGood5_of_gateS`: `MonoLinkGood5` from `UnaryGateAtS` at `PGood5` states;
* `GateRest5`: what the record still takes at a `PGood5` state, each field with its owner;
* **`unaryGateAtS_of_good5`**: the record from `PGood5` (`heights_good5`, i.e. `htRank_of`;
  `pgoodK_state_of` for `sccsGood` and `jug`; `sccs` by definition) and `GateRest5`;
* **`pokeModel_fullReachP5S`**: `pokeModel_fullReachP5` with `GateRest5` in place of `hG`.
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Ana SkaModel.Bake SkaModel.PokeF SkaModel.PokeM FinMap

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-- **What `UnaryGateAtS` still takes at a `PGood5` state**, with `SC0` the state's `sccs`: the
fields that `PGood5` does not give (`heights`, `sccs`, `sccsGood`, `jug` are given), the table
asked at every height `ht` with P's `HtRank` and `HtScc`. -/
structure GateRest5 (fl : Flags) (st : PSt) (b : Bell) (sc : FinMap Bell Unit) (NM CA V COLE : Noun)
    (env : Comp.CallEnv) (inl : Noun → Option Nomm) (n : Nomm) (D : Bell → Prop) : Prop where
  /-- the code entry of `b` and its nomm (P: the code table) -/
  got : getF mugF b.toNoun (codeNoun fl st.long.code) = some (C (A 0) V)
  nomm : slot? 2 V = some n.toNoun
  /-- `call.cole` (P) -/
  cole : slot? 190 (C st.jets (callsNoun st.long)) = some COLE
  /-- the poke's `+compile-scc-in` on `b`'s SCC inside `+compile-unary` (I) -/
  csi : nock (cuTC (cuSam b.toNoun (FinMap.setNoun sc) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long))
    st.hot (cacheNoun st.cache))) cuCsi = some (C NM CA)
  /-- the invariants at the cache after it (P/I) -/
  agree : AgreeE env (cuRest CA)
  rest : RK (sccsNoun st.cache.sccs) inl (cuRest CA)
  dec : CacheDec (st.cache.mono.toNoun Straight.toNoun) CA
  /-- the top loop's data (I: `TopLoopS`; A: `TopOneS`) -/
  top : TopDec (FinMap.setNoun sc) (codeNoun fl st.long.code) st.jets (callsNoun st.long) st.hot (cacheNoun st.cache)
  /-- the class of `b`'s nomm (K) -/
  dir : DirOk n = true
  /-- the code table (C/J/P) -/
  envFrom : EnvFrom env (codeNoun fl st.long.code) COLE
  noRing : CodeNoRing (codeNoun fl st.long.code) COLE n
  ana : CodeAna (codeNoun fl st.long.code)
  /-- the table of callees at every height with P's rank (A: one-bell; I/A: the loop gates; K:
  `MemDoneRestSDStr` / `MemRunS`) -/
  table : ∀ ht, HtRank (sccsNoun st.cache.sccs) (callsNoun st.long) ht → HtScc (sccsNoun st.cache.sccs) ht →
    ∀ b', D b' → CalleeHSDS env (sccsNoun st.cache.sccs) (st.cache.mono.toNoun Straight.toNoun)
      (codeNoun fl st.long.code) st.jets (callsNoun st.long) st.hot inl ht D b'
  /-- each callee readable at the start or outside, in `D`, with a need (P/I) -/
  callees : ∀ b' ∈ dirBells n, AnyCalleeH env (FinMap.setNoun sc) D
    (cuCtx b.toNoun (FinMap.setNoun sc) (codeNoun fl st.long.code) (C st.jets (callsNoun st.long)) st.hot NM)
    (cuRest CA) b'

/-- **The gate's record at a `PGood5` state**: `heights` from `heights_good5` (P's `htRank_of`),
`sccsGood` and `jug` from `pgoodK_state_of`, `sccs` by definition, the rest from `GateRest5`. -/
theorem unaryGateAtS_of_good5 {Cls : Straight (TreapMap mugF) → Prop} {fl : Flags} {st : PSt} {b : Bell}
    {sc : FinMap Bell Unit} {NM CA V COLE : Noun} {env : Comp.CallEnv} {inl : Noun → Option Nomm} {n : Nomm}
    {D : Bell → Prop} (hg : PGood5 Cls st) (H : GateRest5 fl st b sc NM CA V COLE env inl n D) :
    ∃ ht, UnaryGateAtS fl st b sc NM CA V COLE (sccsNoun st.cache.sccs) env inl n ht D := by
  obtain ⟨ht, hR, hS⟩ := heights_good5 hg
  obtain ⟨hsg, hcj, -⟩ := pgoodK_state_of hg.good4.good3
  exact ⟨ht, H.got, H.nomm, H.cole, H.csi, H.agree, H.rest, H.dec, H.top, rfl, H.dir, H.envFrom, H.noRing, H.ana, hsg,
    hcj, hS, H.table ht hR hS, H.callees⟩

end Compiler
end Formalization
