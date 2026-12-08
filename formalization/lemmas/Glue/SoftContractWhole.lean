import lemmas.Glue.Answers17
import lemmas.Glue.LeftModel

/-! # WHOLEANS: the whole-subject compile of a key answers (track S10, README Gaps 38)

The raw leaf of `softPess` at a fall asks the bell known by subject, `N c true = some nd` at
`N = refN ArP (refS (DOf tabOf)) L j h`.  By `refS_true` that is the totality of `refDHR .. c true`:
`(realOf L.code c).bind`, at a hint-free nomm `finishLUCMR (envD ..) nm`, at a hinted one
`finishLUCH (envD ..).noRing (snP L) nm`.  Both are `monoRun` (`Glue/Answers17.lean`) at `envD` resp.
its no-ring form, which answers on a nomm with `RunPre` (`monoRun_isSome`: the top run returns a result
`+kerf` takes, `runLCHR_kerfPre` with `sixT`; `+kerf` returns; `+to-straight` returns, `straightReturns`).

* **`realRun_pre`**: `RunPre` and `SoftCases` on the nomm of the code entry of `c` (`realOf`'s nomm), at
  every environment with `envD`'s `need` and `cod`: each call and trap of the nomm is in the entry's
  `calls` (`InfoCalls`, `TrapCalls`), so an edge of the code table (`CodeClosed`), reached from `c`,
  with a code entry (`codeOf_key`) and a table need (`tabNeed_some`, `tabSt_some`) in the author's
  normal form (`tabOf_need_inv`); `runPre_of_env`.  (`refRun_pre` is the same on `+inlined`'s nomm.)
* **`wholeAns_tab`**: at a key `c` of a code table with the invariants of a reached state (those of
  SOFTANS, `softAns_tab`), `refS (DOf tabOf) L j h c true` answers, at every `j`, `h`.
* **`wholeAnsN_tab`**: so `refN Ar (refS (DOf tabOf)) L j h c true = some nd` for some `nd`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Ana Bake PokeM Compiler Pill Hoon SccLoop

open Classical Comp in
/-- **The whole-subject run has its context** (`RunPre`, `SoftCases`) on the nomm of the code entry of
`c`, at every environment with the `need` and `cod` of `envD` (`envD` itself and its no-ring form). -/
theorem realRun_pre {L : LongB FinMap} {j h : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell} {e : VarEntry FinMap}
    (he : FinMap.get L.code c = some e) {env : CallEnv}
    (hn : env.need = (envD tabOf L j h c).need) (hc : env.cod = (envD tabOf L j h c).cod) :
    RunPre env (snP L) true Option.none e.nomm ∧ SoftCases env e.nomm := by
  have hcal : ∀ d, d ∈ callBells e.nomm ∨ d ∈ trapBells e.nomm →
      Compiler.Reach L.code c d ∧ ∃ e', FinMap.get L.code d = some e' := by
    intro d hd
    have hcl : FinMap.get e.calls d = some () := by
      rcases hd with hd | hd
      · obtain ⟨k, hk⟩ := callBells_infos e.nomm d hd
        exact hI c e he d (callInfos_sub_infos e.nomm (d, k) hk)
      · exact hT c e he d hd
    have hk' := (hC c e he).1 d hcl
    exact ⟨Compiler.Reach.step ⟨e, he, hcl, hk'⟩ (Compiler.Reach.refl d), hk'⟩
  refine runPre_of_env hana (hax c e he) (fun d hd => codeOf_key hFL (hcal d hd).2) (fun d hd => ?_)
    (fun d hd => ?_)
  · have hd' := hcal d (Or.inl (hintBells_sub e.nomm d hd))
    rw [hc]
    show (if Compiler.Reach L.code c d then Compiler.codeOf (codeNoun flagsOf L.code) d else Option.none).isSome
      = true
    rw [if_pos hd'.1]
    obtain ⟨v, hv⟩ := codeOf_key hFL hd'.2
    rw [hv]
    rfl
  · obtain ⟨hr, hk'⟩ := hcal d hd
    obtain ⟨s, hs⟩ := tabSt_some L d
    obtain ⟨nb, hnb⟩ := tabNeed_some L h hs (mem_sccL.2 ⟨hk', Compiler.Reach.refl d, Compiler.Reach.refl d⟩)
    refine ⟨nb, ?_, tabOf_need_inv entKeep_alloc L h d nb hnb⟩
    rw [hn]
    show (if Compiler.Reach L.code c d then tabOf.need L h d else Option.none) = some nb
    rw [if_pos hr, hnb]

open Classical Comp in
/-- **WHOLEANS** (TOTALITY of the whole-subject compile at a key): at a key `c` of a code table with the
invariants of a reached state, the reference's whole-subject form answers: `refDHR` at `true` is
`monoRun` at `envD` (hint-free) or at its no-ring form (hinted), and `monoRun` answers on a nomm with
`RunPre` (`monoRun_isSome`, `straightReturns`, `realRun_pre`). -/
theorem wholeAns_tab {L : LongB FinMap} {j h : Noun} (hC : CodeClosed L.code) (hI : InfoCalls L.code)
    (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code) (hana : CodeAna (codeNoun flagsOf L.code))
    (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm) {c : Bell}
    (hk : ∃ e, FinMap.get L.code c = some e) :
    ∃ s, refS (DOf tabOf) L j h c true = some s := by
  obtain ⟨e, he⟩ := hk
  have hreal : realOf L.code c = some e.nomm := by
    show (Treap.get L.code c).map (·.nomm) = _
    rw [show Treap.get L.code c = some e from he]
    rfl
  rw [refS_true]
  simp only [refDHR, ↓reduceIte, hreal, Option.bind_some]
  split
  · rename_i hnh
    have := monoRun_isSome straightReturns
      (realRun_pre (j := j) (h := h) hC hI hT hFL hana hax he (env := envD tabOf L j h c) rfl rfl).1
    unfold monoRun at this
    rw [if_pos hnh] at this
    exact Option.isSome_iff_exists.1 this
  · rename_i hnh
    have := monoRun_isSome straightReturns
      (realRun_pre (j := j) (h := h) hC hI hT hFL hana hax he (env := (envD tabOf L j h c).noRing) rfl rfl).1
    unfold monoRun at this
    rw [if_neg hnh, finishLUR, runLCHR_noRing _ (fun _ => rfl)] at this
    exact Option.isSome_iff_exists.1 this

/-- **The bell is known by subject** (`N c true`, the premise `hN` of the raw leaf of `softPess`) at a
key of a code table with the invariants of a reached state. -/
theorem wholeAnsN_tab {Ar : ArmsP} {L : LongB FinMap} {j h : Noun} (hC : CodeClosed L.code)
    (hI : InfoCalls L.code) (hT : TrapCalls L.code) (hFL : FlagsLoob flagsOf L.code)
    (hana : CodeAna (codeNoun flagsOf L.code)) (hax : ∀ b e, FinMap.get L.code b = some e → NoAx0 e.nomm)
    {c : Bell} (hk : ∃ e, FinMap.get L.code c = some e) :
    ∃ nd, refN Ar (refS (DOf tabOf)) L j h c true = some nd := by
  obtain ⟨s, hs⟩ := wholeAns_tab (j := j) (h := h) hC hI hT hFL hana hax hk
  exact ⟨_, by unfold refN; rw [hs]; rfl⟩

#check @realRun_pre
#check @wholeAns_tab
#check @wholeAnsN_tab
#print axioms realRun_pre
#print axioms wholeAns_tab
#print axioms wholeAnsN_tab

end Glue
end SkaModel
end Formalization
