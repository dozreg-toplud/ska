import proofs.Link.Library.So
import proofs.Link.Analysis.FoldDark

/-!
# `+fold-dark` as a step of a generated second fact

`fold_dark_gate` of `proofs/Link/Analysis/FoldDark.lean` in the form an entry of the link scripts rewrites with
(`minkR` on the formula of a row of the table).  The trap of `+eval-finalized` calls the gate in its cases `%6` and
`%10`; the entry `'s8/eval-finalized/$/^0/$'` of `proofs/generated/tools/linkgen/spec-06.txt` names this file.
-/

namespace Formalization
namespace Link

open Nock SkaModel Hoon Compiler Pill

/-- **`+fold-dark`**, where the model returns (the gate crashes where a cell of the cape lies over an atom).  The
gate is an arm of the analysis core and has no name among the generated nouns of the pill: `f` is its formula as
the table at hand names it (`formulaN`), and `hf` is closed by the kernel (`link_kernel_rfl`).  The gate reads
nothing from its context. -/
theorem foldDark_link (lib : Lib) {f : Noun} (hf : f = Compiler.fold_dark.battery) (s r : Sock) (ctx gul : Noun)
    (tr : Trace) (h : foldDark s = some r) :
    minkR lib gul tr (C f (C s.toNoun ctx)) f = some (Tone.zero r.toNoun) := by
  subst hf
  exact minkR_of_nock lib gul tr (by rw [Compiler.fold_dark_gate, h]; rfl)

end Link
end Formalization
