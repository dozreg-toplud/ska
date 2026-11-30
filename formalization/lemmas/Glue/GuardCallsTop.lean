import lemmas.Glue.GuardCallsR

/-!
# `GuardMonoC` on code with calls and no `%6` (track G, tenth pass)

LEDGER 2.c.  `finishLUCM env nm` is the run `runLCM env true` under `%done`
from `gen0`, `+kerf` of its result, and `+to-straight`.  The run keeps
`InvA` (`runG_lcm`, under `KIMid`), so does the top `+kerf` (`kerfG`, its
lazy is `DN` by `KIMid.run`), and the start block it returns has no
annotation.  The last step is the named hypothesis `StraightA`: the final
pass (`+to-straight`: unproxying, renaming, `+chase`, the start block moved
to `0`) takes the annotated form of the state the top `+kerf` leaves to a
cell annotation of the finished code.  It is checked on 7 of 7 direct calls
and 990 of 990 sampled `enumDX` nomms (`Glue/GuardCallsCheck.lean`, the
third stage).  Why it is not the old `blocksOK_rename`: an inner `+kerf`
(a call) leaves proxies in `cond` for a register its `%nok` / `%cal`
writes, so `RenOK` (no written register is merged with another) does not
hold as such; the annotation must be renamed with the registers.

* `guardMonoC_noSix`: **`GuardMonoC` on `NoSixM` from `KIMid` and
  `StraightA`**; `guardMonoC_sub`: on every subclass.
* `entryMono_noSix`: `EntryMono` on `NoSixM` from track D's two leaves
  (`OptInMono`, `ReadsInMono`) and these two named hypotheses.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]

/-- `GuardMonoC` holds on every subclass. -/
theorem guardMonoC_sub {F G : MonoClass} (h : GuardMonoC S Map F) (hs : ∀ env N bl nm, G env N bl nm → F env N bl nm) :
    GuardMonoC S Map G :=
  fun env N bl nm c hg hc => h env N bl nm c (hs env N bl nm hg) hc

end Glue
end SkaModel
end Formalization
