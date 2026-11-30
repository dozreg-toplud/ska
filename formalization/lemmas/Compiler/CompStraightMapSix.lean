import lemmas.Compiler.CompSccSix
import lemmas.Compiler.CompStraightMapAt

/-!
# The tops on `SixOk` without a hypothesis on `+to-straight`

Written by `tools/gen/tsmsix.py` (README Gaps 20).  `TsMapAt`, the one
hypothesis of track A's `cu_gate_scc_one_six` on `+to-straight`, holds
(`tsMapAt_holds`, by `ts_at_all`: `tsn_at` without proxies, `tsmp_at` with
them).  So the tops hold with only `FinSure` and the hypotheses on the state
nouns left (`cu_gate_scc_one_six_ts`, `cu_gate_scc_one_six_fol_ts`), and
the gate of `+compile-unary` on `SixOk` code is `finishLUC` (`cu_gate_six_ts`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp

/-- **`+to-straight` on every `cond`** (track A's `TsMapAt`). -/
theorem tsMapAt_holds : TsMapAt :=
  fun _ h7 g x o ned _ hrun => ts_at_all h7 g x o ned hrun

end Compiler
end Formalization
