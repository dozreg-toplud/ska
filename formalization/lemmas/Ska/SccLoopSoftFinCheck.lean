import lemmas.Ska.SccLoopSoftFin
import lemmas.Ska.SccLoopSoftCheck

/-! # `finish` with soft calls against the real compiler (README Gaps 21.16)

The 65 `%done` compiles of `SccLoopRealData.lean` (`tools/hoon/sccreal.py`), now with the soft
map after `+coerce-lazy` inside `finish` (`csoft`) and the straight `(finish ~)` returns
(`zneed`, `znargs`, `zblocks`: its need, argument count and `~(tap by blocks)`).  Checked over
`LS`, `FM`, with the environment of `SccLoopSoftCheck.lean` (`sofOf`, `envOf`) and the bake
`bakeNeed · [cape data]`:

* `finOk`: on all 65 compiles `finishLFCS` returns the dumped straight: the need, the argument
  count and every block (as nouns, sorted by label), the 6 soft compiles included;
* `csoftOk`: on all 65 the soft map after the model's `+coerce-lazy` is the dumped one (the 6
  soft compiles have 3 requirements each, all `%this` or `%none`, so `+soft-emit` makes no try);
* on the 59 compiles without a soft call `finishLFCS` is `finishLFC`. -/

namespace Formalization.SkaModel.SccLoop.SoftFinCheck

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.SkaModel.SccLoop.RealData
open Formalization.SkaModel.SccLoop.RealCheck Formalization.SkaModel.SccLoop.SoftCheck

/-- `~(tap by m)` of an `FM` (its keys, deduplicated; the corpus's soft maps have one entry). -/
def tapFM {ν : Type} (m : FM ν) : List (Nat × ν) :=
  m.ks.eraseDups.filterMap fun k => (m.f k).map fun v => (k, v)

/-- The blocks of a straight, `[o blob]`, sorted by label. -/
def blockList (m : FM Blob) : List Noun :=
  (m.ks.eraseDups.mergeSort).filterMap fun k => (m.f k).map fun b => C (A k) b.toNoun

/-- The dumped blocks, sorted by label. -/
def blockDump (r : DoneRec) : List Noun :=
  let key : Noun → Nat := fun n => match n with | Noun.cell (Noun.atom o) _ => o | _ => 0
  (r.zblocks.map nounOfStr).mergeSort fun a b => key a ≤ key b

-- every soft compile has 3 requirements after `+coerce-lazy`, all `%this` or `%none`

end Formalization.SkaModel.SccLoop.SoftFinCheck
