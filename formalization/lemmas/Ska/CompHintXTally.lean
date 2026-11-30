import lemmas.Ska.CompHintWTally
import lemmas.Ska.CompHintXData
import lemmas.Ska.CompHintXBat
import lemmas.Ska.BakeNeedCheck

/-!
# The class `hcX` on real code: the tally (README Gaps 24.24)

Membership of `hcX … |>.top` (`CompHintX.lean`, the glue's class `HintClsBX`,
`CompHintWGlue.lean`) on the 57 real arms of `CompHintWTally.lean` (the 21
code-table entries, the 36 `%mean` entries), with `+sound` from each entry's own
table and `bat` read from the entry's own `less` (`sockBat`, the dump
`HintXData` of `tools/hoon/hintless.hoon`, `hintmeanless.hoon`).  An entry is IN
when the class holds and the decidable part of `HintTabW` holds on the dumped
table (`tabWhyW`).  `FitHX` is a premise about the subject, not decided here.

The 14 arms out, by the construct that puts them out (the shapes were read with
an evaluator in a scratch file; the reasons of `hcWhyW` on them are `#guard`ed in
`CompHintWTally.lean`):
* a cons with a hinted part (no cons rule, `CompHintXCons.lean`): one part a kept
  `%mean` (`m24`, `m31` the head, `m25` the tail) or a `%6` (`m14`, `m15`, the tail,
  under a `%mean`), both parts kept dynamic hints (`t12`: the inlined arm of
  `[9 2 [0 1]]` is a kept hint over `[[11 h [0 13]] [11 h [0 12]]]`);
* `t02`: the inlined arm of `[9 2 [0 1]]` is a kept hint over a `%8` (the body of a
  kept hint must be `reg`, and `hw7G` gives no `reg` to that `%8`);
* `t09`, `t14`: a `%6` branch with a kept dynamic hint over a call or a cons;
* `t10`: a `%6` at the top whose branch is the call `[9 2 [10 6 ..] ..]` (no `st` rule
  for `%7`);
* `t20`: a `%8` at the top whose pushed formula is not a leaf;
* `m26`, `m27`: `[7 kept-%mean [4 [0 2]]]` (the `+past-if` route);
* `m30`: a `%6` whose test is a kept `%mean`.
-/

set_option maxRecDepth 8000

namespace Formalization
namespace SkaModel
namespace Comp

open Nock

/-- The `less` of a real arm, by its name in the dump `HintXData`. -/
def lessOfX (n : String) : Option Sock :=
  match (HintXData.lessT ++ HintXData.lessM).lookup n with
  | some (Noun.cell l _) => some (BakeCheck.sockOf l)
  | _ => Option.none

/-- **In `hcX`'s class**, `bat` from the entry's own `less`. -/
def entInX (e : TEnt) : Bool :=
  (hcX (sndM e.tab) ((lessOfX e.name).elim noBat sockBat) e.fol e.nomm).top && (tabWhyW e.tab e.nomm).isNone

-- every real arm has its `less` in the dump
#guard real.all fun e => (lessOfX e.name).isSome

def inRealX : List String := (real.filter entInX).map (·.name)

#guard inRealX == ["t01", "t03", "t04", "t05", "t06", "t07", "t08", "t11", "t13", "t15", "t16", "t17", "t18", "t19",
  "t21", "m01", "m02", "m03", "m04", "m05", "m06", "m07", "m08", "m09", "m10", "m11", "m12", "m13", "m16", "m17", "m18",
  "m19", "m20", "m21", "m22", "m23", "m28", "m29", "g01", "g02", "g03", "g04", "g05"]
-- **43 of the 57 real arms** (15 of the 21 code-table entries, 28 of the 36 of `hintmean`)
#guard (inRealX.length, (tEnts.filter entInX).length, (mEnts.filter entInX).length) == (43, 15, 28)
-- all five arms of the real `~_` gates (the three inlined calls `g01`, `g02`, `g03` are new)
#guard ["g01", "g02", "g03", "g04", "g05"].filter inRealX.contains == ["g01", "g02", "g03", "g04", "g05"]
-- of the six code-table entries with a kept hint: `t05` and `t21`, as `hcW`
#guard HintClsData.kept.filter inRealX.contains == ["t05", "t21"]
-- every real arm of `hcW`'s class is in `hcX`'s
#guard real.all fun e => !entInW e || entInX e
-- the 14 arms out
#guard (real.filter fun e => !entInX e).map (·.name) == ["t02", "t09", "t10", "t12", "t14", "t20", "m14", "m15", "m24",
  "m25", "m26", "m27", "m30", "m31"]

end Comp
end SkaModel
end Formalization
