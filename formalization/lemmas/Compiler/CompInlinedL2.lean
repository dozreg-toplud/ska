import lemmas.Glue.Inline
import lemmas.Compiler.CompSccOfOne

/-!
# `+inlined`: the `%2` branch with an `info` (track Q)

```hoon
    [%2 *]
  =^  p  cache  $(nomm p.nomm)
  =^  q  cache  $(nomm q.nomm)
  =/  keep=^nomm  [%2 p q info.nomm]
  ?~  info.nomm  [keep cache]
  =/  c=bell  b.u.info.nomm
  ?.  &(?=(~ k.u.info.nomm) (safe-fol-fol q.nomm) !(hot c))
    [keep cache]
  =^  s=(set bell)  sccs.cache  (scc-of c calls.long-ska sccs.cache)
  ?.  ?=([* ~ ~] s)  [keep cache]
  ?:  (~(has in (~(gut by calls.long-ska) c ~)) c)  [keep cache]
  =^  m=^nomm  cache  inlined-loop(b c, cache cache)
  ?:  (gth (nomm-size m) inline-max)  [keep cache]
  [[%7 p m] cache]
```

`inl_b2` proves the hypothesis `h2` of `inl_trap` (`CompInlinedL.lean`)
from four facts about the parts the branch calls, each on the nouns:
* `hHot`: the gate `hot` (`HOT = [HB HS HC]`) on a bell `c` is `hot c`;
* `hCalls`: `(~(has in (~(gut by calls) c ~)) c)` is `calls c c`;
* `hScc`: on a cache with `I`, `+scc-of` (track P's `sccBat`) on `c`,
  `calls` and the `sccs` of the cache returns a set `S` with
  `sing S = single c` and new `sccs` that keep `I`;
* `hGo`: on a cache with `I`, the gate `+inlined` itself on `c` returns
  `go c` and a cache with `I`, when `go c` returns (the fuel induction
  hypothesis of the gate).
`+safe-fol-fol` (`safe_fol_fol_pill`), `+nomm-size` (`nsz_gate`) and `+gth`
are linked.  The `sccs` are the third field of `comp-cache`
(`cacheN C1 C2 C3 INL SURE`, `C3`).
-/

namespace Formalization
namespace Compiler

open Nock Pill Hoon SkaModel SkaModel.Comp SkaModel.Glue

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-- `?=([* ~ ~] s)`: the set noun `s` has one element. -/
def sing : Noun → Bool
  | .cell _ (.cell (.atom 0) (.atom 0)) => true
  | _ => false

/-- The hypotheses of `inl_b2` on the parts the `%2` branch calls. -/
structure B2Env (calls : Bell → Bell → Bool) (hot single : Bell → Bool) (go : Bell → Option Nomm)
    (I : Noun → Prop) (HB HC CODE JETS CALLS JH : Noun) : Prop where
  hot : ∀ c : Bell, nock (C HB (C c.toNoun HC)) HB = some (loob (hot c))
  calls : ∀ c : Bell, ∃ out S, getF mugF c.toNoun CALLS = some out ∧ (out = A 0 ∧ S = A 0 ∨ out = C (A 0) S) ∧
    hasInF mugF c.toNoun S = some (calls c c)
  scc : ∀ CA (c : Bell), I CA → ∃ C1 C2 C3 INL SURE S SC', CA = cacheN C1 C2 C3 INL SURE ∧
    nock (C sccBat (C (C c.toNoun (C CALLS C3)) compK)) sccBat = some (C S SC') ∧
    sing S = single c ∧ I (cacheN C1 C2 SC' INL SURE)
  go : ∀ CA (c : Bell) m, I CA → go c = some m → ∃ CA', I CA' ∧
    nock (C inlBodyN (C (C c.toNoun (C (C CODE (C JETS CALLS)) (C JH CA))) compK)) inlBodyN
      = some (C m.toNoun CA')

end Compiler
end Formalization
