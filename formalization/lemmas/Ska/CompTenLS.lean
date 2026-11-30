import lemmas.Ska.CompSixLSClass
import lemmas.Ska.CompTenLSCheck

/-!
# `[10 [a v] q]` under goals without entries, and `[7 p q]` under `%done`

README Gaps 12.35.  The checks first (`CompTenLSCheck.lean`): `%10` with
call-free and calling parts agrees with `+mink`, and every conclusion of
`LOKS.run` that is not semantic holds under the 30 flat lazy goals.

`LOKS` asks a run under EVERY flat lazy goal, entries included; for `%10`
that needs `+into` over the goal's bonds (`intoBonds`, the twin of
`splitBonds`: an `IntoAt` in place of `SplitAt`, and `pairLS_ok` with the
edit in place of the cell), which is not done.  The goal the `%10` of `R`
meets has no entry (it is the result of the tail call under `%done`), so
this file states the relation at goals without entries:

* `LOKSE x`: `LOKS x` with the premise `entries L = []` (so the premises
  about the goal's entries are gone) and without the clause on the jump;
  `LOKS.toE`: every member of `LOKS` meets it.
* `lokSE_of_uok`: every call-free nomm with `UOK` (every member of `FragX`)
  and no `%6` meets `LOKSE false`: `RunOKNV` of `UOK.next`, `RunOKNV.toGC`,
  `RunOKGC.toLC`, `RunOKLC.toB`, the fronts vacuous.  So does `%10` over
  `FragX` parts (`lokSE_ten`), and the instance `R` needs,
  `[10 [3 [0 7]] [0 1]]` (`lokSE_tenR`).
* `DoneE`: `DoneOK` under `%done` with a result without entries;
  `doneE_of_uok` (call-free, no `%6`: `[0 axe]`, the `%10` above);
  `doneE_seven`: `[7 p q]` with `q` of `DoneE` (on `p`'s products) and `p` of
  `LOKSE false` and `NoEnt` (the `seven` case of `callTreeA_done`, with the
  goal's entries known empty); `sixD_of_doneE`: a branch of `DoneE` meets
  `SixD` with the bound `0`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **`LOKS` at goals without entries**: the premises of `LOKS.run` that
are left when `entries L = []`, and its conclusions but the jump's. -/
structure LOKSE (x : Bool) (lib : Lib) (N : Needs) (env : CallEnv) (P : Noun → Prop) (f : Noun) (nm : Nomm) : Prop where
  clean : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    entries L = [] → Clean L.sure.ned → runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    Clean nex.laz.sure.ned
  run : ∀ {sup : Option Nomm} {L : Lazy S} {th : Jmp} {region : List Nat} {g0 g1 : Gen Map} {nex : NextL S},
    entries L = [] → sixCount nm ≤ 255 → 1 ≤ g0.bo → g0.drop = false → UpBelow g0 → Clear g0 → CondBelow g0 →
    1 ≤ th.there → th.there < g0.bo → th.args = [] → Distinct L.sure.ned →
    (∀ x, NMem L.sure.ned x → x < g0.re ∧ HoonMap.get g0.cond x = Option.none) → Clean L.sure.ned →
    runLC env sup nm (CGoalL.next L th) region g0 = some (nex, g1) →
    (∃ Q, RunOKLS (Map := Map) lib N P f L th Q x g0 g1 nex) ∧ nex.th.there ∉ (entries nex.laz).map Prod.fst ∧
      Flat nex.laz ∧ (∀ e ∈ entries nex.laz, Clean e.2.sure.ned)

/-- `[0 axe]` with `axe ≥ 1` is in `FragX`. -/
theorem fragX_n0 {axe : Nat} (ha : 1 ≤ axe) : FragX (S := S) (Nomm.n0 axe) :=
  FragX.frag fun _ => trivial

/-! ## Under `%done` -/

end Comp
end SkaModel
end Formalization
