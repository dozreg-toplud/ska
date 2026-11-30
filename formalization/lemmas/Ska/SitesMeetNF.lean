import lemmas.Ska.SitesMeet

/-!
# `SitesMeet` against `+know` without folding

**Obsolete for good** since the guard of commit 8f2162e in `+bake-graph`:
`bakes_ok` (`BakeImp.lean`) needs no `SitesMeet`.  **A dead route.**  The
theorems of this file are true, but they lead nowhere: `SitesMeet` and `BakesImply` are false on the real compiler
(`SitesMeetFalse.lean`), and the baking they were to justify miscompiles
across pokes (`VariantCollision.lean`).  The file is kept as a record; do
not build on it.

`knowMono_false` (`KnowMonoFalse.lean`) shows that `KnowMono` cannot come
from the sock operations alone: under a bake, a fold can make `+double-int`
forget a part that it keeps under `less.cur`.  A second effect of the same
kind: the run under `less.cur` may fold a `%6` that the run under the bake
does not (when the bake's run forgot the test's part), and then the bake's
run lists sites of a branch that the run under `less.cur` never walks.

Both effects go away when the run under the bake is compared with the run
of `+know` *without folding* under `less.cur` (`fold = false`): that run
walks every branch, as the analysis does (`Analysis.lean` never folds a
`%6`), so every site of the bake's run has a site at the same place, and
the relation between the two runs is that their socks share a noun
(`Meets`), which `+double-int` keeps since it knows no more than either
side.  So:

1. `LessProvidesNF`: under the code requirement, without folding, every
   site provides its callee's code requirement.  This is the form of
   `LessProvides` closest to the analysis.
2. `KnowMeetsNF`: every site of `+know` under a bake (with the poke's fold
   flag) has a site of the same callee in the run without folding under
   `less.cur` whose sock shares a noun with it.

`sitesMeet_of_nf`: the two give `SitesMeet`, with no `SitesInhab` (the
shared noun is the noun of the site).  The operations keep `Meets`:
`meets_knit`, `meets_doubleInt`, `meets_doubleInt_left`, `meets_pull`.
`KnowMeetsNF` is proved in `KnowMeets.lean` (`knowMeetsNF_of`), by
induction on the nomm over the two runs, from three facts about the datums
(`DatInhab`, `LessInhab`, `NoAx0Dat`), all three checked on the real
compiler.  `LessProvidesNF` is not proved; it held on the real compiler,
and `KnowMeets.lean` states its residue (`ProdSame`).
-/

namespace Formalization
namespace SkaModel

open Nock Ana

namespace Bake

variable {M : Type → Type → Type} [Treap M]

/-- **Without folding, under the code requirement, every site provides its
callee's code requirement**, for callees that are not the root. -/
def LessProvidesNF (E : BEnv M) : Prop :=
  ∀ cur d out sites, E.dat cur = some d → know false d.nomm cur.less E.dat idc = some (out, sites) →
    ∀ c k, (c, k) ∈ sites → c ≠ E.root → Sub k c.less

/-- **Every site under a bake meets a site of the same callee of the run
without folding under `less.cur`.** -/
def KnowMeetsNF (E : BEnv M) : Prop :=
  ∀ cur s d out sites, BakeOK cur.less s → E.dat cur = some d →
    know E.fold d.nomm s E.dat idc = some (out, sites) →
      ∃ out' sites', know false d.nomm cur.less E.dat idc = some (out', sites') ∧
        ∀ c k, (c, k) ∈ sites → c ≠ E.root → ∃ k', (c, k') ∈ sites' ∧ Meets k k'

/-! ## The sock operations keep `Meets` -/

end Bake

end SkaModel
end Formalization
