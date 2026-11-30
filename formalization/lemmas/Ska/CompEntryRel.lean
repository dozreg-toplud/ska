import lemmas.Ska.CompRelX

/-!
# The relaxed `sem` for goals with entries

README Gaps 12.2.  The strict `RunOKE` (`CompEntryGoal.lean`) asks the input
registers `ned` to lie at or above the end of the run, in its `sem` and in
`FrontSem`.  Here both take `InR` of the run for its goal
`%next laz.sure th` instead: from the end on, below the start and outside the
goal's sure need, or in the result's sure need.

* `FrontER`: the front clause of `RunOKE` with that hypothesis (`FrontK` at
  `InR`).  `[0 axe]` meets it with no use of the hypothesis
  (`frontER_n0`, from `fillSem_from`), and `[1 k]` because `+mede` writes
  only the entries' own registers and the registers it allocates, which
  `InR` excludes from `ned` (`runOKE_n1R`, through `runOKE_n1K`).  The
  registers of the goal's entries need not be excluded from `ned`: the
  front of a fill keeps only registers outside the filled need, and the
  ops `F` of `+mede` at one entry write that entry's registers and fresh
  ones only.
* `semGR_sevenE`: `runOKG_sevenE` with the relaxed `sem`: `SemGR` of `q`,
  `SemNR` and `FrontER` of `p` give `SemGR` of `[7 p q]`.  It needs neither
  `hgm` nor `nf` of the strict form, and no disjointness: `KeepI` keeps the
  input registers whatever they are.
* `semPR_seven1`: `[7 [1 k] q]` for `%done` with `q` in `FragX`, the relaxed
  counterpart of `runOKP_seven1`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- For `%done` and `%pick` the two relaxed `sem` agree; this direction
needs no hypothesis. -/
theorem SemPR.toG {lib : Lib} {nm : Nomm} {goal : CGoal S} {g0 g1 : Gen Map} {nex : NextL S}
    (h : SemPR (Map := Map) lib nm goal g0 g1 nex) : SemGR (Map := Map) lib nm goal g0 g1 nex :=
  fun c ned σ O st t gul s0 s ag hned regs hh hn =>
    goalSem_mono (fun _ hr => hr.elim (fun e => Or.inl e.1) Or.inr) goal _ (h c ned σ O st t gul s0 s ag hned regs hh hn)

end Comp
end SkaModel
end Formalization
