import lemmas.Ska.CompSixNextCond
import lemmas.Ska.CompSixNextRun

/-!
# The threading of `+sect` when every proxy of the branches stays inside

README Gaps 12.2 (eighth session), a first piece of `%6` under a fork-free
`%next` with branches that make proxies.  `sectThread` folds `sectStep`
over the keys the branches made (`made-0`, `made-1`); a step skips a key
whose tag names the branches' region id `rid`.  When every step skips, the
accumulator is the start one, so the join keeps its parameters and the two
ends their arguments, and the threading puts every block back as it was and
leaves `cond` (`sectThread_skip`).

* `sectThread_skip`: `SameBlocks` of the threading when every key the
  branches made has a tag that names `rid` (track M26: from `+sect`'s spec,
  `SectThr.nil`).
* `sect_specV`: `sect_spec` under that hypothesis in place of an unchanged
  `cond`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The threading of `+sect` keeps the blocks and `cond`** when every key
the branches made (`made-0` and `made-1`) has a tag that names the
branches' region id `rid`. -/
theorem sectThread_skip {rid o0 o1 : Nat} {cb cw : Map (Nat × List Nat)} {g g' : Gen Map} {u : Unit}
    (h0 : ∀ k df tag, HoonMap.get (difM g.cond cw) k = some (df, tag) → rid ∈ tag)
    (h1 : ∀ k df tag, HoonMap.get (difM cw cb) k = some (df, tag) → rid ∈ tag)
    (h : sectThread rid o0 o1 cb cw g = some (u, g')) : SameBlocks g g' := by
  obtain ⟨b0, b1, bt, t0, t1, ths, d⟩ := sectThread_spec h
  obtain ⟨-, r, c, B⟩ := d.nil fun k df tag s => by
    have e : tag.any (· == rid) = true := List.any_eq_true.mpr ⟨rid, s.1.elim (h0 k df tag) (h1 k df tag), by simp⟩
    rw [s.2] at e; cases e
  exact ⟨r, d.bo, d.id, d.drop, d.tags, c, B⟩

/-- **`+sect` when every proxy the branches made stays inside**: every key
they made (`made-0`, `made-1`) has a tag that names the region id `rid`
of `rb`; then, as in `sect_spec`, the two lazy blocks at the next labels,
tagged, and the blocks otherwise and `cond` as they were. -/
theorem sect_specV {nex0 nex1 : NextL S} {o0 o1 : Nat} {rb : List Nat} {cb cw : Map (Nat × List Nat)}
    {g g' : Gen Map} {lz : Lazy S} {yes nuh : Nat} (hd : g.drop = false)
    (h0 : ∀ rid rest, rb = rid :: rest → ∀ k df tag, HoonMap.get (difM g.cond cw) k = some (df, tag) → rid ∈ tag)
    (h1 : ∀ rid rest, rb = rid :: rest → ∀ k df tag, HoonMap.get (difM cw cb) k = some (df, tag) → rid ∈ tag)
    (h : sect nex0 nex1 o0 o1 rb cb cw g = some ((lz, yes, nuh), g')) :
    yes = g.bo ∧ nuh = g.bo + 1 ∧ nex0.th.args = [] ∧ nex1.th.args = [] ∧
    lz = mk Sure.bunt [((g.bo, nex0.laz), (g.bo + 1, nex1.laz))] [] ∧
    SameBlocks (sixGenL g nex0.th nex1.th rb) g' := by
  obtain ⟨rid, rest, rfl, ex, a0, a1, -, hF⟩ := sect_specF h
  simp only [Prod.mk.injEq] at ex
  obtain ⟨rfl, rfl, rfl⟩ := ex
  exact ⟨rfl, rfl, a0, a1, rfl, sectThread_skip (fun k df tag e => h0 rid rest rfl k df tag (by rwa [sixGenL_cond] at e))
    (h1 rid rest rfl) (hF hd)⟩

end Comp
end SkaModel
end Formalization
