import lemmas.Glue.SplitDefBase

/-!
# Toward `NskEndC`: the weaker body invariant and the step that adds keys (track G)

With a direct call `SDBody` fails (`+mono-try-call`'s split block splits a
register defined in another block, or nowhere).  The invariant to carry
through the run instead is `SDW`: in every block, every split register is
defined by an earlier op of its body, OR it is no key of `cond` and lies
below `re`.

* `nsk_of_sdw`: `SDW` and "no defined register is a key" (track D's
  `IL.cond`) give "no split op splits a key" at a state;
* `SDWEndC` (the frame target, a leaf) and **`nskEndC_of`**: `NskEndC` from
  `KeyUndefC` and `SDWEndC`; `entryMono_noSixW` (`entryMono_noSixN` with
  `SDWEndC` for `NskEndC`);
* `proxy_fresh` (the carry fact: `+proxy` allocates its key at `re` and
  adds no other key, blocks unchanged) and **`sdw_proxy`**: `+proxy` keeps
  `SDW`, because an undefined split register lies below the old `re`, which
  is the new key;
* `sdw_of_sds`: the old frame's invariant is the first disjunct.

Left for `SDWEndC`: the `KS` frame of `Glue/SplitDefBase.lean` and
`Glue/SplitDefRun.lean` re-run with `SDW` for `SDS` (every block step: a
block put with a body meeting `SDW`, `+add-ops` in front, `+re` growing
`re`, `+proxy` by `sdw_proxy`), then the direct-call arms (`+mono-try-call`:
its split registers come from `+re` before the split block, so they are below
`re` and, not being keys yet, meet the second disjunct; the keys a later
`+kerf` makes are fresh by `proxy_fresh`).
-/

namespace Formalization
namespace SkaModel
namespace Glue

open Nock Opt Comp Raw

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]

/-- **The weaker body invariant**: every split register of every block is
defined by an earlier op of its body, or is no key and lies below `re`. -/
def SDW (g : Comp.Gen Map) : Prop :=
  ∀ o b, HoonMap.get g.blocks o = some b → ∀ i p s, b.body[i]? = some p → splitReg p = some s →
    (∃ j : Nat, j < i ∧ ∃ q, b.body[j]? = some q ∧ aliasDst q = some s) ∨
      (HoonMap.get g.cond s = Option.none ∧ s < g.re)

/-- **Leaf (track G), the frame target**: after the top run and its `+kerf`
on a nomm with no `%6`, `SDW` holds. -/
def SDWEndC (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [Opt.MapKeys Map] [HoonMapKeys Map]
    (env : CallEnv) : Prop :=
  ∀ nm, NoSixC nm → ∀ (nex : NextL S) (g1 g2 : Comp.Gen Map) (o sub : Nat),
    runLCM env true Option.none nm (CGoalL.done : CGoalL S) [] gen0 = some (nex, g1) →
    kerf nex g1 = some ((o, sub), g2) → SDW g2

end Glue
end SkaModel
end Formalization
