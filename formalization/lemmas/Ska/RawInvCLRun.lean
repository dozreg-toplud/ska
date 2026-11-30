import lemmas.Ska.RawInvCLColSpec

/-!
# The run-level liveness with calls: the induction on `PlainN`

README Gaps 14 (b), track D.  `LR env sup nm` is `LiveRun IL JL` of
`runLC env sup nm`.

* `ArmsL env`: the statements not yet proved: the arms `%5`, cons, `%10`,
  the call `%2`, each from `LR` of its parts.  `%3` and `%4` are closed
  (`liveRun_n3`, `liveRun_n4`) by the local specs `collapseSpecL` and
  `forlSpecL`.
* **`liveRun_plainOf`**: `LR env sup nm` on all of `PlainN` from `ArmsL`
  (`%0`, `%1`, `%7` by `liveRun_n0`, `liveRun_n1`, `liveRun_n7`, `%3`, `%4`
  by `liveRun_n3`, `liveRun_n4`).
* `il_gen0`: the precondition at the top (`gen0`, `%done`, no outer kills);
  **`liveRun_plain_topOf`**: the top run's `JL` and `LiveC` from `ArmsL`.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Raw

open Nock Opt Comp Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- `LiveRun IL JL` of one run of `runLC`. -/
abbrev LR (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv)
    (sup : Option Nomm) (nm : Nomm) : Prop :=
  LiveRun (Map := Map) IL JL (runLC (S := S) env sup nm)

/-- **The arms not closed yet**, each from `LR` of its parts. -/
structure ArmsL (S : Type) [HoonSet S] (Map : Type → Type) [HoonMap Map] [HoonMapKeys Map] (env : CallEnv) :
    Prop where
  n5 : ∀ sup p q, PlainN p → PlainN q → LR S Map env sup p → LR S Map env sup q →
    LR S Map env sup (Nomm.n5 p q)
  cons : ∀ sup p q, PlainN p → PlainN q → LR S Map env sup p → LR S Map env sup q →
    LR S Map env sup (Nomm.cons p q)
  n10 : ∀ sup a v q, PlainN v → PlainN q → LR S Map env sup v → LR S Map env sup q →
    LR S Map env sup (Nomm.n10 a v q)
  n2 : ∀ sup p q, PlainN p → PlainN q → LR S Map env sup p → LR S Map env sup q →
    LR S Map env sup (Nomm.n2 p q Option.none)

/-- **The precondition at the top**: `gen0`, the goal `%done`, no outer kills. -/
theorem il_gen0 : IL (S := S) (fun _ _ => False) CGoalL.done (gen0 : Comp.Gen Map) := by
  refine ⟨ats_gen0, fun k b hb => ?_, fun k v hk => ?_, KVan.none _, trivial⟩
  · simp [gen0, HoonMap.get_empty] at hb
  · simp [gen0, HoonMap.get_empty] at hk

end Raw
end SkaModel
end Formalization
