import Lean

/-! The simp set of track NS (`lemmas/Run/NoSubCore.lean`): how the predicate `Ok` reads at each type former and
on each op and terminator the walk writes. -/

/-- The simp set of the tactic `ns_run`: `Ok` at each type former, `opOK` / `finOK` at each constructor. -/
register_simp_attr ns_simp
