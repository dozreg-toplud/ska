import Lean

/-! The simp set of track SC (`lemmas/Run/BellsCore.lean`): how the predicate `BL.Ok` reads at each type former,
on each op and terminator, and on each constructor of a nomm. -/

/-- The simp set of the tactic `bl_run`: `Ok` at each type former, `opOK` / `finOK` at each constructor. -/
register_simp_attr bl_simp
