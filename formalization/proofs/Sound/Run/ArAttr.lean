import Lean

/-! The simp set of `proofs/Sound/Run/ArCore.lean`: how the predicate `AR.Ok` reads at each type former and on each
op and terminator. -/

/-- The simp set of the tactic `ar_run`: `Ok` at each type former, `opOK` / `finOK` at each constructor. -/
register_simp_attr ar_simp
