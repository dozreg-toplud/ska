import Lean

/-! The simp set of `proofs/Sound/Run/RetsEmitCore.lean`: how the predicate `RW.Ok` reads at each type former, on each
op, body and terminator. -/

/-- The simp set of the tactic `rw_run`: `Ok` at each type former, `opOK` / `bodyOK` / `finOK` at each constructor. -/
register_simp_attr rw_simp
