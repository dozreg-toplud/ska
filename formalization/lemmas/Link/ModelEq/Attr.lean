import Lean

/-! The simp sets of track L2M (a simp set is registered in a module of its own). -/

/-- The encoder of `termin`, one equation per constructor (`lemmas/Link/ModelEq/Enc.lean`). -/
register_simp_attr l2_termin

/-- `=(a b)` on a shape whose other side the run has opened: `a.toNoun = C ..` is `a = constructor ..`
(`lemmas/Link/ModelEq/Enc.lean`). -/
register_simp_attr l2_ordeq
