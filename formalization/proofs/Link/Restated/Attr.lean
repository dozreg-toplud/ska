import Lean

/-! Two simp sets of the links (a simp set is registered in a module of its own). -/

/-- The encoder of `termin`, one equation per constructor (`proofs/Link/Restated/Enc.lean`). -/
register_simp_attr link_termin_encoder

/-- `=(a b)` on a shape whose other side the run has opened: `a.toNoun = C ..` is `a = constructor ..`
(`proofs/Link/Restated/Enc.lean`). -/
register_simp_attr link_need_ord_eq
