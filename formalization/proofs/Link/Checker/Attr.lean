import Lean
import proofs.Model.Ska.NommSem

/-! The simp set of the generated facts of a link table: the formula of a callee row. -/

/-- The generated facts of a link table. -/
register_simp_attr link_gen

/-- The generated tables write the site of a call as its sock alone: the tables have no product of a fold.  This
instance is for them; no theorem by hand should rely on it, because a variable of type `Sock` in the place of a site
says that the site has no product of a fold. -/
instance : Coe Formalization.SkaModel.Sock Formalization.SkaModel.SiteK := ⟨fun s => ⟨s, none⟩⟩
