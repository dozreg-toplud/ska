import lemmas.Ska.CompHypOf
import lemmas.Ska.CompNCInd

/-!
# `RawMono` on the class of the induction: `NCG`

README Gaps 12.22.  (b) of `CompHypOf.lean` for the whole-subject version on
`NCG`: the nomms of `NC` at level `0` (`CompNC.lean`, which contains the
call-free `FragU` through `NC.pure`) with at most 255 `%6`, from the
induction `ncOK` (`finishLUC_contractNC`).  The earlier fragments are inside
it: `nc_of_fragI` maps every constructor of `FragI` (`CompFragF.lean`) to
the constructors of `NC`, so `FragUFG ⊆ NCG` (`fragUFG_subNC`) and
`rawMono_fragUFG` is a corollary; the statement of `RawMono` is unchanged.
-/

set_option linter.unusedSectionVars false

namespace Formalization
namespace SkaModel
namespace Comp

variable {S : Type} [HoonSet S]

end Comp

namespace PokeM

open Nock Ana Bake

variable {M : Type → Type → Type} [Treap M] {Map : Type → Type} [HoonMap Map] [Comp.HoonMapKeys Map]
  [Opt.MapKeys Map] {J H CR : Type}

/-- **The class of the induction** for the whole-subject version: `NC` at
level `0` with at most 255 `%6`. -/
def NCG (S : Type) [Comp.HoonSet S] (nm : Nomm) : Prop := (∃ t, Comp.NC (S := S) 0 t nm) ∧ Comp.sixCount nm ≤ 255

variable {S : Type} [Comp.HoonSet S] (A : Arms M Map J H CR)

/-- **(b) for the whole-subject version on `NCG`** (`finishLUC_contractNC`). -/
theorem rawMono_NCG (lib : Lib) : RawMono S Map lib (NCG S) := by
  intro code bl nm env cd N hok hA hf _ h
  obtain ⟨⟨t, hn⟩, hc⟩ := hf
  exact (Comp.finishLUC_contractNC hok hA hn hc h N).2

end PokeM
end SkaModel
end Formalization
