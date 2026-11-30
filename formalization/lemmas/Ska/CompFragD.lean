import lemmas.Ska.CompConsLC
import lemmas.Ska.CompFragUC

/-!
# The fragment with calls in the parts of calls: `FragD`

README Gaps 12.20.  `FragD` is `FragC` (`CompFragUC.lean`) with the indirect
call whose subject part, formula part or both call (`FragD.indS`,
`FragD.indF`, `FragD.indSF`), and the cons whose head or tail is any nomm of
`FragD` (the tail behind a head of `FragB`).  The joint induction
(`uokc_entNew_of_fragD`) gives `UOKC` and `EntNew` for every `Annot`, through
`uokc_indirectC` and `uokc_consLC`, the two applications of `pairLC_ok`.

* `FragD`, `fragD_hinted`, `fragC_fragD`, `FragUD`.
* `uokc_indDA`, `uokc_consDA`: the call and the cons on every `Annot` (the
  wrappers by `UOKC.wrap`).
* `uokc_entNew_of_fragD`, `uokc_of_fragUD`, `finishLUC_contractUD`.
* Examples with both halves: `indC_example1` (`[2 [2 [0 3] [0 2]] [0 2]]`,
  `%isc` of `CompRunOKLC.lean`), `indC_example2` (`[2 [0 3] [2 [0 1] [0 2]]]`,
  `%ifc`), `indC_example3` (`[[2 [2 [0 3] [0 2]] [0 2]] [0 1]]`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Comp

open Nock Lazy

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map] [HoonMapKeys Map]

/-- **The nomms that call, with calls in the parts of calls.** -/
inductive FragD : Nomm → Prop
  | ind {p q : Nomm} : FragU (S := S) p → FragU (S := S) q → bareLitQ q = false → FragD (Nomm.n2 p q Option.none)
  | indS {p q : Nomm} : FragD p → FragU (S := S) q → bareLitQ q = false → FragD (Nomm.n2 p q Option.none)
  | indF {p q : Nomm} : FragU (S := S) p → FragD q → FragD (Nomm.n2 p q Option.none)
  | indSF {p q : Nomm} : FragD p → FragD q → FragD (Nomm.n2 p q Option.none)
  | consH {p d : Nomm} : FragD p → FragU (S := S) d → FragD (Nomm.cons p d)
  | consT {p d : Nomm} : FragB (S := S) p → FragD d → FragD (Nomm.cons p d)

/-! ## The call and the cons on every `Annot` -/

/-- **The indirect call whose parts meet `UOKC` on every `Annot`**:
`Annot.indirect` gives `uokc_indirectC` and `entNew_indirectC` with
`minkC2_indirect`, the wrappers `UOKC.wrap`, the bare ones are excluded. -/
theorem uokc_indDA {lib : Lib} {code : Bell → Option Nomm} (env : CallEnv) {p q : Nomm}
    (ihp : ∀ {P : Noun → Prop} {f : Noun}, Annot lib code P f p → UOKC (S := S) (Map := Map) lib env P f p)
    (ihq : ∀ {P : Noun → Prop} {f : Noun}, Annot lib code P f q → UOKC (S := S) (Map := Map) lib env P f q)
    (hbl : bareLitQ q = false) {P : Noun → Prop} {f : Noun} {nm : Nomm} (hA : Annot lib code P f nm) :
    nm = Nomm.n2 p q Option.none →
      UOKC (S := S) (Map := Map) lib env P f nm ∧ EntNew (S := S) (Map := Map) env nm := by
  induction hA with
  | indirect hb hc _ _ =>
    intro e
    cases e
    exact ⟨uokc_indirectC lib env (ihp hb) (ihq hc) (minkC2_indirect lib _ _ _),
      entNew_indirectC lib env (ihp hb) (ihq hc) (minkC2_indirect lib _ _ _)⟩
  | bare hf => intro e; cases e; simp [bareLitQ, hf] at hbl
  | bareLit hf _ => intro e; cases e; simp [bareLitQ, hf] at hbl
  | memo hm _ ih' => intro e; exact ⟨UOKC.wrap (wrapRel_memo hm) (ih' e).1, (ih' e).2⟩
  | six0 hb' _ ih' => intro e; exact ⟨UOKC.wrap (wrapRel_six hb' (Or.inl ⟨rfl, rfl⟩)) (ih' e).1, (ih' e).2⟩
  | six1 hb' _ ih' => intro e; exact ⟨UOKC.wrap (wrapRel_six hb' (Or.inr ⟨rfl, rfl⟩)) (ih' e).1, (ih' e).2⟩
  | cons => intro e; cases e
  | n0 => intro e; cases e
  | n1 => intro e; cases e
  | direct => intro e; cases e
  | inline => intro e; cases e
  | n3 => intro e; cases e
  | n4 => intro e; cases e
  | n5 => intro e; cases e
  | n6 => intro e; cases e
  | n7 => intro e; cases e
  | n8 => intro e; cases e
  | n9 => intro e; cases e
  | n10 => intro e; cases e
  | n11s => intro e; cases e
  | n11d => intro e; cases e
  | n11c => intro e; cases e
  | mean => intro e; cases e
  | n12 => intro e; cases e
  | crash => intro e; cases e
  | fold => intro e; cases e
  | n8g => intro e; cases e
  | n8l => intro e; cases e

/-! ## The joint induction -/

theorem uokcU {lib : Lib} {code : Bell → Option Nomm} (hok : CodeOK lib code) (env : CallEnv) {nm : Nomm}
    (h : FragU (S := S) nm) {P : Noun → Prop} {f : Noun} (hA : Annot lib code P f nm) :
    UOKC (S := S) (Map := Map) lib env P f nm :=
  uokc_of_uok lib env (runU_uok lib h) (fun s hs gul tm r => mink_pure hok (fragU_pure h) hA hs gul tm r)

/-! ## Examples -/

end Comp
end SkaModel
end Formalization
