import lemmas.Opt.CelView

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The cell guard at the end of the walk: the two field texts (track OPT, run one; (CEL))

The emitters of `%hed` / `%tal` in the walk are `+kern-need` (a `%cel` of the register in the same body) and, at
mono `&` only, `+mono-try-call` (a block entered only by the yes edge of a `%clq` of the register).  What the walk
leaves is a static fact of its end state, to be a field of the totality track's `PreOptN` (mono `|`) and `PreOpt`
(mono `&`).  This file holds the two texts as definitions over a state, so that they are checked by Lean before
they are copied, and the way from them to `CelLocal` of the view through `unproxy` (`lemmas/Opt/CelView.lean`):

* `CelBodyW g` (the text for `PreOptN nex s` at `g := s.g`): seen through `unproxy`, a `%hed` / `%tal` is behind a
  `%cel` of its register in its own body, with no write of the register between.
* `CelLocalW g ent E` (the text for `PreOpt nex s` at `g := s.g`, `ent := nex.th.there`, `E := entRegs nex`): that,
  or the block (not `0`, not `ent`) does not take the register as a parameter, has it in no entry of the need at the
  block (`r ∉ E o`; what `lemmas/Opt/CelMono.lean` needs behind the fronts of `+kern`), writes it at no op before,
  and every jump into the block is the yes edge of a `%clq` of the register.
* `celLocalW_of_body`, **`celLocal_of_walk`** : `CelLocalW g ent E → CelLocal (renView g.blocks (unproxy g.cond)) ent`.

Rows (EXECUTED, the 25 sets, `OPT celLocU` and the control "no annotation"): `CelLocalW` 0 false at 1253 end states
of the walk at mono `&` (its first disjunct alone is false at 693 of them); `CelBodyW` 0 false at 2425 end states of
the walk at mono `|`.  NOT proved here: the two facts of the walk.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace Formalization
namespace SkaModel
namespace Opt

open Nock Formalization.SkaModel.Comp Formalization.SkaModel.Total
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Glue Formalization.SkaModel.Path Formalization.Compiler Formalization.Hoon

/-- **The field text for `PreOptN`** (the walk at mono `|`): the in-body guard seen through `unproxy`. -/
def CelBodyW (g : Comp.Gen TM) : Prop :=
  ∀ o b i p r, HoonMap.get g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    ∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r

/-- **The field text for `PreOpt`** (the walk at mono `&`), entered at `ent`, at `E := entRegs nex` (the registers
of the entries of the need at a block): the in-body guard, or the register is no parameter and no register of an
entry at the block, is not written before, and every jump into the block is the yes edge of a `%clq` of it. -/
def CelLocalW (g : Comp.Gen TM) (ent : Nat) (E : Nat → List Nat) : Prop :=
  ∀ o b i p r, HoonMap.get g.blocks o = Option.some b →
    (b.body.map (renPole (unproxy g.cond)))[i]? = Option.some p → Glue.splitReg p = Option.some r →
    (∃ j : Nat, j < i ∧ (b.body.map (renPole (unproxy g.cond)))[j]? = Option.some (Pole.cel r) ∧
      ∀ l, j < l → l < i → ∀ q, (b.body.map (renPole (unproxy g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) ∨
    (o ≠ 0 ∧ o ≠ ent ∧ r ∉ b.par.map (unproxy g.cond) ∧ r ∉ E o ∧
      (∀ l, l < i → ∀ q, (b.body.map (renPole (unproxy g.cond)))[l]? = Option.some q →
        aliasDst q ≠ Option.some r) ∧
      ∀ o' b' j, HoonMap.get g.blocks o' = Option.some b' → j ∈ getJmps b'.fin → j.there = o →
        ∃ s1 z w, b'.fin = Termin.clq s1 z w ∧ unproxy g.cond s1 = r ∧ w.there ≠ o)

theorem celLocalW_of_body {g : Comp.Gen TM} (h : CelBodyW g) (ent : Nat) (E : Nat → List Nat) :
    CelLocalW g ent E :=
  fun o b i p r hb hp hs => Or.inl (h o b i p r hb hp hs)

/-- **The field text gives the local form of the view through `unproxy`.** -/
theorem celLocal_of_walk {g : Comp.Gen TM} {ent : Nat} {E : Nat → List Nat} (h : CelLocalW g ent E) :
    CelLocal (renView g.blocks (unproxy g.cond)) ent := by
  intro o b' i p r hb hp hs
  obtain ⟨b, hb0, rfl⟩ := Option.map_eq_some_iff.mp hb
  rcases h o b i p r hb0 hp hs with h1 | ⟨h0, he, hpar, -, hw, hy⟩
  · exact Or.inl h1
  · refine Or.inr ⟨h0, he, hpar, hw, ?_⟩
    intro o' c' j' hc hj ho'
    obtain ⟨c, hc0, rfl⟩ := Option.map_eq_some_iff.mp hc
    have hj1 : j' ∈ (getJmps c.fin).map (renJmp (unproxy g.cond)) := by rw [← getJmps_renFin]; exact hj
    obtain ⟨j, hj0, rfl⟩ := List.mem_map.mp hj1
    obtain ⟨s1, z, w, e, es, ne⟩ := hy o' c j hc0 hj0 ho'
    exact ⟨renJmp _ z, renJmp _ w, by show renFin _ c.fin = _; rw [e, ← es]; rfl, ne⟩

/-- The local form at the end of a walk at mono `|`, at any entry block. -/
theorem celLocal_of_walkN {g : Comp.Gen TM} (h : CelBodyW g) (ent : Nat) :
    CelLocal (renView g.blocks (unproxy g.cond)) ent :=
  celLocal_of_walk (celLocalW_of_body h ent fun _ => [])

end Opt
end SkaModel
end Formalization

#check @Formalization.SkaModel.Opt.celLocal_of_walk
#check @Formalization.SkaModel.Opt.celLocal_of_walkN
#print axioms Formalization.SkaModel.Opt.celLocal_of_walk
#print axioms Formalization.SkaModel.Opt.celLocal_of_walkN
