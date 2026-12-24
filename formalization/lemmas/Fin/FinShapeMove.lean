import lemmas.Fin.FinShapeLerf

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]

/-!
# The relation by blocks moves along the two walks (track FIN, run twelve)

The step laws of the arms give the relation by blocks (`RelB` of `FinShapeBlocks.lean`) for the need an arm
returns, at the moment behind the arm.  A walk holds other needs meanwhile (at a cons, the need of the tail
while the head is run), and it grows the renaming by the fresh pairs of `+past`, `+bound`, `+sect`.

`RelB.move`: a `laze` and a lazy need related by blocks at one moment under one renaming are related at another
moment under a renaming that holds the first, where the identifiers of the `laze` are in `sofs.gen` as they
were and the blocks of the lazy need are soft labels as they were.

`RelB.frame`: the same from the frame `Frm` of an arm that ran over other entries: the blocks of the lazy need
are older than the arm's run and are none of the entries the arm ran over.
-/

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace Formalization.SkaModel.RunSpec
namespace Drv

open Nock Formalization.SkaModel Formalization.SkaModel.Comp Formalization.Compiler
open Formalization.SkaModel.Total
open Formalization.SkaModel.Raw.RawStGenCheck (TM)
open Lazy

/-- One renaming of a compile holds another. -/
structure Rens.Le (ρ ρ' : Rens) : Prop where
  mf : ∀ a b, ρ.mf a b → ρ'.mf a b
  mo : ∀ a b, ρ.mo a b → ρ'.mo a b
  ms : ∀ a b, ρ.ms a b → ρ'.ms a b

theorem Rens.Le.refl (ρ : Rens) : ρ.Le ρ := ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Rens.Le.trans {ρ ρ' ρ'' : Rens} (h : ρ.Le ρ') (h' : ρ'.Le ρ'') : ρ.Le ρ'' :=
  ⟨fun a b x => h'.mf a b (h.mf a b x), fun a b x => h'.mo a b (h.mo a b x), fun a b x => h'.ms a b (h.ms a b x)⟩

theorem WayR.mono {R R' : Nat → Nat → Prop} (hR : ∀ a b, R a b → R' a b) {w w' : LazyWay} (h : WayR R w w') :
    WayR R' w w' := by
  induction h with
  | nil => exact F2.nil
  | cons hab _ ih => exact F2.cons ⟨hR _ _ hab.1, hab.2⟩ ih

theorem BlkE.move {sofs sofs' : LS} {sofp sofp' : TM SoftPart} {ρ ρ' : Rens} (hρ : ρ.Le ρ')
    {A : List (LazeEnt LS)} {B : List (LazyEnt LS)} (h : BlkE sofs sofp ρ A B) :
    (∀ e ∈ A, sofsHas sofs' e.o = sofsHas sofs e.o) →
    (∀ x ∈ B, HoonMap.get sofp' x.o = HoonMap.get sofp x.o) → BlkE sofs' sofp' ρ' A B := by
  induction h with
  | nil => intro _ _; exact BlkE.nil
  | one e x h1 h2 h3 h4 h5 h6 _ ih =>
    intro hs hp
    exact BlkE.one e x (by rw [hs e (List.mem_cons_self ..)]; exact h1)
      (by rw [hp x (List.mem_cons_self ..)]; exact h2) (hρ.mo _ _ h3) (WayR.mono hρ.mf h4) h5 h6
      (ih (fun e' he => hs e' (List.mem_cons_of_mem _ he)) (fun x' hx => hp x' (List.mem_cons_of_mem _ hx)))
  | soft e blk c h1 h2 h3 h4 h5 h6 h7 h8 h9 _ ih =>
    intro hs hp
    refine BlkE.soft e blk c (by rw [hs e (List.mem_cons_self ..)]; exact h1) h2 (hρ.ms _ _ h3) ?_ h5 h6 h7 h8 h9
      (ih (fun e' he => hs e' (List.mem_cons_of_mem _ he)) (fun x' hx => hp x' (List.mem_append_right _ hx)))
    intro x hx
    obtain ⟨⟨p, hp', hc⟩, hw⟩ := h4 x hx
    exact ⟨⟨p, by rw [hp x (List.mem_append_left _ hx)]; exact hp', hc⟩, WayR.mono hρ.mf hw⟩

/-- **The relation by blocks at another moment, under a renaming that holds the first.** -/
theorem RelB.move {sofs sofs' : LS} {sofp sofp' : TM SoftPart} {ρ ρ' : Rens} (hρ : ρ.Le ρ') {l : Laze LS}
    {z : Lazy LS} (h : RelB sofs sofp ρ l z) (hs : ∀ e ∈ l.ents, sofsHas sofs' e.o = sofsHas sofs e.o)
    (hp : ∀ x ∈ z.ents, HoonMap.get sofp' x.o = HoonMap.get sofp x.o) : RelB sofs' sofp' ρ' l z :=
  ⟨h.ned, h.lok, h.ents.move hρ hs hp⟩

/-- **The relation by blocks behind an arm that ran over other entries** (`ze`): the blocks of the lazy need
are older than the run and none of them is a block of `ze`. -/
theorem RelB.frame {sofs : LS} {ρ ρ' : Rens} (hρ : ρ.Le ρ') {l : Laze LS} {z : Lazy LS}
    {ze : List (LazyEnt LS)} {st st' : GenSf TM} (h : RelB sofs st.sofp ρ l z) (hf : Frm ze st st')
    (hold : ∀ x ∈ z.ents, x.o < st.g.bo) (hno : ∀ x ∈ z.ents, ∀ y ∈ ze, y.o ≠ x.o) :
    RelB sofs st'.sofp ρ' l z :=
  h.move hρ (fun _ _ => rfl) (fun x hx => hf.old x.o (hold x hx) (hno x hx))

end Drv
end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.Drv.RelB.move
#print axioms Formalization.SkaModel.RunSpec.Drv.RelB.frame
