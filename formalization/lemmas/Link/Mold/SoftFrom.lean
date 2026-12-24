import lemmas.Link.Mold.SoftSplit
import lemmas.Link.Mold.Soft
import lemmas.Hoon.LibSpin

/-!
# `+soft-from` (helper k22)

The gate of the `+spin` of `+soft-from` (Hoon `desk/lib/nock-compilation.hoon`, `++  soft-from`) with the steps of the
Hoon: `softFromEntH` reads `sofp.gen` by `+get:by`, asserts `+soft-sane`, retires the label and names the part anew;
the model's `softFromEnt` does the read and the assertion in one step (`softFromEnt_eqH`).  The model's own recursion
over the entries is the `spinT` that `spin_l2` asks for (`softFromEnts_spin`), the test of the arm a value
(`hasSofp`), and the arm is `softFromH` (`softFrom_eqH`).
-/

namespace Formalization
namespace Link

open Nock SkaModel SkaModel.Comp Compiler Hoon

variable {S : Type} [HoonSet S] {Map : Type → Type} [HoonMap Map]

/-- The gate of the `+spin` with the steps of the Hoon. -/
def softFromEntH (axe : Nat) (e : LazyEnt S) : CMS Map (LazyEnt S) := fun s =>
  match HoonMap.get s.sofp e.o with
  | Option.none => some (e, s)
  | some p => (do
      let b ← softSane e.o e.sure
      if b then do
        softEnd e.o
        if p.node = 0 then do
          let n ← softName ⟨p.o, p.node, 1⟩
          pure { e with o := n }
        else if p.pre = 0 then crashS else do
          let n ← softName ⟨p.o, p.node, Hoon.pegF axe p.pre⟩
          pure { e with o := n }
      else crashS : CMS Map (LazyEnt S)) s

theorem softFromEnt_eqH (axe : Nat) (e : LazyEnt S) : (softFromEnt axe e : CMS Map _) = softFromEntH axe e := by
  funext s
  unfold softFromEnt softFromEntH softSaneGot softSane sofpGet
  simp only [bind, StateT.bind, Option.bind_some]
  rcases hg : HoonMap.get s.sofp e.o with _ | p
  · simp only [pure, StateT.pure]
  · rcases hl : softLook p e.sure.lok with _ | _ | _ <;> by_cases h0 : p.node = 0 <;> by_cases h1 : p.pre = 0 <;>
      simp [crashS, StateT.bind, bind, hg, hl, h0, h1, pure, StateT.pure]

theorem softFromEnts_spin (axe : Nat) : ∀ (L : List (LazyEnt S)),
    (softFromEnts axe L : CMS Map _) = fun s => spinT (fun p s => softFromEntH axe p s) L s
  | [] => by funext s; simp [softFromEnts, spinT, pure, StateT.pure]
  | e :: L => by
    funext s
    simp only [softFromEnts, spinT, bind, StateT.bind, pure, StateT.pure, softFromEnts_spin axe L, softFromEnt_eqH]
    cases softFromEntH axe e s with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      cases spinT (fun p s => softFromEntH axe p s) L r.2 with
      | none => rfl
      | some q => rfl

/-- `|=(e=lazy-ent (~(has by sofp.gen) o.e))`. -/
def hasSofp (sofp : Map SoftPart) (o : Nat) : Bool := (HoonMap.get sofp o).isSome

theorem softFrom_eqH (axe : Nat) (laz : Lazy S) (s : GenSf Map) :
    softFrom axe laz s =
      if laz.ents = [] then some (laz, s) else
      if (laz.ents.any fun e => hasSofp s.sofp e.o) = false then some (laz, s) else
      (spinT (fun p s => softFromEntH axe p s) laz.ents s).map fun r => (⟨laz.sure, r.1⟩, r.2) := by
  unfold softFrom
  by_cases h1 : laz.ents = []
  · simp [h1]
  · by_cases h2 : (laz.ents.any fun e => (HoonMap.get s.sofp e.o).isSome) = false
    · simp only [List.isEmpty_iff, hasSofp, h1, h2, Bool.not_false, ↓reduceIte]
    · simp only [List.isEmpty_iff, hasSofp, h1, h2, Bool.not_eq_eq_eq_not, Bool.not_true, ↓reduceIte, softFromEnts_spin,
        Functor.map, StateT.map, bind, pure]
      cases spinT (fun p s => softFromEntH axe p s) laz.ents s <;> rfl

instance keepsDropS_softFromEntH (axe : Nat) (e : LazyEnt S) : KeepsDropS (softFromEntH axe e : CMS Map _) :=
  ⟨fun s r h => by
    unfold softFromEntH at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; rfl
    · refine @drop_ofS Map _ _ ?_ _ _ h
      keeps_dropS⟩

end Link
end Formalization

#print axioms Formalization.Link.softFromEnt_eqH
#print axioms Formalization.Link.softFromEnts_spin
#print axioms Formalization.Link.softFrom_eqH
#print axioms Formalization.Link.keepsDropS_softFromEntH
