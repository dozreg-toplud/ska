import lemmas.RunS.RunMeetLax
import lemmas.RunS.RunMonoC

variable {libS : Formalization.SkaModel.Lib} [Formalization.SkaModel.Comp.LibAt libS]
variable {blQ : Type} {blT : Formalization.SkaModel.Frame → blQ} {blO : Formalization.SkaModel.Frame → Formalization.SkaModel.Frame} {blG : Formalization.SkaModel.Trace → Prop} [Formalization.SkaModel.RunSpec.BlurAt blT blO blG]

/-! # The cut of `+meet-lax` and the texts (G), (K), (M) (track RN1, run forty-six, 2026-12-23)

`+meet-lax` cuts the block `o` (`cutG`, `RunMeetLax.lean`): `o` keeps its parameters, loses its body and hops to
the test of the flag; five new blocks, of which `bo-gen + 2` holds the body and the terminator that `o` held and
the other four have no op.  What the pass (`RunMonoC.lean`) needs of that state:

* `cutG_celKeep`: (K) across the cut, with no hypothesis: `o` has no op behind it, every other old block is as it
  was.
* `cutG_celLab`: every block of the cut is guarded when the body that `o` held is.
* `cutG_monoC`: (M) across the cut, when the body that `o` held is guarded (`o` is the target of a goal or the
  block of an entry: (G)).  A cut of a mono block would not keep (M): the body would move under a fresh label that
  the join reaches by a `%hop`.

No hypothesis says that `o` ends in a hop: the block `bo-gen + 2` ends as the old block `o` ended, which is the
first disjunct of `MonoC.step`.
-/

set_option maxRecDepth 8000

namespace Formalization.SkaModel.RunSpec

open Nock Formalization.SkaModel Formalization.SkaModel.Comp
open Formalization.SkaModel.Raw Formalization.SkaModel.Raw.RawStGenCheck
open Formalization.SkaModel.Raw.SectCountCheck
open Formalization.Compiler (TreapMap)

/-- The blocks of the cut, read through a state whose blocks are those of `cutG`. -/
private theorem cut_get {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need}
    {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) (x : Nat) :
    HoonMap.get s'.g.blocks x =
      if x = o then some { b with body := [], fin := Termin.hop ⟨[], s.g.bo + 4⟩ } else
      if x = s.g.bo + 2 then some ⟨[], b.body, b.fin⟩ else
      if x = s.g.bo + 4 then some ⟨[], [], Termin.brz R (jmp0 s.g.bo) (jmp0 (s.g.bo + 1))⟩ else
      if x = s.g.bo + 1 then some ⟨[], [], Termin.hop ⟨(flattenNeed t1).map some, s.g.bo + 3⟩⟩ else
      if x = s.g.bo then some ⟨[], [], Termin.hop ⟨(flattenNeed t0).map some, s.g.bo + 3⟩⟩ else
      if x = s.g.bo + 3 then some ⟨flattenNeed t, [], Termin.hop (jmp0 (s.g.bo + 2))⟩ else
        HoonMap.get s.g.blocks x :=
  (congrArg (fun m => HoonMap.get m x) e).trans (cutG_blocks s.g o b tag g t t0 t1 R x)

/-- What a block of the cut is: an old block as it was, the block that holds what `o` held, or a block with no
op whose targets are new labels. -/
private theorem cut_cases {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat} {t t0 t1 : Need}
    {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) {x : Nat} {bx : Blob}
    (hg : HoonMap.get s'.g.blocks x = some bx) :
    (x ≠ o ∧ HoonMap.get s.g.blocks x = some bx) ∨
    (x = s.g.bo + 2 ∧ bx.body = b.body ∧ bx.fin = b.fin) ∨
    (bx.body = [] ∧ ∀ y ∈ finTargets bx.fin, s.g.bo ≤ y) := by
  rw [cut_get e] at hg
  split at hg
  · cases hg
    exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets] at hy; omega⟩)
  · rename_i hxo
    split at hg
    · rename_i hx
      cases hg
      exact Or.inr (Or.inl ⟨hx, rfl, rfl⟩)
    · split at hg
      · cases hg
        exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets, jmp0] at hy; omega⟩)
      · split at hg
        · cases hg
          exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets] at hy; omega⟩)
        · split at hg
          · cases hg
            exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets] at hy; omega⟩)
          · split at hg
            · cases hg
              exact Or.inr (Or.inr ⟨rfl, fun y hy => by simp [finTargets, jmp0] at hy; omega⟩)
            · exact Or.inl ⟨hxo, hg⟩

/-- **(K) across the cut of `+meet-lax`**: the block `o` has no op behind the cut and every other old block is as
it was.  No hypothesis on what `o` held. -/
theorem cutG_celKeep {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) : CelKeep s s' := by
  refine CelKeep.step fun x bx hx hg => ?_
  rcases cut_cases e hg with ⟨-, hold⟩ | ⟨hx2, -, -⟩ | ⟨hnil, -⟩
  · exact Or.inr ⟨[], bx, hold, rfl, opsCel_nil⟩
  · omega
  · exact Or.inl (by rw [hnil]; exact opsCel_nil)

/-- **Every label at or above the old `bo-gen` is guarded behind the cut**, when the body that `o` held is. -/
theorem cutG_celLab {s s' : GenSf TM} (hl : Lab s) {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (hcl : OpsCel b.body) {x : Nat} (hx : s.g.bo ≤ x) : CelLab s' x := by
  intro bx hg
  rcases cut_cases e hg with ⟨-, hold⟩ | ⟨-, hb, -⟩ | ⟨hnil, -⟩
  · exact absurd (hl x bx hold).1 (by omega)
  · rw [hb]; exact hcl
  · rw [hnil]; exact opsCel_nil

/-- The block `o` has no op behind the cut. -/
theorem cutG_celLab_cut {s s' : GenSf TM} {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks) : CelLab s' o := by
  intro bx hg
  rw [cut_get e, if_pos rfl] at hg
  cases hg
  exact opsCel_nil

/-- **(M) across the cut of `+meet-lax`**, when the body that `o` held is guarded.  `hu` is `StOK.uses` (the
registers that a block reads are below `re-gen`): the proxy of the flag is the fresh register `R`. -/
theorem cutG_monoC {s s' : GenSf TM} (h : MonoC s) (hl : Lab s) {o : Nat} {b : Blob} {tag : List Nat} {g : Nat}
    {t t0 t1 : Need} {R : Nat} (e : s'.g.blocks = (cutG s.g o b tag g t t0 t1 R).blocks)
    (ec : s'.g.cond = HoonMap.put s.g.cond R (g, tag))
    (hb : HoonMap.get s.g.blocks o = some b) (hcl : OpsCel b.body) (hR : s.g.re ≤ R)
    (hu : ∀ x bx, HoonMap.get s.g.blocks x = some bx → ∀ r ∈ bx.body.flatMap Opt.poleRegs, r < s.g.re) :
    MonoC s' := by
  refine h.step (fun x bx r hbx hr hn => ?_) fun x bx hg => ?_
  · rw [ec, HoonMap.get_put, if_neg (by have := hu x bx hbx r hr; omega)]
    exact hn
  · rcases cut_cases e hg with ⟨-, hold⟩ | ⟨-, hbd, hfin⟩ | ⟨hnil, htg⟩
    · exact Or.inl hold
    · exact Or.inr ⟨by rw [hbd]; exact hcl, Or.inl ⟨o, b, hb, hfin⟩⟩
    · exact Or.inr ⟨by rw [hnil]; exact opsCel_nil, Or.inr fun y hy => cutG_celLab hl e hcl (htg y hy)⟩

end Formalization.SkaModel.RunSpec

#print axioms Formalization.SkaModel.RunSpec.cutG_celKeep
#print axioms Formalization.SkaModel.RunSpec.cutG_celLab
#print axioms Formalization.SkaModel.RunSpec.cutG_celLab_cut
#print axioms Formalization.SkaModel.RunSpec.cutG_monoC
